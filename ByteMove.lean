import SubsetRelabel
import PackBridge
import MaskLogic
set_option maxHeartbeats 180000
set_option maxRecDepth 65536
namespace CIM24Perm
open CIM24Canonical CIM24

theorem ij_inj {p : Array Nat} (hp : p ∈ allPerms) : Function.Injective (ij p) := by
  intro i j h
  have hs : ∀ v, subset i v = subset j v := by
    intro v
    rw [← transports_subset hp i v, ← transports_subset hp j v, h]
  have unique : ∀ a b : Coord, ((List.finRange 6).all fun v => subset a v == subset b v) = true → a = b := by
    native_decide
  apply unique
  apply List.all_eq_true.mpr
  intro v _
  simp [hs]

theorem ij_raw {p : Array Nat} (hp : p ∈ allPerms) (i : Coord) :
    (ij p i).val = subindex (encSub p subs[i.val]!) := by
  obtain ⟨k,hk,hkp⟩ := Array.mem_iff_getElem.mp hp
  have h := Array.all_eq_true.mp coordsMapChecked k hk
  rw [hkp] at h
  have hi : i.val < (Array.ofFn (fun j : Coord => j)).size := by simp
  have hh := Array.all_eq_true.mp h i.val hi
  simp only [Array.getElem_ofFn, ib, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact Nat.mod_eq_of_lt hh.1

theorem byte_lt (x : UInt64) (k : UInt64) : chunk x k < 256 := by
  have h : ((x >>> k) &&& (255 : UInt64)).toNat ≤ (255 : UInt64).toNat := by
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  exact Nat.lt_of_le_of_lt h (by decide)

theorem chunk_test (x : UInt64) (k l : Nat) (hk : k < 64) (hl : l < 8) :
    (chunk x k.toUInt64).testBit l = x.toBitVec.getLsbD (k+l) := by
  simp only [chunk, UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_shiftRight, Nat.testBit_shiftRight]
  have hK : k.toUInt64.toNat = k := by
    change (UInt64.ofNat k).toNat = k
    change k % 2^64 = k
    exact Nat.mod_eq_of_lt (by omega)
  have hb : (255 : Nat).testBit l = true := by
    have small : ∀ i : Fin 8, (255 : Nat).testBit i.val = true := by decide
    exact small ⟨l,hl⟩
  rw [hK, Nat.mod_eq_of_lt hk, show (255 : UInt64).toNat = 255 by decide, hb, Bool.and_true]
  rfl

theorem orBit (a b : UInt64) (n : Nat) :
    (a ||| b).toBitVec.getLsbD n = (a.toBitVec.getLsbD n || b.toBitVec.getLsbD n) := by
  simp only [UInt64.toBitVec_or, BitVec.getLsbD_or]

theorem foldBit (xs : List Nat) (f : Nat → UInt64) (r : UInt64) (n : Nat) :
    (xs.foldl (fun t i => t ||| f i) r).toBitVec.getLsbD n =
      (r.toBitVec.getLsbD n || xs.any (fun i => (f i).toBitVec.getLsbD n)) := by
  induction xs generalizing r with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih, orBit, List.any_cons, Bool.or_assoc]

theorem dst_bit {p : Array Nat} (hp : p ∈ allPerms) (s : Nat) (i : Coord) :
    ((dst p)[s]?.getD 0).toBitVec.getLsbD (ij p i).val = decide (s = i.val) := by
  have size : (dst p).size = 57 := by simp [dst,show subs.size = 57 by decide]
  by_cases hs : s < 57
  · have hD : s < (dst p).size := by omega
    let j : Coord := ⟨s,hs⟩
    have hj := ij_raw hp j
    have anyArray (ar : Array UInt64) (n : Nat) (hn : n < ar.size) : ar[n]? = some (ar[n]'hn) := getElem?_pos ar n hn
    have ho := anyArray (dst p) s hD
    simp only [ho, Option.getD_some]
    simp only [dst, Array.getElem_map]
    have hS : s < subs.size := by rw [show subs.size = 57 by decide]; exact hs
    change (ij p j).val = subindex (encSub p subs[s]!) at hj
    rw [getElem!_pos subs s hS] at hj
    rw [← hj]
    have hbits : ∀ a b : Coord, (singleton a.val).toBitVec.getLsbD b.val = decide (a = b) := by
      native_decide
    rw [hbits]
    have e : (ij p j = ij p i) ↔ (s = i.val) :=
      ⟨fun z => congrArg Fin.val (ij_inj hp z),fun z => congrArg (ij p) (Fin.ext z)⟩
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using e)
  · have anyArray (ar : Array UInt64) (n : Nat) (hn : ¬n < ar.size) : ar[n]? = none := getElem?_neg ar n hn
    have hn := anyArray (dst p) s (by omega)
    rw [hn]
    simp [show s ≠ i.val by have := i.isLt; omega]

theorem table_bit {p : Array Nat} (hp : p ∈ allPerms) (k b : Nat) (hk : k < 8) (hb : b < 256)
    (i : Coord) :
    ((table p)[k]![b]!).toBitVec.getLsbD (ij p i).val =
       (decide (k = i.val / 8) && b.testBit (i.val % 8)) := by
  rw [getElem!_pos (table p) k (by simpa [table] using hk)]
  simp only [table, Array.getElem_map, Array.getElem_range]
  rw [getElem!_pos _ b (by simpa using hb)]
  simp only [Array.getElem_map, Array.getElem_range]
  have step : (fun (t : UInt64) l => if b.testBit l then t ||| (dst p)[k*8+l]?.getD 0 else t) =
    (fun (t : UInt64) l => t ||| (if b.testBit l then (dst p)[k*8+l]?.getD 0 else 0)) := by
    funext t l
    split <;> simp
  rw [step, foldBit]
  simp only [UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨l,hl,he⟩
    split at he
    · rename_i h
      rw [dst_bit hp, decide_eq_true_eq] at he
      have hk' : k = i.val / 8 := by omega
      refine ⟨hk', ?_⟩
      rwa [show i.val % 8 = l by omega]
    · simp at he
  · rintro ⟨hk',h⟩
    refine ⟨i.val % 8, by omega, ?_⟩
    rw [if_pos h,dst_bit hp,decide_eq_true_eq]
    omega

theorem move_bit {p : Array Nat} (hp : p ∈ allPerms) (x : UInt64) (i : Coord) :
    CIM24Bridge.coordBit (move (table p) x) (ij p i) = CIM24Bridge.coordBit x i := by
  have h (k : Nat) (hk : k < 8) :
      ((table p)[k]![chunk x (8*k).toUInt64]!).toBitVec.getLsbD (ij p i).val =
      (decide (k = i.val / 8) && x.toBitVec.getLsbD i.val) := by
    rw [table_bit hp k _ hk (byte_lt _ _), chunk_test x (8*k) (i.val % 8) (by omega) (by omega)]
    by_cases hki : k = i.val / 8
    · rw [show 8*k + i.val % 8 = i.val by omega]
    · simp [hki]
  unfold CIM24Bridge.coordBit move
  simp only [orBit]
  have h0 := h 0 (by decide)
  rw [show (8 * 0 : Nat).toUInt64 = 0 by decide] at h0
  have h1 := h 1 (by decide)
  rw [show (8 * 1 : Nat).toUInt64 = 8 by decide] at h1
  have h2 := h 2 (by decide)
  rw [show (8 * 2 : Nat).toUInt64 = 16 by decide] at h2
  have h3 := h 3 (by decide)
  rw [show (8 * 3 : Nat).toUInt64 = 24 by decide] at h3
  have h4 := h 4 (by decide)
  rw [show (8 * 4 : Nat).toUInt64 = 32 by decide] at h4
  have h5 := h 5 (by decide)
  rw [show (8 * 5 : Nat).toUInt64 = 40 by decide] at h5
  have h6 := h 6 (by decide)
  rw [show (8 * 6 : Nat).toUInt64 = 48 by decide] at h6
  have h7 := h 7 (by decide)
  rw [show (8 * 7 : Nat).toUInt64 = 56 by decide] at h7
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  have hi : i.val / 8 < 8 := by have := i.isLt; omega
  have hc : ∀ j : Nat, j < 8 → j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    intro j hj
    omega
  rcases hc _ hi with e|e|e|e|e|e|e|e <;> simp [e]

#print axioms move_bit
#print axioms dst_bit
#print axioms table_bit
#print axioms ij_inj
#print axioms ij_raw
#print axioms chunk_test
end CIM24Perm
