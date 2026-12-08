import Canonical
import CoreDefs

set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24Bridge
open CIM24Canonical

def coordBit (x : UInt64) (i : Coord) := x.toBitVec.getLsbD i.val

def required (i : Coord) : Skeleton :=
  packSkeleton (fun u v =>
    subset i u && decide (u < top i) && decide (v = top i))

def reqCheck (m : Skeleton) (r : Nat) : Bool := (m.val &&& r) == r

theorem testBit_required (i : Coord) (u : V) (h : u < top i) :
    (required i).val.testBit (arcIndex u (top i)) = subset i u := by
  simp [required, packSkeleton_at _ h, h]



theorem arc_index_inv : ∀ j : Fin 15, (invArc j).1 < (invArc j).2 ∧
    arcIndex (invArc j).1 (invArc j).2 = j.val := by native_decide

theorem reqCheck_iff (m : Skeleton) (i : Coord) :
    reqCheck m (required i).val = true ↔ imCoord (orderedArc m) i = true := by
  rw [imCoord_at_top]
  simp only [List.all_eq_true, reqCheck, beq_iff_eq]
  constructor
  · intro he u _
    by_cases hsub : subset i u = true
    · by_cases hu : u = top i
      · simp [hu]
      · have hle := le_top i u hsub
        have hl : u < top i := by
          change u.val < (top i).val
          exact Nat.lt_of_le_of_ne hle (fun e => hu (Fin.ext e))
        have hreq : (required i).val.testBit (arcIndex u (top i)) = true :=
          (testBit_required i u hl).trans hsub
        have ht := congrArg (fun n : Nat => n.testBit (arcIndex u (top i))) he
        simp [Nat.testBit_and, hreq] at ht
        simp [orderedArc, hl, ht]
    · have hf : subset i u = false := by
        cases he : subset i u with
        | false => rfl
        | true => exact (hsub he).elim
      simp [hf]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro n
    rw [Nat.testBit_and]
    cases hr : (required i).val.testBit n with
    | false => simp
    | true =>
      have hn : n < 15 := by
        by_cases hn : n < 15
        · exact hn
        · have hn' : 15 ≤ n := Nat.le_of_not_gt hn
          have hlt : (required i).val < 2 ^ n :=
            Nat.lt_of_lt_of_le (required i).isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hn')
          rw [Nat.testBit_lt_two_pow hlt] at hr
          contradiction
      let j : Fin 15 := ⟨n, hn⟩
      let u := (invArc j).1
      let v := (invArc j).2
      have hi := arc_index_inv j
      change u < v ∧ arcIndex u v = n at hi
      rw [← hi.2, required, packSkeleton_at _ hi.1] at hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨⟨hsub, hul⟩, hv⟩ := hr
      have hn' : u ≠ top i := fun e => Fin.lt_irrefl (top i) (e ▸ hul)
      have ha := h u (range_mem u)
      simp [hsub, hn', orderedArc, hul] at ha
      rw [← hv, hi.2] at ha
      simp [ha]

theorem reqCheck_eq (m : Skeleton) (i : Coord) :
    reqCheck m (required i).val = imCoord (orderedArc m) i :=
  Bool.eq_iff_iff.mpr (reqCheck_iff m i)

def reqs : Array Nat := Array.ofFn (fun i : Coord => (required i).val)

def coordsOK : Bool :=
  CIM24.canonical.size == 32768 &&
  (Array.range 32768).all (fun m =>
    (Array.range 57).all (fun i =>
      CIM24.canonical[m]!.toBitVec.getLsbD i ==
        (((m &&& reqs[i]!) == reqs[i]!))))

theorem coordsChecked : coordsOK = true := by native_decide

theorem packSound (m : Skeleton) (i : Coord) :
    coordBit CIM24.canonical[m.val]! i = imCoord (orderedArc m) i := by
  have h := (Bool.and_eq_true_iff.mp coordsChecked).2
  have hm : m.val < (Array.range 32768).size := by simp
  have hi : i.val < (Array.range 57).size := by simp
  have e := Array.all_eq_true.mp (Array.all_eq_true.mp h m.val hm) i.val hi
  simp only [Array.getElem_range, beq_iff_eq] at e
  have hiR : i.val < reqs.size := by simp [reqs]
  have hr : reqs[i.val]! = (required i).val := by
    rw [getElem!_pos reqs i.val hiR]
    simp [reqs]
  simp only [hr] at e
  exact e.trans (reqCheck_eq m i)

#print axioms packSound
end CIM24Bridge
