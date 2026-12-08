import GenericCut
import FiniteCertificate
import GeneratedDAG
import Agreement57
open scoped BigOperators
set_option maxRecDepth 4096
namespace CIM24
open CIM24Canonical CIM24Bridge CIM24Mask CIM24Geometry

theorem singleton_test (i : Coord) (j : Fin 64) :
    test (CIM24.singleton i.val) j = decide (i.val = j.val) := by
  revert i j
  native_decide

theorem pick_coordinate (x : UInt64) (i : Coord) :
    (x &&& CIM24.singleton i.val ≠ 0) ↔ coordBit x i = true := by
  change ¬ (x &&& CIM24.singleton i.val = 0) ↔ _
  rw [CIM24Mask.zero_iff]
  simp only [not_forall]
  constructor
  · rintro ⟨j,h⟩
    simp only [test, UInt64.toBitVec_and, BitVec.getLsbD_and] at h
    change ¬ (x.toBitVec.getLsbD j.val && test (CIM24.singleton i.val) j) = false at h
    change ¬ (x.toBitVec.getLsbD j.val && test (CIM24.singleton i.val) j) = false at h
    rw [singleton_test] at h
    by_cases e : i.val = j.val
    · simpa [e,coordBit] using h
    · simp [e] at h
  · intro h
    refine ⟨⟨i.val, by have := i.isLt; omega⟩,?_⟩
    simp only [test, UInt64.toBitVec_and, BitVec.getLsbD_and]
    change ¬ (coordBit x i && test (CIM24.singleton i.val) (⟨i.val, by have := i.isLt; omega⟩ : Fin 64)) = false
    rw [h,singleton_test]
    simp

def cutWeights (l : List (Coord × Int)) (i : Coord) : Int :=
  (l.map (fun p => if p.1 = i then p.2 else 0)).sum

theorem cutWeights_cons (p : Coord × Int) (l : List (Coord × Int)) (i : Coord) :
    cutWeights (p::l) i = (if p.1 = i then p.2 else 0) + cutWeights l i := rfl

theorem intScore_cons (p : Coord × Int) (l : List (Coord × Int)) (a x : Coord → Bool) :
    intScore (cutWeights (p::l)) a x =
      (if x p.1 != a p.1 then p.2 else 0) + intScore (cutWeights l) a x := by
  unfold intScore
  simp only [cutWeights_cons]
  have e (i : Coord) :
      (if x i != a i then (if p.1 = i then p.2 else 0) + cutWeights l i else 0) =
        (if p.1 = i then (if x p.1 != a p.1 then p.2 else 0) else 0) +
         (if x i != a i then cutWeights l i else 0) := by
    by_cases hi : p.1 = i
    · subst i
      split <;> simp_all
    · simp [hi]
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

def encodedWeights (l : List (Coord × Int)) : List (UInt64 × Int) :=
  l.map (fun p => (CIM24.singleton p.1.val, p.2))

theorem score_cons (k : UInt64 × Int) (l : List (UInt64 × Int)) (a x : UInt64) :
    score ⟨0,0,k::l⟩ (x ^^^ a) =
      (if (x ^^^ a) &&& k.1 != 0 then k.2 else 0) + score ⟨0,0,l⟩ (x ^^^ a) := by
  have e (l : List (UInt64 × Int)) (d : UInt64) (r : Int) :
      l.foldl (fun t (b,v) => if d &&& b != 0 then t+v else t) r =
      r + l.foldl (fun t (b,v) => if d &&& b != 0 then t+v else t) 0 := by
    induction l generalizing r with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨b,v⟩ := p
      simp only [List.foldl_cons]
      by_cases h : d &&& b = 0
      · rw [if_neg (by simp [h]), if_neg (by simp [h]), ih]
      · rw [if_pos (by simpa using h), if_pos (by simpa using h), Int.zero_add, ih, ih v]
        omega
  change _ = _
  unfold score
  simp only [List.foldl_cons]
  rw [e]
  split <;> simp

theorem score_eq_intScore (l : List (Coord × Int)) (a x : UInt64) :
    score ⟨0,0,encodedWeights l⟩ (x ^^^ a) = intScore (cutWeights l) (coordBit a) (coordBit x) := by
  induction l with
  | nil => simp [score,encodedWeights,intScore,cutWeights]
  | cons p l ih =>
    change score ⟨0,0,(CIM24.singleton p.1.val,p.2)::encodedWeights l⟩ (x ^^^ a) = _
    rw [score_cons, intScore_cons, ih]
    have eq : (((x ^^^ a) &&& CIM24.singleton p.1.val) != 0) =
        (coordBit x p.1 != coordBit a p.1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne]
      rw [pick_coordinate]
      exact ⟨fun h => of_decide_eq_true ((xor_test x a ⟨p.1.val, by have := p.1.isLt; omega⟩).symm.trans h),
        fun h => (xor_test x a ⟨p.1.val, by have := p.1.isLt; omega⟩).trans (decide_eq_true h)⟩
    rw [eq]

#print axioms score_eq_intScore
end CIM24
