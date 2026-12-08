import IndexedCuts
import MaskLogic
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24

def addIdx (h : Std.HashMap Mask (Array Mask)) (a : Mask) :
    Std.HashMap Mask (Array Mask) :=
  h.insert (skeleton a) ((h.getD (skeleton a) #[]).push a)

theorem bucket_cons (v x : Mask) (h : Std.HashMap Mask (Array Mask)) :
    x ∈ (addIdx h v).getD (skeleton x) #[] ↔
      x = v ∨ x ∈ h.getD (skeleton x) #[] := by
  unfold addIdx
  rw [Std.HashMap.getD_insert]
  by_cases e : skeleton v = skeleton x
  · simp [e, Array.mem_push, eq_comm, or_comm]
  · have hv : x ≠ v := fun w => e (w ▸ rfl)
    simp [e, hv]

theorem bucket_fold (vs : List Mask) (h : Std.HashMap Mask (Array Mask)) (x : Mask) :
    x ∈ (vs.foldl addIdx h).getD (skeleton x) #[] ↔
    x ∈ vs ∨ x ∈ h.getD (skeleton x) #[] := by
  induction vs generalizing h with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons, ih, bucket_cons]
    simp only [List.mem_cons]
    grind

theorem bucket_cover (vs : Array Mask) (x : Mask) (hx : x ∈ vs) :
    ∃ a : Array Mask, (skeleton x,a) ∈ (indexFast vs).toArray ∧ x ∈ a := by
  have hh : x ∈ (indexFast vs).getD (skeleton x) #[] := by
    change x ∈ (vs.foldl addIdx _).getD (skeleton x) #[]
    rw [← Array.foldl_toList, bucket_fold]
    exact Or.inl (Array.mem_toList_iff.mpr hx)
  rw [Std.HashMap.getD_eq_getD_getElem?] at hh
  cases he : (indexFast vs)[skeleton x]? with
  | none => simp [he] at hh
  | some a =>
    exact ⟨a, Std.HashMap.mem_toArray_iff_getElem?_eq_some.mpr he, by simpa [he] using hh⟩

theorem skeleton_agreement {a b x : Mask}
    (h : (x ^^^ a) &&& ~~~(a ^^^ b) = 0) :
    (skeleton x ^^^ skeleton a) &&& ~~~(a ^^^ b) = 0 := by
  apply (CIM24Mask.zero_iff _).mpr
  intro i
  have hh := (CIM24Mask.zero_iff _).mp h i
  simp only [CIM24Mask.test, skeleton, UInt64.toBitVec_and, UInt64.toBitVec_not,
    UInt64.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor,
    i.isLt, decide_true, Bool.true_and] at hh ⊢
  have ht : ∀ aa bb xx ss : Bool,
      ((xx ^^ aa) && !(aa ^^ bb)) = false →
      (((xx && ss) ^^ (aa && ss)) && !(aa ^^ bb)) = false := by decide
  exact ht _ _ _ _ hh

theorem goodIndexed_sound {s : Std.HashSet Mask} {k : Cert}
    (h : goodIndexed s (indexFast s.toArray).toArray k = true)
    {x : Mask} (hx : x ∈ s.toArray)
    (hxa : x ≠ k.a) (hxb : x ≠ k.b)
    (ha : (x ^^^ k.a) &&& ~~~(k.a ^^^ k.b) = 0) :
    score k (x ^^^ k.a) < 0 := by
  obtain ⟨a, hka, hxa'⟩ := bucket_cover s.toArray x hx
  unfold goodIndexed at h
  have h' := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨j, hj, he⟩ := Array.mem_iff_getElem.mp hka
  have hj' := Array.all_eq_true.mp h' j hj
  rw [he] at hj'
  simp [skeleton_agreement ha] at hj'
  obtain ⟨i, hi, he'⟩ := Array.mem_iff_getElem.mp hxa'
  have hi' := hj' i hi
  rw [he'] at hi'
  simpa [ha, hxa, hxb] using hi'

#print axioms goodIndexed_sound
end CIM24
