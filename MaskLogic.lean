import CoreDefs
namespace CIM24Mask

def test (x : UInt64) (i : Fin 64) := x.toBitVec.getLsbD i.val

theorem test_agreement (a b x : UInt64) (i : Fin 64) :
    test ((x ^^^ a) &&& ~~~(a ^^^ b)) i =
      (decide (test a i = test b i) && decide (test x i ≠ test a i)) := by
  simp only [test, UInt64.toBitVec_and, UInt64.toBitVec_not, UInt64.toBitVec_xor,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, i.isLt,
    decide_true, Bool.true_and]
  have h : ∀ aa bb xx : Bool, ((xx ^^ aa) && !(aa ^^ bb)) =
      (decide (aa = bb) && decide (xx ≠ aa)) := by decide
  exact h _ _ _

theorem zero_iff (a : UInt64) : a = 0 ↔ ∀ i, test a i = false := by
  rw [← UInt64.toBitVec_inj, BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h i
    simpa [test, UInt64.toBitVec_zero, BitVec.getLsbD_zero] using h i.val i.isLt
  · intro h i hi
    simpa [test, UInt64.toBitVec_zero, BitVec.getLsbD_zero] using h ⟨i,hi⟩

theorem agreement (a b x : UInt64) :
    (x ^^^ a) &&& ~~~(a ^^^ b) = 0 ↔
    ∀ i : Fin 64, test a i = test b i → test x i = test a i := by
  rw [zero_iff]
  simp only [test_agreement]
  constructor
  · intro h i hi
    have e := h i
    simpa [hi] using e
  · intro h i
    by_cases hi : test a i = test b i
    · simp [hi, h i hi]
    · simp [hi]

theorem xor_test (a b : UInt64) (i : Fin 64) :
    test (a ^^^ b) i = decide (test a i ≠ test b i) := by
  simp only [test, UInt64.toBitVec_xor, BitVec.getLsbD_xor]
  have h : ∀ aa bb : Bool, (aa ^^ bb) = decide (aa ≠ bb) := by decide
  exact h _ _

theorem test_injective : Function.Injective (fun x : UInt64 => test x) := by
  intro a b h
  rw [← UInt64.toBitVec_inj, BitVec.eq_of_getLsbD_eq_iff]
  intro i hi
  exact congrFun h ⟨i,hi⟩

#print axioms agreement
#print axioms test_injective
end CIM24Mask
