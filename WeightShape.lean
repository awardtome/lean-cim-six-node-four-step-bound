import CoreDefs
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24

def weightShape (w : UInt64 × Int) : Bool :=
  (List.finRange 57).any (fun i => singleton i.val == w.1)

def weightsOK : Bool :=
  let chk := fun a : Option (Array Cert) => (a.map (fun cs => cs.all (fun k => k.w.all weightShape))).getD false
  chk hubCerts && chk nearCerts && chk farCerts

theorem weightShape_sound {p : UInt64 × Int} (h : weightShape p = true) :
    ∃ i : Fin 57, singleton i.val = p.1 := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
  exact ⟨i,beq_iff_eq.mp hi⟩

theorem decode_weight_list (xs : List (UInt64 × Int)) (h : xs.all weightShape = true) :
    ∃ ys : List (Fin 57 × Int), xs = ys.map (fun p => (singleton p.1.val,p.2)) := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨i,hi⟩ := weightShape_sound h1
    obtain ⟨ys,hy⟩ := ih h2
    refine ⟨(i,x.2)::ys,?_⟩
    simp only [List.map_cons,← hy]
    rw [hi]
#print axioms decode_weight_list
end CIM24
