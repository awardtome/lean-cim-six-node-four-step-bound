import EdgeIndex
import HubLemma
namespace CIM24

def farIndex (cs : Array Cert) : EdgeSet :=
  cs.foldl (fun s k => insertEdge s k.a k.b) {}

def hubIndex (cs : Array Cert) : EdgeSet :=
  cs.foldl (fun s k => insertEdge (insertEdge s k.a k.b) k.b k.a) {}

def R (a b : UInt64) : Prop :=
  a = b ∨ CIMDistance.PolyEdge CIM6Points (cimPoint a) (cimPoint b)

theorem edge_swap {x y : CIM24Geometry.Point CIM24Canonical.Coord}
    (he : CIMDistance.PolyEdge CIM6Points x y) :
    CIMDistance.PolyEdge CIM6Points y x := by
  exact ⟨he.1.symm, by simpa only [segment_symm ℝ y x] using he.2⟩

theorem R_refl : Reflexive R := fun _ => Or.inl rfl

theorem R_symm : Symmetric R := by
  intro x y h
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (edge_swap h)

theorem R_transport {p : Array Nat} (hp : p ∈ allPerms) {x y : UInt64} (h : R x y) :
    R (move (table p) x) (move (table p) y) := by
  rcases h with h|h
  · exact Or.inl (congrArg (move (table p)) h)
  · exact Or.inr (geom_edge_relabel hp h)

theorem walk_transport {p : Array Nat} (hp : p ∈ allPerms) {n : Nat} {x y : UInt64}
    (h : CIM24Hub.Walk R n x y) :
    CIM24Hub.Walk R n (move (table p) x) (move (table p) y) := by
  induction n generalizing y with
  | zero => exact congrArg (move (table p)) h
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := h
    exact ⟨move (table p) c,ih hc,R_transport hp he⟩

theorem mem_farIndex (cs : Array Cert) (a b : UInt64) :
    (a,b) ∈ farIndex cs ↔ ∃ k ∈ cs, (k.a,k.b) = (a,b) := by
  simp only [farIndex,insertEdge,← Array.foldl_toList,mem_insert_list,
    Std.HashSet.not_mem_empty, false_or, Array.mem_toList_iff]

theorem hub_list (cs : List Cert) (s : EdgeSet) (x : UInt64 × UInt64) :
    x ∈ cs.foldl (fun ss k => insertEdge (insertEdge ss k.a k.b) k.b k.a) s ↔
    x ∈ s ∨ ∃ k ∈ cs, (k.a,k.b) = x ∨ (k.b,k.a) = x := by
  induction cs generalizing s with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons,ih]
    simp only [insertEdge, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((h|(h|h))|⟨k,hk,he⟩)
      · exact Or.inr ⟨c,Or.inl rfl,Or.inr h⟩
      · exact Or.inr ⟨c,Or.inl rfl,Or.inl h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k,Or.inr hk,he⟩
    · rintro (hs|⟨k,(rfl|hk),h⟩)
      · exact Or.inl (Or.inr (Or.inr hs))
      · rcases h with h|h
        · exact Or.inl (Or.inr (Or.inl h))
        · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨k,hk,h⟩

theorem mem_hubIndex (cs : Array Cert) (a b : UInt64) :
    (a,b) ∈ hubIndex cs ↔ ∃ k ∈ cs, (k.a,k.b) = (a,b) ∨ (k.b,k.a) = (a,b) := by
  simp only [hubIndex, ← Array.foldl_toList,hub_list,Std.HashSet.not_mem_empty,
    false_or, Array.mem_toList_iff]

theorem far_index_R {cs : Array Cert} (hc : farCerts = some cs) {a b : UInt64}
    (h : (a,b) ∈ farIndex cs) : R a b := by
  obtain ⟨k,hk,e⟩ := (mem_farIndex _ _ _).1 h
  injection e with ea eb
  have hh := geom_edge_of_stored (Or.inr (Or.inr ⟨cs,hc,hk⟩))
  rw [ea,eb] at hh
  exact Or.inr hh

theorem hub_index_R {cs : Array Cert} (hc : hubCerts = some cs) {a b : UInt64}
    (h : (a,b) ∈ hubIndex cs) : R a b := by
  obtain ⟨k,hk,e⟩ := (mem_hubIndex _ _ _).1 h
  have hh := geom_edge_of_stored (Or.inl ⟨cs,hc,hk⟩)
  rcases e with e|e
  · injection e with ea eb
    rw [ea,eb] at hh
    exact Or.inr hh
  · injection e with eb ea
    rw [ea,eb] at hh
    exact Or.inr (edge_swap hh)

#print axioms hub_index_R
#print axioms far_index_R
#print axioms walk_transport
end CIM24
