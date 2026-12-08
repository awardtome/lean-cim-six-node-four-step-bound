import HubRoutes
open CIM24Hub
namespace CIM24
open CIM24Canonical CIM24Bridge CIM24Geometry CIM24Model
attribute [local irreducible] gen tables centers Ps sources NCs

theorem source_cases {a : UInt64} (ha : a ∈ sources) :
    (∃ c ∈ centers, R a c) ∨ (∃ c ∈ centers, a ∈ farSources ∧ Walk R 2 a c) := by
  unfold sources at ha
  simp only [Array.mem_push,Array.mem_append,Array.mem_map] at ha
  rcases ha with (⟨k,hk,rfl⟩|⟨⟨x,y,c⟩,ht,rfl⟩)|hc
  · obtain ⟨ch,r⟩ := near_witness hk
    exact Or.inl ⟨k.b,ch,r⟩
  · obtain ⟨ch,r⟩ := path_witness ht
    exact Or.inr ⟨c,ch,far_source_of_path ht,r⟩
  · subst a
    have h := nearInsideChecked
    simp only [insideCheck,Bool.and_eq_true] at h
    exact Or.inl ⟨_,Array.contains_iff_mem.mp h.1.2,R_refl _⟩

theorem generated_walk_four {x y : UInt64} (hx : x ∈ gen tables) (hy : y ∈ gen tables) :
    Walk R 4 x y := by
  obtain ⟨a,ha,p,hp,rfl⟩ := route_representative hx
  obtain ⟨b,hb,q,hq,rfl⟩ := route_representative hy
  rcases source_cases ha with ⟨s,hs,ras⟩|⟨s,hs,fa,ras⟩ <;>
    rcases source_cases hb with ⟨t,ht,rbt⟩|⟨t,ht,fb,rbt⟩
  · have h := (one (R_transport hp ras)).join
        (one (center_clique (center_transport hp hs) (center_transport hq ht)))
    exact (h.join (one (R_symm (R_transport hq rbt)))).join (one (R_refl _))
  · have h := (one (R_transport hp ras)).join
        (one (center_clique (center_transport hp hs) (center_transport hq ht)))
    exact h.join ((walk_transport hq rbt).rev R_symm)
  · have h := (walk_transport hp ras).join
        (one (center_clique (center_transport hp hs) (center_transport hq ht)))
    exact h.join (one (R_symm (R_transport hq rbt)))
  · obtain ⟨c,_,r1,r2⟩ := transformed_common_hub fa fb hp hq
    exact r1.join (r2.rev R_symm)

noncomputable def geometricStep (x y : Point Coord) : Prop :=
  x = y ∨ CIMDistance.PolyEdge CIM6Points x y

theorem walk_to_geometry {n : Nat} {x y : UInt64} (h : Walk R n x y) :
    Walk geometricStep n (cimPoint x) (cimPoint y) := by
  induction n generalizing y with
  | zero => exact congrArg cimPoint h
  | succ n ih =>
    obtain ⟨c,hc,hy⟩ := h
    exact ⟨cimPoint c,ih hc,hy.elim (fun e => Or.inl (congrArg cimPoint e)) Or.inr⟩

theorem cim6_walk_four {x y : Point Coord} (hx : x ∈ CIM6Points) (hy : y ∈ CIM6Points) :
    Walk geometricStep 4 x y := by
  obtain ⟨u,⟨Du,rfl⟩,rfl⟩ := hx
  obtain ⟨v,⟨Dv,rfl⟩,rfl⟩ := hy
  obtain ⟨a,ha,ea⟩ := (generated_dag_bits_iff (imset Du)).mpr ⟨Du,rfl⟩
  obtain ⟨b,hb,eb⟩ := (generated_dag_bits_iff (imset Dv)).mpr ⟨Dv,rfl⟩
  have h := walk_to_geometry (generated_walk_four ha hb)
  simpa only [cimPoint,ea,eb] using h

#print axioms cim6_walk_four
end CIM24
