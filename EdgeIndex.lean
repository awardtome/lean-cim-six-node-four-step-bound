import GeoRelabel
namespace CIM24
attribute [local irreducible] allPerms table gen

theorem mem_insert_list {α β : Type} [BEq β] [LawfulBEq β] [Hashable β]
    (f : α → β) (l : List α) (s : Std.HashSet β) (x : β) :
    x ∈ l.foldl (fun t z => t.insert (f z)) s ↔ x ∈ s ∨ ∃ z ∈ l, f z = x := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih]
    simp only [Std.HashSet.mem_insert,beq_iff_eq,List.mem_cons]
    constructor
    · rintro ((he|hs)|⟨z,hz,he⟩)
      · exact Or.inr ⟨a,Or.inl rfl,he⟩
      · exact Or.inl hs
      · exact Or.inr ⟨z,Or.inr hz,he⟩
    · rintro (hs|⟨z,(rfl|hz),he⟩)
      · exact Or.inl (Or.inr hs)
      · exact Or.inl (Or.inl he)
      · exact Or.inr ⟨z,hz,he⟩

theorem mem_insert_product {α β γ : Type} [BEq γ] [LawfulBEq γ] [Hashable γ]
    (f : α → β → γ) (as : List α) (bs : List β) (s : Std.HashSet γ) (x : γ) :
    x ∈ as.foldl (fun t z => bs.foldl (fun r y => r.insert (f z y)) t) s ↔
      x ∈ s ∨ ∃ a ∈ as, ∃ b ∈ bs, f a b = x := by
  induction as generalizing s with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih,mem_insert_list]
    simp only [List.mem_cons]
    constructor
    · rintro ((hs|hb)|⟨z,hz,he⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨a,Or.inl rfl,hb⟩
      · exact Or.inr ⟨z,Or.inr hz,he⟩
    · rintro (hs|⟨z,(rfl|hz),hb⟩)
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr hb)
      · exact Or.inr ⟨z,hz,hb⟩

theorem mem_edgeIndex (t : Array (Array (Array UInt64))) (cs : Array Cert) (x : UInt64 × UInt64) :
    x ∈ relNear t cs ↔ ∃ k ∈ cs, ∃ p ∈ t, (move p k.a,move p k.b) = x := by
  unfold relNear insertEdge
  simp only [← Array.foldl_toList,mem_insert_product,Std.HashSet.not_mem_emptyWithCapacity,
    false_or,Array.mem_toList_iff]

theorem geom_edge_of_near {cs : Array Cert} (hc : nearCerts = some cs) {a b : UInt64}
    (h : (a,b) ∈ relNear tables cs) : CIMDistance.PolyEdge CIM6Points (cimPoint a) (cimPoint b) := by
  obtain ⟨k,hk,t,ht,he⟩ := (mem_edgeIndex _ _ _).1 h
  obtain ⟨p,hp,rfl⟩ := Array.mem_map.mp ht
  have raw := geom_edge_of_stored (Or.inr (Or.inl ⟨cs,hc,hk⟩))
  have e := geom_edge_relabel hp raw
  injection he with ha hb
  rwa [ha,hb] at e

#print axioms geom_edge_of_near
end CIM24
