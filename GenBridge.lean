import ByteMove
set_option maxHeartbeats 120000
namespace CIM24
open CIM24Canonical

theorem member_insert_fold (l : List UInt64) (s : Std.HashSet UInt64)
    (f : UInt64 → UInt64) (x : UInt64) :
    x ∈ l.foldl (fun a c => a.insert (f c)) s ↔ x ∈ s ∨ ∃ c ∈ l, x = f c := by
  induction l generalizing s with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih]
    simp only [Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq]
    constructor
    · rintro ((h|h)|⟨d,hd,he⟩)
      · exact Or.inr ⟨c,Or.inl rfl,h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨d,Or.inr hd,he⟩
    · rintro (hs|⟨d, (rfl|hd), he⟩)
      · exact Or.inl (Or.inr hs)
      · exact Or.inl (Or.inl he.symm)
      · exact Or.inr ⟨d,hd,he⟩

theorem member_table_fold (cs : Array UInt64) (l : List (Array (Array UInt64))) (s : Std.HashSet UInt64) (x : UInt64) :
    x ∈ l.foldl (fun acc t => cs.toList.foldl (fun a z => a.insert (move t z)) acc) s ↔
      x ∈ s ∨ ∃ t ∈ l, ∃ c ∈ cs.toList, x = move t c := by
  induction l generalizing s with
  | nil => simp
  | cons t ts ih =>
    rw [List.foldl_cons, ih, member_insert_fold]
    simp only [List.mem_cons]
    constructor
    · rintro ((hs|hc)|⟨u,hu,hw⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨t,Or.inl rfl,hc⟩
      · exact Or.inr ⟨u,Or.inr hu,hw⟩
    · rintro (hs|⟨u,(rfl|hu),hw⟩)
      · exact Or.inl (Or.inl hs)
      · exact Or.inl (Or.inr hw)
      · exact Or.inr ⟨u,hu,hw⟩

theorem member_array_fold (cs : Array UInt64) (tt : Array (Array (Array UInt64))) (x : UInt64) :
    x ∈ tt.foldl (fun acc t => cs.foldl (fun a z => a.insert (move t z)) acc)
        (Std.HashSet.emptyWithCapacity 1067825) ↔
      ∃ t ∈ tt, ∃ c ∈ cs, x = move t c := by
  simp only [← Array.foldl_toList, member_table_fold, Std.HashSet.not_mem_emptyWithCapacity,
    false_or, Array.mem_toList_iff]

theorem witness_maps (ps : Array (Array Nat)) (cs : Array UInt64) (x : UInt64) :
    (∃ t ∈ ps.map table, ∃ c ∈ cs, x = move t c) ↔
      (∃ p ∈ ps, ∃ c ∈ cs, x = move (table p) c) := by
  simp only [Array.mem_map]
  constructor
  · rintro ⟨t,⟨p,hp,rfl⟩, c,hc,e⟩
    exact ⟨p,hp,c,hc,e⟩
  · rintro ⟨p,hp,c,hc,e⟩
    exact ⟨table p,⟨p,hp,rfl⟩,c,hc,e⟩

attribute [local irreducible] canonical allPerms
set_option maxHeartbeats 15000
theorem member_gen_tables (ts : Array (Array (Array UInt64))) {x : UInt64} :
    x ∈ gen ts ↔ ∃ t ∈ ts, ∃ c ∈ canonical, x = move t c := by
  unfold gen
  exact member_array_fold canonical ts x

theorem member_gen {x : UInt64} :
    x ∈ gen tables ↔ ∃ p ∈ allPerms, ∃ c ∈ canonical, x = move (table p) c := by
  have h1 := @member_gen_tables tables x
  have h2 : (∃ t ∈ tables, ∃ c ∈ canonical, x = move t c) ↔
    (∃ p ∈ allPerms, ∃ c ∈ canonical, x = move (table p) c) := witness_maps allPerms canonical x
  exact h1.trans h2

#print axioms member_gen
end CIM24
