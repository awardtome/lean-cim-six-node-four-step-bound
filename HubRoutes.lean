import HubDataChecked
import RouteWitness
open CIM24Mask
namespace CIM24
attribute [local irreducible] gen tables centers Ps NCs FCs HCs sources hubSetMasks

theorem table_mem_iff {t : Array (Array UInt64)} : t ∈ tables ↔ ∃ p ∈ allPerms, table p = t := by
  unfold tables
  exact Array.mem_map

theorem center_clique {a b : UInt64} (ha : a ∈ centers) (hb : b ∈ centers) : R a b := by
  have hh := hubsChecked
  unfold hubCheck at hh
  simp only [Bool.and_eq_true] at hh
  have hx : centers.all (fun a => centers.all (fun b => a == b || (hubIndex HCs).contains (a,b))) = true := hh.1.2
  have he := array_all_of_mem (array_all_of_mem hx ha) hb
  simp only [Bool.or_eq_true,beq_iff_eq,Std.HashSet.contains_iff_mem] at he
  exact he.elim Or.inl (hub_index_R hCs_load)

theorem center_transport {p : Array Nat} (hp : p ∈ allPerms) {a : UInt64} (ha : a ∈ centers) :
    move (table p) a ∈ centers := by
  have h := hubsChecked
  unfold hubCheck at h
  simp only [Bool.and_eq_true] at h
  exact Array.contains_iff_mem.mp (array_all_of_mem
    (array_all_of_mem h.2 (table_mem_iff.mpr ⟨p,hp,rfl⟩)) ha)

theorem pathCenter_of_observed {a h : UInt64} (hh : h ∈ observedHubs a) :
    h ∈ centers ∧ CIM24Hub.Walk R 2 a h := by
  simp only [observedHubs, List.mem_map, List.mem_filter, Array.mem_toList_iff] at hh
  obtain ⟨⟨x,b,c⟩,⟨hm,he⟩,rfl⟩ := hh
  have e : x = a := by simpa [isFrom] using he
  subst x
  exact path_witness hm

theorem head_mem_of_some {α : Type} {xs : List α} {x : α} (h : xs.head? = some x) : x ∈ xs := by
  cases xs with
  | nil => simp at h
  | cons a as => simp_all

theorem route_to_replay {a h : UInt64} (hh : h ∈ replayHubs a) :
    h ∈ centers ∧ CIM24Hub.Walk R 2 a h := by
  by_cases ha : a = 0
  · subst a
    have hc : h ∈ centers := by simpa only [replayHubs,beq_self_eq_true,if_true,Array.mem_toList_iff] using hh
    have hd := zeroHubChecked
    unfold zeroHubCheck at hd
    cases hz : (observedHubs 0).head? with
    | none => simp [hz] at hd
    | some k =>
      simp only [hz] at hd
      have hg := array_all_of_mem hd hc
      obtain ⟨i,hi,he⟩ := Array.any_eq_true.mp hg
      have ht : tables[i] ∈ tables := Array.mem_iff_getElem.mpr ⟨i,hi,rfl⟩
      obtain ⟨p,hp,e⟩ := table_mem_iff.mp ht
      rw [← e] at he
      simp only [Bool.and_eq_true,beq_iff_eq] at he
      have W := walk_transport hp (pathCenter_of_observed (head_mem_of_some hz)).2
      rw [he.1,he.2] at W
      exact ⟨hc,W⟩
  · have hb : (a == 0) = false := beq_eq_false_iff_ne.mpr ha
    exact pathCenter_of_observed (by simpa only [replayHubs,hb,Bool.false_eq_true,if_false] using hh)

theorem far_source_of_path {a b c : UInt64} (h : (a,b,c) ∈ Ps) : a ∈ farSources := by
  simp only [farSources,List.mem_map,Array.mem_toList_iff]
  exact ⟨(a,b,c),h,rfl⟩

theorem indexed_mask_mem {a : UInt64} (ha : a ∈ farSources) {p : Array Nat} (hp : p ∈ allPerms) :
    maskFor (replayHubs a) (table p) ∈ hubSetMasks := by
  unfold hubSetMasks
  simp_rw [← Array.foldl_toList]
  rw [mem_insert_product]
  exact Or.inr ⟨a,ha,table p,Array.mem_toList_iff.mpr (table_mem_iff.mpr ⟨p,hp,rfl⟩),rfl⟩

theorem mask_intersect {u v : UInt64} (hu : u ∈ hubSetMasks) (hv : v ∈ hubSetMasks) :
    ∃ i : Fin 64, test u i = true ∧ test v i = true := by
  have hc : hubSetMasks.toArray.all (fun x => hubSetMasks.toArray.all (fun y => x &&& y != 0)) = true := intersectionsChecked
  have he := array_all_of_mem (array_all_of_mem hc (Std.HashSet.mem_toArray.mpr hu)) (Std.HashSet.mem_toArray.mpr hv)
  simp only [bne_iff_ne] at he
  change ¬ (u &&& v = 0) at he
  rw [zero_iff,not_forall] at he
  obtain ⟨i,he⟩ := he
  refine ⟨i,?_⟩
  simp only [test,UInt64.toBitVec_and,BitVec.getLsbD_and,Bool.not_eq_false,Bool.and_eq_true] at he
  exact he

theorem score_fold_test {α : Type} (l : List α) (f : α → UInt64) (r : UInt64) (i : Fin 64) :
    test (l.foldl (fun x a => x ||| f a) r) i =
      (test r i || l.any (fun a => test (f a) i)) := by
  induction l generalizing r with
  | nil => simp
  | cons h l ih =>
    rw [List.foldl_cons,ih,List.any_cons]
    unfold test
    rw [CIM24Perm.orBit,Bool.or_assoc]

theorem bits_of_mask {hs : List UInt64} {p : Array (Array UInt64)} {i : Fin 64}
    (h : test (maskFor hs p) i = true) :
    ∃ c, (c,i.val) ∈ centers.toList.zipIdx ∧ ∃ a ∈ hs, move p a = c := by
  have hsiz := hubsChecked
  unfold hubCheck at hsiz
  simp only [Bool.and_eq_true,beq_iff_eq] at hsiz
  have hlen : centers.toList.length = 15 := by simpa only [Array.length_toList] using hsiz.1.1.1.1
  let f (z : UInt64 × Nat) := if hs.any (fun k => move p k == z.1) then singleton z.2 else 0
  have step (m : UInt64) (z : UInt64 × Nat) :
    (if hs.any (fun k => move p k == z.1) then m ||| singleton z.2 else m) = m ||| f z := by
    unfold f
    split <;> simp
  unfold maskFor at h
  simp only [step,Array.toList_zipIdx,score_fold_test] at h
  have hz : test 0 i = false := by simp [test]
  simp only [hz,Bool.false_or] at h
  obtain ⟨⟨c,j⟩,hm,ht⟩ := List.any_eq_true.mp h
  have jlt := List.snd_lt_of_mem_zipIdx hm
  simp only [hlen,Nat.add_zero] at jlt
  by_cases a : hs.any (fun k => move p k == c) = true
  · have ht' : test (singleton j) i = true := by simpa only [f,a,if_true] using ht
    have eq := singleton_test ⟨j,by omega⟩ i
    rw [eq,decide_eq_true_eq] at ht'
    change j = i.val at ht'
    subst j
    obtain ⟨u,hu,uEq⟩ := List.any_eq_true.mp a
    exact ⟨c,hm,u,hu,beq_iff_eq.mp uEq⟩
  · have ae := Bool.eq_false_iff.mpr a
    simp only [f,ae,Bool.false_eq_true,if_false,hz,Bool.false_eq_true] at ht

theorem transformed_common_hub {a b : UInt64} (ha : a ∈ farSources) (hb : b ∈ farSources)
    {p q : Array Nat} (hp : p ∈ allPerms) (hq : q ∈ allPerms) :
    ∃ h ∈ centers, CIM24Hub.Walk R 2 (move (table p) a) h ∧
                    CIM24Hub.Walk R 2 (move (table q) b) h := by
  obtain ⟨i,hl,hr⟩ := mask_intersect (indexed_mask_mem ha hp) (indexed_mask_mem hb hq)
  obtain ⟨c,hc,k,hk,he⟩ := bits_of_mask hl
  obtain ⟨d,hd,l,hl,he'⟩ := bits_of_mask hr
  have eq : c = d := by
    have H := List.mk_mem_zipIdx_iff_getElem?.mp hc
    rw [List.mk_mem_zipIdx_iff_getElem?.mp hd] at H
    exact (Option.some.inj H).symm
  rw [← eq] at he'
  have center : c ∈ centers := Array.mem_toList_iff.mp (List.fst_mem_of_mem_zipIdx hc)
  exact ⟨c,center,he ▸ walk_transport hp (route_to_replay hk).2,
    he' ▸ walk_transport hq (route_to_replay hl).2⟩

#print axioms transformed_common_hub
end CIM24
