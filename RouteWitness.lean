import RouteDataChecked
import HubEdgeIndex
namespace CIM24
attribute [local irreducible] gen sources centers nearCerts farCerts hubCerts paths

theorem array_all_of_mem {α : Type} {xs : Array α} {f : α → Bool}
    (h : xs.all f = true) {x : α} (hx : x ∈ xs) : f x = true := by
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp hx
  exact he ▸ Array.all_eq_true.mp h i hi

theorem paint_mem {rs : Array UInt64} {ts : Array (Array (Array UInt64))} {x : UInt64} :
    x ∈ paint rs ts ↔ ∃ a ∈ rs, ∃ p ∈ ts, move p a = x := by
  simp only [paint,← Array.foldl_toList,mem_insert_product,
    Std.HashSet.not_mem_emptyWithCapacity,false_or,Array.mem_toList_iff]

theorem route_representative {x : UInt64} (hx : x ∈ gen tables) :
    ∃ a ∈ sources, ∃ p ∈ allPerms, move (table p) a = x := by
  have hc : (gen tables).toArray.all (paint sources tables).contains = true := coverageChecked
  have hm := Std.HashSet.contains_iff_mem.mp (array_all_of_mem hc (Std.HashSet.mem_toArray.mpr hx))
  obtain ⟨a,ha,t,ht,he⟩ := paint_mem.mp hm
  obtain ⟨p,hp,rfl⟩ := Array.mem_map.mp ht
  exact ⟨a,ha,p,hp,he⟩

theorem loaded_val {α : Type} (x : Option α) (d : α) (h : x.isSome = true) :
    x = some (x.getD d) := by cases x <;> simp_all

theorem hCs_load : hubCerts = some HCs := by
  have h := dataLoaded
  simp only [dataLoads,Bool.and_eq_true] at h
  exact loaded_val hubCerts #[] h.1.1.1

theorem nCs_load : nearCerts = some NCs := by
  have h := dataLoaded
  simp only [dataLoads,Bool.and_eq_true] at h
  exact loaded_val nearCerts #[] h.1.1.2

theorem fCs_load : farCerts = some FCs := by
  have h := dataLoaded
  simp only [dataLoads,Bool.and_eq_true] at h
  exact loaded_val farCerts #[] h.1.2

theorem near_witness {k : Cert} (hk : k ∈ NCs) :
    k.b ∈ centers ∧ R k.a k.b := by
  have h := nearInsideChecked
  simp only [insideCheck,Bool.and_eq_true] at h
  exact ⟨Array.contains_iff_mem.mp (array_all_of_mem h.1.1 hk),
    Or.inr (geom_edge_of_stored (Or.inr (Or.inl ⟨NCs,nCs_load,hk⟩)))⟩

theorem path_witness {a b c : UInt64} (hp : (a,b,c) ∈ Ps) :
    c ∈ centers ∧ CIM24Hub.Walk R 2 a c := by
  have h := pathIndexChecked
  have check : Ps.all (fun (a,b,c) => centers.contains c &&
      (farIndex FCs).contains (a,b) && (relNear tables NCs).contains (b,c)) = true := h
  have e := array_all_of_mem check hp
  simp only [Bool.and_eq_true,Array.contains_iff_mem,Std.HashSet.contains_iff_mem] at e
  exact ⟨e.1.1, ⟨b,CIM24Hub.one (far_index_R fCs_load e.1.2),
    Or.inr (geom_edge_of_near nCs_load e.2)⟩⟩

#print axioms route_representative
#print axioms path_witness
end CIM24
