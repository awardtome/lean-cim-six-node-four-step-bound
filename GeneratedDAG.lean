import GenBridge
import PackedRepresentation
namespace CIM24Model
open CIM24Canonical CIM24Bridge

theorem canonical_size : CIM24.canonical.size = 32768 :=
  beq_iff_eq.mp ((Bool.and_eq_true_iff.mp coordsChecked).1)

attribute [local irreducible] CIM24.canonical
theorem canonical_member_iff {x : UInt64} :
    x ∈ CIM24.canonical ↔ ∃ m : Skeleton, x = CIM24.canonical[m.val]! := by
  constructor
  · intro hx
    obtain ⟨n,hn,he⟩ := Array.mem_iff_getElem.mp hx
    let m : Skeleton := ⟨n,canonical_size ▸ hn⟩
    refine ⟨m,?_⟩
    change x = CIM24.canonical[n]!
    rw [getElem!_pos CIM24.canonical n hn, he]
  · rintro ⟨m,rfl⟩
    have hm : m.val < CIM24.canonical.size := canonical_size.symm ▸ m.isLt
    rw [getElem!_pos CIM24.canonical m.val hm]
    exact Array.mem_iff_getElem.mpr ⟨_,hm,rfl⟩

theorem generated_iff_packed {x : UInt64} : x ∈ CIM24.gen CIM24.tables ↔ Packed x := by
  rw [CIM24.member_gen]
  unfold Packed
  constructor
  · rintro ⟨p,hp,c,hc,hx⟩
    obtain ⟨m,rfl⟩ := canonical_member_iff.mp hc
    exact ⟨p,hp,m,hx⟩
  · rintro ⟨p,hp,m,hx⟩
    exact ⟨p,hp,_,canonical_member_iff.mpr ⟨m,rfl⟩,hx⟩

theorem generated_dag_bits_iff (v : Coord → Bool) :
    (∃ x ∈ CIM24.gen CIM24.tables, coordBit x = v) ↔ (∃ D : CIM24Rank.DAG, imset D = v) := by
  simpa only [generated_iff_packed] using packed_bits_iff v

#print axioms generated_dag_bits_iff
end CIM24Model
