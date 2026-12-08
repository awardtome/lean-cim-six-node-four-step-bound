import AbstractRepresentation
import PermInverse
namespace CIM24Model
open CIM24Canonical CIM24Bridge CIM24Perm

def Packed (x : UInt64) : Prop :=
  ∃ p ∈ CIM24.allPerms, ∃ m : Skeleton, x = CIM24.move (CIM24.table p) CIM24.canonical[m.val]!

theorem packed_to_dag {x : UInt64} (hx : Packed x) :
    ∃ D : CIM24Rank.DAG, coordBit x = imset D := by
  obtain ⟨p,hp,m,rfl⟩ := hx
  obtain ⟨q,hq,h,_⟩ := inverse_perm hp
  obtain ⟨D,hD⟩ := reverse_rep hq m
  refine ⟨D,?_⟩
  funext i
  have e := move_bit hp CIM24.canonical[m.val]! (ij q i)
  have hp' : ij p (ij q i) = i := by
    apply ij_inj hq
    rw [h]
  rw [hp'] at e
  exact e.trans (congrFun hD i)

theorem dag_to_packed (D : CIM24Rank.DAG) :
    ∃ x, Packed x ∧ coordBit x = imset D := by
  obtain ⟨p,hp,m,hD⟩ := forward_rep D
  obtain ⟨q,hq,h⟩ := inverse_move hp
  refine ⟨_,⟨q,hq,m,rfl⟩,?_⟩
  funext i
  exact (h CIM24.canonical[m.val]! i).trans (congrFun hD i)

theorem packed_bits_iff (v : Coord → Bool) :
    (∃ x, Packed x ∧ coordBit x = v) ↔ (∃ D : CIM24Rank.DAG, imset D = v) := by
  constructor
  · rintro ⟨x,hx,hv⟩
    obtain ⟨D,hD⟩ := packed_to_dag hx
    exact ⟨D,hD.symm.trans hv⟩
  · rintro ⟨D,rfl⟩
    exact dag_to_packed D

#print axioms packed_bits_iff
end CIM24Model
