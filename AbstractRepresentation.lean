import RankBridge
import PackBridge
import SubsetRelabel
namespace CIM24Model
open CIM24Canonical CIM24Rank CIM24Bridge CIM24Perm

noncomputable def imset (D : CIM24Rank.DAG) (i : Coord) : Bool :=
  imCoord (fun u v => @decide (D.arc u v) (Classical.propDecidable _)) i

def orderedBits (p : Array Nat) (m : Skeleton) (i : Coord) : Bool :=
  coordBit CIM24.canonical[m.val]! (ij p i)

theorem forward_rep (D : CIM24Rank.DAG) :
    ∃ p ∈ CIM24.allPerms, ∃ m : Skeleton, orderedBits p m = imset D := by
  classical
  obtain ⟨o,m,h⟩ := ordered_representation D
  let p := encode o
  have hp : p ∈ CIM24.allPerms := encode_mem o.injective
  refine ⟨p,hp,m,?_⟩
  funext i
  rw [orderedBits, packSound, imCoord_relabel _ hp]
  congr 1
  funext u v
  simp only [p, fOf_encode]
  exact Bool.eq_iff_iff.mpr (by simpa using h u v)

theorem reverse_rep {p : Array Nat} (hp : p ∈ CIM24.allPerms) (m : Skeleton) :
    ∃ D : CIM24Rank.DAG, orderedBits p m = imset D := by
  classical
  have hinv := (inverseTable_sound hp).2.1
  let a (u v : V) := orderedArc m (fOf p u) (fOf p v)
  let D : CIM24Rank.DAG := {
    arc := fun u v => a u v = true
    rank := fun u => (fOf p u).val
    injective := fun {_ _} e => (hinv _).symm.trans
      ((congrArg (inverseOf p) (Fin.ext e)).trans (hinv _))
    forward := fun {_ _} e => by
      unfold a orderedArc at e
      exact of_decide_eq_true ((Bool.and_eq_true_iff.mp e).1) }
  refine ⟨D,?_⟩
  funext i
  rw [orderedBits, packSound, imCoord_relabel _ hp]
  congr 1
  funext u v
  exact Bool.eq_iff_iff.mpr (by simp [D,a])

#print axioms forward_rep
#print axioms reverse_rep
end CIM24Model
