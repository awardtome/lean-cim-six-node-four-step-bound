import Canonical
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

set_option maxHeartbeats 0

namespace CIM24Rank
open CIM24Canonical

/-- A DAG with an injective topological ranking of its six nodes. -/
structure DAG where
  arc : V → V → Prop
  rank : V → Nat
  injective : Function.Injective rank
  forward : ∀ {u v}, arc u v → rank u < rank v

def prior (D : DAG) (u : V) : Finset V :=
  Finset.univ.filter (fun v => D.rank v < D.rank u)

theorem prior_lt (D : DAG) (u : V) : (prior D u).card < 6 := by
  have h : prior D u ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    intro e
    have hx : u ∈ prior D u := e ▸ Finset.mem_univ u
    simp [prior] at hx
  simpa using Finset.card_lt_card h

def rank6 (D : DAG) (u : V) : V := ⟨(prior D u).card, prior_lt D u⟩

theorem rank6_lt (D : DAG) {u v : V} (h : D.rank u < D.rank v) :
    rank6 D u < rank6 D v := by
  change (prior D u).card < (prior D v).card
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro t ht
    simp only [prior, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ht.trans h
  · intro e
    have ht : u ∈ prior D v := by simp [prior,h]
    have hx : u ∈ prior D u := e ▸ ht
    simp [prior] at hx

theorem rank6_inj (D : DAG) : Function.Injective (rank6 D) := by
  intro u v e
  by_contra h
  have hn : D.rank u ≠ D.rank v := fun hh => h (D.injective hh)
  rcases lt_or_gt_of_ne hn with hlt|hlt
  · exact (rank6_lt D hlt).ne e
  · exact (rank6_lt D hlt).ne e.symm

noncomputable def rankOrder (D : DAG) : V ≃ V :=
  by
  letI : Finite V := Finite.of_fintype V
  exact Equiv.ofBijective (rank6 D) ⟨rank6_inj D,
    Finite.injective_iff_surjective.mp (rank6_inj D)⟩

theorem ordered_representation (D : DAG) :
    ∃ (order : V ≃ V) (m : Skeleton),
      ∀ u v, orderedArc m (order u) (order v) = true ↔ D.arc u v := by
  classical
  let p := rankOrder D
  let a (u v : V) : Bool := decide (D.arc (p.symm u) (p.symm v))
  refine ⟨p, packSkeleton a, ?_⟩
  have h : ∀ u v, a u v = true → u < v := by
    intro u v he
    have hr := rank6_lt D (D.forward (of_decide_eq_true he))
    change p (p.symm u) < p (p.symm v) at hr
    simpa using hr
  intro u v
  rw [orderedArc_encodes a h]
  simp [a]

#print axioms ordered_representation
end CIM24Rank
