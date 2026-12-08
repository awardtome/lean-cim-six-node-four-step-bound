import Mathlib.Data.Finset.Card
namespace CIM24Hub

variable {A H Q : Type*} [DecidableEq H]

/-- A walk of length exactly n in a reflexive version of the edge relation. -/
def Walk (R : A → A → Prop) : Nat → A → A → Prop
  | 0, a, b => a = b
  | n+1, a, b => ∃ c, Walk R n a c ∧ R c b

theorem Walk.join {R : A → A → Prop} {m n : Nat} {a b c : A}
    (x : Walk R m a b) (y : Walk R n b c) : Walk R (m+n) a c := by
  induction n generalizing c with
  | zero => exact y ▸ x
  | succ n ih =>
    obtain ⟨d,h,k⟩ := y
    exact ⟨d,ih h,k⟩

theorem Walk.rev {R : A → A → Prop} (sym : Symmetric R) {n : Nat} {a b : A}
    (h : Walk R n a b) : Walk R n b a := by
  induction n generalizing b with
  | zero => exact Eq.symm h
  | succ n ih =>
    obtain ⟨c,h,k⟩ := h
    have i : Walk R 1 b c := ⟨b,rfl,sym k⟩
    simpa only [Nat.add_comm 1 n] using i.join (ih h)

theorem one {R : A → A → Prop} {a b : A} (h : R a b) :
    Walk R 1 a b := ⟨a,rfl,h⟩

theorem majority_intersect {t p q : Finset H}
    (hp : p ⊆ t) (hq : q ⊆ t) (ht : t.card = 15)
    (hp₈ : 8 ≤ p.card) (hq₈ : 8 ≤ q.card) : (p ∩ q).Nonempty := by
  by_contra h
  have hempty : p ∩ q = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have hunion : p ∪ q ⊆ t := Finset.union_subset hp hq
  have hle := Finset.card_le_card hunion
  have he := Finset.card_union_add_card_inter p q
  rw [hempty, Finset.card_empty, Nat.add_zero] at he
  omega

inductive CoverKind (Q : Type*)
  | close
  | ordinary
  | empty
  | isolatedClique (q : Q)

variable (R : A → A → Prop) (embed : H → A) (t : Finset H)
  (inc : Q → H → Prop)

def Covers (a : A) : CoverKind Q → Prop
  | .close => ∃ h ∈ t, R a (embed h)
  | .ordinary => ∃ hs : Finset H, hs ⊆ t ∧ 8 ≤ hs.card ∧
      (∀ h ∈ hs, Walk R 2 a (embed h)) ∧ (∀ q, ∃ h ∈ hs, inc q h)
  | .empty => ∀ h ∈ t, Walk R 2 a (embed h)
  | .isolatedClique q => ∀ h ∈ t, inc q h → Walk R 2 a (embed h)

theorem max_four [DecidableEq Q] (refl : Reflexive R) (sym : Symmetric R)
    (ht : t.card = 15) (clique : ∀ h ∈ t, ∀ k ∈ t, R (embed h) (embed k))
    (incPair : ∀ p q : Q, ∃ h ∈ t, inc p h ∧ inc q h)
    {a b : A}
    (ha : ∃ v : CoverKind Q, Covers R embed t inc a v)
    (hb : ∃ v : CoverKind Q, Covers R embed t inc b v) : Walk R 4 a b := by
  have same {h : H} (x : Walk R 2 a (embed h)) (y : Walk R 2 b (embed h)) :
      Walk R 4 a b := x.join (y.rev sym)
  have closeA {h k : H} (hh : h ∈ t) (hk : k ∈ t) (x : R a (embed h))
      (y : Walk R 2 b (embed k)) : Walk R 4 a b :=
    ((one x).join (one (clique h hh k hk))).join (y.rev sym)
  have closeB {h k : H} (hh : h ∈ t) (hk : k ∈ t) (x : Walk R 2 a (embed h))
      (y : R b (embed k)) : Walk R 4 a b :=
    (x.join (one (clique h hh k hk))).join (one (sym y))
  have ht' : t.Nonempty := Finset.card_pos.mp (by omega)
  have nearly {x : A} {h : H} (hx : R x (embed h)) : Walk R 2 x (embed h) :=
    (one hx).join (one (refl (embed h)))
  rcases ha with ⟨ha,x⟩
  rcases hb with ⟨hb,y⟩
  cases ha with
  | close =>
    obtain ⟨h,hh,hx⟩ := x
    cases hb with
    | close => obtain ⟨k,hk,hy⟩ := y; exact closeA hh hk hx (nearly hy)
    | ordinary =>
      obtain ⟨p,hp,hp₈,hy,_⟩ := y
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      exact closeA hh (hp hk) hx (hy k hk)
    | empty => exact same (nearly hx) (y h hh)
    | isolatedClique q =>
      obtain ⟨k,hk,hq,_⟩ := incPair q q
      exact closeA hh hk hx (y k hk hq)
  | ordinary =>
    obtain ⟨p,hp,hp₈,hx,allx⟩ := x
    cases hb with
    | close =>
      obtain ⟨k,hk,hy⟩ := y
      obtain ⟨h,hh⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      exact closeB (hp hh) hk (hx h hh) hy
    | ordinary =>
      obtain ⟨q,hq,hq₈,hy,_⟩ := y
      obtain ⟨h,hh⟩ := majority_intersect hp hq ht hp₈ hq₈
      exact same (hx h (Finset.mem_inter.mp hh).1) (hy h (Finset.mem_inter.mp hh).2)
    | empty =>
      obtain ⟨h,hh⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      exact same (hx h hh) (y h (hp hh))
    | isolatedClique q =>
      obtain ⟨h,hh,hi⟩ := allx q
      exact same (hx h hh) (y h (hp hh) hi)
  | empty =>
    cases hb with
    | close => obtain ⟨h,hh,hy⟩ := y; exact same (x h hh) (nearly hy)
    | ordinary =>
      obtain ⟨p,hp,hp₈,hy,_⟩ := y
      obtain ⟨h,hh⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      exact same (x h (hp hh)) (hy h hh)
    | empty => obtain ⟨h,hh⟩ := ht'; exact same (x h hh) (y h hh)
    | isolatedClique q =>
      obtain ⟨h,hh,hq,_⟩ := incPair q q
      exact same (x h hh) (y h hh hq)
  | isolatedClique q =>
    cases hb with
    | close =>
      obtain ⟨k,hk,hy⟩ := y
      obtain ⟨h,hh,hq,_⟩ := incPair q q
      exact closeB hh hk (x h hh hq) hy
    | ordinary =>
      obtain ⟨p,hp,_,hy,ally⟩ := y
      obtain ⟨h,hh,hi⟩ := ally q
      exact same (x h (hp hh) hi) (hy h hh)
    | empty =>
      obtain ⟨h,hh,hq,_⟩ := incPair q q
      exact same (x h hh hq) (y h hh)
    | isolatedClique p =>
      obtain ⟨h,hh,hq,hp⟩ := incPair q p
      exact same (x h hh hq) (y h hh hp)
#print axioms max_four
end CIM24Hub
