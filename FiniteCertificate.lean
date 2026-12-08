import IndexedChecked
import IndexedSound
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace CIM24

def stored (k : Cert) : Prop :=
  (∃ a, hubCerts = some a ∧ k ∈ a) ∨
  (∃ a, nearCerts = some a ∧ k ∈ a) ∨
  (∃ a, farCerts = some a ∧ k ∈ a)

theorem stored_checked {k : Cert} (hk : stored k) :
    goodIndexed (gen tables) (indexFast (gen tables).toArray).toArray k = true := by
  have hc := indexedChecked
  unfold cutIndexedOK at hc
  cases hH : hubCerts with
  | none => simp [hH] at hc
  | some H =>
    cases hN : nearCerts with
    | none => simp [hH,hN] at hc
    | some N =>
      cases hF : farCerts with
      | none => simp [hH,hN,hF] at hc
      | some F =>
        rw [hH,hN,hF] at hc
        change (let vs := gen tables; let buckets := (indexFast vs.toArray).toArray
          (vs.size == 1067825 && H.all (goodIndexed vs buckets) &&
            N.all (goodIndexed vs buckets) && F.all (goodIndexed vs buckets)) = true) at hc
        simp only [Bool.and_eq_true] at hc
        have extract (a : Array Cert) (h :
            a.all (goodIndexed (gen tables) (indexFast (gen tables).toArray).toArray) = true)
            (hm : k ∈ a) :
            goodIndexed (gen tables) (indexFast (gen tables).toArray).toArray k = true := by
          obtain ⟨j,hj,he⟩ := Array.mem_iff_getElem.mp hm
          simpa only [he] using Array.all_eq_true.mp h j hj
        rcases hk with ⟨a, he, ha⟩ | ⟨a, he, ha⟩ | ⟨a, he, ha⟩
        · rw [hH] at he
          cases he
          exact extract _ hc.1.1.2 ha
        · rw [hN] at he
          cases he
          exact extract _ hc.1.2 ha
        · rw [hF] at he
          cases he
          exact extract _ hc.2 ha

theorem finite_supporting_certificate {k : Cert} (hk : stored k) :
    k.a ∈ gen tables ∧ k.b ∈ gen tables ∧ k.a ≠ k.b ∧ score k (k.a ^^^ k.b) = 0 ∧
      ∀ x ∈ gen tables, x ≠ k.a → x ≠ k.b →
        (x ^^^ k.a) &&& ~~~(k.a ^^^ k.b) = 0 → score k (x ^^^ k.a) < 0 := by
  have h := stored_checked hk
  have h' := h
  unfold goodIndexed at h'
  simp only [Bool.and_eq_true, Std.HashSet.contains_iff_mem, bne_iff_ne, beq_iff_eq] at h'
  refine ⟨h'.1.1.1.1,h'.1.1.1.2,h'.1.1.2,h'.1.2,?_⟩
  intro x hx hxa hxb ha
  exact goodIndexed_sound h (Std.HashSet.mem_toArray.mpr hx) hxa hxb ha

#print axioms finite_supporting_certificate

end CIM24
