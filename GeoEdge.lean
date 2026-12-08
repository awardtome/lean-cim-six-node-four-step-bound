import GeoScore
import WeightShape
open Set
namespace CIM24
open CIM24Canonical CIM24Bridge CIM24Model CIM24Geometry

theorem weightsChecked : weightsOK = true := by native_decide

attribute [local irreducible] hubCerts nearCerts farCerts gen tables

theorem stored_weights {k : Cert} (hk : stored k) :
    ∃ l : List (Coord × Int), k.w = encodedWeights l := by
  have h := weightsChecked
  unfold weightsOK at h
  simp only [Bool.and_eq_true] at h
  have lift (z : Option (Array Cert)) (hz : (z.map (fun cs => cs.all (fun k => k.w.all weightShape))).getD false = true)
      (hh : ∃ a, z = some a ∧ k ∈ a) : k.w.all weightShape = true := by
    obtain ⟨a,rfl,hm⟩ := hh
    obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp hm
    exact he ▸ Array.all_eq_true.mp hz i hi
  have h' : k.w.all weightShape = true := by
    rcases hk with hu|ne|fa
    · exact lift _ h.1.1 hu
    · exact lift _ h.1.2 ne
    · exact lift _ h.2 fa
  exact decode_weight_list _ h'

def GenBits : Set (Coord → Bool) := { v | ∃ x ∈ gen tables, coordBit x = v }

theorem genBits_eq : GenBits = Set.range imset := by
  ext v
  exact generated_dag_bits_iff v

noncomputable def cimPoint (x : UInt64) : CIM24Geometry.Point Coord := value (coordBit x)

noncomputable def CIM6Points : Set (CIM24Geometry.Point Coord) :=
  value '' Set.range imset

theorem geom_edge_of_stored {k : Cert} (hk : stored k) :
    CIMDistance.PolyEdge CIM6Points (cimPoint k.a) (cimPoint k.b) := by
  obtain ⟨ha,hb,hab,tie,strict⟩ := finite_supporting_certificate hk
  obtain ⟨l,hl⟩ := stored_weights hk
  have sc (x : UInt64) :
      score k (x ^^^ k.a) = intScore (cutWeights l) (coordBit k.a) (coordBit x) := by
    have e := score_eq_intScore l k.a x
    simpa only [score,← hl] using e
  have habits : coordBit k.a ≠ coordBit k.b := fun e =>
    hab (generated_bits_injective ha hb (congrFun e))
  have hat : coordBit k.a ∈ GenBits := ⟨k.a,ha,rfl⟩
  have hbt : coordBit k.b ∈ GenBits := ⟨k.b,hb,rfl⟩
  unfold CIM6Points cimPoint
  rw [← genBits_eq]
  apply edge_of_certificate habits hat hbt (cutWeights l)
  · rw [← sc, UInt64.xor_comm, tie]
  · rintro _ ⟨x,hx,rfl⟩ hxa hxb hface
    rw [← sc]
    exact strict x hx (fun e => hxa (congrArg coordBit e))
      (fun e => hxb (congrArg coordBit e)) (agrees_bits_to_mask ha hx hface)

#print axioms geom_edge_of_stored
end CIM24
