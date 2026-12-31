module

public import Flows.Framework.Criteria.ContactTriples

/-! # Endpoint estimates for distance boxes -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.Contact
noncomputable section
open Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {ν : Measure X} {m : Measure Y}
    {d : X → X → Y → ℝ} {C c α β b r ρ : ℝ} {P : Set X × Set Y}
    {S : Set (Set X × Set Y)}

variable {σ : X → Measure X} {s : X → Y → ℝ}
namespace Endpoints

/-- Endpoint bounds for unit weights.
The first endpoint stays at the anchor and the factor
has no contribution above one. -/
theorem estimates [IsFiniteMeasure m] (h : Endpoints s ν m d C c b ρ P σ)
    (hP : MeasurableSet P.1) (hp : 0 < m P.2) (hs : Measurable (uncurry s))
    (F : X → X) (hν : ν univ = 1) (hC : 1 ≤ C) :
    EndpointBounds s ν (pastMeasure m P.2) (univ ∩ P.1) (Visits.fullFamily F hν).densities
      (2*C) c 1 ρ (h.measures hP) := by
  rw [univ_inter]
  refine ⟨fun A ha => (h.measurable_triples hP A ha).comp measurable_subtype_coe,?_,?_,?_,?_⟩
  · filter_upwards [h.agreement hP,h.mass] with z hz hm
    rw [hz,Measure.map_apply (triple_measurable _) MeasurableSet.univ,preimage_univ,hm]
  · filter_upwards [h.agreement hP,h.mass,h.large] with z hz hm hl
    let _ : IsFiniteMeasure (σ z) := ⟨hm.trans_lt ENNReal.one_lt_top⟩
    let μ := pastMeasure m P.2
    let _ : IsFiniteMeasure μ := ⟨(past_mass hp).trans_lt ENNReal.one_lt_top⟩
    have he := Measure.map_prod_map (σ z) (μ.prod μ) (triple_measurable z) measurable_id
    rw [Measure.map_id] at he
    rw [hz,he,Measure.map_apply ((triple_measurable z).prodMap measurable_id)
      (measurable_displacement_test hs _)]
    exact hl
  · rintro _ ⟨ε,rfl⟩ A ha t ht
    classical
    simp only [Visits.fullFamily,ENNReal.ofReal_one,one_mul,setLIntegral_const]
    have hset : MeasurableSet {p : Triple X | p.1 ∈ A ∧ t ≤ (p.2.2 : ℝ)} :=
      (measurable_fst ha).inter (measurableSet_le measurable_const
        (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)))
    rcases ht.eq_or_lt with rfl|ht
    · calc
        _ ≤ ∫⁻ z in P.1, A.indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν := by
          apply lintegral_mono_ae
          filter_upwards [h.agreement hP,h.mass] with z hz hm
          rw [hz,Measure.map_apply (triple_measurable z) hset]
          by_cases hA : z ∈ A <;> simp [preimage,triple,hA,hm]
        _ ≤ _ := by
          rw [lintegral_indicator ha,Real.one_rpow,mul_one,setLIntegral_const,one_mul]
          exact ((Measure.restrict_le_self (μ := ν) (s := P.1)) A).trans
            (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (by linarith)))
    · refine le_trans (b := 0) ?_ bot_le
      rw [← lintegral_zero (μ := ν.restrict P.1)]
      apply lintegral_mono_ae
      filter_upwards [h.agreement hP] with z hz
      rw [hz,Measure.map_apply (triple_measurable z) hset]
      simp [preimage,triple,ht.not_ge]
  rintro _ ⟨ε,rfl⟩ A ha
  simp only [Visits.fullFamily,ENNReal.ofReal_one,one_mul,setLIntegral_const]
  refine (lintegral_congr_ae ?_).le.trans ((h.endpoint A ha).trans
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (show C ≤ 2*C by linarith)) _))
  filter_upwards [h.agreement hP] with z hz
  rw [hz]
  exact Measure.map_apply (triple_measurable z) (show MeasurableSet {p : Triple X | p.2.1 ∈ A} from (measurable_fst.comp measurable_snd) ha)

end Endpoints
end
end Flows.Framework.Contact
