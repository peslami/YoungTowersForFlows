module

public import Flows.Framework.Criteria.ContactEstimates

/-! # Triple witnesses for distance boxes -/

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

/-- Size in the product of triples and pasts.
First fix the past. Exchange the integrations only after
establishing joint measurability of both inequalities. -/
theorem size [IsFiniteMeasure m] (h : Endpoints s ν m d C c b ρ P σ)
    (hP : MeasurableSet P.1) (hm : MeasurableSet P.2)
    (hd : Measurable fun q : X × X × Y => d q.1 q.2.1 q.2.2)
    (hz : ∀ z y, d z z y = 0)
    (hC : 1 ≤ C) (hr : 0 < r) (hu : r ≤ 1) (hb : 0 < β) (hl : r^(1+β) ≤ ρ) :
    ∀ᵐ z ∂ν.restrict P.1, ∀ᵐ t ∂h.measures hP z, ∀ᵐ y ∂m.restrict P.2,
      (data S d b β r).gauge z t.1 y ≤ ENNReal.ofReal (2*C*ρ*(t.2.2 : ℝ)) ∧
      (data S d b β r).gauge t.1 t.2.1 y ≤ ENNReal.ofReal (2*C*ρ) := by
  have he : r^(1+2*β) ≤ ρ :=
    (Real.rpow_le_rpow_of_exponent_ge hr hu (by linarith : 1+β ≤ 1+2*β)).trans hl
  have hρ := le_mul_of_one_le_left ((Real.rpow_pos_of_pos hr _).le.trans hl) hC
  filter_upwards [h.agreement hP,h.mass,h.near] with z ha hmass hn
  rw [ha]
  let _ : IsFiniteMeasure (σ z) := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  let p := fun (y : Y) (t : Triple X) =>
    b*d z t.1 y + r^(1+2*β) ≤ 2*C*ρ*(t.2.2 : ℝ) ∧
    b*d t.1 t.2.1 y + r^(1+2*β) ≤ 2*C*ρ
  have hp : MeasurableSet {q : Y × Triple X | p q.1 q.2} := by
    have hm₁ : Measurable fun q : Y × Triple X => d z q.2.1 q.1 :=
      hd.comp (show Measurable (fun q : Y × Triple X => (z,q.2.1,q.1)) by fun_prop)
    have hm₂ : Measurable fun q : Y × Triple X => d q.2.1 q.2.2.1 q.1 :=
      hd.comp (show Measurable (fun q : Y × Triple X => (q.2.1,q.2.2.1,q.1)) by fun_prop)
    exact (measurableSet_le ((measurable_const.mul hm₁).add measurable_const)
      (measurable_const.mul (measurable_subtype_coe.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))).inter
      (measurableSet_le ((measurable_const.mul hm₂).add measurable_const) measurable_const)
  have hh : ∀ᵐ y ∂m.restrict P.2, ∀ᵐ t ∂(σ z).map (triple z), p y t := by
    filter_upwards [ae_restrict_mem hm] with y hy
    apply (ae_map_iff (triple_measurable z).aemeasurable
      (show MeasurableSet {t | p y t} from (measurable_const.prodMk measurable_id) hp)).mpr
    filter_upwards [hn y hy] with x hx
    simp only [p,triple,hz,mul_zero,zero_add,mul_one]
    constructor <;> linarith [Real.rpow_pos_of_pos hr (1+β)]
  filter_upwards [(Measure.ae_ae_comm (p := p) hp).mp hh] with t ht
  exact ht.mono fun y hy => ⟨ENNReal.ofReal_le_ofReal hy.1, ENNReal.ofReal_le_ofReal hy.2⟩


/-- Anchored witness.
The coherence bounds hold on every inverse word,
including the pairs used by the endpoint measures. -/
theorem witness [IsFiniteMeasure m] (h : Endpoints B.shift ν m d C c b ρ P σ)
    (hP : MeasurableSet P.1) (hm : MeasurableSet P.2) (hp : 0 < m P.2)
    (hd : Measurable fun q : X × X × Y => d q.1 q.2.1 q.2.2)
    (hz : ∀ z y, d z z y = 0) (hs : Measurable (uncurry B.shift))
    (F : X → X) (hν : ν univ = 1)
    (hC : 1 ≤ C) (hr : 0 < r) (hu : r ≤ 1) (hb : 0 < β) (hl : r^(1+β) ≤ ρ)
    (ha : ∀ x z, Pair B m (data S d b β r) (2*C) (1/2) β r x z) :
    Witness B ν m univ (Visits.fullFamily F hν).densities (data S d b β r) P
      (2*C) c 1 (1/2) β r ρ (h.measures hP) := by
  refine ⟨h.estimates hP hp hs F hν hC,?_,?_,?_⟩
  · rw [univ_inter]
    filter_upwards [h.agreement hP,ae_restrict_mem hP,h.supported] with z he hz hs
    rw [he]
    apply (ae_map_iff (triple_measurable z).aemeasurable
      ((measurable_fst hP).inter ((measurable_fst.comp measurable_snd) hP))).mpr
    exact hs.mono fun x hx => ⟨hz,hx⟩
  · rw [univ_inter]
    exact h.size hP hm hd hz hC hr hu hb hl
  exact ae_of_all _ fun _ => ae_of_all _ fun _ => ⟨fun _ => ha _ _,fun _ => ha _ _⟩

end Endpoints
end
end Flows.Framework.Contact
