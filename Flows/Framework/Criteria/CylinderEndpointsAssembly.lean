module

public import Flows.Framework.Criteria.CylinderEndpointsBound

/-! # The endpoint and displacement estimates at a fixed scale -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Cylinders
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {width : List ι → ℝ} {r η C c K lam E κ : ℝ} {m : Measure Y}

/-- The endpoint measures at scale r.
The third coordinate cuts off the first endpoint sum at diameter
t times r. For the second endpoint the cutoff is just r. -/
theorem assemble (hs : Sizes width lam) (hr : 0 < r) (hu : r ≤ 1)
    (hk : 0 < κ) (he : 0 ≤ E) (hK : 0 ≤ K)
    (hex : ∀ w, T.ν (exitSet T width r w) ≤ ENNReal.ofReal E *
      ENNReal.ofReal ((r / width w)^κ) * T.ν (wordStrip T.F T.A w))
    (hp : ∀ w, r ≤ width w → ∃ τ, WordPair T m width r η C c K w τ) :
    let D := max C (E*K*(1-lam^κ)⁻¹)
    ∃ σ : TripleMeasures X,
      EndpointBounds T.B.shift T.ν m univ (Visits.fullFamily T.F T.mass).densities
        D c (κ/2) r σ ∧ StarSize T.B.shift T.ν univ η D r σ := by
  intro D
  choose! τ hτ using hp
  have hd : E*K*(1-lam^κ)⁻¹ ≤ D := le_max_right _ _
  have hc : C*r ≤ D*r := mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le
  have hg := exit_reduction (T := T) τ hs hr hu
  refine ⟨exitMeasures T width r τ,⟨fun A _ =>
    (exit_eval_measurable T width r τ A).comp measurable_subtype_coe,?_,?_,?_,?_⟩,?_⟩
  · rw [Measure.restrict_univ]
    filter_upwards [hg] with z hz
    obtain ⟨w,hw,heq⟩ := hz
    rw [heq]
    exact (hτ w hw.2.1).mass
  · rw [Measure.restrict_univ]
    filter_upwards [hg] with z hz
    obtain ⟨w,hw,heq⟩ := hz
    rw [heq]
    exact (hτ w hw.2.1).lower
  · rintro _ ⟨ε,rfl⟩ A ha t ht
    have ht' := zero_lt_one.trans_le ht
    have h := exit_estimate τ hs hr hk he hK hex ht' A
      {p | p.1 ∈ A ∧ t ≤ (p.2.2 : ℝ)} (fun w hw hne => by
        have h := hτ w hw
        exact ⟨h.threshold hr hne,(mul_le_mul_right
          (measure_mono (show {p : Triple X | p.1 ∈ A ∧ t ≤ (p.2.2 : ℝ)} ⊆
            {p | p.1 ∈ A} from fun _ hx => hx.1)) _).trans (h.first A ha)⟩)
    simp only [Visits.fullFamily,ENNReal.ofReal_one,one_mul,Measure.restrict_univ,
      setLIntegral_const,show -2*(κ/2) = -κ by ring]
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hd (Real.rpow_nonneg ht'.le _))) _)
  · rintro _ ⟨ε,rfl⟩ A ha
    have h := exit_estimate τ hs hr hk he hK hex one_pos A {p | p.2.1 ∈ A}
      (fun w hw _ => ⟨by simpa using hw,(hτ w hw).second A ha⟩)
    rw [Real.one_rpow,mul_one] at h
    simp only [Visits.fullFamily,ENNReal.ofReal_one,one_mul,Measure.restrict_univ,
      setLIntegral_const]
    exact h.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hd) _)
  · unfold StarSize
    rw [Measure.restrict_univ]
    filter_upwards [hg] with z hz
    obtain ⟨w,hw,heq⟩ := hz
    rw [heq]
    filter_upwards [(hτ w hw.2.1).size z hw.1] with p hb
    intro y v
    have hn := Real.rpow_nonneg (dist_nonneg (x := y) (y := v)) η
    exact ⟨(hb y v).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (zero_le_one.trans p.2.2.property)) hn),
      (hb y v).2.trans (mul_le_mul_of_nonneg_right hc hn)⟩

end
end Flows.Framework.Cylinders
