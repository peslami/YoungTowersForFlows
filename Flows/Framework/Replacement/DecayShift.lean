module

public import Flows.Framework.Replacement.DecayHeight
public import Flows.Framework.Replacement.ReplacementBounds
public import Flows.Framework.Cancellation.ShortClocks

/-! # Weighted estimates after changing the height origin

Fix the symbolic past. When the future changes, first vary the
profile at the same stable height, then vary the stable height.
The bound on the origin shift is uniform in both coordinates. -/

@[expose] public section
open MeasureTheory Function Real
noncomputable section
namespace Flows.Framework.YoungStructure.Realization
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {v : X → ℝ → ℝ} {c γ B R a b : ℝ}

/-- Translation of the exponential bound.
The increase in the majorant is controlled by the radius of
the interval of possible shifts. -/
theorem decay_translate (hb : 0 ≤ B) (hc : 0 < c) (ha : |a| ≤ R) (s : ℝ) :
    B * exp (-c*|s-a|) ≤ B * exp (c*R) * exp (-c*|s|) := by
  have h := abs_sub_le s a 0
  rw [sub_zero,sub_zero] at h
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hb
  exact exp_le_exp.mpr (by nlinarith)

/-- Two bounded changes of origin.
Near shifts use the local height estimate. For more distant
shifts the two translated size estimates suffice. -/
theorem ProfileDecay.two_origins (hv : ProfileDecay v γ B c) (hb : 0 ≤ B) (hc : 0 < c)
    (ha : |a| ≤ R) (hb' : |b| ≤ R) (x : X) (s : ℝ) :
    |v x (s-a) - v x (s-b)| ≤ 2 * (B * exp (c*R) * exp (-c*|s|)) * |a-b| := by
  have h := decay_translate hb hc ha s
  rcases le_total |a-b| 1 with h' | h'
  · have he : |s-a-(s-b)| = |a-b| := by rw [sub_sub_sub_cancel_left,abs_sub_comm]
    have hu := hv.height x (s-a) (s-b) (he.trans_le h')
    rw [he] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right
      (h.trans (le_mul_of_one_le_left (by positivity) one_le_two)) (abs_nonneg _))
  rw [two_mul]
  exact (abs_sub _ _).trans ((add_le_add ((hv.size x _).trans h)
    ((hv.size x _).trans (decay_translate hb hc hb' s))).trans
      (le_mul_of_one_le_right (by positivity) h'))

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {Y ι : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} (V : T.Realization)

/-- Pointwise decay in unstable heights.
At each fixed symbolic past the variation of the shift has
the same future exponent as the original profile. -/
theorem decay_atUnstable (hR : ∀ x y, |T.B.shift x y| ≤ R)
    (hg : 0 < γ) (hz : γ ≤ T.ζ) (hb : 0 ≤ B) (hc : 0 < c)
    (hv : ProfileDecay v γ B c) (y : ℕ → ι) :
    ProfileDecay (fun x => V.atUnstable v (x,y)) γ (B * exp (c*R) * (1+2*T.C)) c := by
  have hC := zero_le_one.trans T.constant
  have hs (x : X) (s : ℝ) := decay_translate hb hc (hR x (V.π y)) s
  have he (x : X) (s : ℝ) : B * exp (-c*|s-T.B.shift x (V.π y)|) ≤
      B * exp (c*R) * (1+2*T.C) * exp (-c*|s|) :=
    (hs x s).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by linarith)) (exp_pos _).le)
  refine ⟨(V.measurable_atUnstable hv.measurable).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd),
    fun x s => (hv.size x _).trans (he x s),?_,?_⟩
  · intro x s t h
    have hu := hv.height x (s-T.B.shift x (V.π y)) (t-T.B.shift x (V.π y))
      (by rwa [sub_sub_sub_cancel_right])
    rw [sub_sub_sub_cancel_right] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (he x s) (abs_nonneg _))
  intro x z s
  refine (abs_sub_le _ (v z (s-T.B.shift x (V.π y))) _).trans ?_
  have hu := (hv.spatial x z (s-T.B.shift x (V.π y))).trans
    (mul_le_mul_of_nonneg_right (hs x s) (rpow_nonneg dist_nonneg _))
  have hw := (hv.two_origins hb hc (hR x (V.π y)) (hR z (V.π y)) z s).trans
    (mul_le_mul_of_nonneg_left (shift_holder hg hz x z (V.π y)) (by positivity))
  exact (add_le_add hu hw).trans_eq (by ring)

/-- Uniform weighted bounds for stable profiles.
The required constant depends on the decay rate and the
structure. The size of the profile enters linearly. -/
theorem decay_stable (hc : 0 < c) :
    ∃ J : ℝ, 0 < J ∧ ∀ {v : X → ℝ → ℝ} {γ B C Q : ℝ},
      0 < γ → γ ≤ T.ζ → 0 ≤ B → ProfileDecay v γ B c →
      J*B ≤ C*exp (C*Q) → V.StableBounds (c/2) C γ Q v := by
  obtain ⟨R,hR⟩ := T.bounded
  obtain ⟨E,hE,hw⟩ := decay_weighted X hc
  have hC := zero_le_one.trans T.constant
  refine ⟨E * exp (c*R) * (1+2*T.C),by positivity,?_⟩
  intro v γ B C Q hg hz hb hv he
  have hu (y : ℕ → ι) := hw (by positivity) (V.decay_atUnstable hR hg hz hb hc hv y)
  have h : E * (B * exp (c*R) * (1+2*T.C)) ≤ C * exp (C*Q) :=
    le_trans (le_of_eq (by ring)) he
  refine ⟨hv.measurable,fun x y => HeightBound.mono ((hu y).1 x) h,?_,
    fun x z y => HeightBound.mono ((hu y).2.2 x z)
      (mul_le_mul_of_nonneg_right h (by positivity))⟩
  intro x y
  obtain ⟨u,hd⟩ := (hu y).2.1 x
  exact ⟨u,HeightBound.mono hd h⟩

end Flows.Framework.YoungStructure.Realization
