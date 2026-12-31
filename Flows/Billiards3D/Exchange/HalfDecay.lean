import Flows.Billiards3D.Exchange.Splice

/-! # Decay on each half. Use a common rate for the common itinerary and the exchanged words -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {C lam ρ : ℝ}

/-- Slower exp. -/
theorem slower_exp (h : ρ ≤ lam) {x : ℝ} (hx : 0 ≤ x) : exp (-lam*x) ≤ exp (-ρ*x) :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hx)

/-- A smaller positive rate preserves all pair bounds. -/
theorem PairRates.reduce (hp : PairRates T C lam) (hρ : 0 < ρ) (h : ρ ≤ lam) :
    PairRates T C ρ := by
  have hc := zero_le_one.trans hp.one
  refine ⟨hp.one,hρ,?_,?_,?_,?_,?_⟩
  · intro w u l i r hl hr ha
    exact (hp.interval w u l i r hl hr ha).trans (mul_le_mul_of_nonneg_left
      (add_le_add (slower_exp h (sub_nonneg.mpr (by exact_mod_cast hl)))
        (slower_exp h (sub_nonneg.mpr (by exact_mod_cast hr)))) hc)
  · intro w u l i hl ha
    exact (hp.future w u l i hl ha).trans (mul_le_mul_of_nonneg_left
      (slower_exp h (sub_nonneg.mpr (by exact_mod_cast hl))) hc)
  · intro w u i r hr ha
    exact (hp.past w u i r hr ha).trans (mul_le_mul_of_nonneg_left
      (slower_exp h (sub_nonneg.mpr (by exact_mod_cast hr))) hc)
  · intro w u i k hi ha
    exact (hp.right w u i k hi ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (slower_exp h (sub_nonneg.mpr (by exact_mod_cast hi))) hc)
      (norm_nonneg _))
  intro w u i k hi ha
  obtain ⟨hl,hv,hd⟩ := hp.left w u i k hi ha
  exact ⟨hl,hv,hd.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (slower_exp h (sub_nonneg.mpr (by exact_mod_cast hi))) hc)
    (norm_nonneg _))⟩

namespace Polygon
variable {N : Option ℕ} {w u : Orbit T} {β e t : ℝ} {x : Positions} {i : ℤ}

/-- Mono. -/
theorem Protected.mono (hw : Protected w β e) (he : 0 < e) (h : β ≤ ρ) : Protected w ρ e :=
  fun i => (hw i).mono (mul_le_mul_of_nonneg_left (slower_exp h (abs_nonneg _)) he.le)

/-- Neg. -/
theorem Interior.neg (h : Interior N i) : Interior N (-i) := by
  intro m hm
  have := h m hm
  omega

/-- Displacement from a reference trajectory in a common lift. -/
def delta (p : States) (w : Orbit T) (i : ℤ) :=
  ‖(p i).1 - w.q i‖ + ‖(p i).2 - w.v i‖

/-- The sum of the displacements on the two halves. -/
theorem Follow.decay (h : Follow N w u x ρ t) (hi : Interior N i) (hs : 0 ≤ i) :
    delta (states T N x) w (-i) + delta (states T N x) u i ≤
      4*t*exp (-ρ*(i:ℝ)) := by
  have ha := h.initial_right hi.right hs
  have hb := (h.after i hi.right hs).2
  have hl : ‖a w x (-i)‖ ≤ t*scale ρ (-i) ∧ ‖b w x (-i)‖ ≤ t*scale ρ (-i) := by
    rcases hs.eq_or_lt with rfl|hp
    · rw [neg_zero,scale_zero,mul_one]
      exact h.start
    exact ⟨h.initial_left hi.neg.right (neg_neg_of_pos hp),
      (h.before _ hi.neg.right (neg_neg_of_pos hp)).2⟩
  rw [delta,delta,states_eq _ _ hi.neg.right,states_eq _ _ hi.right]
  change ‖a w x (-i)‖ + ‖b w x (-i)‖ + (‖a u x i‖ + ‖b u x i‖) ≤ _
  have he : scale ρ (-i) = scale ρ i := by rw [scale,scale,Int.cast_neg,abs_neg]
  rw [he] at hl
  have ht : scale ρ i = exp (-ρ*(i:ℝ)) := by
    rw [scale,abs_of_nonneg (by exact_mod_cast hs : (0:ℝ) ≤ i)]
  rw [← ht]
  linarith only [ha,hb,hl.1,hl.2]

end Polygon
end Flows.Billiards3D.Section
end

/- Decay on each half. Estimates valid for every crossing of the prescribed lifted word. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {C lam β e ρ : ℝ}

/-- The half-word decay estimate of Decay on each half.
The crossing is in one common lift, aligned by its ball at zero. -/
def HalfDecay (S : Projection T M) (β e lam : ℝ) : Prop :=
  ∃ (n : ℕ) (D : ℝ), 0 < D ∧ ∀ w u : Orbit T,
    Protected w β e → Protected u β e → Agree w u (Icc (-(n:ℤ)) n) →
    ∀ (N : Option ℕ) (p : States), Crossed N w u p →
    ∀ i : ℤ, 0 ≤ i → Interior N i →
      delta p w (-i) + delta p u i ≤
        D * exp (-(lam/2)*(i:ℝ)) * dist (w.point S 0) (u.point S 0)

/-- Decay unique. -/
theorem decay_unique {N : Option ℕ} {p : States} {w u : Orbit T}
    {t : ℝ} {i : ℤ} {x : Positions} (hT : T.FiniteHorizon)
    (hp : Crossed N w u p) (hc : Crossed N w u (states T N x))
    (h : Follow N w u x ρ t) (hs : 0 ≤ i) (hi : Interior N i) :
    delta p w (-i) + delta p u i ≤ 4*t*exp (-ρ*(i:ℝ)) := by
  have hh := hp.unique hc hT
  rw [delta,delta,hh (show -i ∈ {j | Inside N j} from hi.neg.inside),
    hh (show i ∈ {j | Inside N j} from hi.inside)]
  exact h.decay hi hs

/-- Decay with half a common pair rate.
Two comparisons with the same stationary polygon distinguish
the requested clearance exponent from the stronger error decay. -/
theorem half_decay (S : Projection T M) (hT : T.FiniteHorizon) (d : Control T)
    (hp : PairRates T C lam) (hβ : 0 < β) (hb : β ≤ lam/2)
    (hρ : 3*(lam/2) ≤ rate d) (he : 0 < e) : HalfDecay S β e lam := by
  have hr := half_pos hp.positive
  obtain ⟨H,hH,h⟩ := follow d hβ (by linarith only [hb,hρ]) he
  obtain ⟨K,hK,h'⟩ := follow d hr hρ he
  obtain ⟨n,hn⟩ := small_word hp hH he β
  obtain ⟨B,hB,hb'⟩ := size_bound hT S
  have hk := zero_lt_one.trans_le hK
  have h₀ := zero_lt_one.trans_le hB
  refine ⟨n,4*K*B,by positivity,fun w u hw hu ha N p h₁ i hs hi => ?_⟩
  obtain ⟨x,hx⟩ := joined h₁.middle h₁.common
  have hv := size_v w u
  have hq := size_q h₁.common
  have hc := (h N w u x _ hw hu hx hq hv).crossed hw hu hβ.le he (hn w u ha)
  have hd := h' N w u x _ (hw.mono he hb) (hu.mono he hb) hx hq hv
  refine (decay_unique hT h₁ hc hd hs hi).trans ?_
  have hy := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (hb' w u) (by positivity : 0 ≤ 4*K)) (exp_pos (-(lam/2)*(i:ℝ))).le
  linarith only [hy]

/-- One rate and agreement estimates for all sufficiently small exponents. -/
theorem uniform (hT : T.FiniteHorizon) (hc : Orbit.Incidence T) :
    ∃ C lam, PairRates T C lam ∧ ∀ β : ℝ, 0 < β → β ≤ lam/2 →
      ∀ e : ℝ, 0 < e → ∀ S : Projection T M, Exchange S β e ∧ HalfDecay S β e lam := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT hc
  obtain ⟨C,r,hp⟩ := pair_rates_of_incidence hT hc
  let lam := min r (2*rate d/3)
  have h₁ : 0 < lam := lt_min hp.positive (by have := rate_pos d; positivity)
  have h₂ : 3*(lam/2) ≤ rate d := by
    linarith only [show lam ≤ 2*rate d/3 from min_le_right _ _]
  have hh := hp.reduce h₁ (min_le_left _ _)
  refine ⟨C,lam,hh,fun _ hβ hb _ he S => ?_⟩
  exact ⟨exchange S hT d hh hβ (by linarith only [hb,h₂]) he,
    half_decay S hT d hh hβ hb h₂ he⟩

end Flows.Billiards3D.Section.Polygon
end
