import Flows.Billiards3D.Exchange.SwapAgreement
import Flows.Billiards3D.Endpoints.FiniteFlux
import Flows.Billiards3D.Geometry.Incidence

/-! # The exchange inequalities on a finite-horizon periodic table -/

open Set Billiard3D Real MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {β C lam : ℝ}

namespace Polygon
open Curvature

/-- The finite coordinate formulas as measures.
The density includes the cell normalization and vanishes off the endpoint range. -/
theorem end_formula (hT : T.FiniteHorizon) (n : ℕ) (hn : 0 < n) (a : Word T) :
    Nonempty (EndFormula a n) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨W,D,hW,hD,_,h₁,h₂,h₃⟩ := finite_flux hT a n
    let K := (T.cellMeasure univ)⁻¹
    let R := endRange a (n+1)
    let F := R.indicator (fun y => K * ENNReal.ofReal (D y))
    have hm : MeasurableSet R := endRange_measurable hT a hn
    have hf : Measurable F := (measurable_const.mul hD.ennreal_ofReal).indicator hm
    refine ⟨W,F,hW,hf,?_,fun y hy => indicator_of_notMem hy _,?_⟩
    · refine transport_value hW hf ?_
      intro f h
      have hg : Measurable (fun y => ENNReal.ofReal (D y) * f (W y)) :=
        hD.ennreal_ofReal.mul (h.comp hW)
      rw [h₃ f h,← lintegral_const_mul _ hg,← lintegral_indicator hm]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ R
      · simp only [F,indicator_of_mem hy,K,mul_assoc]
      simp only [F,indicator_of_notMem hy,zero_mul]
    filter_upwards [almost_every_segment hT a hn] with y hy
    intro hr
    obtain ⟨p,hp,he⟩ := (show ∃ p, Segment (some (n+1)) T a p ∧
        ((p (-(↑(n+1:ℕ):ℤ))).1,(p (n+1:ℕ)).1) = y by
      rw [endRange_eq hT] at hr
      exact hr)
    obtain ⟨w,hw,ha⟩ := hy p hp he
    have ht : positions w (n+1) = y := by
      unfold positions Orbit.q
      have hl : -(↑(n+1:ℕ):ℤ) ∈ Icc (-(↑(n+1:ℕ):ℤ)) (n+1:ℕ) := by rw [mem_Icc]; omega
      have hu : (↑(n+1:ℕ):ℤ) ∈ Icc (-(↑(n+1:ℕ):ℤ)) (n+1:ℕ) := by rw [mem_Icc]; omega
      rw [ha hl,ha hu]
      exact he
    refine ⟨w,hw,ht,?_,?_⟩
    · rw [← ht]
      simpa only [positions,Orbit.q,Nat.cast_succ] using h₁ _ hw.segment
    have hd : D (positions w (n+1)) = endDensity w (n+1) := by
      simpa only [positionPair,positions,endDensity,Nat.cast_succ,Nat.add_sub_cancel]
        using h₂ w hw
    rw [show F y = K * ENNReal.ofReal (D y) from indicator_of_mem hr _,← ht,hd]
    rfl

end Polygon

/-- the exchange estimate for the given decay rate.
The exponent threshold precedes the initial clearance parameter. -/
theorem exchange_of_rates (hT : T.FiniteHorizon) (S : Projection T M) (hp : PairRates T C lam) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, 0 < β → β ≤ b → ∀ n₀ : ℕ,
    ∃ (K : ℕ) (B c : ℝ), 0 < B ∧ 0 < c ∧ ∀ N : ℕ, K ≤ N → ∀ z : Orbit T,
      ∀ d : Coded S z β n₀ N C lam, d.ExchangeBounds B c := by
  obtain ⟨D⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  refine ⟨min (lam/24) (Polygon.rate D/3),
    lt_min (div_pos hp.positive (by norm_num)) (div_pos (Polygon.rate_pos D) (by norm_num)),?_⟩
  intro β hb h n₀
  exact Coded.chart_exchange hT S D hp (ae_orbit hT)
    (fun n hn a => Classical.choice (Polygon.end_formula hT n hn a))
    hb (by linarith [le_min_iff.mp h |>.1]) (by linarith [le_min_iff.mp h |>.2]) n₀

/-- For Lemma 20.4. the exchange estimate for finite horizon.
Both the rates and the exponent threshold are obtained from the table. -/
theorem exchange_bounds_table (hT : T.FiniteHorizon) (S : Projection T M) :
    ∃ C lam : ℝ, PairRates T C lam ∧
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, 0 < β → β ≤ b → ∀ n₀ : ℕ,
    ∃ (K : ℕ) (B c : ℝ), 0 < B ∧ 0 < c ∧ ∀ N : ℕ, K ≤ N → ∀ z : Orbit T,
      ∀ d : Coded S z β n₀ N C lam, d.ExchangeBounds B c := by
  obtain ⟨C,lam,hp⟩ := pair_rates hT
  exact ⟨C,lam,hp,exchange_of_rates hT S hp⟩

end Flows.Billiards3D.Section
