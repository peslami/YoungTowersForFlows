module

public import Flows.Anosov.Scales.ScalesGrowth

/-! # Rectangles with a prescribed terminal width -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {P : Parameters A} {n : ℕ} {l T B δ : ℝ}

/-- Passage rectangle.
Specify the two initial intervals and require a lower bound on the final width. -/
structure Band (P : Parameters A) (n : ℕ) (l : ℝ) where
  U : Box A
  R : Slice U n P.r
  S : Itinerary A n
  track : R.Tracks P.s S
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  hor : a < b
  ver : c < d
  first : R.I = Icc a b
  second : Icc c d ⊆ R.J
  inner : Icc a b ⊆ ball (0:ℝ) U.r
  stable : Icc c d ⊆ ball (0:ℝ) U.r
  reached : l ≤ |coord S.f n b - coord S.f n a|

section
open Band
variable (Q : Band P n l)

/-- Initial box.
Read membership from the tracked itinerary. -/
theorem Band.member : Q.U ∈ P.s := Q.track.1 ▸ Q.track.2.1 0 (Nat.zero_le _)

/-- Stable regularity.
Restrict the stable changes to the chosen initial interval. -/
theorem Band.regular : Passage.Regular Q.S.g (Icc Q.c Q.d) n P.m P.K P.η := by
  have h := (P.regular Q.track).2
  exact ⟨h.positive,h.bound,h.exponent,
    fun i hi _ hy => h.diff i hi _ (Q.second hy),
    fun i hi _ hy => h.lower i hi _ (Q.second hy),
    fun i hi _ hy _ hz => h.variation i hi _ (Q.second hy) _ (Q.second hz)⟩

/-- Finite density.
Normalize at any stable label. -/
theorem Band.weight {y : ℝ} (hy : y ∈ Icc Q.c Q.d) :
    Weight (Icc Q.c Q.d) P.D (rho Q.S.g n y) := by
  obtain ⟨w,hw⟩ := (P.limits Q.U Q.member _ Q.inner _ Q.stable ordConnected_Icc y hy).1
  have ha := left_mem_Icc.mpr Q.hor.le
  exact hw.finite_weight ordConnected_Icc ha Q.track (Q.first.ge ha) Q.second Q.regular le_rfl

/-- Terminal diameter.
Bound the separation of any two terminal labels. -/
theorem Band.diameter {a b : ℝ} (ha : a ∈ Icc Q.a Q.b) (hb : b ∈ Icc Q.a Q.b) :
    |coord Q.S.f n b - coord Q.S.f n a| ≤ P.L := by
  have hh := (P.widths Q.U n Q.R Q.S Q.track n le_rfl).1 b (Q.first.ge hb) a (Q.first.ge ha)
  simpa only [Nat.sub_self,Nat.cast_zero,mul_zero,exp_zero,mul_one,Real.dist_eq] using hh

/-- Projected circuit bound.
Use the growth hypothesis to sum the geometric terms. -/
theorem Band.projection (P : Parameters A) (h : Reference A V) (T : ℝ) (hl : 0 < l)
    (hB : 0 ≤ B) (he : P.q * exp (2*δ) < 1) :
    ∃ K > 0, ∀ n (Q : Band P n l), ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d,
    ∀ τ : ℝ, |τ| ≤ T →
      (∀ i : ℕ, i ≤ n → h.jac i (A.act τ (disk Q.U.b (x,y))) ≤ B * exp (2*δ*i)) →
    ∀ a ∈ Icc Q.a Q.b, ∀ b ∈ Icc Q.a Q.b, ∀ z ∈ Icc Q.c Q.d, ∀ u ∈ Icc Q.c Q.d,
      |project (rho Q.S.g n y) Q.c Q.d ((A.coefficients Q.U.b).time a b) z u| ≤
        K*(Q.b-Q.a)*|coord Q.S.f n b - coord Q.S.f n a|^P.α*|u-z|^P.α := by
  obtain ⟨K,hK,hf⟩ := P.finite_bounds h T hl
  have hp := sub_pos.mpr he
  refine ⟨K*(1+B*(1/(1-P.q*exp (2*δ)))),by positivity,?_⟩
  intro n Q x hx y hy τ ht hg a ha b hb z hz u hu
  have h₀ := (hf _ Q.member _ _ Q.ver Q.stable y hy _ _ Q.hor Q.inner x hx τ ht n
    Q.R Q.S Q.track Q.first Q.second Q.reached _ ha _ hb _ hz _ hu).1
  exact absorb_growth P.positive.le hB he hK.le (sub_nonneg.mpr Q.hor.le)
    (by positivity) (by positivity) hg h₀


/-- Unprojected circuit bound.
Use a bound on the sum of the Jacobians. -/
theorem Band.unprojected (P : Parameters A) (h : Reference A V) (T : ℝ)
    (hl : 0 < l) (hB : 0 ≤ B) :
    ∃ K > 0, ∀ n (Q : Band P n l), ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d,
    ∀ τ : ℝ, |τ| ≤ T →
      (∑ i ∈ Finset.range (n+1), h.jac i (A.act τ (disk Q.U.b (x,y)))) ≤ B →
    ∀ a ∈ Icc Q.a Q.b, ∀ b ∈ Icc Q.a Q.b, ∀ z ∈ Icc Q.c Q.d, ∀ u ∈ Icc Q.c Q.d,
      |(A.coefficients Q.U.b).time a b z u| ≤ K*(Q.b-Q.a)*|u-z|^P.α := by
  obtain ⟨K,hK,hf⟩ := P.finite_bounds h T hl
  have hL : 0 ≤ P.L := P.length
  refine ⟨K*(P.L^P.α+1)*(1+B),by positivity,?_⟩
  intro n Q x hx y hy τ ht hg a ha b hb z hz u hu
  have h₀ := (hf _ Q.member _ _ Q.ver Q.stable y hy _ _ Q.hor Q.inner x hx τ ht n
    Q.R Q.S Q.track Q.first Q.second Q.reached _ ha _ hb _ hz _ hu).2
  have hr := sub_pos.mpr Q.hor
  have hd := (rpow_le_rpow (abs_nonneg _) (Q.diameter ha hb) P.interval.le).trans
    (le_add_of_nonneg_right (zero_le_one' ℝ))
  refine h₀.trans ?_
  calc
    _ ≤ K*(Q.b-Q.a)*(P.L^P.α+1)*|u-z|^P.α*(1+B) := by
      apply mul_le_mul _ (add_le_add_right hg 1) _ (by positivity)
      · gcongr
      exact add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => (h.jac_pos _ _).le))
    _ = _ := by ring

end
end Flows.Anosov.Scales
