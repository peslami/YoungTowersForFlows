module

public import Flows.Anosov.Records.RecordsMarginalPortions
public import Flows.Anosov.Records.RecordsOverlap

/-! # Square estimate from the scale sum -/

@[expose] public section
open Real MeasureTheory Set Filter
open scoped ENNReal Function
noncomputable section
namespace Flows.Anosov.Records
variable {X I J Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} [IsFiniteMeasure ν] {η : Measure Y} [IsFiniteMeasure η]
    {Q E : J → Set X} {P : Set X} {t : J → ℕ} {s : J → ℝ} {w : I → ℝ}
    {A c C d κ L : ℝ} [Countable I] [Countable J]

/-- Record square.
Apply the weighted square bound to a stopping family with controlled overlap. -/
theorem Stopping.record_square (D : Stopping ν I) (M : ℝ)
    (hd : 0 < d) (hk : 0 < κ) (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) (hl : 0 < L)
    (hp : MeasurableSet P) (hm : ∀ j, MeasurableSet (Q j)) (hs : ∀ j, Q j ⊆ P)
    (hi : ∀ x, Set.InjOn t {i | x ∈ Q i}) (hsc : ∀ j, d ≤ s j)
    (hu : ∀ x, ∀ i, x ∈ Q i → ∀ j, x ∈ Q j → t i ≤ t j →
      s j ≤ A*exp (-(c*↑(t j-t i)))*s i)
    (he : ∀ j, MeasurableSet (E j)) (hdis : Pairwise (AEDisjoint ν on E))
    (hy : (⋃ j, E j) =ᵐ[ν] D.Y) (hmass : ν.real P ≤ 2*ν.real D.Y)
    (hw : ∀ i, 0 < w i ∧ w i ≤ d) {f : X → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hf' : ∀ j, IntegrableOn f (E j) ν)
    (hjump : ∀ j, (∫ x in E j, f x ∂ν) ≤ C * (ν.real (Q j)*(d/s j)^κ))
    (hval : ∀ i, ∀ᵐ x ∂ν.restrict (D.piece i ∩ D.Y), f x = (d/w i)^κ)
    {τ : (X × X × ℝ) × Y × Y → ℝ}
    (ht : Integrable (fun p => τ p ^ 2) ((D.triples M).prod (η.prod η)))
    (hlocal : ∀ i, L * w i ^ 2 ≤ ∫ p, τ p ^ 2 ∂D.component M η i) :
    L * (2*C*(1 + scaleBound A c κ))^(-(2/κ)) * d^2 ≤
      ∫ p, τ p ^ 2 ∂(D.triples M).prod (η.prod η) := by
  have hb : 0 ≤ scaleBound A c κ :=
    mul_nonneg (Real.rpow_nonneg hA.le _) (tsum_nonneg fun _ => (exp_pos _).le)
  have hr (j) : 0 ≤ (d/s j)^κ :=
    Real.rpow_nonneg (div_nonneg hd.le (hd.le.trans (hsc j))) _
  have ho (S : Finset J) (x) (_ : x ∈ P) (hx : ∀ j ∈ S, x ∈ Q j) :
      ∑ j ∈ S, (d/s j)^κ ≤ 1 + scaleBound A c κ := by
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    simpa only [Real.one_rpow,mul_one] using overlap_scale hA hc zero_lt_one hd hk
      (fun i => (one_mul d).trans_le (hsc i)) hi hu S x hx
  obtain ⟨hu₁,hu₂⟩ := D.weighted_bound hp hm hs hr hC.le (by positivity) ho
    he hdis hf hf' hjump hy hmass hval
  exact D.mean_square M hd hk (by positivity) hl hw hu₁ hu₂ ht hlocal

end Flows.Anosov.Records
