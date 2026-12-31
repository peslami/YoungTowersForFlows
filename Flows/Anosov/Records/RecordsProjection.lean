module

public import Flows.Anosov.Records.RecordsMixture

/-! # Projection to the first destination -/

@[expose] public section
open Real MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
variable {X J : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {ι : J → Type} [∀ j, Countable (ι j)]
    {Q Z : J → Set X} {w : X → ℝ} {E : Set X} {t : J → ℕ} {s : J → ℝ}
    {A c C L d m θ : ℝ}

/-- Weighted projection estimate.
Restrict the family to the selected records and sum their destination estimates. -/
theorem mixture_bound (D : ∀ j, Stopping ν (ι j))
    (he : MeasurableSet E) (hsub : ∀ j i, (D j).piece i ⊆ Q j)
    (hw : Integrable w ν) (hw2 : Integrable (fun x => w x ^ 2) ν)
    (hw' : ∀ᵐ x ∂ν, 0 < w x) (hA : 0 < A) (hc : 0 < c) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hd : 0 < d) (hm : 0 < m) (ht : 0 < θ)
    (hi : ∀ᵐ x ∂ν, Set.InjOn t {i | x ∈ Q i})
    (hu : ∀ᵐ x ∂ν, ∀ i, x ∈ Q i → ∀ j, x ∈ Q j → t i ≤ t j →
      s j ≤ A*exp (-(c*↑(t j-t i)))*s i)
    (hq : ∀ j, MeasurableSet (Q j)) (hz : ∀ j, Z j ⊆ Q j)
    (hp : ∀ j, ν.real (Q j) ≤ 2 * ν.real (D j).Y)
    (hj : ∀ j, ν.real (Z j) ≤ C * ((d/s j)^θ)^2 * ν.real (Q j))
    (hl : ∀ᵐ x ∂ν, ∀ j, x ∈ Q j → (∫ v in Q j, w v ^ 2 ∂ν) ≤ L * w x ^ 2 * ν.real (Q j)) :
    mixture D (fun j => s j / d) (fun j => ∫ v in Z j, w v ∂ν) (E ×ˢ univ ×ˢ Ici m) ≤
    ENNReal.ofReal (((L+C) * scaleBound A c θ * m^(-θ)) * ∫ x in E, w x ∂ν) := by
  let R := {i | m ≤ s i / d}
  have hi' : ∀ᵐ x ∂ν, Set.InjOn (fun j : R => t j) {i : R | x ∈ Q i} := by
    filter_upwards [hi] with x hx
    intro i h j h' hij
    exact Subtype.ext (hx h h' hij)
  have hy (j) : 0 < ν.real (D j).Y :=
    ENNReal.toReal_pos (D j).pos.ne' (measure_ne_top _ _)
  have ha (j) : 0 ≤ ∫ v in Z j, w v ∂ν :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hw'.mono fun _ h => h.le))
  obtain ⟨ha',hb⟩ := destination (Q := fun j : R => Q j) (s := fun j : R => s j)
    (Z := fun j : R => Z j) (Y := fun j : R => (D j).Y) (E := E)
    hw hw2 hw' hA hc hC hL hd hm ht (fun j => (le_div_iff₀ hd).mp j.2) hi'
    (hu.mono fun _ h i hx j hy' => h i hx j hy')
    (fun j => hq j) (fun j => hz j) (fun j => hy j) (fun j => hp j)
    (fun j => hj j) (hl.mono fun _ h j => h j)
  rw [mixture_select D _ _ he]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun j : R => mul_nonneg
    (div_nonneg (ha j) (hy j).le) (show 0 ≤ ν.real (Q j ∩ E) from measureReal_nonneg)) ha']
  refine tsum_le_tsum fun j => ?_
  exact weighted_piece D (fun i => s i / d) (fun i => ∫ v in Z i, w v ∂ν) he hsub ha m j

end Flows.Anosov.Records
