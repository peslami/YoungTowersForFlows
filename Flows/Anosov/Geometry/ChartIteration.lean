module

public import Flows.Anosov.Geometry.ChartLimit
public import Flows.Anosov.Geometry.ChartRates

/-! # Uniform derivative estimates in local frames -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Charts
variable {E V : Type} [NormedAddCommGroup E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {C η r B H : ℝ}

/-- Difference of affine updates.
Use the linear coefficient at the first point to estimate
the difference of the old derivatives. -/
theorem affine_difference {a b u v : V} {L K : V →L[ℝ] V} {d D : ℝ}
    (hC : 0 ≤ C) (hH : 0 ≤ H) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (he : 0 ≤ η) (he' : η ≤ 1)
    (hv : ‖v‖ ≤ B) (huv : ‖u-v‖ ≤ H * D^η)
    (hab : ‖a-b‖ ≤ C*d) (hLK : ‖L-K‖ ≤ C*d)
    (hL : ‖L‖ * D^η ≤ 1/2 * d^η) :
    ‖a + L u - (b + K v)‖ ≤ (C * (1+B) + H/2) * d^η := by
  have hB := (norm_nonneg _).trans hv
  have hd'' : d ≤ d^η := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hd hd' he (show η ≤ 1 from he')
  have h₁ : ‖(L-K) v‖ ≤ C*d*B :=
    ((L-K).le_opNorm v).trans (mul_le_mul hLK hv (norm_nonneg _) (mul_nonneg hC hd))
  have h₂ : ‖L (u-v)‖ ≤ H * (1/2 * d^η) := by
    calc
      _ ≤ ‖L‖ * (H * D^η) :=
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left huv (norm_nonneg _))
      _ = H * (‖L‖ * D^η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL hH
  calc
    _ = ‖(a-b) + (L-K) v + L (u-v)‖ := by
      rw [map_sub,sub_apply]
      congr 1
      abel
    _ ≤ C*d + C*d*B + H*(1/2 * d^η) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hab h₁)) h₂)
    _ = C*(1+B)*d + H/2 * d^η := by ring
    _ ≤ C*(1+B)*d^η + H/2 * d^η :=
      add_le_add_left (mul_le_mul_of_nonneg_left hd'' (by positivity)) _
    _ = _ := by ring

variable {ι : Type} {U : ι → Set E} {D : ℕ → ι → E → V}

/-- Derivative update in a family of charts.
Two nearby points have preimages in one source chart.
The coefficients may depend on the step and the chart. -/
def Update (U : ι → Set E) (D : ℕ → ι → E → V) (C r η : ℝ) : Prop :=
  ∀ n i, ∀ x ∈ U i, ∀ y ∈ U i, ‖x-y‖ ≤ r →
    ∃ j, ∃ p ∈ U j, ∃ q ∈ U j, ∃ a b : V, ∃ L K : V →L[ℝ] V,
      D (n+1) i x = a + L (D n j p) ∧ D (n+1) i y = b + K (D n j q) ∧
      ‖a‖ ≤ C ∧ ‖L‖ ≤ 1/4 ∧ ‖a-b‖ ≤ C * ‖x-y‖ ∧ ‖L-K‖ ≤ C * ‖x-y‖ ∧
      ‖L‖ * ‖p-q‖ ^ η ≤ 1/2 * ‖x-y‖ ^ η

/-- Uniform derivative bound.
Apply the update at two identical points to propagate the bound. -/
theorem Update.bound (hu : Update U D C r η) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (h₀ : ∀ i, ∀ x ∈ U i, ‖D 0 i x‖ ≤ C) :
    ∀ n i, ∀ x ∈ U i, ‖D n i x‖ ≤ 2*C := by
  intro n
  induction n with
  | zero => exact fun i x hx => (h₀ i x hx).trans (by linarith)
  | succ n ih =>
    intro i x hx
    obtain ⟨j,p,hp,_,_,a,_,L,_,h,_,ha,hL,_⟩ :=
      hu n i x hx x hx (by simpa using hr)
    rw [h]
    exact (norm_add_le _ _).trans <| (add_le_add ha ((L.le_opNorm _).trans
      (mul_le_mul hL (ih j p hp) (norm_nonneg _) (by norm_num)))).trans (by linarith)

/-- Uniform Hölder bound.
For nearby points subtract the affine updates. Beyond the chart
radius use the derivative bound at both endpoints. -/
theorem Update.holder (hu : Update U D C r η) (hC : 0 ≤ C) (hr : 0 < r) (hr' : r ≤ 1)
    (he : 0 ≤ η) (he' : η ≤ 1)
    (hH : C ≤ H) (h₁ : 2*C*(1+2*C) ≤ H) (h₂ : 4*C/r^η ≤ H)
    (h₀ : ∀ i, ∀ x ∈ U i, ‖D 0 i x‖ ≤ C)
    (hη : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖D 0 i x-D 0 i y‖ ≤ C * ‖x-y‖ ^ η) :
    ∀ n i, ∀ x ∈ U i, ∀ y ∈ U i, ‖D n i x-D n i y‖ ≤ H * ‖x-y‖ ^ η := by
  have hb := hu.bound hC hr.le h₀
  have hn := hC.trans hH
  intro n
  induction n with
  | zero =>
    exact fun i x hx y hy => (hη i x hx y hy).trans
      (mul_le_mul_of_nonneg_right hH (by positivity))
  | succ n ih =>
    intro i x hx y hy
    by_cases hd : ‖x-y‖ ≤ r
    · obtain ⟨j,p,hp,q,hq,a,b,L,K,hx',hy',_,_,hab,hLK,hL⟩ := hu n i x hx y hy hd
      rw [hx',hy']
      exact (affine_difference hC hn (norm_nonneg _) (hd.trans hr') he he'
        (hb n j q hq) (ih j p hp q hq) hab hLK hL).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · have h₃ := (div_le_iff₀ (show 0 < r^η by positivity)).mp h₂
      have h₄ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le (not_le.mp hd).le he) hn
      exact (norm_sub_le _ _).trans ((add_le_add (hb _ i x hx) (hb _ i y hy)).trans
        (by linarith))

/-- Regularity under iteration.
Use the uniform derivative estimates to pass to the pointwise
limit on every open convex chart with one common constant. -/
theorem regularity [NormedSpace ℝ E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {g : ℕ → ι → E → V} {f : ι → E → V}
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, Convex ℝ (U i))
    (hC : 0 ≤ C) (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (hu : Update U (fun n i => fderiv ℝ (g n i)) C r η)
    (hg : ∀ n i, ∀ x ∈ U i, DifferentiableAt ℝ (g n i) x)
    (h₀ : ∀ i, ∀ x ∈ U i, ‖fderiv ℝ (g 0 i) x‖ ≤ C)
    (hη : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i,
      ‖fderiv ℝ (g 0 i) x - fderiv ℝ (g 0 i) y‖ ≤ C * ‖x-y‖ ^ η)
    (hl : ∀ i, ∀ x ∈ U i, Tendsto (fun n => g n i x) atTop (𝓝 (f i x))) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ i, ContDiffOn ℝ 1 (f i) (U i) ∧
      (∀ x ∈ U i, ‖fderiv ℝ (f i) x‖ ≤ 2*C) ∧
      ∀ x ∈ U i, ∀ y ∈ U i, ‖fderiv ℝ (f i) x - fderiv ℝ (f i) y‖ ≤ H * ‖x-y‖ ^ η := by
  let H := max C (max (2*C*(1+2*C)) (4*C/r^η))
  have hH : C ≤ H := le_max_left _ _
  have hb := hu.bound hC hr.le h₀
  have hho := hu.holder hC hr hr' he.le he' hH (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _)) h₀ hη
  refine ⟨H,hC.trans hH,fun i => ?_⟩
  exact limit (g := fun n => g n i) (hc i) (ho i) (hC.trans hH) he
    (fun n => hg n i) (fun n => hb n i) (fun n => hho n i) (hl i)

end Flows.Anosov.Charts
