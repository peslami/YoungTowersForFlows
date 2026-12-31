module

public import Flows.Anosov.Geometry.ChartLocal

/-! # Hölder regularity of the derivative of an invariant graph -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Charts
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ι → Set E} {u : ι → E → ℝ} {C R K H η ε : ℝ}
    {i j : ι} {x y : E} {F : E × ℝ → ℝ} {B : E → E} {a c : ℝ}
    {V : Set E} {W : Set ℝ}

/-- Derivative of the invariant field.
Differentiate the update on its open domain. -/
theorem Step.derivative (h : Step U u C η i j V W B F a c)
    (hx : x ∈ V) (hp : DifferentiableAt ℝ (u j) (B x)) :
    fderiv ℝ (u i) x = term F B (x,u j (B x)) +
      multiplier F B (x,u j (B x)) (fderiv ℝ (u j) (B x)) :=
  (Charts.derivative (h.base_diff _ hx) hp (h.diff x hx _ (h.image hx))
    (v := u i) (by filter_upwards [h.openV.mem_nhds hx] with y hy using h.update _ hy)).2

/-- Improvement of the Hölder estimate.
Only the difference of the old derivatives requires the additional
fractional power of the inverse expansion. -/
theorem Step.holder (h : Step U u C η i j V W B F a c)
    (hx : x ∈ V) (hy : y ∈ V) (hxy : ‖x-y‖ ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hH : 0 ≤ H) (he : 0 ≤ ε)
    (hη : 0 < η) (hη' : η ≤ 1)
    (hlarge : 2*(C*(1+K*C)*(1+2*C)) ≤ H)
    (hL : ‖u j (B x)-u j (B y)‖ ≤ K * ‖B x-B y‖)
    (hd : ∀ z ∈ U j, DifferentiableAt ℝ (u j) z ∧ ‖fderiv ℝ (u j) z‖ ≤ 2*C)
    (hu : ‖fderiv ℝ (u j) (B x)-fderiv ℝ (u j) (B y)‖ ≤ H * ‖B x-B y‖^η + ε) :
    ‖fderiv ℝ (u i) x-fderiv ℝ (u i) y‖ ≤ H * ‖x-y‖^η + ε/2 := by
  let p := (x,u j (B x))
  let q := (y,u j (B y))
  let L := multiplier F B p
  let M := multiplier F B q
  let D := fderiv ℝ (u j)
  let A := C * (1+K*C)
  have ha : 0 ≤ a := zero_le_one.trans h.a_pos
  have hp := hd _ (h.source hx)
  have hq := hd _ (h.source hy)
  have hdist : ‖p-q‖ ≤ (1+K*C) * ‖x-y‖^η := by
    have h₁ : ‖x-y‖ ≤ ‖x-y‖^η := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy hη.le hη'
    rw [add_mul,one_mul]
    change ‖(x-y,u j (B x)-u j (B y))‖ ≤ _
    rw [Prod.norm_def]
    exact max_le (h₁.trans (le_add_of_nonneg_right (by positivity)))
      ((hL.trans (mul_le_mul_of_nonneg_left
        ((h.base x hx y hy).trans (mul_le_mul h.upper h₁ (norm_nonneg _) hC)) hK)).trans
        (by rw [mul_assoc]; exact le_add_of_nonneg_left (by positivity)))
  obtain ⟨ha',hb'⟩ := h.difference _ hx _ hy _ (h.image hx) _ (h.image hy)
  have hcommon : C * ‖p-q‖ ≤ A * ‖x-y‖^η := by
    unfold A
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hdist hC
  have h₁ : ‖(L-M) (D (B y))‖ ≤ A * ‖x-y‖^η * (2*C) :=
    ((L-M).le_opNorm _).trans (mul_le_mul (hb'.trans hcommon) hq.2 (norm_nonneg _)
      (by unfold A; positivity))
  have h₂ : ‖L (D (B x)-D (B y))‖ ≤ H/2 * ‖x-y‖^η + ε/2 := by
    calc
      _ ≤ c*a*(H * (a * ‖x-y‖)^η + ε) :=
        (L.le_opNorm _).trans (mul_le_mul (h.contract x hx _ (h.image hx))
          (hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (norm_nonneg _) (h.base x hx y hy) hη.le) hH) _))
          (norm_nonneg _) (mul_nonneg h.c_pos ha))
      _ = (c*a*a^η)*(H*‖x-y‖^η) + c*a*ε := by
        rw [Real.mul_rpow ha (norm_nonneg _)]
        ring
      _ ≤ 1/2*(H*‖x-y‖^η) + 1/2*ε := add_le_add
        (mul_le_mul_of_nonneg_right h.smaller (by positivity))
        (mul_le_mul_of_nonneg_right (h.small.trans (by norm_num)) he)
      _ = _ := by ring
  rw [h.derivative hx hp.1,h.derivative hy hq.1]
  calc
    _ = ‖(term F B p-term F B q) + (L-M) (D (B y)) + L (D (B x)-D (B y))‖ := by
      rw [map_sub,sub_apply]
      change ‖term F B p + L (D (B x)) - (term F B q + M (D (B y)))‖ = _
      congr 1
      abel
    _ ≤ A * ‖x-y‖^η + A * ‖x-y‖^η * (2*C) + (H/2 * ‖x-y‖^η + ε/2) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (ha'.trans hcommon) h₁)) h₂)
    _ ≤ _ := by
      unfold A
      linarith [mul_le_mul_of_nonneg_right hlarge (show 0 ≤ ‖x-y‖^η by positivity)]

/-- Uniform derivative regularity.
Remove the additive error simultaneously on all charts in the cover. -/
theorem Cover.regular [FiniteDimensional ℝ E] (h : Cover U u C R η)
    (ho : ∀ i, IsOpen (U i)) (hr : 0 < R) (hr' : R ≤ 1)
    (hC : 0 ≤ C) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : ∀ i, ∀ x ∈ U i, ‖u i x‖ ≤ C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ i, ∀ x ∈ U i,
      (DifferentiableAt ℝ (u i) x ∧ ‖fderiv ℝ (u i) x‖ ≤ 2*C) ∧
      ∀ y ∈ U i, ‖fderiv ℝ (u i) x-fderiv ℝ (u i) y‖ ≤ H * ‖x-y‖^η := by
  let K := max (2*C) (2*C/R)
  have hK : 0 ≤ K := by unfold K; positivity
  have hL := h.lipschitz hr hC hb (show 2*C ≤ K from le_max_left _ _) (le_max_right _ _)
  have hd := h.differentiable ho hr hC hK hL
  let H := max (2*(C*(1+K*C)*(1+2*C))) (4*C/R^η)
  have hH : 0 ≤ H := by unfold H; positivity
  let D := fun i => fderiv ℝ (u i)
  have h₀ (i) (x) (hx : x ∈ U i) (y) (hy : y ∈ U i) : ‖D i x-D i y‖ ≤ 4*C :=
    (norm_sub_le _ _).trans ((add_le_add (hd _ _ hx).2 (hd _ _ hy).2).trans_eq (by ring))
  refine ⟨H,hH,fun i x hx => ⟨hd i x hx,?_⟩⟩
  refine halve (U := U) (f := fun i x y => ‖D i x-D i y‖)
    (g := fun _ x y => H * ‖x-y‖^η) (C := 4*C) (by positivity) ?_ ?_ i x hx
  · exact fun i x hx y hy => (h₀ i x hx y hy).trans (le_add_of_nonneg_left (by positivity))
  intro ε he hε i x hx y hy
  by_cases hxy : ‖x-y‖ ≤ R
  · obtain ⟨j,V,W,B,F,a,c,hx',hy',hs⟩ := h i x hx y hy hxy
    exact hs.holder hx' hy' (hxy.trans hr') hC hK hH he hη hη' (le_max_left _ _)
      (hL j _ (hs.source hx') _ (hs.source hy')) (hd j)
      (hε j _ (hs.source hx') _ (hs.source hy'))
  · have h₁ : 4*C ≤ H * R^η :=
      (div_le_iff₀ (by positivity : 0 < R^η)).mp (le_max_right _ _)
    exact (h₀ i x hx y hy).trans (h₁.trans
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le
        (le_of_not_ge hxy) hη.le) hH).trans (le_add_of_nonneg_right (by positivity))))

end Flows.Anosov.Charts
