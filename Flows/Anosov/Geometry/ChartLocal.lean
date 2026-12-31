module

public import Flows.Anosov.Geometry.ChartGerms

/-! # Local estimates for an invariant slope field -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Charts
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : ι → Set E} {u : ι → E → ℝ} {C R K η ε : ℝ}
    {i j : ι} {x y : E} {F : E × ℝ → ℝ} {B : E → E} {a c : ℝ}

/-- Local graph transform.
Bound the changes of the inverse base map and slope action
on a neighborhood of the invariant graph. -/
structure Step (U : ι → Set E) (u : ι → E → ℝ) (C η : ℝ) (i j : ι)
    (V : Set E) (W : Set ℝ) (B : E → E) (F : E × ℝ → ℝ) (a c : ℝ) : Prop where
  openV : IsOpen V
  openW : IsOpen W
  a_pos : 1 ≤ a
  upper : a ≤ C
  c_pos : 0 ≤ c
  small : c*a ≤ 1/4
  smaller : c*a*a^η ≤ 1/2
  source : MapsTo B V (U j)
  image : MapsTo (u j ∘ B) V W
  update : ∀ x ∈ V, u i x = F (B x, u j (B x))
  base_diff : ∀ x ∈ V, DifferentiableAt ℝ B x
  diff : ∀ x ∈ V, ∀ s ∈ W, DifferentiableAt ℝ F (B x,s)
  base : ∀ x ∈ V, ∀ y ∈ V, ‖B x-B y‖ ≤ a * ‖x-y‖
  line : ∀ x ∈ V, ∀ s ∈ W, ∀ t ∈ W, ‖F (B x,s)-F (B x,t)‖ ≤ c * ‖s-t‖
  move : ∀ x ∈ V, ∀ y ∈ V, ∀ s ∈ W, ‖F (B x,s)-F (B y,s)‖ ≤ C * ‖x-y‖
  bound : ∀ x ∈ V, ∀ s ∈ W, ‖term F B (x,s)‖ ≤ C
  contract : ∀ x ∈ V, ∀ s ∈ W, ‖multiplier F B (x,s)‖ ≤ c*a
  difference : ∀ x ∈ V, ∀ y ∈ V, ∀ s ∈ W, ∀ t ∈ W,
    ‖term F B (x,s)-term F B (y,t)‖ ≤ C * ‖(x,s)-(y,t)‖ ∧
      ‖multiplier F B (x,s)-multiplier F B (y,t)‖ ≤ C * ‖(x,s)-(y,t)‖

/-- Cover by graph transforms.
Nearby points in one chart must share an update and a source chart. -/
def Cover (U : ι → Set E) (u : ι → E → ℝ) (C R η : ℝ) : Prop :=
  ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖x-y‖ ≤ R →
    ∃ j V W B F a c, x ∈ V ∧ y ∈ V ∧ Step U u C η i j V W B F a c

variable {V : Set E} {W : Set ℝ}

/-- Improvement of first order approximations.
Transport the approximating germ through one update and halve its error. -/
theorem Step.approx (h : Step U u C η i j V W B F a c)
    (hx : x ∈ V) (hC : 0 ≤ C) (he : 0 ≤ ε) {g : E → ℝ}
    (hg : Approx (u j) g (B x) (2*C) ε) :
    Approx (u i) (fun y => F (B y,g (B y))) x (2*C) (ε/2) := by
  obtain ⟨hd,hb,hg₀,he'⟩ := hg
  have hm : g (B x) ∈ W := hg₀.symm ▸ h.image hx
  obtain ⟨hd',heq⟩ := derivative (h.base_diff x hx) hd (h.diff x hx _ hm)
    (v := fun y => F (B y,g (B y))) .rfl
  refine ⟨hd',?_,by dsimp only; rw [hg₀,h.update x hx],?_⟩
  · rw [heq]
    exact (norm_add_le _ _).trans ((add_le_add (h.bound x hx _ hm)
      (((multiplier F B _).le_opNorm _).trans
        (mul_le_mul ((h.contract x hx _ hm).trans h.small) hb (norm_nonneg _)
          (by norm_num)))).trans (by linarith))
  · have hc := (h.base_diff x hx).continuousAt
    filter_upwards [h.openV.mem_nhds hx, hc.eventually he',
      (hd.continuousAt.comp hc).eventually (h.openW.mem_nhds hm)] with y hy hy' hy''
    rw [h.update y hy]
    calc
      _ ≤ c * (ε * (a * ‖y-x‖)) :=
        (h.line y hy _ (h.image hy) _ hy'').trans (mul_le_mul_of_nonneg_left
          (hy'.trans (mul_le_mul_of_nonneg_left (h.base y hy x hx) he)) h.c_pos)
      _ = c * a * (ε * ‖y-x‖) := by ring
      _ ≤ 1/4 * (ε * ‖y-x‖) := mul_le_mul_of_nonneg_right h.small (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg he (norm_nonneg (y-x))]

/-- Improvement of a Lipschitz estimate.
The slope contraction absorbs the expansion of the inverse map. -/
theorem Step.lipschitz (h : Step U u C η i j V W B F a c)
    (hx : x ∈ V) (hy : y ∈ V) (hC : 0 ≤ C) (hK : 2*C ≤ K) (he : 0 ≤ ε)
    (hu : ‖u j (B x) - u j (B y)‖ ≤ K * ‖B x-B y‖ + ε) :
    ‖u i x-u i y‖ ≤ K * ‖x-y‖ + ε/2 := by
  have hk : 0 ≤ K := by linarith
  have hc : c ≤ 1/4 := (le_mul_of_one_le_right h.c_pos h.a_pos).trans h.small
  rw [h.update x hx,h.update y hy]
  calc
    _ ≤ C*‖x-y‖ + c*(K*(a*‖x-y‖) + ε) :=
      (norm_sub_le_norm_sub_add_norm_sub _ (F (B y,u j (B x))) _).trans
        (add_le_add (h.move x hx y hy _ (h.image hx))
          ((h.line y hy _ (h.image hx) _ (h.image hy)).trans
            (mul_le_mul_of_nonneg_left (hu.trans (add_le_add_left
              (mul_le_mul_of_nonneg_left (h.base x hx y hy) hk) _)) h.c_pos)))
    _ = C*‖x-y‖ + (c*a*(K*‖x-y‖) + c*ε) := by ring
    _ ≤ C*‖x-y‖ + (1/4*(K*‖x-y‖) + 1/4*ε) :=
      add_le_add_right (add_le_add (mul_le_mul_of_nonneg_right h.small (by positivity))
        (mul_le_mul_of_nonneg_right hc he)) _
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hK (norm_nonneg (x-y)),
      mul_nonneg hk (norm_nonneg (x-y))]

/-- Uniform Lipschitz estimate.
Use boundedness for distant points and iterate the local estimate for nearby points. -/
theorem Cover.lipschitz (h : Cover U u C R η) (hr : 0 < R) (hC : 0 ≤ C)
    (hb : ∀ i, ∀ x ∈ U i, ‖u i x‖ ≤ C) (hK : 2*C ≤ K) (hk : 2*C/R ≤ K) :
    ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖u i x-u i y‖ ≤ K * ‖x-y‖ := by
  have hK₀ : 0 ≤ K := by linarith
  have h₀ (i) (x) (hx : x ∈ U i) (y) (hy : y ∈ U i) : ‖u i x-u i y‖ ≤ 2*C :=
    (norm_sub_le _ _).trans ((add_le_add (hb _ _ hx) (hb _ _ hy)).trans_eq (two_mul C).symm)
  refine halve (U := U) (f := fun i x y => ‖u i x-u i y‖)
    (g := fun _ x y => K * ‖x-y‖) (C := 2*C) (by positivity) ?_ ?_
  · exact fun i x hx y hy => (h₀ i x hx y hy).trans
      (le_add_of_nonneg_left (mul_nonneg hK₀ (norm_nonneg _)))
  intro ε he hε i x hx y hy
  by_cases hd : ‖x-y‖ ≤ R
  · obtain ⟨j,V,W,B,F,a,c,hx',hy',hs⟩ := h i x hx y hy hd
    exact hs.lipschitz hx' hy' hC hK he (hε j _ (hs.source hx') _ (hs.source hy'))
  · exact (h₀ i x hx y hy).trans (((div_le_iff₀ hr).mp hk).trans
      ((mul_le_mul_of_nonneg_left (le_of_not_ge hd) hK₀).trans
        (le_add_of_nonneg_right (by positivity))))

/-- Differentiability of the invariant field.
Start with constant approximations and transport them along
successive inverse images of the base point. -/
theorem Cover.differentiable [FiniteDimensional ℝ E] (h : Cover U u C R η)
    (ho : ∀ i, IsOpen (U i)) (hr : 0 < R) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hL : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, ‖u i x-u i y‖ ≤ K * ‖x-y‖) :
    ∀ i, ∀ x ∈ U i, DifferentiableAt ℝ (u i) x ∧ ‖fderiv ℝ (u i) x‖ ≤ 2*C := by
  have ha (n : ℕ) : ∀ i, ∀ x ∈ U i, ∃ g, Approx (u i) g x (2*C) (K * (1/2)^n) := by
    induction n with
    | zero =>
      intro i x hx
      refine ⟨fun _ => u i x,differentiableAt_const _,?_,rfl,?_⟩
      · simp [hC]
      · filter_upwards [(ho i).mem_nhds hx] with y hy
        simpa using hL i y hy x hx
    | succ n ih =>
      intro i x hx
      obtain ⟨j,V,W,B,F,a,c,hx',_,hs⟩ := h i x hx x hx (by simpa using hr.le)
      obtain ⟨g,hg⟩ := ih j _ (hs.source hx')
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact ⟨_,hs.approx hx' hC (by positivity) hg⟩
  exact fun i x hx => approx_limit (C := K) (fun n => ha n i x hx)

end Flows.Anosov.Charts
