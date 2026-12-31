module

public import Flows.Anosov.Arcs.ArcLocalBounds
public import Flows.Anosov.Arcs.ArcMargin

/-! # Zero extension of a test supported inside the box -/

@[expose] public section
open Flows.Framework
open Set Metric Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Arcs
open Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M]
    {P : BorelFlow M}


/-- Zero extension from the box. -/
def spread (b : Box P) (f : Coordinates → ℝ) : M → ℝ :=
  (place b '' parameters b).indicator (f ∘ Function.invFunOn (place b) (parameters b))

theorem spread_place (b : Box P) (f : Coordinates → ℝ) {z : Coordinates}
    (hz : z ∈ parameters b) : spread b f (place b z) = f z := by
  have h : InjOn (place b) (parameters b) := b.inj
  rw [spread,indicator_of_mem (mem_image_of_mem _ hz),Function.comp_apply,
    h.leftInvOn_invFunOn hz]

theorem spread_zero (b : Box P) (f : Coordinates → ℝ) {p : M}
    (hp : p ∉ place b '' parameters b) : spread b f p = 0 := indicator_of_notMem hp _


/-- Hölder control across the boundary of the box.
The cost of extending by zero is uniform over the functions supported
on the inner parameter set. -/
theorem extend_bound (b : Box P) (hp : ContinuousOn (place b) (parameters b)) (ho : OpenBox b) {S : Set ℝ}
    (hs : IsCompact S) (hi : S ⊆ interior b.J) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) :
    ∃ α C : ℝ, α ∈ Ioc (0 : ℝ) 1 ∧ 0 < C ∧ ∀ f K, Bound (parameters b) β K f →
      (∀ z ∈ parameters b, f z ≠ 0 → z ∈ inner b S) → HolderControl (spread b f) α (C*K) := by
  obtain ⟨r,hr,hr'⟩ := separated b hp ho hs hi
  obtain ⟨L,η,hL,hη,hl⟩ := b.inverse
  let α := η*β
  have ha : α ∈ Ioc (0 : ℝ) 1 := ⟨mul_pos hη.1 hβ.1,
    (mul_le_of_le_one_right hη.1.le hβ.2).trans hη.2⟩
  let D := 2*L^β+(r^α)⁻¹
  have hD : 0 < D := by unfold D; positivity
  refine ⟨α,1+D,ha,by positivity,?_⟩
  intro f K hk hf
  have hK := hk.nonneg
  refine ⟨by positivity,?_,?_⟩
  · intro x
    rw [Real.norm_eq_abs]
    refine le_trans (b := K) ?_ (le_mul_of_one_le_left hK (by linarith))
    by_cases hx : x ∈ place b '' parameters b
    · obtain ⟨z,hz,rfl⟩ := hx
      rw [spread_place b f hz]
      exact hk.size z hz
    rw [spread_zero b f hx,abs_zero]
    exact hK
  have hcross (x : M) (y : M) (hy : y ∉ place b '' parameters b) :
      |spread b f x - spread b f y| ≤ D*K * dist x y ^ α := by
    rw [spread_zero b f hy,sub_zero]
    by_cases hx : x ∈ place b '' parameters b
    · obtain ⟨z,hz,rfl⟩ := hx
      rw [spread_place b f hz]
      by_cases hn : f z = 0
      · rw [hn,abs_zero]
        positivity
      have hd := Real.rpow_le_rpow hr.le (hr' z (hf z hz hn) y hy) ha.1.le
      have hh : 1 ≤ D * dist (place b z) y ^ α := by
        have h : (r^α)⁻¹ ≤ D := le_add_of_nonneg_left (by positivity)
        exact (inv_mul_cancel₀ (by positivity : r^α ≠ 0)).symm.le.trans
          (mul_le_mul h hd (by positivity) hD.le)
      exact (hk.size z hz).trans ((le_mul_of_one_le_left hK hh).trans_eq (by ring))
    rw [spread_zero b f hx,abs_zero]
    positivity
  intro x y
  rw [Real.norm_eq_abs]
  refine le_trans (b := D*K * dist x y ^ α) ?_ (by gcongr; linarith)
  by_cases hy : y ∈ place b '' parameters b
  · by_cases hx : x ∈ place b '' parameters b
    · obtain ⟨z,hz,rfl⟩ := hx
      obtain ⟨w,hw,rfl⟩ := hy
      rw [spread_place b f hz,spread_place b f hw]
      have h : dist z w ≤ L * dist (place b z) (place b w) ^ η :=
        hl _ hz.1.1 _ hw.1.1 _ hz.1.2 _ hw.1.2 _ hz.2 _ hw.2
      have hh := Real.rpow_le_rpow dist_nonneg h hβ.1.le
      rw [Real.mul_rpow hL.le (by positivity),← Real.rpow_mul dist_nonneg] at hh
      refine (hk.global_bound hβ.1 z hz w hw).trans
        ((mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*K)).trans ?_)
      have h' : 2 * L ^ β ≤ D := le_add_of_nonneg_right (by positivity)
      exact le_trans (le_of_eq (by unfold α; ring))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hK)
          (by positivity : 0 ≤ dist (place b z) (place b w) ^ α))
    rw [abs_sub_comm,dist_comm]
    exact hcross y x hx
  exact hcross x y hy

end Flows.Anosov.Arcs
