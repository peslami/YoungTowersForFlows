module

public import Flows.Anosov.Visits.RelativeLiftSpeed
public import Flows.Anosov.Visits.VisitsPositivity
public import Flows.Anosov.Geometry.HeightsOrigins

/-! # Control of nearby stable displacements -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
open Flow Transverse Metric
variable {b : Chart M} {r c C : ℝ} {U : Set M}

/-- Stable comparison near the reference label.
Keep the required shift and the length of the strong stable lift small. -/
theorem stable_near (R : Heights A b) (h₀ : R.h = 0)
    (hu : U ∈ 𝓝 (disk b (R.a,R.d))) (hr : 0 < r) (hC : 0 < C)
    (hs : ∀ s, 0 ≤ s → Plante.Contracts A A.stable s (C*exp (-c*s))) :
    ∀ᶠ w : Coordinates in 𝓝 ((R.a,R.d),(0:ℝ)),
      shiftHeight (Function.uncurry R.u) w ∈ b.target ∧ strong R w ∈ U ∧
      ∃ a : ℝ, |a| ≤ r ∧ ∀ s : ℝ, 0 ≤ s →
        dist (A.act s (A.act a (strong R w))) (A.act s (R.oU w.1.1 R.d)) ≤ r*exp (-c*s) := by
  let z := (R.a,R.d)
  let l := 𝓝 (z,(0:ℝ))
  have hz : (z,(0:ℝ)) ∈ b.target := R.target _ ⟨R.ha,R.hd⟩
  have hv : Tendsto (fun _ : Coordinates => z) l (𝓝 z) := tendsto_const_nhds
  have ht : Tendsto (fun _ : Coordinates => (0:ℝ)) l (𝓝 0) := tendsto_const_nhds
  have hw : Tendsto (fun w : Coordinates => w.1) l (𝓝 z) := continuousAt_fst.tendsto
  have hx : Tendsto (fun w : Coordinates => (w.1.1,R.d)) l (𝓝 z) :=
    hw.fst_nhds.prodMk_nhds tendsto_const_nhds
  have hy : Tendsto (fun w : Coordinates => (R.a,w.1.2)) l (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds hw.snd_nhds
  have hu₀ : Tendsto (fun w : Coordinates => R.u w.1.1 R.d) l (𝓝 0) := by
    simpa only [Heights.u,Circulation.Form.unstableOrigin,h₀,intervalIntegral.integral_same,
      sub_zero,z,advance,height,integral_x] using R.adapted.advance_limit hz hv hx ht
  have hu₁ : Tendsto (fun w : Coordinates => R.u w.1.1 w.1.2) l (𝓝 0) := by
    have hw' : Tendsto (fun w : Coordinates => (w.1.1,w.1.2)) l (𝓝 z) := hw
    simpa only [Heights.u,Circulation.Form.unstableOrigin,h₀,z,advance,height,integral_x,
      integral_y] using R.adapted.advance_limit hz hy hw' (R.adapted.advance_limit hz hv hy ht)
  have hh : Tendsto (fun w : Coordinates => w.2 + R.u w.1.1 w.1.2) l (𝓝 0) := by
    have h : Tendsto (fun w : Coordinates => w.2) l (𝓝 0) := continuousAt_snd.tendsto
    simpa only [add_zero] using h.add hu₁
  have hshift : Tendsto (shiftHeight (Function.uncurry R.u)) l (𝓝 (z,(0:ℝ))) :=
    hw.prodMk_nhds hh
  have hsym : Tendsto b.symm (𝓝 (z,(0:ℝ))) (𝓝 (disk b z)) :=
    (b.symm.continuousOn.continuousAt (b.open_target.mem_nhds hz)).tendsto
  have hd := (R.adapted.advance_limit hz hx hw hu₀).sub hh
  rw [sub_zero] at hd
  filter_upwards [hshift.eventually (b.open_target.mem_nhds hz),
    (hsym.comp hshift).eventually hu, (hx.prodMk_nhds hu₀).eventually (b.open_target.mem_nhds hz),
    Relative.small_speed (div_pos hr hC) R.adapted hz hx hw hu₀,
    hd.abs.eventually (ge_mem_nhds (by simpa using hr))] with w hm hn hp hv' hd'
  have he : b.symm (shiftHeight (Function.uncurry R.u) w) = strong R w := by
    unfold strong Heights.oU
    rw [A.add]
    exact R.adapted.2.2.2.1 _ _ hm
  refine ⟨hm,he ▸ (show b.symm (shiftHeight (Function.uncurry R.u) w) ∈ U from hn),_,hd',?_⟩
  intro s h
  obtain ⟨g,hg,hg₀,hg₁,hl⟩ := Relative.speed_arc R.adapted hv'.1 hv'.2 rfl
  have hdist := hg.distance (hs s h) (div_pos hr hC).le hl
  rw [hg₀,hg₁,R.adapted.2.2.2.1 _ _ hp,R.adapted.2.2.2.1 _ _ hv'.1.last,
    mul_right_comm,mul_div_cancel₀ _ hC.ne'] at hdist
  unfold strong Heights.oU
  rw [A.add,A.add,A.add,add_assoc,add_assoc,sub_add_cancel,← A.add,dist_comm]
  exact hdist

end Flows.Anosov.Visits
