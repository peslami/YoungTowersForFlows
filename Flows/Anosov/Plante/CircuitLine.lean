module

public import Flows.Anosov.Plante.CircuitCoordinates
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Continuity of the two coefficients on the disk -/

@[expose] public section
open Manifold Bundle Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Flows.Anosov.Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
  {p : M} {z : Coordinates}

/-- Local section in adapted coordinates.
Use the tangent map on a continuous nonvanishing section. -/
theorem section_exists (hb : A.Adapted b) (hp : p ∈ b.source)
    {L : ∀ x : M, Submodule ℝ (TangentSpace I₃ x)}
    (hl : letI := A.smooth; LineField L) :
    ∃ v : ∀ q : M, TangentSpace I₃ q, ContinuousAt (fun q => chartVector b q (v q)) p ∧
      ∀ᶠ q in 𝓝 p, q ∈ b.source ∧ v q ≠ 0 ∧ v q ∈ L q := by
  let _ := A.smooth
  obtain ⟨U,v,ho,hp',hc,hv⟩ := hl p
  refine ⟨v,?_,?_⟩
  · let V := fun q => (⟨q,v q⟩ : TangentBundle I₃ M)
    have hV : ContinuousAt V p := hc.continuousAt (ho.mem_nhds hp')
    have hB : ContinuousAt (tangentMap I₃ Iᶜ b) (V p) :=
      (hb.2.1.contMDiffAt (b.open_source.mem_nhds hp)).continuousAt_tangentMap le_rfl
    have ht : Continuous (fun w : TangentBundle Iᶜ Coordinates => (w.2 : Coordinates)) :=
      (tangentBundleModelSpaceHomeomorph (I := Iᶜ)).continuous.snd
    exact ht.continuousAt.comp (hB.comp hV)
  · filter_upwards [ho.mem_nhds hp',b.open_source.mem_nhds hp] with q hq hq'
    obtain ⟨hne,he⟩ := hv q hq
    exact ⟨hq',hne,by rw [he]; exact Submodule.mem_span_singleton_self (v q)⟩

/-- Unstable slope.
Divide the negative height component by the first component. -/
theorem unstable_slope (hb : A.Adapted b) (hp : p ∈ b.source)
    {v : TangentSpace I₃ p} (hne : v ≠ 0) (hv : v ∈ A.unstable p) :
    let V := chartVector b p v
    V.1.1 ≠ 0 ∧ (A.coefficients b).P (b p).1.1 (b p).1.2 = -V.2 / V.1.1 := by
  obtain ⟨he,h₂⟩ := (hb.unstable hp).mp hv
  have hh : (chartVector b p v).1.1 ≠ 0 := fun h => hne (hb.unique hp he h h₂)
  refine ⟨hh,(eq_div_iff hh).mpr ?_⟩
  rw [hb.coordinates hp v] at he
  let V := chartVector b p v
  change (A.coefficients b).P (b p).1.1 (b p).1.2 * V.1.1 +
    (A.coefficients b).Q (b p).1.1 (b p).1.2 * V.1.2 + V.2 = 0 at he
  change V.1.2 = 0 at h₂
  rw [h₂,mul_zero,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

/-- Stable slope.
Divide the negative height component by the second component. -/
theorem stable_slope (hb : A.Adapted b) (hp : p ∈ b.source)
    {v : TangentSpace I₃ p} (hne : v ≠ 0) (hv : v ∈ A.stable p) :
    let V := chartVector b p v
    V.1.2 ≠ 0 ∧ (A.coefficients b).Q (b p).1.1 (b p).1.2 = -V.2 / V.1.2 := by
  obtain ⟨he,h₁⟩ := (hb.stable hp).mp hv
  have hh : (chartVector b p v).1.2 ≠ 0 := fun h => hne (hb.unique hp he h₁ h)
  refine ⟨hh,(eq_div_iff hh).mpr ?_⟩
  rw [hb.coordinates hp v] at he
  let V := chartVector b p v
  change (A.coefficients b).P (b p).1.1 (b p).1.2 * V.1.1 +
    (A.coefficients b).Q (b p).1.1 (b p).1.2 * V.1.2 + V.2 = 0 at he
  change V.1.1 = 0 at h₁
  rw [h₁,mul_zero,zero_add] at he
  exact eq_neg_of_add_eq_zero_left he

/-- Continuity of the first coefficient.
Use the local unstable section and the nonvanishing denominator. -/
theorem continuous_P (hb : A.Adapted b) (hp : p ∈ b.source) :
    ContinuousAt (fun q => (A.coefficients b).P (b q).1.1 (b q).1.2) p := by
  obtain ⟨v,hc,hv⟩ := hb.section_exists hp A.unstable_line
  obtain ⟨_,hn,hm⟩ := hv.self_of_nhds
  refine (hc.snd.neg.div hc.fst.fst (hb.unstable_slope hp hn hm).1).congr_of_eventuallyEq ?_
  filter_upwards [hv] with q hq
  exact (hb.unstable_slope hq.1 hq.2.1 hq.2.2).2

/-- Continuity of the second coefficient.
Use the corresponding stable section. -/
theorem continuous_Q (hb : A.Adapted b) (hp : p ∈ b.source) :
    ContinuousAt (fun q => (A.coefficients b).Q (b q).1.1 (b q).1.2) p := by
  obtain ⟨v,hc,hv⟩ := hb.section_exists hp A.stable_line
  obtain ⟨_,hn,hm⟩ := hv.self_of_nhds
  refine (hc.snd.neg.div hc.fst.snd (hb.stable_slope hp hn hm).1).congr_of_eventuallyEq ?_
  filter_upwards [hv] with q hq
  exact (hb.stable_slope hq.1 hq.2.1 hq.2.2).2

/-- Continuity on a transverse rectangle.
Restrict the two continuous slope expressions to the disk. -/
theorem continuous_coefficients (hb : A.Adapted b) {I J : Set ℝ}
    (hd : ∀ u ∈ I ×ˢ J, (u,(0:ℝ)) ∈ b.target) :
    (A.coefficients b).ContinuousCoefficients I J := by
  have hD : ContinuousOn (disk b) (I ×ˢ J) :=
    b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) hd
  constructor
  · have h : ContinuousOn (fun q => (A.coefficients b).P (b q).1.1 (b q).1.2) b.source :=
      fun _ hp => (hb.continuous_P hp).continuousWithinAt
    refine (h.comp hD (fun _ hu => b.map_target (hd _ hu))).congr ?_
    intro u hu
    simp [Function.uncurry,disk,b.right_inv (hd _ hu)]
  · have h : ContinuousOn (fun q => (A.coefficients b).Q (b q).1.1 (b q).1.2) b.source :=
      fun _ hp => (hb.continuous_Q hp).continuousWithinAt
    refine (h.comp hD (fun _ hu => b.map_target (hd _ hu))).congr ?_
    intro u hu
    simp [Function.uncurry,disk,b.right_inv (hd _ hu)]

end Flows.Anosov.Flow.Adapted
