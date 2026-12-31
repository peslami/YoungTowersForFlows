module

public import Flows.Anosov.Equilibrium.AppendixPatchMeasure

/-! # Short shifts of the glued measure -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}

namespace ProductFamilies
variable [MeasurableSpace M] [BorelSpace M] (H : ProductFamilies A φ P)

/-- Agreement on open patches. -/
def Agrees (Λ : Measure M) :=
  ∀ U : Passage.Box A, ∀ Z ⊆ patch U, MeasurableSet Z → Λ Z = H.coordinates U (U.b '' Z)

variable {H} {Λ : Measure M} {q : M} {t : ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- Short time in the smaller box.
After the shift the transverse labels still lie in the interior of the large square. -/
theorem core_shift (hq : q ∈ U.core) (ht : |t| ≤ U.r) :
    q ∈ patch U ∧ A.act t q ∈ patch U ∧ U.b (A.act t q) =
      shiftHeight (fun _ => t) (U.b q) := by
  have hb : dist (U.b q) 0 < U.r := hq.2
  rw [Prod.dist_eq] at hb
  obtain ⟨hl,hs⟩ := max_lt_iff.mp hb
  have hu := hl.trans (show U.r < 2*U.r by linarith [U.pos])
  have hi : (U.b q).1 ∈ interior (labels U) ×ˢ interior (labels U) := by
    rw [Prod.dist_eq] at hu
    exact ⟨ball_subset_interior_closedBall (max_lt_iff.mp hu).1,
      ball_subset_interior_closedBall (max_lt_iff.mp hu).2⟩
  have he : ((U.b q).1,(U.b q).2+t) ∈ U.b.target := by
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq]
    refine max_le hu.le ?_
    change dist (U.b q).2 (0:ℝ) < _ at hs
    change dist ((U.b q).2+t) (0:ℝ) ≤ _
    rw [Real.dist_eq,sub_zero] at hs ⊢
    exact (abs_add_le _ _).trans (by linarith)
  have hw := U.at_height hq.1 he
  rw [add_sub_cancel_left] at hw
  rw [hw]
  have hh := U.b.right_inv he
  refine ⟨⟨hq.1,hi⟩,⟨U.b.map_target he,?_⟩,hh⟩
  change (U.b (U.b.symm _)).1 ∈ interior (labels U) ×ˢ interior (labels U)
  rwa [hh]

/-- Preservation on a small box.
Compute the image under time minus t when evaluating the preimage at time t. -/
theorem Agrees.short (h : H.Agrees Λ) (ht : |t| ≤ U.r) {Z : Set M}
    (hz : Z ⊆ U.core) (hm : MeasurableSet Z) : Λ (A.act t ⁻¹' Z) = Λ Z := by
  have hk : |-t| ≤ U.r := by rwa [abs_neg]
  have he : A.act t ⁻¹' Z = A.act (-t) '' Z := by
    ext p
    constructor
    · exact fun hp => ⟨_,hp,by rw [A.add,neg_add_cancel,A.zero]⟩
    rintro ⟨p,hp,rfl⟩
    simpa only [mem_preimage,A.add,add_neg_cancel,A.zero] using hp
  have hi : A.act (-t) '' Z ⊆ patch U := by
    rintro _ ⟨p,hp,rfl⟩
    exact (core_shift (hz hp) hk).2.1
  have hf : U.b '' (A.act (-t) '' Z) = shiftHeight (fun _ => -t) '' (U.b '' Z) := by
    rw [← image_comp,← image_comp]
    exact image_congr (fun _ hp => (core_shift (hz hp) hk).2.2)
  have hv := hm.preimage (A.spatial t).continuous.measurable
  rw [he] at hv ⊢
  rw [h U _ hi hv,h U Z (fun _ hp => (core_shift (hz hp) ht).1) hm,hf]
  exact shifted_mass (H.transverse U) measurable_const
    (image_meas U.b (fun _ hp => (hz hp).1) hm)

/-- Flow invariance.
Take a common small step on a finite cover and subdivide any given duration. -/
theorem Agrees.preserves (h : H.Agrees Λ) (t : ℝ) : MeasurePreserving (A.act t) Λ Λ := by
  let := A.compact
  obtain ⟨s,hs,_⟩ := Passage.Box.atlas A
  have he : ∀ᶠ b : ℝ in 𝓝 0, MeasurePreserving (A.act b) Λ Λ := by
    have hi (V : Passage.Box A) : ∀ᶠ b : ℝ in 𝓝 0, |b| ≤ V.r := by
      filter_upwards [closedBall_mem_nhds (0:ℝ) V.pos] with b hb
      simpa [mem_closedBall,Real.dist_eq] using hb
    filter_upwards [(eventually_all_finset s).mpr (fun V _ => hi V)] with b hb
    have hm := (A.spatial b).continuous.measurable
    refine ⟨hm,?_⟩
    ext Z hz
    apply local_agreement hz
    intro p _
    obtain ⟨V,hV,hp⟩ := hs p
    refine ⟨V.core,V.open_core.mem_nhds hp,?_⟩
    intro W hw hk
    rw [Measure.map_apply hm hk]
    exact h.short (hb V hV) (hw.trans inter_subset_right) hk
  obtain ⟨n,hn,hp⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually he)).exists
  have hh (k : ℕ) : MeasurePreserving (A.act (k*(t/n))) Λ Λ := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul,show A.act 0 = id from funext A.zero]
      exact MeasurePreserving.id Λ
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (show A.act (t/n + k*(t/n)) = A.act (t/n) ∘ A.act (k*(t/n)) from
        funext (fun x => (A.add _ _ x).symm)) ▸ hp.comp ih
  simpa only [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] using hh n

end ProductFamilies
end Flows.Anosov.Equilibrium
