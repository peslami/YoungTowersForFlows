module

public import Flows.Anosov.RelativeMotion.RelativeLiftAgreement

/-! # Invariance from short shifts -/

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Visits Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {g : M → ℝ}

/-- Subdivision in time.
Iterate a sufficiently small step with a separate null exception for each fixed time. -/
theorem invariant_near_zero (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ᵐ p ∂μ, g (A.act t p) = g p) :
    ∀ t, ∀ᵐ p ∂μ, g (A.act t p) = g p := by
  intro t
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually h)).exists
  let s := t/n
  have hm (k : ℕ) : ∀ᵐ p ∂μ, g (A.act (k*s) p) = g p := by
    induction k with
    | zero => exact ae_of_all _ (fun p => by simp [A.zero])
    | succ k ih =>
      filter_upwards [ih,(hp (k*s)).quasiMeasurePreserving.ae he] with p h₁ h₂
      rw [Nat.cast_succ,add_mul,one_mul,add_comm,← A.add]
      exact h₂.trans h₁
  have ht : n*s = t := by
    unfold s
    exact mul_div_cancel₀ _ (by positivity)
  simpa only [ht] using hm n

/-- Local invariance.
Use compactness to obtain one neighborhood of zero in time. -/
theorem invariant_local (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (h : ∀ p : M, ∀ᶠ z : ℝ × M in 𝓝 (0,p),
      ∃ U, IsOpen U ∧ z.2 ∈ U ∧ ∀ᵐ q ∂μ, q ∈ U → g (A.act z.1 q) = g q) :
    ∀ t, ∀ᵐ p ∂μ, g (A.act t p) = g p := by
  let := A.compact
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ p ∈ (univ : Set M),
      ∃ U, IsOpen U ∧ p ∈ U ∧ ∀ᵐ q ∂μ, q ∈ U → g (A.act t q) = g q :=
    isCompact_univ.eventually_forall_of_forall_eventually (fun p _ => h p)
  apply invariant_near_zero hp
  filter_upwards [he] with t ht
  exact (ae_of_near ht).mono fun q hq => hq (mem_univ q)

variable {U : Passage.Box A} {B : MeasuredBox μ U} {V : Volume M}
    {D : SignedDisk V B} {p : M}

/-- Shifting within a signed disk.
Keep the two transverse coordinates unchanged. -/
theorem SignedDisk.near_shift (h : p ∈ D.region) :
    ∀ᶠ z : ℝ × M in 𝓝 (0,p), z.2 ∈ D.region ∧ A.act z.1 z.2 ∈ D.region ∧
      D.lift (A.act z.1 z.2) = D.lift z.2 := by
  have hp : p ∈ U.b.source := h.1.1
  have hs : Function.uncurry A.act (0,p) ∈ D.region := by simpa [A.zero] using h
  let F (z : ℝ × M) : Flow.Coordinates := ((U.b z.2).1,z.1+(U.b z.2).2)
  have hc : ContinuousAt F (0,p) := by
    have he := (U.b.continuousAt hp).comp (continuous_snd.continuousAt (x := ((0:ℝ),p)))
    exact he.fst.prodMk (continuous_fst.continuousAt.add he.snd)
  have ht : F (0,p) ∈ U.b.target := by simpa [F] using U.b.map_source hp
  filter_upwards [continuous_snd.continuousAt (x := ((0:ℝ),p)) (D.open_region.mem_nhds h),
    A.joint.continuousAt (D.open_region.mem_nhds hs),hc (U.b.open_target.mem_nhds ht)]
    with z hz hz' ht'
  have hq : z.2 ∈ U.b.source := hz.1.1
  have hq' : A.act z.1 z.2 ∈ U.b.source := hz'.1.1
  have he : U.b.symm (F z) = A.act z.1 z.2 := by
    change U.b.symm ((U.b z.2).1,z.1+(U.b z.2).2) = _
    rw [U.adapted.2.2.2.1 _ _ ht',← A.add,
      ← U.adapted.2.2.2.1 (U.b z.2).1 (U.b z.2).2 (U.b.map_source hq),U.b.left_inv hq]
  refine ⟨hz,hz',?_⟩
  rw [D.lift_eq hq',D.lift_eq hq,← he,U.b.right_inv ht']

end Flows.Anosov.Relative
