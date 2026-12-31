module

public import Flows.Framework.Cancellation.PairEvolution

/-! # The weighted measure of a future and a witness triple -/

@[expose] public section
open MeasureTheory Filter Set Function
open scoped ENNReal
namespace Flows.Framework
namespace EndpointBounds
open ProbabilityTheory
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {m : Measure Y} {s : X → Y → ℝ} {Z U : Set X}
    {W : Set (X → ℝ≥0∞)} {C c γ ρ : ℝ} {σ : TripleMeasures X} {w : X → ℝ≥0∞}
    (h : EndpointBounds s ν m Z W C c γ ρ σ)

/-- Measurable triple kernel.
Outside the distinguished futures and at points where the
given measure lacks mass one, use the zero measure. -/
def tripleKernel (hZ : MeasurableSet Z) : Kernel X (Triple X) := by
  classical
  let f := fun z : Z => if σ z.val univ = 1 then σ z.val else 0
  have hm : Measurable f := by
    have hs := Measure.measurable_of_measurable_coe (fun z : Z => σ z.val) h.measurable
    exact Measurable.ite ((h.measurable univ MeasurableSet.univ) (measurableSet_singleton 1))
      hs measurable_const
  exact ⟨fun z => if hz : z ∈ Z then f ⟨z,hz⟩ else 0,
    hm.dite (g := fun _ => 0) measurable_const hZ⟩

/-- Uniform finite mass.
The kernel is bounded by one everywhere. -/
instance tripleKernel_finite (hZ : MeasurableSet Z) :
    IsFiniteKernel (h.tripleKernel hZ) := by
  classical
  refine ⟨1,ENNReal.one_lt_top,fun z => ?_⟩
  change (if _ : z ∈ Z then (if σ z univ = 1 then σ z else 0) else 0) univ ≤ 1
  split_ifs <;> simp_all

/-- Agreement on the restricted base.
The extension leaves the given triple measures unchanged
almost everywhere on the domain of integration. -/
theorem tripleKernel_eq (hZ : MeasurableSet Z) :
    ∀ᵐ z ∂ν.restrict Z, h.tripleKernel hZ z = σ z := by
  classical
  filter_upwards [ae_restrict_mem hZ,h.mass] with z hz hm
  change (if _ : z ∈ Z then (if σ z univ = 1 then σ z else 0) else 0) = σ z
  simp [hz,hm]

/-- Weighted joint measure.
Integrate the triple at the chosen future against the given
kernel, using the weighted restriction on the future. -/
def joint (hZ : MeasurableSet Z) (w : X → ℝ≥0∞) :=
  ((ν.withDensity w).restrict Z).compProd (h.tripleKernel hZ)

/-- Evaluation on a measurable set.
Express the joint measure in terms of the original witnesses
so the endpoint hypotheses apply directly. -/
theorem joint_apply (hZ : MeasurableSet Z) (hw : Measurable w)
    [IsFiniteMeasure (ν.withDensity w)] {A : Set (X × Triple X)} (ha : MeasurableSet A) :
    h.joint hZ w A = ∫⁻ z in Z, w z * σ z (Prod.mk z ⁻¹' A) ∂ν := by
  have hm : Measurable (fun z => h.tripleKernel hZ z (Prod.mk z ⁻¹' A)) :=
    (h.tripleKernel hZ).measurable_kernel_prodMk_left ha
  rw [joint,Measure.compProd_apply ha,setLIntegral_withDensity_eq_setLIntegral_mul ν hw hm hZ]
  exact lintegral_congr_ae ((h.tripleKernel_eq hZ).mono fun z hz => by simp [hz])

/-- Finiteness of the joint measure.
The weighted base is finite and the kernel has bounded mass. -/
instance joint_finite (hZ : MeasurableSet Z) [IsFiniteMeasure (ν.withDensity w)] :
    IsFiniteMeasure (h.joint hZ w) := by unfold joint; infer_instance

/-- Marginal of the original future.
The original future has exactly its prescribed weighted
measure restricted to the distinguished set. -/
theorem joint_original (hZ : MeasurableSet Z) (hw : Measurable w)
    [IsFiniteMeasure (ν.withDensity w)] :
    (h.joint hZ w).map Prod.fst = (ν.withDensity w).restrict Z := by
  ext A ha
  rw [Measure.map_apply measurable_fst ha,h.joint_apply hZ hw (ha.preimage measurable_fst),
    restrict_withDensity hZ,withDensity_apply _ ha,← lintegral_indicator ha]
  apply lintegral_congr_ae
  filter_upwards [h.mass] with z hz
  classical
  have he : Prod.mk z ⁻¹' Prod.fst ⁻¹' A = if z ∈ A then (univ : Set (Triple X)) else ∅ := by
    ext p
    split <;> simp_all [mem_preimage]
  rw [he]
  split <;> simp_all [Set.indicator]

/-- Factor tail.
The restriction is imposed before projecting onto a future. -/
def factorTail (X : Type*) (t : ℝ) : Set (X × Triple X) := {p | t ≤ (p.2.2.2 : ℝ)}

/-- Measurability of the factor tail.
Project to the last coordinate of the witness triple. -/
theorem measurable_factorTail (t : ℝ) : MeasurableSet (factorTail X t) :=
  measurableSet_le measurable_const
    (measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

/-- First future of the triple with the factor restriction.
The support hypothesis allows the target measure to be
restricted to the future factor of the box. -/
theorem joint_first (hZ : MeasurableSet Z) (hw : Measurable w) (hw' : w ∈ W)
    [IsFiniteMeasure (ν.withDensity w)] (hu : MeasurableSet U)
    (hs : ∀ᵐ z ∂ν.restrict Z, ∀ᵐ p ∂σ z, p.1 ∈ U)
    {t : ℝ} (ht : 1 ≤ t) :
    ((h.joint hZ w).restrict (factorTail X t)).map (fun p => p.2.1) ≤
      ENNReal.ofReal (C * t ^ (-2*γ)) • (ν.withDensity w).restrict U := by
  apply Measure.le_iff.mpr
  intro A ha
  have hp : Measurable (fun p : X × Triple X => p.2.1) := measurable_fst.comp measurable_snd
  rw [Measure.map_apply hp ha,Measure.restrict_apply (hp ha),
    h.joint_apply hZ hw ((hp ha).inter (measurable_factorTail t)),
    smul_apply,smul_eq_mul,Measure.restrict_apply ha,withDensity_apply _ (ha.inter hu)]
  apply le_trans _ (h.first w hw' _ (ha.inter hu) t ht)
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hs] with z hz
  congr 1
  apply measure_congr
  filter_upwards [hz] with p hp'
  simp [factorTail,mem_preimage,hp']

/-- Second future of the triple.
This coordinate carries no extra factor. -/
theorem joint_second (hZ : MeasurableSet Z) (hw : Measurable w) (hw' : w ∈ W)
    [IsFiniteMeasure (ν.withDensity w)] (hu : MeasurableSet U)
    (hs : ∀ᵐ z ∂ν.restrict Z, ∀ᵐ p ∂σ z, p.2.1 ∈ U) :
    (h.joint hZ w).map (fun p => p.2.2.1) ≤
      ENNReal.ofReal C • (ν.withDensity w).restrict U := by
  apply Measure.le_iff.mpr
  intro A ha
  have hp : Measurable (fun p : X × Triple X => p.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply hp ha,h.joint_apply hZ hw (hp ha),
    smul_apply,smul_eq_mul,Measure.restrict_apply ha,withDensity_apply _ (ha.inter hu)]
  apply le_trans _ (h.second w hw' _ (ha.inter hu))
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hs] with z hz
  congr 1
  apply measure_congr
  filter_upwards [hz] with p hp'
  simp [mem_preimage,hp']

end
end EndpointBounds
end Flows.Framework
