module

public import Flows.Anosov.Conformal.AppendixMetric
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Exact image densities from local bounds -/

@[expose] public section
open Set Filter MeasureTheory Real Function
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.TimedCover
variable {X Y : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {W Z : Set X} {f : X → Y} {H : X → ℝ}

/-- Local comparisons on a Borel set. Disjointize a countable
subcover before adding the comparisons in both directions. -/
theorem compare_local (hz : MeasurableSet Z) (hw : Z ⊆ W) (hi : InjOn f W)
    (hm : ∀ S ⊆ W, MeasurableSet S → MeasurableSet (f '' S)) (C : ℝ≥0∞)
    (h : ∀ x ∈ W, ∃ V ∈ 𝓝 x, ∀ S ⊆ W ∩ V, MeasurableSet S →
       ν (f '' S) ≤ C * μ S ∧ μ S ≤ C * ν (f '' S)) :
    ν (f '' Z) ≤ C * μ Z ∧ μ Z ≤ C * ν (f '' Z) := by
  classical
  rcases Z.eq_empty_or_nonempty with rfl|hn
  · simp
  let := hn.to_subtype
  choose V hv g using fun x : Z => h x (hw x.property)
  have hs : Z ⊆ ⋃ x : Z, interior (V x) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hv ⟨x,hx⟩)⟩
  obtain ⟨u,hu⟩ := (IsLindelof.of_coe (s := Z)).indexed_countable_subcover
    _ (fun _ => isOpen_interior) hs
  let U := fun n => Z ∩ interior (V (u n))
  have hb (n) : MeasurableSet (disjointed U n) :=
    MeasurableSet.disjointed (fun _ => hz.inter isOpen_interior.measurableSet) n
  have he : (⋃ n, disjointed U n) = Z := by
    rw [iUnion_disjointed]
    unfold U
    rw [← inter_iUnion,inter_eq_self_of_subset_left hu]
  have hW (n) : disjointed U n ⊆ W ∩ V (u n) :=
    (disjointed_subset U n).trans (inter_subset_inter hw interior_subset)
  have hw' (n) := (hW n).trans inter_subset_left
  have hd : Pairwise (Disjoint on fun n => f '' (disjointed U n)) := by
    intro i j hij
    refine Set.disjoint_image_image fun x hx y hy heq => ?_
    obtain rfl := hi (hw' i hx) (hw' j hy) heq
    exact Set.disjoint_left.mp (disjoint_disjointed U hij) hx hy
  have h₁ : μ Z = ∑' n, μ (disjointed U n) := by
    rw [← measure_iUnion (disjoint_disjointed _) hb,he]
  have h₂ : ν (f '' Z) = ∑' n, ν (f '' disjointed U n) := by
    rw [← measure_iUnion hd (fun n => hm _ (hw' n) (hb n)), ← image_iUnion, he]
  rw [h₁,h₂, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact ⟨tsum_le_tsum fun n => (g (u n) _ (hW n) (hb n)).1,
    tsum_le_tsum fun n => (g (u n) _ (hW n) (hb n)).2⟩

/-- Removal of an exponential error. This argument also
applies to infinite mass. -/
theorem exp_compare {a b : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ENNReal.ofReal (exp (2 * ε)) * b) : a ≤ b := by
  have hh : Tendsto (fun ε : ℝ => ENNReal.ofReal (exp (2 * ε))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun ε : ℝ => exp (2 * ε)) := by fun_prop
    simpa using ENNReal.tendsto_ofReal (hc.continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0))
  have he := ENNReal.Tendsto.mul_const (b := b) hh (Or.inl one_ne_zero)
  rw [one_mul] at he
  exact ge_of_tendsto he (eventually_mem_nhdsWithin.mono fun _ hε => h _ hε)

/-- Exact change of measure. Compare the two measures on
small pieces where the logarithm of the proposed density varies little. -/
theorem exact_density (hz : MeasurableSet Z) (hw : Z ⊆ W) (hi : InjOn f W)
    (hm : ∀ S ⊆ W, MeasurableSet S → MeasurableSet (f '' S)) (hc : ContinuousOn H W)
    (h : ∀ ε : ℝ, 0 < ε → ∀ x ∈ W, ∃ N ∈ 𝓝 x,
      ∀ S ⊆ W ∩ N, MeasurableSet S →
        ν (f '' S) ≤ ENNReal.ofReal (exp (H x + ε)) * μ S ∧
        μ S ≤ ENNReal.ofReal (exp (-H x + ε)) * ν (f '' S)) :
    ν (f '' Z) = ∫⁻ z in Z, ENNReal.ofReal (exp (H z)) ∂μ := by
  let ρ := μ.withDensity (fun y => ENNReal.ofReal (exp (H y)))
  rw [← withDensity_apply _ hz]
  have hh (ε : ℝ) (hε : 0 < ε) :
      ν (f '' Z) ≤ ENNReal.ofReal (exp (2 * ε)) * ρ Z ∧
      ρ Z ≤ ENNReal.ofReal (exp (2 * ε)) * ν (f '' Z) := by
    apply compare_local hz hw hi hm
    intro x hx
    obtain ⟨N,hn,hl⟩ := h ε hε x hx
    obtain ⟨U,hu,hU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      ((hc x hx).preimage_mem_nhdsWithin (Ioo_mem_nhds
        (show H x - ε < H x by linarith) (show H x < H x + ε by linarith)))
    refine ⟨_,inter_mem hn hu,?_⟩
    intro S hs hS
    obtain ⟨h₁,h₂⟩ := hl S (fun y hy => ⟨(hs hy).1,(hs hy).2.1⟩) hS
    have h₃ : ENNReal.ofReal (exp (H x - ε)) * μ S ≤ ρ S := by
      unfold ρ
      rw [withDensity_apply _ hS, ← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with y hy
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
        (hU ⟨(hs hy).2.2,(hs hy).1⟩).1.le)
    have h₄ : ρ S ≤ ENNReal.ofReal (exp (H x + ε)) * μ S := by
      unfold ρ
      rw [withDensity_apply _ hS, ← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with y hy
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
        (hU ⟨(hs hy).2.2,(hs hy).1⟩).2.le)
    constructor
    · refine h₁.trans (le_trans ?_ (mul_le_mul_right h₃ _))
      rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
        show 2 * ε + (H x - ε) = H x + ε by ring]
    refine h₄.trans ((mul_le_mul_right h₂ _).trans_eq ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
      show H x + ε + (-H x + ε) = 2 * ε by ring]
  exact le_antisymm (exp_compare fun ε hε => (hh ε hε).1)
    (exp_compare fun ε hε => (hh ε hε).2)

end Flows.Anosov.TimedCover
