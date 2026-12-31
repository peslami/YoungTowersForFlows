import Flows.Billiards3D.Exchange.SwapLimit

/-! # Passing uniform pushforward domination to a pointwise limit on a fixed domain -/

open Set MeasureTheory Filter Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

/-- A single constant extension makes every truncated map and its limit measurable.
The bound is for the restricted measure, with no division by the mass of the domain. -/
theorem push_limit {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {ν : Measure X} [IsFiniteMeasure ν] {A : Set X} {f : ℕ → X → X} {g : X → X} {C : ℝ}
    (hA : MeasurableSet A) (hf : ∀ n, 0 < n → Measurable (f n))
    (hb : ∀ n, 0 < n → Measure.map (f n) (ν.restrict A) ≤ ENNReal.ofReal C • ν)
    (ht : ∀ x ∈ A, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    ∃ F, Measurable F ∧ EqOn F g A ∧ (∃ z, ∀ x ∉ A, F x = z) ∧
      Measure.map F (ν.restrict A) ≤ ENNReal.ofReal C • ν := by
  classical
  let z : X := Classical.arbitrary X
  let F := A.piecewise g (fun _ => z)
  have he : EqOn F g A := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hm : Measurable F := by
    refine measurable_of_tendsto_metrizable (f := fun n => A.piecewise (f (n+1)) (fun _ => z))
      (fun n => (hf _ (Nat.succ_pos n)).piecewise hA measurable_const) (tendsto_pi_nhds.mpr ?_)
    intro x
    by_cases hx : x ∈ A
    · simpa only [F,piecewise,hx,ite_true,Function.comp_def] using
        (ht x hx).comp (tendsto_add_atTop_nat 1)
    · simp only [F,piecewise,hx,ite_false]
      exact tendsto_const_nhds
  refine ⟨F,hm,he,⟨z,fun x hx => by simp [F,hx]⟩,limit_comparison ?_⟩
  intro s hs ε hε
  rw [Measure.map_apply hm hs.measurableSet,Measure.restrict_apply (hm hs.measurableSet)]
  -- Increasing tails give the set version of Fatou's inequality.
  let U (j : ℕ) := {x | x ∈ A ∧ ∀ n ≥ j, f n x ∈ thickening ε s}
  have hu : Monotone U := fun _ _ h _ hx => ⟨hx.1,fun n hn => hx.2 n (h.trans hn)⟩
  have hsub : F ⁻¹' s ∩ A ⊆ ⋃ j, U j := by
    rintro x ⟨hx,ha⟩
    have hx' : g x ∈ s := (he ha) ▸ (show F x ∈ s from hx)
    obtain ⟨j,hj⟩ := eventually_atTop.1 ((ht x ha).eventually
      (isOpen_thickening.mem_nhds (self_subset_thickening hε s hx')))
    exact mem_iUnion.mpr ⟨j,ha,hj⟩
  refine (measure_mono hsub).trans ?_
  rw [hu.measure_iUnion]
  refine iSup_le fun j => ?_
  have h := Measure.le_iff.mp (hb (j+1) (Nat.succ_pos j)) _ (isOpen_thickening (δ := ε)
    (E := s)).measurableSet
  rw [Measure.map_apply (hf _ (Nat.succ_pos j)) isOpen_thickening.measurableSet,
    Measure.restrict_apply (hf _ (Nat.succ_pos j) isOpen_thickening.measurableSet),
    smul_apply,smul_eq_mul] at h
  refine le_trans (measure_mono ?_) h
  exact fun x hx => ⟨hx.2 _ (Nat.le_succ j),hx.1⟩

/-- Each prescribed conull set contains both output points almost everywhere
for the restricted product measure. -/
theorem conull_outputs {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A : Set (X × X)} {F : X × X → X × X} {C : ℝ} (hf : Measurable F)
    (hb : Measure.map F ((μ.prod μ).restrict A) ≤ ENNReal.ofReal C • (μ.prod μ))
    {Y : Set X} (hY : ∀ᵐ x ∂μ, x ∈ Y) :
    ∀ᵐ p ∂(μ.prod μ).restrict A, (F p).1 ∈ Y ∧ (F p).2 ∈ Y := by
  have h : QuasiMeasurePreserving F ((μ.prod μ).restrict A) (μ.prod μ) :=
    ⟨hf.aemeasurable,Measure.absolutelyContinuous_of_le_smul hb⟩
  exact ((Measure.quasiMeasurePreserving_fst.comp h).ae hY).and
    ((Measure.quasiMeasurePreserving_snd.comp h).ae hY)

end Flows.Billiards3D.Section.Polygon
end
