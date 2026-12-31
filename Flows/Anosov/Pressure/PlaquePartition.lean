module

public import Flows.Anosov.Pressure.PlaqueFinite

/-! # Partition sums on complete unstable lines -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Separated sums of duration t.
Take every center on every line, with initial radius r and terminal separation r/2. -/
def sums (C : Set (LeafDistance A ℝ a)) (φ : M → ℝ) (r t : ℝ) :=
  {z : ℝ | ∃ D ∈ C, ∃ p : ℝ, ∃ F : Finset ℝ, (∀ x ∈ F, dist p x ≤ r) ∧
    D.SeparatedAt t (r/2) F ∧ ∑ x ∈ F, D.weight φ 0 t x = z}

/-- Partition sum. -/
def partitionSum (C : Set (LeafDistance A ℝ a)) (φ : M → ℝ) (r t : ℝ) :=
  sSup (sums C φ r t)

/-- One point contributes. -/
theorem single_mem (hD : D ∈ C) (hr : 0 < r) (x : ℝ) :
    D.weight φ 0 t x ∈ sums C φ r t := by
  refine ⟨D,hD,x,{x},?_,?_,by simp⟩
  · simpa using hr.le
  simp [SeparatedAt]

/-- Upper bound by the partition sum. -/
theorem partition_bound (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a)
    (hf : Continuous φ) (hr : 0 < r) (ht : 0 ≤ t) :
    BoundsSum C φ 0 r t (partitionSum C φ r t) := by
  obtain ⟨B,_,hb⟩ := boundsSum_exists hu ha hf 0 hr ht
  intro D hD p F hF hs
  apply le_csSup _ (show _ ∈ sums C φ r t from ⟨D,hD,p,F,hF,hs,rfl⟩)
  refine ⟨B,?_⟩
  rintro _ ⟨E,hE,q,G,hG,hG',rfl⟩
  exact hb E hE q G hG hG'

/-- Positivity. -/
theorem partition_pos (hn : C.Nonempty) (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a)
    (hf : Continuous φ) (hr : 0 < r) (ht : 0 ≤ t) :
    0 < partitionSum C φ r t := by
  obtain ⟨D,hD⟩ := hn
  obtain ⟨E,hE,q,G,hG,hG',he⟩ := single_mem (φ := φ) (t := t) hD hr 0
  exact (exp_pos _).trans_le (he ▸ partition_bound hu ha hf hr ht E hE q G hG hG' :
    D.weight φ 0 t 0 ≤ _)

/-- Submultiplicative estimate. -/
theorem partition_add (hn : C.Nonempty) (hu : ∀ D ∈ C, D.UnitLine) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    partitionSum C φ r (s+t) ≤ exp (K / (a*α) * r^α) *
      partitionSum C φ r t * partitionSum C φ r s := by
  obtain ⟨D,hD⟩ := hn
  refine csSup_le ⟨_,single_mem hD hr 0⟩ ?_
  rintro _ ⟨E,hE,p,F,hF,hsep,rfl⟩
  have hb {u : ℝ} (h : 0 ≤ u) := partition_bound hu ha (hf.continuous hα) hr h
  exact BoundsSum.add hc ha hf hα hr hs ht (hb hs) (hb ht)
    (partition_pos ⟨D,hD⟩ hu ha (hf.continuous hα) hr ht).le E hE p F hF hsep


end Flows.Anosov.Flow.LeafDistance
