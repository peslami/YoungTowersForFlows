module

public import Flows.Anosov.Pressure.PlaqueConcat

/-! # Uniform plaque masses from a local comparison -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Reverse product bound.
The estimate for each finite set gives an upper bound on the entire
set of sums, without any maximizer assumption. -/
theorem LocalSums.product (h : LocalSums C φ r t c) (hc : Translated C)
    (hn : C.Nonempty) (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a)
    (hf : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (ht : 0 ≤ t) (he : exp (-a*t) ≤ 1/2) (hc' : 0 < c)
    (n m : ℕ) (hm : 0 < m) :
    partitionSum C φ r n * partitionSum C φ r m ≤
      (2 / (exp (-(K / (a*α) * (r/8)^α)) * c)) * partitionSum C φ r (n+m+t) := by
  let b := exp (-(K / (a*α) * (r/8)^α))
  have hb : 0 < b := exp_pos _
  have hp := partition_pos hn hu ha (hf.continuous hα) hr (Nat.cast_nonneg m)
  have hw : 0 < b * (c * partitionSum C φ r m) := by positivity
  have hh : partitionSum C φ r n ≤
      2 * partitionSum C φ r (n+m+t) / (b * (c * partitionSum C φ r m)) := by
    obtain ⟨D,hD⟩ := hn
    refine csSup_le ⟨_,single_mem hD hr 0⟩ ?_
    rintro _ ⟨E,hE,p,F,hF,hsep,rfl⟩
    rw [le_div_iff₀ hw,mul_comm]
    exact h.concat hc hu ha hf hα hr ht he (Nat.cast_nonneg n) hm hE hF hsep
  refine (mul_le_mul_of_nonneg_right hh hp.le).trans_eq ?_
  change _ = 2 / (b * c) * _
  field_simp

/-- Normalized bounds.
The growth rate gives a uniform upper estimate on all separated sets
and a positive lower estimate on arbitrarily long segments. -/
def Normalized (C : Set (LeafDistance A ℝ a)) (φ : M → ℝ) (P r : ℝ) :=
  ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ PackingUpper C φ P r (r/2) B ∧ PackingLower C φ P (r/8) (r/2) c

open scoped Topology

/-- Mass bounds at the growth rate.
The same local comparison gives the lower estimate and, via concatenation,
the upper estimate at every duration. -/
theorem LocalSums.masses (h : LocalSums C φ r t c) (hc : Translated C)
    (hn : C.Nonempty) (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a)
    (hf : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (ht : 0 ≤ t) (he : exp (-a*t) ≤ 1/2) (hc' : 0 < c) :
    ∃ P : ℝ, Tendsto (fun n : ℕ => log (partitionSum C φ r n) / n) atTop (𝓝 P) ∧
      Normalized C φ P r ∧ ∃ l L, MassBounds C ha φ P r (r/4) r l L := by
  obtain ⟨P,hl,hp⟩ := partition_rate hn hu hc ha hf hα hr
  obtain ⟨B,hB,hb⟩ := packing_of_join hn hu hc ha hf hα hr hl ht (by positivity)
    (fun n m _ hm => h.product hc hn hu ha hf hα hr ht he hc' n m hm)
  have hw := h.lower hc' ht hp
  refine ⟨P,hl,⟨_,_,hB,by positivity,hb,hw⟩,?_⟩
  rw [show r/8 = r/4/2 by ring] at hw
  exact packing_masses hc ha hr (by positivity) hf hα hB (by positivity) hb hw


end Flows.Anosov.Flow.LeafDistance
