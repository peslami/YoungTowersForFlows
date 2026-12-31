module

public import Flows.Anosov.Pressure.PlaqueCombine

/-! # Concatenating finite families of orbit segments -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Concatenation for a finite initial set.
Separation across distinct centers makes the union disjoint, so every
extension contributes its full weight. -/
theorem LocalSums.concat (h : LocalSums C φ r t c) (hc : Translated C)
    (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α)
    (hr : 0 < r) (ht : 0 ≤ t) (he : exp (-a*t) ≤ 1/2) (hs : 0 ≤ s)
    {m : ℕ} (hm : 0 < m) (hD : D ∈ C) {p : ℝ} {F : Finset ℝ}
    (hF : ∀ x ∈ F, dist p x ≤ r) (hsep : D.SeparatedAt s (r/2) F) :
    exp (-(K / (a*α) * (r/8)^α)) * (c * partitionSum C φ r m) *
      ∑ x ∈ F, D.weight φ 0 s x ≤ 2 * partitionSum C φ r (s+m+t) := by
  classical
  choose G hg hsep' hb using fun x => h.extend hc ha hf hα hD hs x hm
  have hdiff (x : ℝ) (hx : x ∈ F) (y : ℝ) (hy : y ∈ F) (hxy : x ≠ y)
      (v : ℝ) (hv : v ∈ G x) (w : ℝ) (hw : w ∈ G y) :=
    apart hc hD ha ht he m (hsep x hx y hy hxy) (hg x v hv) (hg y w hw)
  have hd : (↑F : Set ℝ).PairwiseDisjoint G := by
    intro x hx y hy hxy
    refine Finset.disjoint_left.mpr fun z hz hz' => ?_
    have hh := hdiff x hx y hy hxy z hz z hz'
    obtain ⟨_,_,_,_,_,he'⟩ := hc.coordinates hD (s+m+t)
    rw [he',dist_self] at hh
    exact (half_pos hr).not_ge hh.le
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun x _ => hb x)).trans ?_
  rw [← Finset.sum_biUnion hd]
  refine double_interval hu ha (hf.continuous hα) hr (by positivity) hD (p := p) ?_ ?_
  · intro v hv
    obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
    have hh := D.contract 0 s hs x v
    rw [D.initial] at hh
    have hl := hh.trans (mul_le_of_le_one_left (dist_nonneg.trans (D.ambient s x v))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (sub_nonneg.mpr hs))))
    linarith only [dist_triangle p x v,hF x hx,hl,hg x v hv,hr]
  intro v hv w hw hvw
  obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨y,hy,hw⟩ := Finset.mem_biUnion.mp hw
  by_cases hxy : x = y
  · subst y
    exact hsep' x v hv w hw hvw
  exact hdiff x hx y hy hxy v hv w hw


end Flows.Anosov.Flow.LeafDistance
