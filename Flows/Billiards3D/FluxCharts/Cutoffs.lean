import Flows.Billiards3D.FluxCharts.Overlap

/-! # Early and late failures with a fixed prefix and variable cutoff -/
open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {I : Finset ι} {Q : ι → Set X} {B : Set X} {ε M : ℝ}

theorem exceptional_split {D L : Set X} (hs : B ⊆ D ∪ L) :
    exceptional μ I Q B ε ⊆ exceptional μ I Q D (ε/2) ∪ exceptional μ I Q L (ε/2) := by
  intro x hx
  obtain ⟨i,hi,hb,hx⟩ := mem_exceptional.mp hx
  have hm := hb.trans ((measureReal_mono (show Q i ∩ B ⊆ Q i ∩ D ∪ Q i ∩ L by
    rw [← inter_union_distrib_left]
    exact inter_subset_inter_right _ hs)).trans (measureReal_union_le _ _))
  by_cases h : ε/2 * μ.real (Q i) ≤ μ.real (Q i ∩ D)
  · exact Or.inl (mem_exceptional.mpr ⟨i,hi,h,hx⟩)
  exact Or.inr (mem_exceptional.mpr ⟨i,hi,by linarith only [hm,h],hx⟩)

/-- Retain the early intersection, bounding only the late contribution
by a measure independent of the family. -/
theorem early_late_bound {D L : Set X} (hs : B ⊆ D ∪ L)
    (hQ : ∀ i ∈ I, MeasurableSet (Q i)) (hM : BoundedOverlap I Q M)
    (hm : 0 ≤ M) (hd : MeasurableSet D) (hl : MeasurableSet L) (he : 0 < ε) :
    μ.real (exceptional μ I Q B ε) ≤
      2*M/ε * (μ.real (exceptional μ I Q D (ε/2) ∩ D) + μ.real L) := by
  have h₁ := exceptional_inter (μ := μ) hQ hM hd (half_pos he)
  have h₂ := exceptional_inter (μ := μ) hQ hM hl (half_pos he)
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right)
    (div_nonneg hm (half_pos he).le))
  rw [show 2*M/ε = M/(ε/2) by ring,mul_add]
  exact (measureReal_mono (exceptional_split hs)).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ h₃))

/-- Uniform smallness over all admissible families. The predicate A can
fix any chart and any overlap and shape bounds. -/
def UniformSmall (A : ℝ → Finset ι → (ι → Set X) → Prop)
    (f : ℝ → Finset ι → (ι → Set X) → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ I Q, A h I Q → f h I Q ≤ δ*h

/-- The cutoff is selected before applying the fixed-depth assertion.
No measurable dependence of a family on its scale is used. -/
theorem exceptional_uniform {A : ℝ → Finset ι → (ι → Set X) → Prop}
    {full : ℝ → Set X} {early late : ℕ → ℝ → Set X} {n₀ : ℕ}
    (he : 0 < ε) (hm : 0 ≤ M)
    (hc : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ I Q, A h I Q →
      (∀ i ∈ I, MeasurableSet (Q i)) ∧ BoundedOverlap I Q M)
    (hs : ∀ N ≥ n₀, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      full h ⊆ early N h ∪ late N h ∧ MeasurableSet (early N h) ∧ MeasurableSet (late N h))
    (hd : ∀ N ≥ n₀, UniformSmall A fun h I Q =>
      μ.real (exceptional μ I Q (early N h) (ε/2) ∩ early N h))
    (hl : ∀ η : ℝ, 0 < η → ∃ N ≥ n₀, ∀ᶠ h in 𝓝[>] (0 : ℝ), μ.real (late N h) ≤ η*h) :
    UniformSmall A fun h I Q => μ.real (exceptional μ I Q (full h) ε) := by
  intro δ hδ
  let C := 2*M/ε
  have hC : 0 ≤ C := by unfold C; positivity
  let η := δ/(2*(C+1))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨N,hN,hL⟩ := hl η hη
  filter_upwards [hc,hs N hN,hd N hN η hη,hL,self_mem_nhdsWithin] with h hA hS hD hT hh
  intro I Q hq
  obtain ⟨hQ,hM⟩ := hA I Q hq
  have hp : 0 < h := hh
  refine (early_late_bound hS.1 hQ hM hm hS.2.1 hS.2.2 he).trans
    ((mul_le_mul_of_nonneg_left (add_le_add (hD I Q hq) hT) hC).trans ?_)
  calc
    C * (η*h + η*h) ≤ (C+1) * (η*h + η*h) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = δ*h := by
      unfold η
      field_simp
      ring

omit [IsFiniteMeasure μ] in
/-- The required iterated smallness follows from a uniform exponential
tail, even when its upper scale depends on the cutoff. -/
theorem tail_cutoff {late : ℕ → ℝ → Set X} {n₀ : ℕ} {a C : ℝ}
    (ha : 0 < a)
    (ht : ∀ N ≥ n₀, ∀ᶠ h in 𝓝[>] (0 : ℝ), μ.real (late N h) ≤ C*h*Real.exp (-a*N)) :
    ∀ η : ℝ, 0 < η → ∃ N ≥ n₀, ∀ᶠ h in 𝓝[>] (0 : ℝ), μ.real (late N h) ≤ η*h := by
  intro η hη
  have hlim : Tendsto (fun N : ℕ => C*Real.exp (-a*N)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul C
  obtain ⟨N,hN,hc⟩ := ((eventually_ge_atTop n₀).and (hlim.eventually (gt_mem_nhds hη))).exists
  refine ⟨N,hN,?_⟩
  filter_upwards [ht N hN,self_mem_nhdsWithin] with h hm hh
  exact hm.trans (by rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right hc.le (le_of_lt hh))

end Flows.Billiards3D.Section.Polygon
end
