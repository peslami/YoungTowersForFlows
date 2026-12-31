module

public import Flows.Anosov.Pressure.PlaqueLocal

/-! # Extending each initial point by a separated family -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

/-- Extension at one center.
Pull a short interval back from time s. Distortion controls the initial
cost throughout it, while the remaining costs retain their original sum. -/
theorem LocalSums.extend (h : LocalSums C φ r t c) (hc : Translated C)
    (ha : 0 < a) (hf : HolderControl φ α K) (hα : 0 < α)
    (hD : D ∈ C) (hs : 0 ≤ s) (x : ℝ) {m : ℕ} (hm : 0 < m) :
    ∃ G : Finset ℝ, (∀ y ∈ G, D.d s x y ≤ r/8) ∧
      D.SeparatedAt (s+m+t) (r/2) G ∧
      exp (-(K / (a*α) * (r/8)^α)) * (c * partitionSum C φ r m) * D.weight φ 0 s x ≤
        ∑ y ∈ G, D.weight φ 0 (s+m+t) y := by
  classical
  obtain ⟨E,hE,e,he,hd,hd'⟩ := hc.coordinates hD s
  obtain ⟨F,hF,hsep,hb⟩ := h E hE (e x) m hm
  refine ⟨F.image e.symm,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [hd',e.apply_symm_apply]
    exact hF z hz
  · intro y hy z hz hyz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    have hh := hsep v hv w hw (fun h => hyz (congrArg e.symm h))
    have heq := hd (m+t) (e.symm v) (e.symm w)
    rw [e.apply_symm_apply,e.apply_symm_apply] at heq
    rwa [add_assoc,add_comm s,← heq]
  rw [Finset.sum_image e.symm.injective.injOn,mul_right_comm]
  refine (mul_le_mul_of_nonneg_left hb (mul_pos (exp_pos _) (exp_pos _)).le).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have hy : D.d s x (e.symm z) ≤ r/8 := by rw [hd',e.apply_symm_apply]; exact hF z hz
  have hl := (abs_le.mp (D.cost_distortion (P := 0) hf hα ha hs hy)).2
  rw [weight_split (hf.continuous hα) he,e.apply_symm_apply,add_assoc,add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold weight
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith only [hl])


end Flows.Anosov.Flow.LeafDistance
