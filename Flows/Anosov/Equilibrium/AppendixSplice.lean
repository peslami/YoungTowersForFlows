module

public import Flows.Anosov.Equilibrium.AppendixLineReparam

/-! # Joining regular parametrizations with a common velocity -/

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow

/-- Joined parametrization.
Use the first curve up to and including the joining parameter. -/
def splice {X : Type} (x : ℝ) (f g : ℝ → X) (t : ℝ) := if t ≤ x then f t else g t

variable {x : ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E}

/-- Derivative at the joining point.
Combine the two closed half lines. -/
theorem splice_deriv {v : E} (hf : HasDerivAt f v x) (hg : HasDerivAt g v x)
    (he : f x = g x) : HasDerivAt (splice x f g) v x := by
  have hl : HasDerivWithinAt (splice x f g) v (Iic x) x :=
    hf.hasDerivWithinAt.congr_of_mem (fun _ ht => ite_eq_left ht) self_mem_Iic
  have hr : HasDerivWithinAt (splice x f g) v (Ici x) x := by
    apply hg.hasDerivWithinAt.congr_of_mem _ self_mem_Ici
    intro t ht
    rcases eq_or_lt_of_le ht with rfl|ht
    · simpa [splice] using he
    exact ite_eq_right ht.not_ge
  simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using hl.union hr

/-- Regularity at the joining point.
The two velocity functions have the same limit there. -/
theorem splice_smooth (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (he : f x = g x) (hd : deriv f x = deriv g x) :
    ContDiffAt ℝ 1 (splice x f g) x := by
  obtain ⟨S,hS,ho,hx⟩ := mem_nhds_iff.mp
    ((hf.eventually (by decide)).and (hg.eventually (by decide)))
  have hF : ContDiffOn ℝ 1 f S := fun _ hz => (hS hz).1.contDiffWithinAt
  have hG : ContDiffOn ℝ 1 g S := fun _ hz => (hS hz).2.contDiffWithinAt
  have hu : UniqueDiffOn ℝ S := ho.uniqueDiffOn
  have ht (t) (ht : t ∈ S) :
      HasDerivAt (splice x f g) (splice x (deriv f) (deriv g) t) t := by
    have h₁ := ((hS ht).1.differentiableAt one_ne_zero).hasDerivAt
    have h₂ := ((hS ht).2.differentiableAt one_ne_zero).hasDerivAt
    rcases lt_trichotomy t x with ht|rfl|ht
    · rw [show splice x (deriv f) (deriv g) t = deriv f t from ite_eq_left ht.le]
      exact h₁.congr_of_eventuallyEq ((gt_mem_nhds ht).mono fun _ h => ite_eq_left h.le)
    · rw [show splice _ (deriv f) (deriv g) t = deriv f t from ite_eq_left le_rfl]
      rw [← hd] at h₂
      exact splice_deriv h₁ h₂ he
    rw [show splice x (deriv f) (deriv g) t = deriv g t from ite_eq_right ht.not_ge]
    exact h₂.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun _ h => ite_eq_right h.not_ge)
  apply ContDiffOn.contDiffAt (s := S) _ (ho.mem_nhds hx)
  rw [contDiffOn_one_iff_derivWithin hu]
  refine ⟨fun t h => (ht t h).differentiableAt.differentiableWithinAt,?_⟩
  have h₁ := hF.continuousOn_deriv_of_isOpen ho le_rfl
  have h₂ := hG.continuousOn_deriv_of_isOpen ho le_rfl
  have hc : ContinuousOn (splice x (deriv f) (deriv g)) S := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have ha := h₁.continuousAt (ho.mem_nhds hy)
    have hb := h₂.continuousAt (ho.mem_nhds hy)
    rcases lt_trichotomy y x with h|rfl|h
    · exact ha.congr ((gt_mem_nhds h).mono fun _ ht => (ite_eq_left ht.le).symm)
    · intro V hV
      rw [show splice y (deriv f) (deriv g) y = deriv f y from ite_eq_left le_rfl] at hV
      change ∀ᶠ t in 𝓝 y, splice y (deriv f) (deriv g) t ∈ V
      filter_upwards [ha hV,hb (hd ▸ hV)] with t ht ht'
      unfold splice
      split <;> assumption
    exact hb.congr ((lt_mem_nhds h).mono fun _ ht => (ite_eq_right ht.not_ge).symm)
  exact hc.congr fun t h => (ht t h).hasDerivWithinAt.derivWithin (hu _ h)

end Flows.Anosov.Flow
