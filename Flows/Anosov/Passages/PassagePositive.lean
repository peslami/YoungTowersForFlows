module

public import Flows.Anosov.Passages.PassageProduct

/-! # Positive Jacobian and product bounds -/

@[expose] public section
open Set Manifold Bundle
noncomputable section
namespace Flows.Anosov.Passage
open Flow
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {p : M} {T J : ℝ}

/-- Positivity of the Jacobian.
The fixed-time derivative preserves linear independence. -/
theorem Reference.positive (h : Reference A V) (hj : Jacobian A V T p J) : 0 < J := by
  let e : Module.Basis (Fin 3) ℝ (TangentSpace I₃ p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L := (mfderiv I₃ I₃ (A.act T) p).toLinearMap
  have hi : Function.Injective L := by
    intro v w he
    exact (A.push_inverse T p v).symm.trans
      ((congrArg (A.push (-T) (A.act T p)) he).trans (A.push_inverse T p w))
  have hn := h.nonzero _ _ (e.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hi))
  have he : 0 < J * |V p e| := (abs_pos.mpr hn).trans_eq (hj e)
  exact pos_of_mul_pos_left he (abs_nonneg _)

/-- Uniform product comparison.
Combine the scalar representation and the bounds for the absolute Jacobian. -/
theorem Reference.product_bound (h : Reference A V) (s : Finset (Box A)) (hn : s.Nonempty) :
    ∃ l L : ℝ, 0 < l ∧ 0 < L ∧ ∀ U ∈ s, ∀ W ∈ s,
      ∀ T : ℝ, ∀ p ∈ U.outerBox, A.act T p ∈ W.outerBox →
      ∃ J : ℝ, Jacobian A V T p J ∧ 0 < J ∧
      |deriv (firstMap A U.b W.b T (U.b p)) (U.b p).1.1 *
        deriv (secondMap A U.b W.b T (U.b p)) (U.b p).1.2| ∈ Icc (l*J) (L*J) := by
  obtain ⟨l,L,hl,hL,hb⟩ := h.jacobian s hn
  refine ⟨l,L,hl,hL,?_⟩
  intro U hu W hw T p hp hq
  have hd : U.b p ∈ domain A U.b W.b T := by
    refine ⟨U.b.map_source hp.1,?_⟩
    change A.act T (U.b.symm (U.b p)) ∈ W.b.source
    rw [U.b.left_inv hp.1]
    exact hq.1
  obtain ⟨hf,hg,he⟩ := product U.adapted W.adapted hd
  obtain ⟨J,hj,_⟩ := h.exists_jacobian p T
  exact ⟨J,hj,h.positive hj,hb _ hu _ hw T J _ hp hq hj _ _ hf hg he⟩

end Flows.Anosov.Passage
