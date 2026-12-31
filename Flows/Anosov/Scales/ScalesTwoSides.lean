module

public import Flows.Anosov.Scales.ScalesDiskDerivatives
public import Flows.Anosov.RelativeMotion.ScalesPaired

/-! # Projection at both ends of a passage -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' x y z u : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

variable {V : Volume M} {B δ T : ℝ}

/-- Stable projection.
Apply the forward estimate to the stable variable of a paired band. -/
theorem stable_projection (P : Parameters A) (h : Reference A V) (T : ℝ)
    (hl : 0 < l) (hB : 0 ≤ B) (he : P.q * exp (2*δ) < 1) :
    ∃ K > 0, ∀ n (Q : Band P n l) (R : Band P' n l'), Paired Q R →
    ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d, ∀ τ : ℝ, |τ| ≤ T →
      (∀ i : ℕ, i ≤ n → h.jac i (A.act τ (disk Q.U.b (x,y))) ≤ B * exp (2*δ*i)) →
    ∀ i ∈ Icc R.c R.d, ∀ j ∈ Icc R.c R.d, ∀ z ∈ Icc Q.c Q.d, ∀ u ∈ Icc Q.c Q.d,
      |project (rho Q.S.g n y) Q.c Q.d (circuit Q R i j) z u| ≤
        K*(Q.b-Q.a)*|j-i|^P.α*|u-z|^P.α := by
  obtain ⟨K,hK,hf⟩ := Band.projection P h T hl hB he
  refine ⟨K,hK,?_⟩
  intro n Q R hp x hx y hy τ ht hg i hi j hj z hz u hu
  have h₀ := hf n Q _ hx _ hy τ ht hg _ (hp.initial hi) _ (hp.initial hj) _ hz _ hu
  rw [hp.first.eq hj,hp.first.eq hi] at h₀
  exact h₀

/-- Unstable projection.
Use the reversed passage and its bounded terminal shift. -/
theorem unstable_projection (P' : Parameters A.backward) (h : Reference A V) (T : ℝ)
    (hl : 0 < l') (hB : 0 ≤ B) (he : P'.q * exp (2*δ) < 1) :
    ∃ K > 0, ∀ n (Q : Band P n l) (R : Band P' n l'), Paired Q R →
    ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d, ∀ τ : ℝ, |τ| ≤ T →
      (let p := A.act τ (disk Q.U.b (x,y))
       ∀ i : ℕ, i ≤ n → h.jac i p / h.jac n p ≤ B * exp (2*δ*(n-i:ℕ))) →
    ∀ i ∈ Icc R.c R.d, ∀ j ∈ Icc R.c R.d, ∀ z ∈ Icc Q.c Q.d, ∀ u ∈ Icc Q.c Q.d,
      |project (rho R.S.g n (coord Q.S.f n x)) R.c R.d
        (fun a b => circuit Q R a b z u) i j| ≤
        K*(R.b-R.a)*|j-i|^P'.α*|u-z|^P'.α := by
  obtain ⟨K,hK,hf⟩ := Band.projection P' (reverse_reference h) (2+T) hl hB he
  refine ⟨K,hK,?_⟩
  intro n Q R hp x hx y hy τ ht hg i hi j hj z hz u hu
  obtain ⟨σ,hσ,hh⟩ := terminal_growth h Q.track (Q.first.ge hx) (Q.second hy) ht hg
  have hg' : ∀ k : ℕ, k ≤ n → (reverse_reference h).jac k
      (A.backward.act σ (disk R.U.b (coord Q.S.g n y,coord Q.S.f n x))) ≤
        B * exp (2*δ*k) := by
    rw [hp.chart]
    exact hh
  have h₀ := hf n R _ (hp.terminal hy) _ (hp.forward hx) σ hσ hg'
    _ (hp.terminal hz) _ (hp.terminal hu) _ hi _ hj
  unfold Relative.project at h₀
  rw [hp.second.eq hu,hp.second.eq hz,hp.read hi hj hz hu,
    hp.read (left_mem_Icc.mpr R.ver.le) (right_mem_Icc.mpr R.ver.le) hz hu,
    mul_assoc (K*(R.b-R.a)),mul_comm (|u-z|^P'.α),← mul_assoc] at h₀
  exact h₀

end Flows.Anosov.Scales
