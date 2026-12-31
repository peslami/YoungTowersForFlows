module

public import Flows.Framework.Decay.LocalWindowBounds

/-! # Local estimates at arbitrary normalization -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology

variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable [MetricSpace X] [MetricSpace M] [BorelSpace M] {w : Profile X Y}
    {C c ξ t : ℝ}
namespace Profile

/-- Closed normalization bound.
Normalize at a strictly larger height bound and let it decrease
to the given one. This includes profiles whose height norm is zero. -/
theorem Reference.scaled_local (hw : w.Reference) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (γ : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ Q : ℝ, 0 ≤ Q → ∀ R : ℝ, 1 ≤ R →
      ∀ (u : Profile X Y) (K : ℝ), 0 ≤ K →
      (∀ x s, R ≤ |s| → u.value x s = 0) →
      (∀ x, HeightBound (u.value x) K) →
      (∀ x z, HeightBound (fun s => u.value x s - u.value z s) (K * dist x z ^ γ)) →
      ∀ g, UnitLip g → ∀ i t, |u.centered w ψ o ν Q i t g| ≤
        A*K*R^2*w.localWindow ψ o ν γ Q g i t R := by
  obtain ⟨A,ha,he⟩ := hw.local_bound ψ ho hn γ
  refine ⟨2*A,by positivity,fun Q hq R hr u K hk hs hu hf g hg i t => ?_⟩
  let L := w.localWindow ψ o ν γ Q g i t R
  have ht : Tendsto (fun D : ℝ => 2*A*D*R^2*L) (𝓝[>] K) (𝓝 (2*A*K*R^2*L)) :=
    (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const).continuousWithinAt
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with D hd
  have hD : K < D := hd
  have hp : 0 < 2*D := by linarith
  have ham := normalize_amplitude (u := u) (γ := γ) (hk.trans_lt hD) hs
    (fun x => (hu x).mono hD.le)
    (fun x z => (hf x z).mono (mul_le_mul_of_nonneg_right hD.le (by positivity)))
  have hb := he Q hq R hr _ ham g hg i t
  rw [centered_scale,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp] at hb
  exact hb.trans_eq (by unfold L; ring)

end Profile
end
end Flows.Framework
