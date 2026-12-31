import Flows.Billiards3D.Transport.TransportCoefficient
import Flows.Billiards3D.Transport.TransportLocalize
import Flows.Billiards3D.Rotation.RotationOrbitAtlasDecay
import Flows.Billiards3D.Transport.PartsDisplacement
import Flows.Billiards3D.Transport.WeakDecay

/-! # Tangent displacement in the coordinates of a fixed descendant -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open History Guard Angular
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3

namespace Disk
variable {D : Disk} {k : ℕ} {p : Label}

variable {U : Bounds} {i : Fin D.T.k} {z : Fin 3 → ℤ}

variable {l L R : ℝ} {m : StdPair} {ψ : E2 → E2} {x : E2} {V : Set E2}

local notation "Map" => E3 →L[ℝ] E2
variable {S : Set E2} {ρ : E2 → Map}

/-- Combining the angular and coordinate estimates.
The branch is fixed on a neighborhood of the point of differentiation. -/
theorem projected_estimate {A B C : ℝ} {b : E2 → End3}
    (r : D.Ready U) (h : D.Block U L l k ψ V) (hx : x ∈ V)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : ∀ x ∈ V, D.tangent k (ψ x,l) = b x (D.angle k (ψ x,l)))
    (hm : DifferentiableAt ℝ b x ∧ ‖b x‖ ≤ A ∧
        ‖fderiv ℝ b x‖ ≤ A / width D.δ D.e D.θ k)
    (hz : DifferentiableAt ℝ (fun y => D.angle k (ψ y,l)) x ∧
          ‖D.angle k (ψ x,l)‖ + ‖fderiv ℝ (fun y => D.angle k (ψ y,l)) x‖ ≤
            B*D.e*Angular.factor U.Q^k)
    (hd : DifferentiableAt ℝ ρ x ∧ ‖fderiv ℝ ρ x‖ ≤ C) (hr : ‖ρ x‖ ≤ C) :
    let W := D.projected l k ψ ρ
    let E := 2*C*(2*A*B)*D.e*Angular.factor U.Q^k
    DifferentiableAt ℝ W x ∧ ‖W x‖ ≤ E ∧ ‖fderiv ℝ W x‖ ≤ E*(width D.δ D.e D.θ k)⁻¹ := by
  intro W E
  have H : W =ᶠ[𝓝 x] fun y => ρ y (b y (D.angle k (ψ y,l))) := by
    filter_upwards [h.domain.eventually_mem hx] with y hy
    exact congrArg (ρ y) (he y hy)
  have hw : width D.δ D.e D.θ k ∈ Ioc (0:ℝ) 1 :=
    ⟨(r.width_range k).1,(r.width_range k).2.trans (by norm_num)⟩
  have hp := r.aperture.1
  have hf := (factor_mem U.Q).1
  obtain ⟨h₁,h₂,h₃⟩ := Chart.tangent_bound hw hc ha
    (show 0 ≤ B*D.e*Angular.factor U.Q^k from by positivity)
    hd.1 hr (hd.2.trans (le_div_self hc hw.1 hw.2)) hm.1 hm.2.1 hm.2.2 hz.1
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hz.2)
    ((le_add_of_nonneg_left (norm_nonneg _)).trans hz.2)
  refine ⟨h₁.congr_of_eventuallyEq H,?_,?_⟩
  · rw [H.eq_of_nhds]
    exact h₂.trans_eq (by unfold E; ring)
  rw [H.fderiv_eq]
  exact h₃.trans_eq (by unfold E; rw [div_eq_mul_inv]; ring)

/-- For Lemma 22.8. Uniform decay of the displacement in chart coordinates.
The constants are fixed before the radius, tilt, generation and chart. -/
theorem chart_displacement (U : Bounds) : DisplacementEstimate U := by
  obtain ⟨L,hL,cover⟩ := intermediate_chart U
  obtain ⟨C,hC,readout⟩ := readout_bound U
  obtain ⟨A,hA,coefficient⟩ := block_coefficient U hL
  obtain ⟨B,hB,decay⟩ := block_decay U hL
  refine ⟨2*C*(2*A*B),by positivity,?_⟩
  intro D r l hl k ψ S h
  have hρ : ∃ ρ, D.Coordinates U l k ψ S ρ := by
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨m,hm,rfl⟩
    · exact ⟨_,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩
    exact ⟨_,Or.inr ⟨m,hm,rfl,rfl⟩⟩
  obtain ⟨ρ,w⟩ := hρ
  obtain ⟨hr,hb,hd⟩ := readout r hl w
  obtain ⟨h₀,hm⟩ := cover r hl
  refine ⟨D.projected l k ψ ρ,fun x hx h' =>
    ⟨w.projected_lip r hl hr hx h',w.pullback r hl hx h'⟩,w.localize h₀ hm ?_⟩
  intro V hV hS
  obtain ⟨b,he,hy⟩ := coefficient r hl hV
  filter_upwards [hy,decay r hl hV,hd] with x hx hz ht hv
  exact projected_estimate r hV hv hA hB hC he (hx hv) (hz hv) (ht (hS hv)) (hb x (hS hv))

end Disk
end Flows.Billiards3D.Front.Rotation.Transport
