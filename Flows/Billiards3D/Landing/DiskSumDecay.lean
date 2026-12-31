import Flows.Billiards3D.Landing.DiskSumDecayBound

/-! # Decay for a delayed heir at the logarithmic time scale -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {P : Params} {ℓ : StdPair} {f : E3 × E3 → ℝ}
    {h ε A B K R M d D t δ : ℝ}

/-- Time after the advance.
Reserve the fixed threshold for rotation and the additional time needed
to absorb the Lipschitz constant of the approximating phase function. -/
theorem disk_threshold {C : ℝ} (P : Params) (hA : 0 ≤ A) (hR : 0 ≤ R) (hd : 0 < d)
    (hC : R+A+(26+P.γ)/d ≤ C) (hD : D ≤ R) (hδ : 0 < δ) (hs : δ ≤ 1)
    (ht : C*log (1/δ)+C ≤ t) :
    A ≤ t-D ∧ δ^(-(26:ℝ)) * exp (-d*(t-D)) ≤ δ^P.γ := by
  have hl := log_nonneg ((le_div_iff₀ hδ).mpr (by simpa using hs))
  have hγ := P.γ_pos
  have hu : R+A ≤ C := (le_add_of_nonneg_right (by positivity)).trans hC
  have hc := (add_nonneg hR hA).trans hu
  have hv : D ≤ (R+A)*log (1/δ)+(R+A) :=
    hD.trans ((le_add_of_nonneg_right hA).trans (le_add_of_nonneg_left (by positivity)))
  have hw := (add_le_add (mul_le_mul_of_nonneg_right hC hl) hu).trans ht
  refine ⟨by linarith [mul_nonneg hc hl],?_⟩
  exact (YoungStructure.Realization.shadow_threshold (by norm_num : 0 < (26 : ℝ)) hγ hd
    hδ hs hv hw).2

/-- Uniform centered estimate for a delayed heir.
The delay D ends at the original heir. The phase function starts a further
time h later. The threshold and prefactor are fixed before choosing the
heir, its weight, the delay and the approximation scale. -/
theorem disk_decay (hT : T.FiniteHorizon) (P : Params) (hM : 0 < M) (hd : 0 < d)
    (hm : CorrelationRate (flow hT) (vol hT) ℝ 1 1 M d)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hR : 0 ≤ R) :
    ∃ C > 0, ∀ (ℓ : StdPair) (f : E3 × E3 → ℝ) (h D : ℝ),
      0 ≤ ℓ.bdry → 0 ≤ D → D+h ≤ R → DiskApprox hT P ℓ f h ε A B K →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : ℝ, C*log (1/δ)+C ≤ t →
        TestBound hT ℓ.meas (observeAt hT (t-D)) f (C*(1+ℓ.bdry)*δ^P.γ) := by
  let C := max (R+A+(26+P.γ)/d) (2*B+M*(K/ε^26))
  have hγ := P.γ_pos
  have hC : R+A+(26+P.γ)/d ≤ C := le_max_left _ _
  refine ⟨C,lt_of_lt_of_le (by positivity) hC,?_⟩
  intro ℓ f h D hb _ hD ha δ hδ hs t ht
  obtain ⟨h₁,h₂⟩ := disk_threshold P hA hR hd hC hD hδ hs ht
  obtain ⟨ρ,hρ,he⟩ := ha.extend hε hε' hB hK hb hδ hs
  have hg : TestBound hT ℓ.meas (observeAt hT (t-D)) f
      (2*(B*(1+ℓ.bdry)*δ^P.γ) + M*(K/ε^26)*δ^P.γ) := by
    apply disk_center (ρ := ρ) (q := t-(D+h)) (by positivity)
    · intro G L hg
      have hx := he G L hg _ h₁
      rw [show t-(D+h)+h = t-D by ring] at hx
      exact hx.trans_eq (by ring)
    intro G L hg
    have hl := zero_le_one.trans hg.constant
    refine (hm _ _ _ _ hρ hg.holder _ (hA.trans h₁)).trans ?_
    exact (show M * exp (-d*(t-(D+h))) * (K/ε^26 * δ^(-(26:ℝ))) * L =
        M*(K/ε^26)*L * (δ^(-(26:ℝ)) * exp (-d*(t-(D+h)))) by ring).trans_le
      ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (mul_right_comm _ _ _))
  intro L G hG
  refine (hg L G hG).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hG.constant))
  have hk := le_mul_of_one_le_right (show 0 ≤ M*(K/ε^26)*δ^P.γ by positivity)
    (show 1 ≤ 1+ℓ.bdry by linarith)
  refine (add_le_add le_rfl hk).trans ?_
  have hu : 2*B+M*(K/ε^26) ≤ C := le_max_right _ _
  exact (show 2*(B*(1+ℓ.bdry)*δ^P.γ) + M*(K/ε^26)*δ^P.γ*(1+ℓ.bdry) =
      (2*B+M*(K/ε^26))*(1+ℓ.bdry)*δ^P.γ by ring).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity))

end Flows.Billiards3D.Front.Rotation
