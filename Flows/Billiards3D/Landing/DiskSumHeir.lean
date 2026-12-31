import Flows.Billiards3D.Landing.DiskSum

/-! # Approximation by a single phase function on each recent heir -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
  {z : E2} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {G : Phase T → ℝ} {δ e C L B t : ℝ}

variable {P : Params} {ℓ : StdPair} {s : Finset E2} {c : E2 → ℝ} {A K H h ε : ℝ}

/-- Combined error on one heir.
Keep the boundary length of this heir in the estimate. -/
theorem disk_sum_error (P : Params) (hd : 0 < δ) (hd' : δ ≤ 1) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hL : 1 ≤ L) {b : ℝ} (hb : 0 ≤ b) :
    B*(δ^P.γ + δ*b) + B*((1+A)*L*δ) ≤ B*(2+A)*L*(1+b)*δ^P.γ := by
  have hu := Real.self_le_rpow_of_le_one hd.le hd' (by linarith [P.γ_lt] : P.γ ≤ 1)
  have hp := zero_le_one.trans hL
  have hi : δ^P.γ + δ*b ≤ L * ((1+b)*δ^P.γ) := by
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu hb)).trans ?_
    rw [show δ^P.γ + δ^P.γ*b = (1+b)*δ^P.γ by ring]
    exact le_mul_of_one_le_left (by positivity) hL
  have hj : δ ≤ (1+b)*δ^P.γ :=
    hu.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hb))
  exact (add_le_add (mul_le_mul_of_nonneg_left hi hB)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (1+A)*L))
      hB)).trans_eq (by ring)

/-- Phase approximation on one recent heir.
The coefficients include the disk area. The same phase function works
for all flow tests and all sufficiently large observation times. -/
theorem Recent.disk_heir (hr : Recent T P ℓ) (ha : T.Adm P) (hh : room P h)
    (hF : Centered P ℓ F h) (hl : Lip H ℓ) (hH : 0 ≤ H)
    (hd : 0 < δ) (hd' : δ ≤ 1) (hε : 0 < ε) (hs : ε ≤ 1) (he : e = ε * δ^3)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hc : ∑ z ∈ s, |c z| ≤ B)
    (hu : ∀ z ∈ s, ball z δ ⊆ domain F ℓ)
    {f : E3 × E3 → ℝ} {w : E2 → E2 → ℝ}
    (hk : ∀ z ∈ s, Kernels z δ e C (w z) ψ κ)
    (hf : ∀ g : E3 × E3 → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      |(∫ x, f x * g x ∂ℓ.meas) -
        ∑ z ∈ s, c z * ∫ u, w z u * g (ℓ.phase (inv F ℓ u))| ≤ B*(δ^P.γ + δ*ℓ.bdry))
    (hρ : ∀ z ∈ s, Smoothed hT F (delay F ℓ h) (grad F ℓ) z (w z) ψ κ (K/(δ*e)^6))
    (htilt : ∀ z ∈ s, ∀ G L, FlowTest (flow hT) L G → ∀ t, A ≤ t →
      ∀ a : E2, ‖a‖ ≤ e →
      |diskRead hT F (delay F ℓ h) (grad F ℓ) z (w z) κ G t a -
        diskRead hT F (delay F ℓ h) (grad F ℓ) z (w z) κ G t 0| ≤ A*L*Real.sqrt (e/δ)) :
    ∃ ρ : Phase T → ℝ, HolderControl ρ 1 (B*(K/ε^6)/δ^26) ∧
      ∀ G L, FlowTest (flow hT) L G → ∀ t, A ≤ t →
      |(∫ x, f x * G ((flow hT).act (t+h) (Motion.project hT x)) ∂ℓ.meas) -
        ∫ p, ρ p * G ((flow hT).act t p) ∂vol hT| ≤ B*(2+A)*L*(1+ℓ.bdry)*δ^P.γ := by
  have hb := (Finset.sum_nonneg (fun z (_ : z ∈ s) => abs_nonneg (c z))).trans hc
  obtain ⟨D,_,hreg⟩ := regular P h hH
  let v (z : E2) (G : Phase T → ℝ) (t : ℝ) :=
    ∫ u, w z u * G ((flow hT).act (t+h) (Motion.project hT (ℓ.phase (inv F ℓ u))))
  obtain ⟨ρ,hb',hgap⟩ := disk_sum (hT := hT) (A := A) hc (by positivity : 0 ≤ (K/ε^6)/δ^24)
    (by positivity : 0 ≤ 1+A) hd v (fun z hz => by
      obtain ⟨ρ,hρ',he'⟩ := disk_approximation hd hε hs he hA
        (hreg ℓ F hF hl _ (hu z hz) (convex_ball _ _)) (hk z hz) (hρ z hz) (htilt z hz)
      refine ⟨ρ,hρ',fun G L hg t ht => ?_⟩
      unfold v
      rw [← hr.diskValue_eq ha hh hF (hu z hz) (hk z hz)]
      exact he' G L hg t ht)
  have hle : B * ((K/ε^6)/δ^24) ≤ B*(K/ε^6)/δ^26 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_of_le_one hd.le hd' (by decide))
  refine ⟨ρ,⟨hb'.nonneg.trans hle,fun p => (hb'.bound p).trans hle,
    fun p q => (hb'.variation p q).trans (mul_le_mul_of_nonneg_right hle (by positivity))⟩,?_⟩
  intro G L hg t ht
  have h₁ := hf (fun x => G ((flow hT).act (t+h) (Motion.project hT x)))
    (hg.measurable.comp (((flow hT).time (t+h)).comp (project_meas hT)))
    (fun x => hg.bound _)
  exact (abs_sub_le _ (∑ z ∈ s, c z * v z G t) _).trans
    ((add_le_add h₁ (hgap G L hg t ht)).trans
      (disk_sum_error P hd hd' hb hA hg.constant hr.heir.std.isGen.toIsGenStdPair.bdry_nonneg))

end Flows.Billiards3D.Front.Rotation
