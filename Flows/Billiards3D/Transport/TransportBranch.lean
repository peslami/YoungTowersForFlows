import Flows.Billiards3D.Transport.TransportJacobian
import Flows.Billiards3D.Transport.TransportRecovery
import Flows.Billiards3D.Rotation.RotationOrbitRecordedLower

/-! # Timed charts with the original area element -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}
open Angular.Jacobian
variable {F : Plane} {τ : E2 → ℝ} {g : E2 → E2} {q p : E2 → E3} {z a u : E2}
    {m : StdPair} {d δ L M H B C : ℝ} {ψ : E2 → E2} {c : E2 → ℝ}
    {O : E3 ≃ₗᵢ[ℝ] E3}

open History Guard
variable {k : ℕ}

/-- A timed chart of a tilted disk.
The recorded cosine gives a uniform bound for the relative derivative of
area on every region where the retained history forces a lower bound. -/
structure Branch (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (δ : ℝ) (k : ℕ) (K M C : ℝ) (m : StdPair) (ψ : E2 → E2) : Prop where
  pair : T.IsPair P m
  curvature : Lip K m
  change : Change m.D ψ
  area : ∀ u ∈ m.D, LocalLip (jac ψ) u
  mem : ∀ u ∈ m.D, ψ u ∈ ball z δ
  contraction : ∀ u ∈ m.D, ∀ v ∈ m.D, ‖ψ u-ψ v‖ ≤ M*‖u-v‖
  time : ∃ t, ∀ u ∈ m.D,
    (state T P F τ g z a (ψ u) k,arrivalAt T P F τ g z a (ψ u) k) =
      (T.xf P.sf m.toStdGraph u,t-height T P m u)
  density : ∀ σ ∈ Ioc (0:ℝ) 1, ∀ᵐ u ∂volume, u ∈ m.D →
    (∀ t c : ℝ, t < arrivalAt T P F τ g z a (ψ u) k + T.tau1 (state T P F τ g z a (ψ u) k) →
      Recorded T P (front F τ g z a (ψ u),velocity F g a (ψ u)) t c → σ ≤ c) →
    DifferentiableAt ℝ (jac ψ) u ∧
      ∀ v : E2, |fderiv ℝ (jac ψ) u v / jac ψ u| ≤ C/σ * ‖v‖

/-- Physical state, absolute clock, and recorded cosine. -/
theorem branch_clock (ha : T.Adm P)
    (h : Surface P (front F τ g z a) (velocity F g a) z d L)
    (ho : O e3 = velocity F g a z) (hd : δ < d)
    (h₀ : T.IsPre P (patch O (front F τ g z a) z d δ)) (hm : T.IsPair P m)
    (hψ : Distorted T P (patch O (front F τ g z a) z d δ) m t C ψ c)
    (hM : Move T P (patch O (front F τ g z a) z d δ) m k t M) (hk : 0 < k)
    (hs : ∀ y ∈ ball z δ, Clear T P (front F τ g z a y,velocity F g a y) ∧
      |time τ z a y| ≤ P.sf) (hu : u ∈ m.D) :
    let y := backCoord O (front F τ g z a) z d (ψ u)
    (state T P F τ g z a y k,arrivalAt T P F τ g z a y k) =
      (T.xf P.sf m.toStdGraph u,t-height T P m u) ∧
    t < arrivalAt T P F τ g z a y k + T.tau1 (state T P F τ g z a y k) ∧
    Recorded T P (front F τ g z a y,velocity F g a y) t (c u) := by
  intro y
  obtain ⟨hy,he⟩ := on_disk h ho hd (hψ.mem _ hu)
  have hp := h.norm _ (ball_subset_ball hd.le hy)
  obtain ⟨hc,ht⟩ := hs _ hy
  obtain ⟨ht',ht''⟩ := descendant_duration ha hp hc ht h₀ hm hM hk
    (hψ.mem _ hu) hu (hψ.phase _ hu) he
  have hrec := hψ.record _ hu
  rw [he] at hrec
  refine ⟨Prod.ext ?_ (eq_sub_of_add_eq ht'.symm),?_,hrec⟩
  · have hx := (descendant_chart ha h₀ hM hψ hu).1
    unfold Table.xf at hx
    rw [he] at hx
    simp only [state,hk.ne',↓reduceIte,sectionAt,Function.comp_apply]
    exact hx.symm
  rw [(next_impact ha hp hc ht k).2]
  exact ht''

end Flows.Billiards3D.Front.Rotation.Transport
