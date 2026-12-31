import Flows.Billiards3D.Transport.PartsInverse

/-! # Recording the least incidence cosine -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular.Jacobian
open Reflection
variable {T : Table} {P : Params} {κ : ℝ}
  {ℓ : StdPair} {t : ℝ} {i : Fin T.k} {z : Fin 3 → ℤ} {Ds : Set E2}
  {ξ x y : E2} {R : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

variable {m : StdPair} {ψ : E2 → E2} {u : E2}

variable {C : ℝ}

/-- An actual incidence cosine, or one on a free segment. -/
def Recorded (T : Table) (P : Params) (y : E3 × E3) (t c : ℝ) :=
  c = 1 ∨ ∃ (s r : ℝ) (W : StdGraph) (i : Fin T.k) (z : Fin 3 → ℤ) (x : E2),
    0 ≤ s ∧ s+r ≤ t ∧ W.phase x = T.flow s y ∧
    T.ColPt P.toTableConst W r i z x ∧ c = T.cosAt W i z x

/-- A longer time keeps earlier records. -/
theorem Recorded.extend {s : ℝ} {x : E3 × E3} (h : Recorded T P x s C) (ht : 0 ≤ t) :
    Recorded T P x (s+t) C := by
  rcases h with he|⟨a,r,W,i,z,u,ha,hr,hp,hc,he⟩
  · exact Or.inl he
  exact Or.inr ⟨a,r,W,i,z,u,ha,hr.trans (le_add_of_nonneg_right ht),hp,hc,he⟩

/-- Concatenating the elapsed times. -/
theorem Recorded.shift {s : ℝ} {x : E3 × E3} (hT : T.Adm P) (hx : ‖x.2‖ = 1)
    (hs : 0 ≤ s) (h : Recorded T P (T.flow s x) t C) :
    Recorded T P x (s+t) C := by
  rcases h with he|⟨a,r,W,i,z,u,ha,hr,hp,hc,he⟩
  · exact Or.inl he
  exact Or.inr ⟨s+a,r,W,i,z,u,add_nonneg hs ha,by linarith,
    hp.trans (Table.flow_add_const hT.const hx hs ha).symm,hc,he⟩


/-- Inverse chart with distortion below an incidence cutoff.
The map and the recorded cosine are chosen before the common lower bound. -/
structure Distorted (T : Table) (P : Params) (ℓ m : StdPair) (t C : ℝ)
    (ψ : E2 → E2) (c : E2 → ℝ) : Prop where
  mem : ∀ u ∈ m.D, ψ u ∈ ℓ.D
  phase : ∀ u ∈ m.D, m.phase u = T.flow t (ℓ.phase (ψ u))
  smooth : ∀ u ∈ m.D, ContDiffAt ℝ 1 ψ u
  det : ∀ u ∈ m.D, (fderiv ℝ ψ u).det ≠ 0
  incidence : ContinuousOn c m.D
  pos : ∀ u ∈ m.D, 0 < c u
  record : ∀ u ∈ m.D, Recorded T P (ℓ.phase (ψ u)) t (c u)
  distortion : ∀ σ ∈ Ioc (0:ℝ) 1, ∀ u ∈ m.D, ∀ v ∈ m.D, σ ≤ c u → σ ≤ c v →
    |logJac ψ u-logJac ψ v| ≤ C/σ * ‖m.pos u-m.pos v‖

end Flows.Billiards3D.Front.Angular.Jacobian
