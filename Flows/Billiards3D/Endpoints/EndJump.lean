import Flows.Billiards3D.Endpoints.EndData

/-! # Limits of the reflection and free flight operators -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

variable {a : ℕ → Orbit T} {p : States} {i : ℤ}

namespace FiniteSource
/-- Reflection at a specified finite vertex.
The operator acts on ambient vectors and its restriction to the
outgoing transverse plane gives the curvature there. -/
def impulse (z : Word T) (p : States) (i : ℤ) : Op :=
  (2*cosine T p i / T.radius (z i).1) • (1 : Op) +
  (2/(T.radius (z i).1*cosine T p i)) • rank (transverse (p i).2 (T.nrm (p i).1))

/-- Turn. -/
def turn (z : Word T) (p : States) (i : ℤ) (A : Op) : Op :=
  reflect (T.nrm (p i).1) * A * reflect (T.nrm (p i).1) + impulse z p i
end FiniteSource

namespace Approx
/-- Continuity of the rank one operator. -/
theorem rank_cont : Continuous rank :=
  ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp
    (innerSL ℝ (E := E3)).continuous).clm_apply continuous_id

/-- Continuity of the reflection formula at strict incidence. -/
theorem turn (h : Approx a z n p) (hi : Inside (some n) i) {F : ℕ → Op} {A : Op}
    (hf : Tendsto F atTop (𝓝 A)) :
    Tendsto (fun j => theta (a j) i (F j)) atTop (𝓝 (FiniteSource.turn z p i A)) := by
  have hn := h.normal hi
  have hv : Tendsto (fun j => (a j).v i) atTop (𝓝 (p i).2) := (h.state _ hi).snd_nhds
  have he := hn.sub ((h.cosine hi).smul hv)
  have hr := (tendsto_const_nhds (x := (1:Op))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).smul ((rank_cont.tendsto _).comp hn))
  have ha := ((tendsto_const_nhds (x := (2:ℝ))).mul (h.cosine hi)).div (h.radius hi)
    (T.radius_pos (z i).1).ne'
  have hb := (tendsto_const_nhds (x := (2:ℝ))).div ((h.radius hi).mul (h.cosine hi))
    (mul_pos (T.radius_pos _) (h.cosine_pos hi)).ne'
  exact ((hr.mul hf).mul hr).add ((ha.smul (tendsto_const_nhds (x := (1:Op)))).add
    (hb.smul ((rank_cont.tendsto _).comp he)))

/-- Passing a positive symmetric operator to the limit. -/
theorem form {F : ℕ → Op} {A : Op} (hf : Tendsto F atTop (𝓝 A))
    (h : ∀ j, Form (F j)) : Form A := by
  have he (u : E3) : Tendsto (fun j => F j u) atTop (𝓝 (A u)) := by
    have hc : Continuous (fun L : Op => L u) := continuous_id.clm_apply continuous_const
    exact (hc.tendsto A).comp hf
  constructor
  · intro u v
    exact tendsto_nhds_unique ((he u).inner tendsto_const_nhds)
      ((tendsto_const_nhds.inner (he v)).congr (fun j => ((h j).symm u v).symm))
  intro u
  exact ge_of_tendsto' (tendsto_const_nhds.inner (he u)) (fun j => (h j).pos u)

/-- Continuity of inversion at a unit. -/
private theorem inverse_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {b : E →L[ℝ] E}
    (hb : IsUnit b) : ContinuousAt Ring.inverse b := NormedRing.inverse_continuousAt hb.unit

/-- Continuity of the free flight operator. -/
theorem advance_limit {F : ℕ → Op} {A : Op} {L : ℕ → ℝ} {t : ℝ}
    (hf : Tendsto F atTop (𝓝 A)) (hh : ∀ j, Form (F j))
    (hl : Tendsto L atTop (𝓝 t)) (hp : 0 < t) :
    Tendsto (fun j => advance (L j) (F j)) atTop (𝓝 (advance t A)) := by
  have hu := (form hf hh).unit hp.le
  have hi : ContinuousAt Ring.inverse (1 + t • A) := inverse_limit hu
  exact hf.mul (hi.tendsto.comp (tendsto_const_nhds.add (hl.smul hf)))

end Approx

end Flows.Billiards3D.Section.Polygon
