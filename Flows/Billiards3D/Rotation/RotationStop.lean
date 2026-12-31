import Flows.Billiards3D.Rotation.RotationShort
import Flows.Billiards3D.Fronts.FrontFirst

/-! # Stopping at an exact collision count with controlled final age -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {P : Params} {ℓ : StdPair} {G : Coll} {w : WParams}
  {θ C : ℝ} {g : ℕ}

/-- Final age. -/
def ShortAge (T : Table) (P : Params) (m : StdPair) :=
  ∀ u ∈ m.D, T.back (m.phase u) ≤ 9*P.sf/8

/-- The shorter window yields the required age. -/
theorem select (hw : ShortStep T P w θ C) (hT : T.Adm P)
    (hd : P.Cτ P.b * Real.sqrt P.δ ≤ P.sf/8) :
    SelectedStep T P w θ C (ShortAge T P) := by
  intro ℓ hℓ
  obtain ⟨t,G,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hw ℓ hℓ
  refine ⟨t,G,h₁,h₂,h₃,h₄,h₅,?_⟩
  intro j hc v hv
  obtain ⟨u,hu,he⟩ := (h₃ j).2.origin hT hv
  rw [he]
  exact last_hit h₁ h₆ hd u hu (hc v hv u hu he)

/-- Composition of physical durations. -/
theorem combine (hT : T.Adm P) {s : G.ι → ℝ} (hs : Spread T ℓ G s)
    (F : G.ι → Coll) (t : ∀ i, (F i).ι → ℝ)
    (hp : ∀ i j, T.IsPair P ((F i).pair j))
    (ht : ∀ i, Spread T (G.pair i) (F i) (t i)) :
    Spread T ℓ (G.bind F) (fun p => s p.1 + t p.1 p.2) := by
  intro f hf
  rw [← hs f hf]
  change (∑' p : Σ i, (F i).ι, ENNReal.ofReal (G.p p.1 * (F p.1).p p.2) *
    ∫⁻ x, f (act T (-(s p.1 + t p.1 p.2)) x) ∂((F p.1).pair p.2).meas) = _
  rw [tsum_sigma']
  apply tsum_congr
  intro i
  have he := ht i (f ∘ act T (-s i)) (hf.comp (measurable_act T (-s i)))
  simp only [Function.comp_apply] at he
  rw [← he,← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_mul (G.p_pos i).le,mul_assoc]
  congr 2
  apply lintegral_congr_ae
  filter_upwards [(hp i j).std.toIsGenStdPair.ae_leaf] with x hx
  obtain ⟨v,hv,rfl⟩ := hx
  rw [add hT.const.finiteHorizon ((hp i j).isPre.mem_Omega hT hv),neg_add]

/-- Binding with a uniform additive boundary error. -/
theorem bound_bind (hG : P.IsGenFamily G) (F : G.ι → Coll) {A : ℝ≥0∞}
    (hb : ∀ i, (F i).W w ≤ ENNReal.ofReal (w.pairW (G.pair i)) + A) :
    (G.bind F).W w ≤ G.W w + A := by
  have hmass : ∑' j, ENNReal.ofReal (G.p j) = 1 := by
    rw [← hG.mass_eq_one]
    exact tsum_congr fun j => (mul_one _).symm
  rw [Coll.W_bind]
  refine le_trans (tsum_le_tsum (g := fun i => ENNReal.ofReal (G.p i) * (ENNReal.ofReal (w.pairW (G.pair i)) + A)) (fun i => mul_le_mul_right (hb i) _)) ?_
  simp_rw [mul_add]
  rw [tsum_add,ENNReal.tsum_mul_right,hmass,one_mul]
  exact le_rfl

end Flows.Billiards3D.Front.Rotation
