import Flows.Billiards3D.Coding.Generator
/-! # The invariant measure on the two-sided shift -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {x y : X}

theorem link_agree (hT : T.FiniteHorizon) (h : Link T (w.col 0) (u.col 0)) :
    ∃ back, ∀ᶠ n in atTop, code hT (w.col 0) (signedIndex back n) =
      code hT (u.col 0) (signedIndex back n) := by
  obtain ⟨back,d,_,_,_,_,_,hn⟩ := link_names hT h
  obtain ⟨N,hN⟩ := eventually_atTop.1 hn
  refine ⟨back, ?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with n hn'
  obtain ⟨k,hk,hk'⟩ : ∃ k ≥ N, signedIndex back n + 1 = signedIndex back k := by
    cases back
    · exact ⟨n+1,by omega,by simp [signedIndex]⟩
    · exact ⟨n-1,by omega,by simp [signedIndex]; omega⟩
  rw [code_col,code_col]
  have ha := hN n (by omega)
  have hb := (hN k hk).1
  rw [Orbit.translate_ball] at hb
  rw [Orbit.translate_ball] at ha
  apply Subtype.ext
  change mark _ _ = mark _ _
  simp only [mark,hk',ha.1,hb,ha.2,Orbit.move]

def mass (hT : T.FiniteHorizon) : Measure (ℤ → Alphabet T) := T.mu.map (code hT)

instance normalized (hT : T.FiniteHorizon) : IsProbabilityMeasure (mass hT) := by
  have := Table.isProbabilityMeasure_mu hT
  exact ⟨by rw [mass,Measure.map_apply (code_meas hT) MeasurableSet.univ,preimage_univ,
    measure_univ]⟩

theorem code_ae (hT : T.FiniteHorizon) (n : ℕ) :
    ∀ᵐ x ∂T.mu, code hT (T.F^[n] x) = fun i => code hT x (i+n) := by
  filter_upwards [ae_orbit hT] with x hx
  obtain ⟨w,rfl⟩ := hx
  have he (k : ℕ) : T.F^[k] (w.col 0) = w.col k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',ih,w.step,Nat.cast_succ]
  rw [he,code_shift hT]

theorem code_periodic (hT : T.FiniteHorizon) (S : Set (ℤ → Alphabet T)) :
    IsPeriodic (code hT ⁻¹' S) := by
  intro d x
  simp only [mem_preimage, code_translate]

theorem preserving (hT : T.FiniteHorizon) :
    MeasurePreserving (fun (w : ℤ → Alphabet T) i => w (i+1)) (mass hT) (mass hT) := by
  have hs : Measurable (fun (w : ℤ → Alphabet T) i => w (i+1)) :=
    Measurable.of_eval (fun i => measurable_pi_apply (i+1))
  refine ⟨hs,Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hs hS,mass,Measure.map_apply (code_meas hT) (hs hS),
    Measure.map_apply (code_meas hT) hS,
    ← Table.mu_preimage_F hT (hS.preimage (code_meas hT)) (code_periodic hT S)]
  apply measure_congr
  filter_upwards [code_ae hT 1] with x hx
  simp only [Function.iterate_one,Nat.cast_one] at hx
  simp only [mem_preimage,hx]

end Flows.Billiards3D.Section.Polygon.Coding
end
