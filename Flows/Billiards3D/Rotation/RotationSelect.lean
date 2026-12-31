import Flows.Billiards3D.Rotation.RotationStop
import Flows.Billiards3D.Fronts.FrontFacts

/-! # Measured recent heirs with a common number of impacts -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {w : WParams} {θ C : ℝ} {g : ℕ}

/-- At any prescribed positive collision count.
Keep the last step short. After the first collision the remaining
history starts on an heir, so the stronger cone follows from that
history as soon as it contains a full block. -/
theorem stop_at (hT : T.Adm P) (hθ : θ ≤ 1)
    (hw : SelectedStep T P w θ C (ShortAge T P)) (hg : P.τmax ≤ g*P.sf)
    (n : ℕ) : ∀ ℓ, T.IsPre P ℓ →
      ∃ (H : Coll) (s : H.ι → ℝ), P.IsGenFamily H ∧ (∀ j, T.IsPair P (H.pair j)) ∧
        Spread T ℓ H s ∧
        (∀ j, s j ≤ (n+1:ℝ)*(g*P.τmax) ∧ Move T P ℓ (H.pair j) (n+1) (s j) 1 ∧
          ShortAge T P (H.pair j) ∧ (P.M < n → Recent T P (H.pair j))) ∧
        H.W w ≤ ENNReal.ofReal (w.pairW ℓ) + (n+1 : ℝ≥0∞)*(g*ENNReal.ofReal C) := by
  have first (ℓ : StdPair) (h : T.IsPre P ℓ) :=
    first_collision_selected hT hθ hw g ℓ h
      (fun _ hx => (hT.const.flight _ (h.mem_Omega hT hx)).2.trans hg)
  induction n with
  | zero =>
    intro ℓ h
    obtain ⟨H,s,hf,hp,hs,hm,hb,ht⟩ := first ℓ h
    refine ⟨H,s,hf,hp,hs,fun j => ⟨?_,(hm j).2,ht j,by omega⟩,?_⟩
    · simpa using (hm j).1
    · simpa using hb
  | succ n ih =>
    intro ℓ h
    obtain ⟨G,t,hG,hp,hs,hm,hb,_⟩ := first ℓ h
    choose F s hf hp' hs' hm' hb' using fun i => ih _ (hp i).isPre
    refine ⟨G.bind F,_,hG.bind hf,fun j => hp' j.1 j.2,combine hT hs F s hp' hs',?_,?_⟩
    · rintro ⟨i,j⟩
      obtain ⟨ht,ha⟩ := hm i
      obtain ⟨ht',ha',hy,_⟩ := hm' i j
      refine ⟨?_,?_,hy,fun hn => recent_of_move hT (hp i) (hp' i j) ha' (by omega) hy⟩
      · change t i+s i j ≤ _
        push_cast
        linarith only [ht,ht']
      · change Move T P ℓ ((F i).pair j) (n+1+1) (t i+s i j) 1
        simpa only [one_mul,add_comm 1] using Move.trans hT ha ha' zero_le_one
    · refine (bound_bind hG F hb').trans ((add_le_add_left hb _).trans ?_)
      push_cast
      exact le_of_eq (by ring)

/-- Reduction to recent heirs.
Every point is traced back for the physical time assigned to its
own chart. No normalized plane measure is substituted for a chart
measure at this stage. -/
def Reduction (T : Table) (P : Params) (A B : ℝ) :=
  ∀ ℓ, Starts T P ℓ → ∃ (H : Coll) (s : H.ι → ℝ), P.IsGenFamily H ∧
    (∀ j, Recent T P (H.pair j)) ∧ Spread T ℓ H s ∧
    (∀ j, s j ∈ Icc 0 A ∧ Move T P ℓ (H.pair j) (P.M+2) (s j) 1) ∧
    H.bdry ≤ ENNReal.ofReal (B*(1+ℓ.bdry))

/-- Uniform boundary and duration for the reduction. -/
theorem reduction (hT : T.Adm P) (hθ : θ ≤ 1) (hc : 0 ≤ C)
    (hw : ShortStep T P w θ C) (hd : P.Cτ P.b * Real.sqrt P.δ ≤ P.sf/8) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ Reduction T P A B := by
  obtain ⟨g,hg⟩ := exists_nat_ge (P.τmax / P.sf)
  have hg' := (div_le_iff₀ P.sf_pos).mp hg
  let n := P.M+1
  let D := (n+1:ℝ)*(g*C)
  have hD : 0 ≤ D := by unfold D; positivity
  have hΛ := w.one_add_Λ_pos
  have ht := P.τmax_pos
  refine ⟨1+(n+1:ℝ)*(g*P.τmax),1+w.Λ+D,by positivity,by positivity,?_⟩
  intro ℓ h
  obtain ⟨H,s,hf,hp,hs,hm,hb⟩ := stop_at hT hθ (select hw hT hd) hg' n ℓ h.pre
  refine ⟨H,s,hf,fun j => (hm j).2.2.2 (Nat.lt_succ_self _),hs,
    fun j => ⟨⟨(hm j).2.1.descent.time_nonneg,(hm j).1.trans (le_add_of_nonneg_left zero_le_one)⟩,
    (hm j).2.1⟩,?_⟩
  have hh := h.pre.std.toIsGenStdPair
  refine (hf.bdry_le_W w).1.trans (hb.trans ?_)
  have he : (n+1:ℝ≥0∞)*(g*ENNReal.ofReal C) = ENNReal.ofReal D := by
    unfold D
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (by positivity) zero_le_one,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_one,ENNReal.ofReal_natCast]
  rw [he,← ENNReal.ofReal_add (w.pairW_nonneg hh) hD]
  apply ENNReal.ofReal_le_ofReal
  linarith only [w.pairW_le hh,hΛ,mul_nonneg hD hh.bdry_nonneg]

end Flows.Billiards3D.Front.Rotation
