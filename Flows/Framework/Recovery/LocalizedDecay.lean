module

public import Flows.Framework.Recovery.RecoveryPieces

/-! # Uniform bounds for all localized recovery terms -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Recovery HeightPartition

/-- From weighted differences to piece estimates.
Choose a common prefactor and rate for central and outer pieces
before fixing either cutoff multiplier. The central estimate uses
only the ordinary height norms integrated over pasts. -/
theorem recovery_piece_bounds (ht : T.ExponentialTail) {a L d : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hd : 0 < d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (B q : ℝ) (N : ℕ) (F : ℕ → (ℕ → ι) → ℝ → ℝ),
      0 ≤ B → 1 ≤ q → (∀ j, Measurable (Function.uncurry (F j))) →
      (∀ j, ∀ᵐ y ∂V.E.m.snd, WeightedHeight (F j y) a
        (elapsed tail V.previousTime (N+j) y) (L*Real.exp (L*q))) →
      (∀ j, Integrable (fun y => heightSize (F j y)) V.E.m.snd) →
      (∫ y, heightSize (F 0 y) ∂V.E.m.snd) ≤ L*Real.exp (-d*q) →
      (∀ j : ℕ, (∫ y, heightSize (F (j+1) y) ∂V.E.m.snd) ≤
        L*Real.exp (L*q-d*(N+j : ℝ))) →
      PieceBounds (pieceSize V.E.m.snd B N F) C c q B N := by
  obtain ⟨r,D,hr,hD,hs⟩ := V.recovery_shell ht ha hL
  let C := max D L
  let c := min r d
  have hC : 0 < C := hD.trans_le (le_max_left _ _)
  have hc : 0 < c := lt_min hr hd
  refine ⟨C,c,hC,hc,fun B q N F hB hq hm hw hi h₀ h₁ => ?_⟩
  have hp : 0 ≤ q := by linarith
  have hF (j) : ∀ᵐ y ∂V.E.m.snd, ∃ K, HeightBound (F j y) K :=
    (hw j).mono fun y hy => ⟨_,hy.ordinary ha.le
      ((hm j).comp (measurable_const.prodMk measurable_id))⟩
  have he := localized_size hB N hm hF hi
  have hl : L ≤ C := le_max_right _ _
  have hm' : c ≤ d := min_le_right _ _
  constructor
  · refine (he (0,0)).2.trans (h₀.trans ?_)
    gcongr
  · intro j
    refine (he (j+1,0)).2.trans ((h₁ j).trans ?_)
    gcongr
  intro j i
  let R := B*((N : ℝ)+j)
  have hr' : 0 ≤ R := by unfold R; positivity
  have hg := (smooth R (i+1)).continuous.measurable
  have hu (s : ℝ) : |piece R (i+1) s| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := range_piece hr' (i+1) s
    rwa [abs_of_nonneg h₁]
  have hx := (hs q hp (N+j) (R+i) (F j) _ (hm j) (hw j) hg hu
    (fun s h => inner i h.le)).2
  refine hx.trans ?_
  rw [Nat.cast_add]
  have hD' : D ≤ C := le_max_left _ _
  have hc' : c ≤ r := min_le_left _ _
  change _ ≤ C*Real.exp (C*q+C*((N : ℝ)+j)-c*(R+i))
  gcongr

end
end Flows.Framework.YoungStructure.Realization
