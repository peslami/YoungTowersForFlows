import Flows.Billiards3D.Visits.VisitModulus
import Flows.Billiards3D.Towers.JoinWordMetric
import Flows.Billiards3D.Exchange.SwapAgreement

/-! # Metric on pasts of the tested rectangle -/

open Set Real Billiard3D
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ : ℝ} {n₀ N : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- Future agreement through index m. -/
def pastPairs (m : ℕ) := {p : d.block.Domain × d.block.Domain |
  Agree (d.block.orbitAt p.1) (d.block.orbitAt p.2) (Icc (-(m:ℤ)) 0)}

/-- Past symbol. -/
def pastSymbol (i : ℕ) (p : d.block.Domain) : Polygon.Label T :=
  (show pasts z β n₀ N from p.2).val i

/-- Backward pairs iff. -/
theorem pastPairs_iff (m : ℕ) (p q : d.block.Domain) :
    (p,q) ∈ d.pastPairs m ↔ ∀ i : ℕ, i ≤ m → d.pastSymbol i p = d.pastSymbol i q := by
  obtain ⟨a,ha,hp⟩ := d.exists_word p
  obtain ⟨b,hb,hq⟩ := d.exists_word q
  have h₁ := hp.mono (subset_univ (Icc (-(m:ℤ)) 0))
  have h₂ := hq.mono (subset_univ (Icc (-(m:ℤ)) 0))
  have he : ∀ i, d.pastSymbol i p = a.val (-(i:ℤ)) := by rw [← ha]; intro i; rfl
  have hf : ∀ i, d.pastSymbol i q = b.val (-(i:ℤ)) := by rw [← hb]; intro i; rfl
  constructor
  · intro h i hi
    have ht := (decode_canonical a).literal (decode_canonical b) (by simp)
      (h₁.symm.trans (Agree.trans h h₂))
    rw [decode_ball,decode_ball] at ht
    rw [he,hf]
    exact ht (show -(i:ℤ) ∈ Icc (-(m:ℤ)) 0 by rw [mem_Icc]; omega)
  intro h
  refine h₁.trans (Agree.trans (Polygon.literal_agreement ?_) h₂.symm)
  rintro i ⟨hi,hj⟩
  have ht := h (-i).toNat (by omega)
  rw [he,hf,Int.toNat_of_nonneg (neg_nonneg.mpr hj),neg_neg] at ht
  rwa [decode_ball,decode_ball]

/-- Backward pairs zero. -/
theorem pastPairs_zero : d.pastPairs 0 = univ := by
  apply eq_univ_of_forall
  rintro ⟨p,q⟩
  have ha := (d.inQ p).1.trans (d.inQ q).1.symm
  exact ha.mono (Icc_subset_Icc (by omega) (by omega))

/-- Literal past. -/
def past (x : d.block.J) : ℕ → Polygon.Label T := (show pasts z β n₀ N from x).val

/-- Past injective. -/
theorem past_injective : Function.Injective d.past := fun _ _ h => Subtype.ext h

/-- The distance on pasts with exponent γ. -/
@[instance_reducible]
def pastMetric (hγ : 0 < γ) : MetricSpace d.block.J :=
  MetricSpace.induced d.past d.past_injective (Word.metric _ hγ)

/-- The original measurable space and compactness. -/
theorem past_borel (hγ : 0 < γ) :
    letI := d.pastMetric hγ
    BorelSpace d.block.J := by
  let := d.pastMetric hγ
  exact ⟨rfl⟩

/-- Past compact. -/
theorem past_compact (hγ : 0 < γ) :
    letI := d.pastMetric hγ
    CompactSpace d.block.J := by
  let := d.pastMetric hγ
  exact isCompact_iff_compactSpace.mp (compact_halves d.horizon d.exponent z n₀ N).2

/-- Past bounded. -/
theorem past_bounded (hγ : 0 < γ) :
    letI := d.pastMetric hγ
    TotallyBounded (univ : Set d.block.J) := by
  let := d.pastMetric hγ
  have := d.past_compact hγ
  exact isCompact_univ.totallyBounded

/-- Distance determined by the maximal agreement interval.
The same largest index works with every choice of future. -/
theorem past_depth (hγ : 0 < γ) (x x' : d.block.J) (hne : x ≠ x') (y : d.block.I) :
    letI := d.pastMetric hγ
    ∃ n : ℕ, dist x x' = exp (-γ*n) ∧ ∀ v : d.block.I, ∀ m : ℕ,
      Agree (d.block.orbitAt (v,x)) (d.block.orbitAt (v,x')) (Icc (-(m:ℤ)) 0) ↔ m ≤ n := by
  let := d.pastMetric hγ
  have hd : d.past x ≠ d.past x' := fun he => hne (d.past_injective he)
  let i := PiNat.firstDiff (d.past x) (d.past x')
  have hh : d.past x i ≠ d.past x' i := PiNat.apply_firstDiff_ne hd
  have hi : i ≠ 0 := by
    intro h
    rw [h] at hh
    exact hh ((d.pastPairs_iff 0 (y,x) (y,x')).mp (by rw [d.pastPairs_zero]; trivial)
      0 le_rfl)
  refine ⟨i-1,?_,?_⟩
  · exact ite_eq_right hd
  intro v m
  change ((v,x),(v,x')) ∈ d.pastPairs m ↔ _
  rw [d.pastPairs_iff]
  constructor
  · intro ha
    have h : ¬ i ≤ m := fun e => hh (ha i e)
    omega
  intro hm j hj
  exact PiNat.apply_eq_of_lt_firstDiff (show j < i by omega)

/-- Agreement bounds distance. -/
theorem past_dist_of_agree (hγ : 0 < γ) {x x' : d.block.J} {y : d.block.I} {n : ℕ}
    (ha : Agree (d.block.orbitAt (y,x)) (d.block.orbitAt (y,x')) (Icc (-(n:ℤ)) 0)) :
    letI := d.pastMetric hγ
    dist x x' ≤ exp (-γ*n) := by
  let := d.pastMetric hγ
  by_cases h : x = x'
  · subst x'; rw [dist_self]; exact (exp_pos _).le
  obtain ⟨k,hk,hq⟩ := d.past_depth hγ x x' h y
  exact hk.trans_le (Word.exp_mono hγ ((hq y n).mp ha))

end Flows.Billiards3D.Section.Coded
