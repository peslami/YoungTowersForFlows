module

public import Flows.Anosov.Records.RecordsCellSquare

/-! # Excluding the first finitely many times -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Records.ArcPartitions
variable {I : ArcCell} {l : ℝ} {f : ℕ → ℝ → ℝ} (F : ArcPartitions I f l)
    {s : ℕ → ArcCell → ℝ}

/-- Early scales.
Take a strict lower bound over the finitely many cells. -/
theorem early_cutoff (hs : ∀ n, ∀ Q ∈ (F.atBlock n).cells, 0 < s n Q) (N : ℕ) :
    ∃ d > 0, d < 1 ∧ d < s 0 I ∧ ∀ n ≤ N, ∀ Q ∈ (F.atBlock n).cells, d < s n Q := by
  classical
  let t := fun n => (F.atBlock n).finite.toFinset
  have hn (n : ℕ) : (t n).Nonempty := by
    obtain ⟨Q,hq,_⟩ := (F.atBlock n).cover I.left ⟨le_rfl,I.lt⟩
    exact ⟨Q,(F.atBlock n).finite.mem_toFinset.mpr hq⟩
  choose q hq h using fun n => Finset.exists_min_image (t n) (s n) (hn n)
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image (Finset.range (N+1))
    (fun n => s n (q n)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
  have hp := hs m _ ((F.atBlock m).finite.mem_toFinset.mp (hq m))
  let d := min 1 (s m (q m))/2
  have hd : 0 < min 1 (s m (q m)) := lt_min zero_lt_one hp
  have hh : d < min 1 (s m (q m)) := half_lt_self hd
  have hb (n : ℕ) (hn : n ≤ N) (Q : ArcCell) (hQ : Q ∈ (F.atBlock n).cells) : d < s n Q :=
    ((hh.trans_le (min_le_right _ _)).trans_le
      (hm n (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hn)))).trans_le
        (h n Q ((F.atBlock n).finite.mem_toFinset.mpr hQ))
  exact ⟨d,half_pos hd,hh.trans_le (min_le_left _ _),hb _ (Nat.zero_le _) I
    (by rw [F.start]; exact rfl),hb⟩

/-- Stopping cutoff.
Force all stops beyond the required block time. -/
theorem stopping_cutoff (hs : ∀ n, ∀ Q ∈ (F.atBlock n).cells, 0 < s n Q) (N : ℕ) :
    ∃ d₀ > 0, d₀ < 1 ∧ d₀ < s 0 I ∧ ∀ d ≤ d₀, ∀ K : ℕ, 0 < K →
      ∀ (h : ℕ → ℝ → ℝ) (n : ℕ), ∀ x ∈ I.labels, F.First h s d n x → N < K*n := by
  obtain ⟨d₀,h₀,h₁,h₂,h₃⟩ := F.early_cutoff hs N
  refine ⟨d₀,h₀,h₁,h₂,?_⟩
  intro d hd K hk h n x hx hf
  apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left n hk)
  exact lt_of_not_ge fun hn =>
    (not_lt_of_ge (hf.1.2.trans hd)) (h₃ n hn _ ((F.atBlock n).contains hx).1)

end Flows.Anosov.Records.ArcPartitions
