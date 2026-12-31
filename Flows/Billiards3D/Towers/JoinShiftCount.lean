import Flows.Billiards3D.Geometry.Orbit

/-! # The finite flight partition for a bounded signed time shift -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Flight

variable {T : Table} {x : E3 × E3} {t s v δ : ℝ} {N : ℕ}

/-- A uniform finite list of collisions.
Translate the beginning of the unit interval back one time unit.
Both readings then occur between times zero and three. -/
theorem count_le_three (hg : T.GapBound δ) (hx : ‖x.2‖ = 1) (ht : 0 ≤ t)
    (ht' : t ≤ 3) (hN : 3 < N*δ) : ∃ n ≤ N, T.NCol x t n := by
  by_contra! h
  have hs : ∀ n : ℕ, n ≤ N+1 → (∀ k < n, T.HasCol (T.F^[k] x)) ∧ T.cTime x n ≤ t := by
    intro n
    induction n with
    | zero => intro; exact ⟨fun _ hk => False.elim (by omega),ht⟩
    | succ n ih =>
      intro hn
      obtain ⟨hh,he⟩ := ih (by omega)
      have hc : T.ColBy (T.F^[n] x) (t-T.cTime x n) :=
        by_contra fun hf => h n (by omega) ⟨hh,he,hf⟩
      refine ⟨?_,?_⟩
      · intro k hk
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|hl
        · exact hc.1
        exact hh k hl
      rw [Table.cTime]
      linarith only [hc.2]
  obtain ⟨h₁,h₂⟩ := hs (N+1) le_rfl
  exact (not_lt_of_ge ((hg.le_cTime hx N (fun k hk => h₁ k (by omega))).trans
    (h₂.trans ht'))) hN

/-- Dist same flight. -/
theorem dist_same_flight {n : ℕ} (hx : ‖x.2‖ = 1)
    (ht : T.NCol x t n) (hs : T.NCol x s n) :
    dist (T.flow t x) (T.flow s x) = |t-s| := by
  rw [ht.flow_eq.2,hs.flow_eq.2,flow0,flow0,Prod.dist_eq]
  simp only [dist_self,max_eq_left dist_nonneg]
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,sub_sub_sub_cancel_right,
    norm_smul,Table.norm_iterate_F_snd hx,Real.norm_eq_abs,mul_one]

/-- A short shift without a collision.
Only the intervals centered at positive collision indices are removed. -/
theorem shift_same (hg : T.GapBound δ) (hx : ‖x.2‖ = 1)
    (hN : 3 < N*δ) (hs : s ∈ Ioc (0:ℝ) 1) (hv : |v| ≤ 1)
    (h : ∀ i ≤ N, s ∉ Icc (T.cTime x (i+1)-1-|v|) (T.cTime x (i+1)-1+|v|)) :
    dist (T.flow (s+v+1) x) (T.flow (s+1) x) = |v| := by
  let a := min (s+v+1) (s+1)
  have ha : 0 ≤ a := le_min (by linarith [hs.1,(abs_le.mp hv).1]) (by linarith [hs.1])
  have hb : a ≤ 3 := (min_le_right _ _).trans (by linarith [hs.2])
  obtain ⟨i,hi,hn⟩ := count_le_three hg hx ha hb hN
  have hf (t : ℝ) (ht : a ≤ t) (ht' : t ≤ s+1+|v|) : T.NCol x t i := by
    refine ⟨hn.1,hn.2.1.trans ht,?_⟩
    intro hc
    have h₁ : a < T.cTime x (i+1) := by
      rw [Table.cTime]
      exact lt_of_not_ge fun h' => hn.2.2 ⟨hc.1,by linarith only [h']⟩
    apply h i hi
    rw [Table.cTime]
    have hm : s+1-|v| ≤ a := le_min (by linarith [neg_le_abs v]) (sub_le_self _ (abs_nonneg _))
    rw [Table.cTime] at h₁
    exact ⟨by linarith only [ht',hc.2],by linarith only [hm,h₁]⟩
  rw [dist_same_flight hx (hf _ (min_le_left _ _) (by linarith [le_abs_self v]))
    (hf _ (min_le_right _ _) (le_add_of_nonneg_right (abs_nonneg _)))]
  ring_nf

end Flows.Billiards3D.Section.Flight
