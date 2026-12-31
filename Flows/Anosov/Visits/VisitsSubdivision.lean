module

public import Flows.Anosov.Visits.VisitsRangeJacobian

/-! # Subdivision of a long unstable arc into normalized local pieces -/

@[expose] public section
noncomputable section
namespace Flows.Anosov.Visits

open Set MeasureTheory Real
open scoped ENNReal
open Flows.Anosov.Flow Relative Records Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {l r R : ℝ} {S : Set M}

/-- Equal lengths for the pieces.
The lower bound depends only on the original minimum length and the box scale. -/
theorem piece_width (hr : 0 < r) (hR : 0 < R) :
    ∃ n : ℕ, 0 < n ∧ ∃ d ∈ Icc (min r (R/2)) R, n*d = r := by
  let n := ⌈r/R⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos hr hR)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨n,hn,r/n,⟨?_,(div_le_iff₀ hn').mpr ?_⟩,mul_div_cancel₀ _ hn'.ne'⟩
  · apply (le_div_iff₀ hn').mpr
    have ht : (n:ℝ) < r/R+1 := Nat.ceil_lt_add_one (div_pos hr hR).le
    have hu := (lt_div_iff₀ hR).mp (sub_lt_iff_lt_add.mpr ht)
    by_cases h : n = 1
    · simp [h]
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    apply (mul_le_mul_of_nonneg_right (min_le_right r (R/2)) hn'.le).trans
    nlinarith
  · rw [mul_comm]
    exact (div_le_iff₀ hR).mp (Nat.le_ceil _)

/-- Partition of the parameter interval. -/
theorem piece_union {d : ℝ} {n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    Icc (0:ℝ) (n*d) = ⋃ i : Fin n, Icc (i.val*d) ((i.val+1:ℝ)*d) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨hx,hx'⟩
    rcases hx'.eq_or_lt with he|hl
    · have ht : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast Nat.sub_add_cancel hn
      refine ⟨⟨n-1,by omega⟩,?_⟩
      change (↑(n-1:ℕ):ℝ)*d ≤ x ∧ x ≤ ((↑(n-1:ℕ):ℝ)+1)*d
      rw [ht,he]
      exact ⟨mul_le_mul_of_nonneg_right (by linarith) hd.le,le_rfl⟩
    refine ⟨⟨⌊x/d⌋₊,(Nat.floor_lt (div_nonneg hx hd.le)).mpr ((div_lt_iff₀ hd).mpr hl)⟩,?_,?_⟩
    · exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx hd.le))
    · exact ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (x/d))).le
  rintro ⟨i,hi,hi'⟩
  exact ⟨(mul_nonneg (Nat.cast_nonneg _) hd.le).trans hi,
    hi'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hd.le)⟩

/-- Equal subdivision in arclength.
The images of successive closed parameter intervals share their endpoints. -/
theorem subdivide (h : A.hasArcLength r S) (hR : 0 < R) :
    ∃ n : ℕ, 0 < n ∧ ∃ d ∈ Icc (min r (R/2)) R, n*d = r ∧
      ∃ f : ℝ → M, S = ⋃ i : Fin n, f '' Icc (i.val*d) ((i.val+1:ℝ)*d) ∧
        ∀ i : Fin n, A.hasArcLength d (f '' Icc (i.val*d) ((i.val+1:ℝ)*d)) := by
  have hr := segment_pos h
  obtain ⟨n,hn,d,hd,he⟩ := piece_width hr hR
  have hd' := (lt_min hr (half_pos hR)).trans_le hd.1
  obtain ⟨γ,a,b,hγ,rfl,rfl⟩ := h
  obtain ⟨u,hu⟩ := hγ.parameters
  refine ⟨n,hn,d,hd,he,γ ∘ u,?_,?_⟩
  · rw [← image_iUnion,← piece_union hd' hn,he,image_comp]
    apply congrArg (γ '' ·)
    apply Subset.antisymm
    · intro x hx
      have hy : A.arcCoord γ a x ∈ Icc 0 (A.arcCoord γ a b) := by
        have hm := hγ.coord_strict.monotoneOn
        have ha := hm (left_mem_Icc.mpr hγ.lt.le) hx hx.1
        rw [show A.arcCoord γ a a = 0 by simp [arcCoord]] at ha
        exact ⟨ha,hm hx (right_mem_Icc.mpr hγ.lt.le) hx.2⟩
      exact ⟨_,hy,hγ.coord_strict.injOn (hu _ hy).1 hx (hu _ hy).2⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (hu _ hy).1
  intro i
  have hb : (i.val+1:ℝ)*d ≤ A.arcCoord γ a b := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) hd'.le
  have ha := hγ.subarc hu (mul_nonneg (Nat.cast_nonneg i.val) hd'.le) hb
    (by linarith)
  rwa [show (i.val+1:ℝ)*d - i.val*d = d by ring] at ha

end Flows.Anosov.Visits
