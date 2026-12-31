import Flows.Billiards3D.Visits.VisitSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # VisitTotal -/

open MeasureTheory Real Set Filter
noncomputable section
namespace Flows.Billiards3D.Section.Flight
variable {lam t l L A D : ℝ}

/-- Integrate the finite family of flight bounds and
sum using the lower time cutoff for every contributing flight. -/
theorem total (hp : 0 < lam) (hl : 0 < L) (ha : 0 ≤ A) (hd : 0 ≤ D) (ht : 0 ≤ l)
    (a : ℕ → ℝ) (hb : ∀ i, a i ≤ a (i+1)) (hu : ∀ i, a (i+1)-a i ≤ L)
    (g : ℝ → ℝ) (hg : ∀ s, 0 ≤ g s)
    (N : ℕ) (h : ∀ s ∈ Ioc (-l) l, ∃ i : ℕ, i < N ∧ t-l ≤ ((i:ℝ)+1)*L ∧
      g s ≤ band (a i) (a (i+1)) A D (exp (-lam*i)) s) :
    (∫ s in -l..l, g s) ≤ cost lam (L*D+8*A) * exp (-speed lam L * (t-l)) := by
  let F := (Finset.range N).filter (fun i : ℕ => t-l ≤ ((i:ℝ)+1)*L)
  let G := fun i => band (a i) (a (i+1)) A D (exp (-lam*i))
  have hi (i) (_ : i ∈ F) : Integrable (G i) := band_integrable _ _ _ _ _
  have hn (s : ℝ) (i : ℕ) (_ : i ∈ F) : 0 ≤ G i s :=
    band_nonneg _ _ _ hd (exp_pos _).le _
  have hsum := integrable_finsetSum F hi
  rw [intervalIntegral.integral_of_le (by linarith only [ht])]
  refine (integral_mono_of_nonneg (ae_of_all _ hg) hsum.integrableOn ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨i,hN,hL,hg'⟩ := h s hs
    exact hg'.trans (Finset.single_le_sum (hn s)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN,hL⟩))
  refine (setIntegral_le_integral hsum (ae_of_all _ fun s =>
    Finset.sum_nonneg (hn s))).trans ?_
  rw [integral_finsetSum F hi]
  refine le_trans ?_ (series hp hl (by positivity : 0 ≤ L*D+8*A) F
    (fun i hi => (Finset.mem_filter.mp hi).2))
  apply Finset.sum_le_sum
  intro i _
  exact band_integral (hb i) (hu i) ha hd (exp_pos _).le

end Flows.Billiards3D.Section.Flight
