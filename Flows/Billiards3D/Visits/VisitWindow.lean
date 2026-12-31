import Flows.Billiards3D.Visits.VisitScale

/-! # VisitWindow -/

open Billiard3D Real Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {β A : ℝ}

/-- The word fraction depends on the table, the clearance
exponent and the growth bound on the two angle products. It works
for every regular comparison orbit in the section ball. -/
theorem window (hT : T.FiniteHorizon) (hβ : 0 < β) (ha : 0 < A) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {M : Type} [MetricSpace M]
      [MeasurableSpace M] (S : Projection T M) (w u : Orbit T),
      let m := ⌊c*n⌋₊
      w.Good β (m+1) → w.angles m ≤ A^m → w.rev.angles m ≤ A^m →
      dist (w.point S 0) (u.point S 0) ≤ exp (-(n:ℝ)) →
        Agree w u {i : ℤ | |(i:ℝ)| ≤ c*n} := by
  obtain ⟨δ,D,H⟩ := uniform_exists hT
  have hd := zero_lt_one.trans_le H.one
  have ht := offset_pos hT
  let B := 8*D^2*(5*D*((2+offset T)*2))
  obtain ⟨c,hc,hf⟩ := fraction hβ (show 0 < 16*D^2*A by positivity)
    (show 0 < B by unfold B; positivity)
  have hp := H.sep.1
  have he : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
    by simpa only [Function.comp_def,neg_one_mul] using
      (tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (by norm_num : (-1:ℝ) < 0)) : Tendsto (fun n : ℕ => exp (-1*(n:ℝ))) atTop (𝓝 0))
  have hl := (he.const_mul 2).const_mul (2+offset T)
  simp only [mul_zero] at hl
  refine ⟨c,hc,?_⟩
  filter_upwards [hf,hl.eventually (gt_mem_nhds hp)] with n hn hδ
  intro M _ _ S w u m hw hw' hr hu
  have hq := hu.trans_lt (show exp (-(n:ℝ)) < 2*exp (-(n:ℝ)) by
    linarith only [exp_pos (-(n:ℝ))])
  apply (H.projected hT hw hw' hr hδ _ hq).mono (real_interval n)
  change B * (16*D^2*A)^m * exp (-(n:ℝ)) < _ at hn
  unfold B at hn
  convert hn using 1
  ring

end Flows.Billiards3D.Section.Orbit
