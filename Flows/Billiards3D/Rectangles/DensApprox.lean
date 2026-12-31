import Flows.Billiards3D.Rectangles.DensFamily

/-! # DensApprox -/

open MeasureTheory Set Filter Classical
noncomputable section
namespace Flows.Billiards3D.Section.Density.Prefix.Family
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {n m l : ℕ} {x u : X} (F : P.Family μ ν H r)

/-- At each depth read the density at the chosen
future and the original past. On exceptional pasts use one. -/
def point (x : X) (n : ℕ) := P.chosen μ F.a F.x₀ x (n+1)
/-- Approx. -/
def approx (n : ℕ) (p : X × Y) :=
  if p.2 ∈ F.pasts then H (F.point p.1 n,p.2) else 1

/-- Point measurable. -/
theorem point_measurable [Countable K] (n : ℕ) : Measurable (fun x => F.point x n) := by
  intro E _
  let A := (fun x => F.point x n) ⁻¹' E
  have he : A = ⋃ k ∈ P.key n '' A, {x | P.key n x = k} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion₂.mpr ⟨_,⟨x,hx,rfl⟩,rfl⟩
    intro hx
    obtain ⟨k,⟨u,hu,rfl⟩,hk⟩ := mem_iUnion₂.mp hx
    change P.chosen μ F.a F.x₀ x (n+1) ∈ E
    rw [P.chosen_eq μ F.a F.x₀ (show P.key n x = P.key n u from hk)]
    exact hu
  change MeasurableSet A
  rw [he]
  exact MeasurableSet.biUnion (to_countable _) fun k _ => P.cell n k

/-- Approx measurable. -/
theorem approx_measurable [Countable K] (hH : Measurable H) (n : ℕ) :
    Measurable (F.approx n) :=
  Measurable.ite (measurable_snd F.borel)
    (hH.comp (((F.point_measurable n).comp measurable_fst).prodMk measurable_snd))
    measurable_const

/-- At a shared prefix of zero mass all later points
coincide, including those selected at different depths. -/
theorem agree_null (he : P.key n x = P.key n u) (hn : ¬P.live μ x n)
    (hm : n ≤ m) (hl : n ≤ l) : F.point x m = F.point u l := by
  have hu : ¬ P.live μ u n := by unfold live at hn ⊢; rwa [← he]
  unfold point
  rw [fixed hn hm,fixed hu hl]
  cases n with
  | zero => rfl
  | succ n => exact P.chosen_eq μ F.a F.x₀ (P.shorter (Nat.le_succ _) he)

end Flows.Billiards3D.Section.Density.Prefix.Family
