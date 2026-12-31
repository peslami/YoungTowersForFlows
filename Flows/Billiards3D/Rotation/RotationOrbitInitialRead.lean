import Flows.Billiards3D.Rotation.RotationOrbitInitial

/-! # Reading endpoint differences on the initial labels -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "Label" => E2 × ℝ
local notation "Y" => (E2 × ℝ) × ℝ
local notation "I" => Icc (0:ℝ) 1
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {δ d L C e : ℝ} {m ψ : E2 → ℝ} {κ : ℝ → ℝ} {H : J → ℝ}

/-- Testing a signed density by a compactly supported function. -/
theorem compact_test {μ : Measure Y} {w : Y → ℝ} {j : Y → J}
    (hi : Integrable w μ) (hj : Measurable j) (hh : ContDiff ℝ 1 H) (hc : HasCompactSupport H) :
    Integrable (fun x => w x * H (j x)) μ := by
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hh.continuous
  exact hi.mul_bdd (hh.continuous.measurable.comp hj).aestronglyMeasurable
    (.of_forall fun x => hb (j x))

/-- The two endpoint contributions.
The test need only agree with the physical lifted test on the disk. -/
theorem initial_endpoints {G : Label → ℝ → ℝ}
    (h : Kernels z δ e C m ψ κ) (hh : ContDiff ℝ 1 H) (hc : HasCompactSupport H)
    (hm : Measurable (Function.uncurry G)) (hb : ∀ p s, G p s ∈ Set.range H)
    (hp : ∀ u ∈ ball z δ, ∀ l ∈ I, ∀ s, G (u,l) s = H (start F τ g z a u l s)) :
    sliceRead m κ G 1 - sliceRead m κ G 0 =
      ∫ u in tsupport m, m u * ∫ s, κ s *
        (H (start F τ g z a u 1 s) - H (start F τ g z a u 0 s)) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hh.continuous
  have hg (u l s) : ‖G (u,l) s‖ ≤ B := by
    obtain ⟨x,hx⟩ := hb (u,l) s
    exact hx ▸ hB x
  have hi : Integrable m := .of_integral_ne_zero (by rw [h.plane.total]; norm_num)
  have hj : Integrable κ := .of_integral_ne_zero (by rw [h.clock.total]; norm_num)
  have hs (u l) : Integrable (fun s => κ s * G (u,l) s) :=
    hj.mul_bdd (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hg u l))
  have hu (l) : Integrable (fun u => m u * ∫ s, κ s * G (u,l) s) := by
    have ha : Integrable (fun x : E2 × ℝ => m x.1*κ x.2*G (x.1,l) x.2) :=
      (hi.mul_prod hj).mul_bdd
        (hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aestronglyMeasurable
        (.of_forall fun x => hg x.1 l x.2)
    simp_rw [← integral_const_mul,← mul_assoc]
    exact ha.integral_prod_left
  rw [sliceRead,sliceRead,← integral_sub (hu 1) (hu 0),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      rw [image_eq_zero_of_notMem_tsupport hu,zero_mul])]
  refine integral_congr_ae (.of_forall fun u => ?_)
  by_cases hu : m u = 0
  · simp [hu]
  dsimp only
  rw [← mul_sub,← integral_sub (hs u 1) (hs u 0)]
  simp_rw [hp u (h.disk u hu) 1 ⟨zero_le_one,le_rfl⟩,hp u (h.disk u hu) 0 ⟨le_rfl,zero_le_one⟩,mul_sub]

end Flows.Billiards3D.Front.Rotation.Transport
