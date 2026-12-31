import Flows.Billiards3D.Transport.EndLocalLipResult
import Flows.Billiards3D.Transport.WeakZero

/-! # From terminal charts to the original disk labels -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard
variable {D : Disk} {U : Bounds}

/-- Full area at a fixed tilt.
The null sets in terminal coordinates may vary with the chart. -/
theorem Ready.chart_ae (r : D.Ready U) {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1)
    (k : ℕ) (Q : E2 → Prop)
    (h : ∀ (ψ : E2 → E2) (S : Set E2),
      ((k = 0 ∧ ψ = id ∧ S = ball D.z D.δ) ∨
        ∃ m, D.Leaf l k U.K U.M U.C m ψ ∧ S = m.D) →
      ∀ᵐ x ∂volume, x ∈ S → Q (ψ x)) :
    ∀ᵐ u ∂volume.restrict (ball D.z D.δ), Q u := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · exact (ae_restrict_iff' measurableSet_ball).mpr (h id _ (.inl ⟨rfl,rfl,rfl⟩))
  filter_upwards [r.charts l hl k hk (fun _ ψ x => Q (ψ x))
    (fun m ψ g => h ψ m.D (.inr ⟨m,g,rfl⟩))] with u hu
  obtain ⟨_,_,_,_,_,rfl,hq⟩ := hu
  exact hq

/-- Measurable extension of the weight.
Only agreement on the open disk at interior tilts is required. -/
theorem Ready.weight_rep (r : D.Ready U) (hm : ContDiff ℝ 1 D.m) (k : ℕ) :
    ∃ w : E2 × ℝ → ℝ, Measurable w ∧
      ∀ u ∈ ball D.z D.δ, ∀ l ∈ Ioo (0:ℝ) 1, w (u,l) = D.weight k (u,l) := by
  let c := χ D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ
  have hc (i : ℕ) : Measurable (c i) :=
    (globalCut_meas _ _ _).comp (point_meas le_rfl r.regular i)
  refine ⟨fun p => D.δ^2 * D.m p.1 * ∏ i ∈ Finset.range k, c i p,
    (measurable_const.mul (hm.continuous.measurable.comp measurable_fst)).mul
      (Finset.measurable_prod _ fun i _ => hc i),?_⟩
  intro u hu l hl
  unfold weight
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => cut_label (p := (u,l)) hu hl i)

/-- Transfer of the signed bound.
First integrate at a fixed tilt against plane area divided by the squared
radius. The tilt measure is Lebesgue measure on the open unit interval. -/
theorem Ready.transfer (r : D.Ready U) (hm : ContDiff ℝ 1 D.m)
    (hs : tsupport D.m ⊆ ball D.z D.δ) (k : ℕ) (M : ℝ)
    (h : ∀ l ∈ Ioo (0:ℝ) 1, ∀ (ψ : E2 → E2) (S : Set E2),
      ((k = 0 ∧ ψ = id ∧ S = ball D.z D.δ) ∨
        ∃ m, D.Leaf l k U.K U.M U.C m ψ ∧ S = m.D) →
      ∀ᵐ x ∂volume, x ∈ S → (ψ x,l) ∈ D.live (k+1) →
        |D.Z k (ψ x,l) - divergence (fun u => D.Y k (u,l)) (ψ x)| ≤ M) :
    ∀ᵐ p ∂interiorLabels D.z D.δ, D.weight (k+1) p ≠ 0 →
      |D.Z k p - planeDiv (D.Y k) p| ≤ M := by
  let _ := plane_finite D.z r.radius.1
  obtain ⟨_,hy,hz,hb⟩ := r.measurable hm hs k
  obtain ⟨w,hw,he⟩ := r.weight_rep hm (k+1)
  have hq : MeasurableSet {p | w p ≠ 0 → |D.Z k p - planeDiv (D.Y k) p| ≤ M} := by
    simp_rw [imp_iff_not_or,not_not]
    exact (measurableSet_eq_fun hw measurable_const).union
      (measurableSet_le (hz.sub (measurable_planeDiv hy)).abs measurable_const)
  have ha : ∀ᵐ p ∂interiorLabels D.z D.δ, w p ≠ 0 →
      |D.Z k p - planeDiv (D.Y k) p| ≤ M := by
    refine (Measure.ae_prod_iff_ae_ae hq).mpr ((Measure.ae_ae_comm
      (p := fun u l => w (u,l) ≠ 0 → |D.Z k (u,l) - planeDiv (D.Y k) (u,l)| ≤ M) hq).mpr ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    refine Measure.ae_smul_measure ?_ _
    have hf := r.chart_ae hl k (fun x => (x,l) ∈ D.live (k+1) →
      |D.Z k (x,l) - divergence (fun u => D.Y k (u,l)) x| ≤ M) (h l hl)
    filter_upwards [ae_restrict_mem measurableSet_ball,hf,
      ae_restrict_of_ae (planeDiv_ae isOpen_univ (hb l hl).locallyLipschitzOn)] with x hx hf hd
    rw [he x hx l hl,hd (mem_univ _)]
    exact fun hn => hf (by_contra fun hc => hn (weight_zero r hs hl hc))
  have hu : ∀ᵐ u ∂planeLabels D.z D.δ, u ∈ ball D.z D.δ :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _
  filter_upwards [ha,Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with p hp hu hl
  rwa [he _ hu _ hl] at hp

end Flows.Billiards3D.Front.Rotation.Transport.Disk
