module

public import Flows.Anosov.Scales.ScalesLocalTest
public import Flows.Anosov.RelativeMotion.RelativeWitness
public import Flows.Anosov.RelativeMotion.RelativeAtReference

/-! # Changing the stable reference label -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {R : TestArc P} {x y : ℝ}

/-- Tracking at a label.
Require the fixed stable interval to be tracked for all finite times. -/
def TrackedAt (R : TestArc P) (x : ℝ) :=
  ∀ n : ℕ, ∃ (T : Slice R.U n P.r) (S : Itinerary A n),
    T.Tracks P.s S ∧ x ∈ T.I ∧ Icc R.a R.b ⊆ T.J

/-- Tracking on short intervals.
Apply the uniform tracking bound. -/
theorem tracked_at (hx : x ∈ R.I) (hr : Icc R.a R.b ⊆ ball R.y P.δ) : TrackedAt R x :=
  (P.limits R.U R.chart R.I R.inner _ R.full ordConnected_Icc R.y
    (Ioo_subset_Icc_self (R.inside R.label))).2 hr x hx

/-- Changing the normalization.
Read the new profile using a constant factor. -/
theorem TrackedAt.normalize (ht : TrackedAt R x) (hx : x ∈ R.I)
    {W : ℝ → ℝ → ℝ} {I J : Set ℝ} (hI : x ∈ I)
    (hJ : J ⊆ Icc R.a R.b) (hy : y ∈ J)
    (hw : Limit P.s R.U I J y P.r P.D P.B P.q W) :
    ∀ z ∈ J, R.W x z = W x z * R.W x y := by
  choose T S hs hi hj using ht
  have hh := R.profile.converges P.positive P.decay hx
    (n := id) (fun _ => le_rfl) T S hs hi hj
  have hk := hw.converges P.positive P.decay hI
    (n := id) (fun _ => le_rfl) T S hs hi (fun n => hJ.trans (hj n))
  intro z hz
  apply tendsto_nhds_unique (hh.tendsto_at (hJ hz))
  apply ((hk.tendsto_at hz).mul (hh.tendsto_at (hJ hy))).congr'
  filter_upwards with n
  have hv := ((P.regular (hs n)).2.derivative le_rfl (hj n (hJ hy))).2.1
  dsimp only [rho]
  rw [div_mul_div_cancel₀ hv]

/-- Change of relative length.
Integrate the constant multiple. -/
theorem change_length {w v : ℝ → ℝ} {J : Set ℝ} {C : ℝ} (hJ : OrdConnected J)
    (h : ∀ z ∈ J, w z = v z * C) (hx : x ∈ J) (hy : y ∈ J) :
    ell w x y = ell v x y * C := by
  unfold ell
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_congr (fun z hz => h z (hJ.uIcc_subset hx hy hz))

/-- Preservation of detection.
Use the same two test intervals after normalization. -/
theorem Detects.change {w v : ℝ → ℝ} {J I : Set ℝ} {C : ℝ} {L : ℝ → ℝ → ℝ}
    (hd : Detects w L I) (hi : I ⊆ J) (hJ : OrdConnected J)
    (h : ∀ z ∈ J, w z = v z * C) : Detects v L I := by
  obtain ⟨a,ha,b,hb,hab,c,hc,d,hd,hcd,hn⟩ := hd
  refine ⟨a,ha,b,hb,hab,c,hc,d,hd,hcd,?_⟩
  intro hz
  apply hn
  unfold test at *
  rw [change_length hJ h (hi ha) (hi hb),change_length hJ h (hi hc) (hi hd),
    ← div_div,← div_div,← sub_div,hz,zero_div]

/-- Shorter projection.
Pass the derivative estimate to the restricted interval. -/
theorem project_shorter {w v : ℝ → ℝ} {a b c d C D η : ℝ}
    {F : ℝ → ℝ → ℝ → ℝ} {L : ℝ → ℝ → ℝ}
    (h : PowerLimit (Icc a b) η (fun u z t => project w a b (F u) z t / u) L)
    (hi : Icc c d ⊆ Icc a b) (hv : Weight (Icc c d) D v)
    (hw : ∀ z ∈ Icc c d, w z = v z * C) (hc : c < d) (he : 0 < η) (he' : η ≤ 1) :
    PowerLimit (Icc c d) η (fun u z t => project v c d (F u) z t / u) (project v c d L) := by
  apply PowerLimit.projected (c := fun u => C / ell w a b * F u a b) _ hv hc he he'
  intro ε hε
  filter_upwards [h ε hε] with u hu z hz t ht
  have hg := hu z (hi hz) t (hi ht)
  unfold Relative.project at hg
  dsimp only at hg
  rw [change_length ordConnected_Icc hw hz ht,mul_div_assoc,mul_assoc] at hg
  exact hg

end Flows.Anosov.Scales
