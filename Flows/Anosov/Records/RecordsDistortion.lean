module

public import Flows.Anosov.Records.RecordsEnds
public import Flows.Anosov.Passages.PassageObservation
public import Flows.Anosov.Visits.VisitsDivergence

/-! # Logarithmic Jacobian distortion -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Records
open Passage Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {V : Volume M} {l η H : ℝ}

/-- Logarithmic Jacobian.
Read the spatial Jacobian at integer times along the arc. -/
def logJac (v : Reference A V) (γ : ℝ → M) (i : ℕ) (x : ℝ) := log (v.jac i (γ x))

/-- Distortion on the closed cell.
Integrate the Hölder estimate along points approaching the terminal arc. -/
theorem distortion (v : Reference A V)
    (hv : ∀ p, DifferentiableAt ℝ (fun t => log (v.jac t p)) 0)
    (he : 0 < η) (hf : Framework.HolderControl (divergence v) η H) (hl : 0 < l) :
    ∃ D : ℝ, 0 ≤ D ∧
      ∀ (I : ArcCell) (γ : ℝ → M), A.UnstableSegment γ I.left I.right →
      ∀ (K : ℕ) (P : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l)
        (n : ℕ), ∀ Q ∈ (P.atBlock n).cells, ∀ i ≤ K*n,
        ∀ x ∈ Q.closed, ∀ y ∈ Q.closed, |logJac v γ i x - logJac v γ i y| ≤ D := by
  obtain ⟨C,c,hC,hc,hh⟩ := from_terminal A
  have h₀ := hf.nonneg
  refine ⟨H*(C*(2*l))^η*(c*η)⁻¹,by positivity,?_⟩
  intro I γ h K P n Q hq i hi x hx y hy
  have ht : (i:ℝ) ≤ (↑(K*n:ℕ) : ℝ) := by exact_mod_cast hi
  have hd := hh I γ h l K P n Q hq x hx y hy i ht
  rw [logJac,logJac,jac_exponential v hv (hf.continuous he),
    jac_exponential v hv (hf.continuous he),log_exp,log_exp]
  exact Passage.together (A := A) (p := γ x) (q := γ y)
    hf he (Nat.cast_nonneg i) (by positivity) hc (Or.inr rfl) hd

/-- Short increment.
Use the divergence bound between consecutive blocks. -/
theorem short_increment (v : Reference A V)
    (hv : ∀ p, DifferentiableAt ℝ (fun t => log (v.jac t p)) 0)
    (he : 0 < η) (hf : Framework.HolderControl (divergence v) η H) (γ : ℝ → M)
    {δ : ℝ} (hd : 0 ≤ δ) {K i j : ℕ} (hj : j ≤ i) (hi : i < j + K) (x : ℝ) :
    logJac v γ i x + δ*i - (logJac v γ j x + δ*j) ≤ (H+δ)*K := by
  have h₀ := hf.continuous he
  have hn : 0 ≤ (i:ℝ)-j := sub_nonneg.mpr (by exact_mod_cast hj)
  have hk : (i:ℝ)-j ≤ K := by
    rw [sub_le_iff_le_add, add_comm]
    exact_mod_cast hi.le
  have hb := total_bound A (fun x => (Real.norm_eq_abs _).symm.trans_le (hf.bound x)) ((i:ℝ)-j) (A.act j (γ x))
  have ha := total_add A h₀ j ((i:ℝ)-j) (γ x)
  rw [add_sub_cancel] at ha
  rw [abs_of_nonneg hn] at hb
  rw [logJac,logJac,jac_exponential v hv h₀,jac_exponential v hv h₀,log_exp,log_exp,ha]
  linarith only [(le_abs_self _).trans hb,
    mul_le_mul_of_nonneg_left hk (add_nonneg hf.nonneg hd)]

/-- Terminal Jacobian ratio.
Apply the record bound at all intermediate integer times. -/
theorem record_ratio (v : Reference A V)
    (hv : ∀ p, DifferentiableAt ℝ (fun t => log (v.jac t p)) 0)
    (he : 0 < η) (hf : Framework.HolderControl (divergence v) η H) (hl : 0 < l)
    {δ : ℝ} (hd : 0 ≤ δ) {K : ℕ} (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : ArcCell) (γ : ℝ → M), A.UnstableSegment γ I.left I.right →
      ∀ (P : ArcPartitions I (fun n => travelled A γ I.left (K*n)) l)
        (n : ℕ), ∀ Q ∈ (P.atBlock n).cells,
        Record (height K δ (logJac v γ)) n Q.labels → ∀ x ∈ Q.labels, ∀ i ≤ K*n,
          v.jac i (γ x) / v.jac (K*n:ℕ) (γ x) ≤ C * exp (δ * ((K*n:ℕ) - (i:ℝ))) := by
  obtain ⟨D,_,hg⟩ := distortion v hv he hf hl
  refine ⟨exp ((H+δ)*K + 2*D),exp_pos _,?_⟩
  intro I γ h P n Q hq hr x hx i hi
  have hD := hg I γ h K P n Q hq
  have hu := record_end hk hi hx hr
    (D := D) (fun j hj u hu w hw => (le_abs_self _).trans
      (hD j hj u (Ico_subset_Icc_self hu) w (Ico_subset_Icc_self hw)))
    (fun j hj hj' => short_increment v hv he hf γ hd hj hj' x)
  rw [← exp_add,← log_le_iff_le_exp (div_pos (v.jac_pos _ _) (v.jac_pos _ _)),
    log_div (v.jac_pos _ _).ne' (v.jac_pos _ _).ne']
  exact hu

end Flows.Anosov.Records
