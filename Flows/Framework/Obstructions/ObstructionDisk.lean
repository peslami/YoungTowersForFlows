module

public import Flows.Framework.Obstructions.ObstructionMultipliers
public import Flows.Framework.Obstructions.ObstructionCircle

/-! # A common disk for the translated transfer families -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {a : ℝ} {b : Option ℕ → ℝ} {d : ι → ℝ}

/-- Small perturbations near returning frequencies.
The log distortion bound reduces all terminal futures to one.
Divergence of the frequencies is unnecessary for this estimate. -/
theorem close_eventually (x₀ : X) (hd : ∀ i, 0 ≤ d i) (ha : 0 < a)
    (hs : Summable fun i => T.q i x₀ * Real.exp (a*d i))
    {c : ℕ → ℝ} (hc : ∀ i, Tendsto
      (fun n => Complex.exp (-(c n : ℂ) * Complex.I * d i)) atTop (𝓝 1)) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 0,
      Close T (fun i => Complex.exp (-(↑(c p.1)*Complex.I+p.2)*d i)) := by
  have hp (i : ι) := (T.strips.positive i x₀).le
  have ht := (tendsto_multipliers hd hp ha hs hc).const_mul (Real.exp T.C)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by positivity : 0 < Real.exp (-T.C)/8)),
    tendsto_snd.eventually (Metric.ball_mem_nhds (0 : ℂ) ha)] with p he hz
  rw [dist_zero_right] at hz
  have hm := (summable_multipliers hd hp hs (c p.1) hz.le).mul_left (Real.exp T.C)
  intro x
  let e := fun i => ‖Complex.exp (-(↑(c p.1)*Complex.I+p.2)*d i)-1‖
  have hl (i : ι) : e i*T.q i x ≤ Real.exp T.C * (e i*T.q i x₀) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (upper T i x x₀) (norm_nonneg _)
  have hu := Summable.of_nonneg_of_le (fun i =>
    mul_nonneg (norm_nonneg _) (T.strips.positive i x).le) hl hm
  exact ⟨_,(hu.tsum_le_tsum hl hm).trans (by rw [tsum_mul_left]; exact he.le),hu.hasSum⟩

/-- Common disk.
Discard finitely many frequencies. Keep the original
parameter as the limiting member of the family. -/
theorem disk_with {J : Type*} [Countable J] (e : J → ℝ) (x₀ : X) (hd : ∀ i, 0 ≤ d i) (ha : 0 < a)
    (hs : Summable fun i => T.q i x₀ * Real.exp (a*d i)) :
    ∃ (b : Option ℕ → ℝ) (r : ℝ), Returns d b ∧ Returns e b ∧ 0 < r ∧ r ≤ a ∧
      ∀ n z, z ∈ Metric.ball (0 : ℂ) r → Close T (wave d b n z) := by
  let _ := T.countable
  obtain ⟨c,hc,hcst⟩ := return_frequencies (Sum.elim d e)
  have he (i : ι) := hcst (.inl i)
  obtain ⟨p,hp,q,hq,H⟩ := eventually_prod_iff.mp (close_eventually T x₀ hd ha hs (c := c) he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hq
  have hz (i : ι) : Tendsto
      (fun _ : ℕ => Complex.exp (-(↑(0 : ℝ) : ℂ) * Complex.I * d i)) atTop (𝓝 1) := by
    simp
  obtain ⟨p',hp',q',hq',H'⟩ := eventually_prod_iff.mp
    (close_eventually T x₀ hd ha hs (c := fun _ => 0) hz)
  obtain ⟨m,hm⟩ := hp'.exists
  obtain ⟨s,hss,hs'⟩ := Metric.eventually_nhds_iff.mp hq'
  let b := fun n : Option ℕ => n.elim 0 (fun j => c (j+N))
  have ht := tendsto_add_atTop_nat N
  refine ⟨b,min a (min r s),⟨rfl,hc.comp ht,fun i => (he i).comp ht⟩,
    ⟨rfl,hc.comp ht,fun i => (hcst (.inr i)).comp ht⟩,by positivity,min_le_left _ _,?_⟩
  intro n z h
  have hl := lt_min_iff.mp (lt_min_iff.mp (Metric.mem_ball.mp h)).2
  cases n with
  | none => exact H' hm (hs' hl.2)
  | some j => exact H (hN (j+N) (Nat.le_add_left _ _)) (hr' hl.1)

/-- A single alphabet.
The same construction suffices when no other phases are needed. -/
theorem disk (x₀ : X) (hd : ∀ i, 0 ≤ d i) (ha : 0 < a)
    (hs : Summable fun i => T.q i x₀ * Real.exp (a*d i)) :
    ∃ (b : Option ℕ → ℝ) (r : ℝ), Returns d b ∧ 0 < r ∧ r ≤ a ∧
      ∀ n z, z ∈ Metric.ball (0 : ℂ) r → Close T (wave d b n z) := by
  let _ := T.countable
  obtain ⟨b,r,h,_,hp⟩ := disk_with T d x₀ hd ha hs
  exact ⟨b,r,h,hp⟩

end
end Flows.Framework.YoungStructure.Obstruction
