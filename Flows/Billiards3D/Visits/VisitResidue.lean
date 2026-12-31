import Flows.Billiards3D.Visits.VisitMoment

/-! # Lemma 20.6(ii). Combining complete blocks of the same length -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits

variable {X : Type} [MeasurableSpace X] {U : Set (Measure X)}
variable {F : X → X} {g h : X → ℝ} {a b : ℝ} {m : ℕ}
open Real
variable {ψ : X → ℝ} {μ : Measure X} {d n p : ℕ} {t : ℝ}

/-- The sum along an arithmetic progression starting at zero. -/
def sample (F : X → X) (ψ : X → ℝ) (d p : ℕ) (x : X) :=
  ∑ j ∈ Finset.range p, ψ (F^[d*j] x)

/-- Sample meas. -/
theorem sample_meas (hF : Measurable F) (hψ : Measurable ψ) (d p : ℕ) :
    Measurable (sample F ψ d p) := by
  unfold sample
  exact Finset.measurable_fun_sum _ fun j _ => hψ.comp (hF.iterate _)

omit [MeasurableSpace X] in
/-- Sample shift. -/
theorem sample_shift (F : X → X) (ψ : X → ℝ) (m p : ℕ) (x : X) :
    series F ψ m p x = sample F ψ (m+m) p (F^[m] x) := by
  simp only [series,sample,Function.iterate_add_apply]

/-- Inv iterate. -/
theorem inv_iterate (hF : Measurable F)
    (hi : ∀ A, MeasurableSet A → μ (F ⁻¹' A) = μ A)
    {A : Set X} (ha : MeasurableSet A) (n : ℕ) : μ (F^[n] ⁻¹' A) = μ A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ,preimage_comp,hi _ (ha.preimage (hF.iterate n)),ih]

/-- Invariance permits every starting offset in the estimate. -/
theorem residue (hF : Measurable F) (hψ : Measurable ψ)
    (hi : ∀ A, MeasurableSet A → μ (F ⁻¹' A) = μ A)
    (hs : μ {x | series F ψ m p x < t*p} ≤ ENNReal.ofReal (exp (-(t*p)))) (r : ℕ) :
    μ {x | sample F ψ (m+m) p (F^[r] x) < t*p} ≤ ENNReal.ofReal (exp (-(t*p))) := by
  have he : MeasurableSet {x | sample F ψ (m+m) p x < t*p} :=
    measurableSet_lt (sample_meas hF hψ _ _) measurable_const
  have eq (j : ℕ) :
      μ {x | sample F ψ (m+m) p (F^[j] x) < t*p} = μ {x | sample F ψ (m+m) p x < t*p} :=
    inv_iterate hF hi he j
  rw [eq r,← eq m]
  simpa only [sample_shift] using hs

omit [MeasurableSpace X] in
/-- The sums over starting offsets partition the complete blocks. -/
theorem partition (F : X → X) (ψ : X → ℝ) (d p : ℕ) (x : X) :
    ∑ r ∈ Finset.range d, sample F ψ d p (F^[r] x) =
      ∑ j ∈ Finset.range (d*p), ψ (F^[j] x) := by
  unfold sample
  rw [Finset.sum_comm]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,ih,Nat.mul_succ,Finset.sum_range_add]
    simp only [Function.iterate_add_apply]

omit [MeasurableSpace X] in
/-- One short. -/
theorem one_short (ht : 0 < t) (hψ : ∀ x, 0 ≤ ψ x) (hd : 0 < d) (hn : d ≤ n)
    {x : X} (h : (∑ j ∈ Finset.range n, ψ (F^[j] x)) < t/2*n) :
    ∃ r ∈ Finset.range d, sample F ψ d (n/d) (F^[r] x) < t*(n/d : ℕ) := by
  by_contra! h'
  have hle := Finset.sum_le_sum h'
  rw [partition,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hle
  have hl := hle.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.mul_div_le n d)) fun j _ _ => hψ (F^[j] x))
  have hp := (Nat.le_div_iff_mul_le hd).mpr (show 1*d ≤ n by simpa)
  have hq : n ≤ 2*(d*(n/d)) := by
    have hh := Nat.mod_lt n hd
    have hh' := Nat.mod_add_div n d
    have hh'' : d ≤ d*(n/d) := Nat.le_mul_of_pos_right d hp
    omega
  have hq' : (n:ℝ) ≤ 2*((d:ℝ)*(n/d : ℕ)) := by exact_mod_cast hq
  linarith [mul_le_mul_of_nonneg_left hq' ht.le]

/-- The loss from the last incomplete block is absorbed in
the prefactor, also when the number of complete blocks is zero. -/
theorem combine (ht : 0 < t) (hψ : ∀ x, 0 ≤ ψ x) (hd : 0 < d)
    (hu : μ univ = 1) (hs : ∀ r ∈ Finset.range d,
      μ {x | sample F ψ d (n/d) (F^[r] x) < t*(n/d : ℕ)} ≤
        ENNReal.ofReal (exp (-(t*(n/d : ℕ))))) :
    μ {x | (∑ j ∈ Finset.range n, ψ (F^[j] x)) < t/2*n} ≤
      ENNReal.ofReal ((d * exp t) * exp (-(t/d)*n)) := by
  let p := n/d
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
  have hscale : (n:ℝ) ≤ (d:ℝ)*(1+(p:ℝ)) := by
    have hx : n ≤ d*(1+p) := by
      rw [Nat.mul_add,Nat.mul_one]
      unfold p
      have h₁ := Nat.mod_lt n hd
      have h₂ := Nat.mod_add_div n d
      omega
    exact_mod_cast hx
  have he : exp (-(t*p)) ≤ exp t * exp (-(t/d)*n) := by
    rw [← exp_add,exp_le_exp]
    have h' := mul_le_mul_of_nonneg_left hscale (show 0 ≤ t/d by positivity)
    rw [← mul_assoc,div_mul_cancel₀ _ (by linarith : (d:ℝ) ≠ 0)] at h'
    linarith
  rw [mul_assoc]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (d:ℝ))))
  by_cases hn : d ≤ n
  · let E (r : ℕ) := {x | sample F ψ d p (F^[r] x) < t*p}
    have hsub : {x | (∑ j ∈ Finset.range n, ψ (F^[j] x)) < t/2*n} ⊆
        ⋃ r ∈ Finset.range d, E r := by
      intro x hx
      obtain ⟨r,hr,he⟩ := one_short ht hψ hd hn hx
      exact mem_iUnion₂.mpr ⟨r,hr,he⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ _ hs).trans ?_
    rw [Finset.card_range,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine (measure_mono (subset_univ _)).trans ?_
  rw [hu,show p = 0 from Nat.div_eq_of_lt (lt_of_not_ge hn)]
  simpa using (ENNReal.ofReal_le_ofReal hd')

/-- Progression moments imply the exponential estimate for
all consecutive times with half the original threshold. -/
theorem visits [IsFiniteMeasure μ] (hu : μ univ = 1) (hF : Measurable F)
    (hi : ∀ A, MeasurableSet A → μ (F ⁻¹' A) = μ A)
    (hψ : Measurable ψ) (hp : ∀ x, 0 ≤ ψ x) (hm : 0 < m) (ht : 0 < t)
    (he : ∀ p : ℕ, (∫ x, exp (-series F ψ m p x) ∂μ) ≤ exp (-2*t*p)) (n : ℕ) :
    μ {x | (∑ j ∈ Finset.range n, ψ (F^[j] x)) < t/2*n} ≤
      ENNReal.ofReal (((m+m:ℕ) * exp t) * exp (-(t/(m+m:ℕ))*n)) := by
  apply combine ht hp (show 0 < m+m by omega) hu
  intro r _
  apply residue hF hψ hi _ r
  apply lower_tail
  · exact Finset.measurable_fun_sum _ fun j _ => hψ.comp (hF.iterate _)
  · exact fun x => Finset.sum_nonneg fun _ _ => hp _
  rw [← mul_assoc]
  exact he _

end Flows.Billiards3D.Visits
