module

public import Flows.Framework.Criteria.CylinderExit

/-! # Geometric summation over nested cylinders -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}

namespace Cylinders
variable {r lam : ℝ} {width : List ι → ℝ}

variable {x : X} {p : ℕ → List ι} {κ t : ℝ}

/-- Diameter ratio at an earlier level.
Count backwards from the last cylinder of diameter at least
the threshold. -/
theorem Track.ratio (h : Track T x p) (hs : Sizes width lam) (hr : 0 < r)
    (ht : 0 < t) (hk : 0 < κ) {n : ℕ} (hn : t*r ≤ width (p n)) {i : ℕ} (hi : i ≤ n) :
    (r / width (p i)) ^ κ ≤ (lam ^ κ) ^ (n-i) * t ^ (-κ) := by
  have hu := h.decrease hs i (n-i)
  rw [Nat.add_sub_of_le hi] at hu
  have hb : r / width (p i) ≤ lam ^ (n-i) / t := by
    rw [div_le_div_iff₀ (hs.positive _) ht,mul_comm r]
    exact hn.trans hu
  refine (Real.rpow_le_rpow (div_nonneg hr.le (hs.positive _).le) hb hk.le).trans_eq ?_
  rw [Real.div_rpow (pow_nonneg hs.lower.le _) ht.le,Real.rpow_neg ht.le,
    div_eq_mul_inv,← Real.rpow_natCast_mul hs.lower.le,mul_comm _ κ,Real.rpow_mul_natCast hs.lower.le]

/-- Sum of the charges on a track.
The estimate applies to arbitrary nonnegative charges
supported above the threshold and vanishing off the cylinder. -/
theorem Track.charges (h : Track T x p) (hs : Sizes width lam)
    (hr : 0 < r) (ht : 0 < t) (hk : 0 < κ) (f : List ι → ℝ≥0∞)
    (hf : ∀ w, f w ≠ 0 → x ∈ wordStrip T.F T.A w ∧ t*r ≤ width w ∧
      f w ≤ ENNReal.ofReal ((r / width w) ^ κ)) :
    ∑' w, f w ≤ ENNReal.ofReal ((1-lam^κ)⁻¹ * t^(-κ)) := by
  classical
  by_cases hu : t*r ≤ 1
  · obtain ⟨n,hn⟩ := h.exit hs (mul_pos ht hr) hu
    let S := Finset.range (n+1)
    have hin : InjOn p S := fun i _ j _ he =>
      (h.length i).symm.trans ((congrArg List.length he).trans (h.length j))
    have hz (w) (hw : w ∉ S.image p) : f w = 0 := by
      by_contra ha
      obtain ⟨hx,hb,_⟩ := hf w ha
      exact hw (Finset.mem_image.mpr ⟨w.length,Finset.mem_range.mpr
        (Nat.lt_succ_of_le (h.before hs hn hx hb)),(h.unique w hx).symm⟩)
    rw [tsum_eq_sum hz,Finset.sum_image hin]
    have hl := Real.rpow_nonneg hs.lower.le κ
    have hl' := Real.rpow_lt_one hs.lower.le hs.upper hk
    let g (i : ℕ) := (lam^κ)^i * t^(-κ)
    have hg (i) : 0 ≤ g i := mul_nonneg (pow_nonneg hl _) (Real.rpow_nonneg ht.le _)
    refine le_trans (b := ∑ i ∈ S, ENNReal.ofReal (g (n-i))) (Finset.sum_le_sum ?_) ?_
    · intro i hi
      by_cases he : f (p i) = 0
      · simp [he]
      exact (hf _ he).2.2.trans (ENNReal.ofReal_le_ofReal
        (h.ratio hs hr ht hk hn.2.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hg (n-i))]
    apply ENNReal.ofReal_le_ofReal
    have he : InjOn (fun i => n-i) S := by
      intro i hi j hj hij
      simp only [S,Finset.mem_coe,Finset.mem_range] at hi hj
      dsimp at hij
      omega
    rw [← Finset.sum_image he]
    have hd : HasSum g ((1-lam^κ)⁻¹ * t^(-κ)) :=
      (hasSum_geometric_of_lt_one hl hl').mul_right _
    exact (hd.summable.sum_le_tsum _ (fun i _ => hg i)).trans_eq hd.tsum_eq
  have he (w) : f w = 0 := by
    by_contra hw
    obtain ⟨hx,hb,_⟩ := hf w hw
    have hl := h.antitone hs (Nat.zero_le w.length)
    dsimp only at hl
    rw [List.eq_nil_of_length_eq_zero (h.length 0),hs.unit] at hl
    exact hu (hb.trans ((congrArg width (h.unique w hx)).le.trans hl))
  simp [he]

/-- Integrated cylinder sum.
Integrate the pointwise geometric estimate on an arbitrary
measurable set of futures. -/
theorem charge_sum (T : YoungStructure ψ X Y ι) (hs : Sizes width lam)
    (hr : 0 < r) (ht : 0 < t) (hk : 0 < κ) (a : List ι → ℝ≥0∞)
    (ha : ∀ w, a w ≠ 0 → t*r ≤ width w ∧ a w ≤ ENNReal.ofReal ((r/width w)^κ))
    (A : Set X) :
    ∑' w, a w * T.ν (A ∩ wordStrip T.F T.A w) ≤
      ENNReal.ofReal ((1-lam^κ)⁻¹ * t^(-κ)) * T.ν A := by
  let _ := T.countable
  let f (w : List ι) := (wordStrip T.F T.A w).indicator (fun _ => a w)
  have hm (w) : Measurable (f w) := measurable_const.indicator (T.strips.word_set w)
  have he (w) : a w * T.ν (A ∩ wordStrip T.F T.A w) = ∫⁻ x in A, f w x ∂T.ν := by
    unfold f
    rw [lintegral_indicator (T.strips.word_set _),Measure.restrict_restrict
      (T.strips.word_set _),setLIntegral_const,inter_comm]
  simp_rw [he]
  rw [← lintegral_tsum (fun w => (hm w).aemeasurable),← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (tracks T)] with x hx
  obtain ⟨p,hp⟩ := hx
  refine hp.charges hs hr ht hk (fun w => f w x) ?_
  intro w hw
  have hx : x ∈ wordStrip T.F T.A w := by
    by_contra h
    exact hw (indicator_of_notMem h _)
  unfold f at hw ⊢
  rw [indicator_of_mem hx] at hw ⊢
  exact ⟨hx,ha w hw⟩

end Cylinders
end
end Flows.Framework
