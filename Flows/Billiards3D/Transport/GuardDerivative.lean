import Flows.Billiards3D.Transport.GuardLocal

/-! # Variation along shifted rays -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

variable {R d e θ C : ℝ} {q p : ℝ → E3} {v : ℝ → ℝ} {dq dp : E3} {dv u M L : ℝ}

/-- Derivative bound for compact bumps. -/
theorem bump_bound {a : ℝ} (f : ContDiffBump a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |deriv f u| ≤ C := by
  obtain ⟨C,h⟩ := f.hasCompactSupport.deriv.exists_bound_of_continuous
    ((f.contDiff (n := 1)).continuous_deriv le_rfl)
  exact ⟨C,(norm_nonneg _).trans (h 0),fun x => by rw [← Real.norm_eq_abs]; exact h x⟩

/-- One derivative bound over the table. -/
theorem bump_uniform (T : Table) (P : Params) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ u, |deriv radial u| ≤ C) ∧
      ∀ i u, |deriv (window P (T.radius i) (T.radius_pos _)) u| ≤ C := by
  choose f _ hf using fun i => bump_bound (window P (T.radius i) (T.radius_pos _))
  obtain ⟨M,hm⟩ := (Set.finite_range f).bddAbove
  obtain ⟨A,ha,hb⟩ := bump_bound radial
  exact ⟨max A M,ha.trans (le_max_left _ _),fun u => (hb u).trans (le_max_left _ _),
    fun i u => (hf i u).trans ((hm (Set.mem_range_self i)).trans (le_max_right _ _))⟩

/-- Chain rule for a bump. -/
theorem bump_deriv {a : ℝ} (f : ContDiffBump a) (hm : ∀ v, |deriv f v| ≤ M)
    (hv : HasDerivAt v dv u) :
    ∃ b, HasDerivAt (fun t => f (v t)) b u ∧ |b| ≤ M*|dv| := by
  refine ⟨_,(((f.contDiff (n := 1)).differentiable one_ne_zero (v u)).hasDerivAt.comp u hv),?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm _) (abs_nonneg _)

/-- Derivative of a bounded product. -/
theorem product_deriv {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ)
    (h : ∀ i ∈ S, ∃ b, HasDerivAt (f i) b u ∧ |b| ≤ C)
    (hr : ∀ i ∈ S, f i u ∈ Icc (0:ℝ) 1) :
    ∃ b, HasDerivAt (fun x => ∏ i ∈ S, f i x) b u ∧ |b| ≤ S.card*C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simpa using (hasDerivAt_const u (1:ℝ)),by simp⟩
  | @insert i S hi ih =>
    obtain ⟨b,hb,hb'⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => hr j (Finset.mem_insert_of_mem hj))
    obtain ⟨a,ha,ha'⟩ := h i (Finset.mem_insert_self _ _)
    have hh := hr i (Finset.mem_insert_self _ _)
    have hf (j) (hj : j ∈ S) := hr j (Finset.mem_insert_of_mem hj)
    have hp : |∏ i ∈ S, f i u| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j hj => (hf j hj).1)]
      exact (Finset.prod_le_prod₀ (fun j hj => (hf j hj).1)
        (fun j hj => (hf j hj).2)).trans (by simp)
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    refine ⟨_,ha.mul hb,?_⟩
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hh.1]
    exact (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hp).trans ha')
      ((mul_le_of_le_one_left (abs_nonneg _) hh.2).trans hb')).trans (le_of_eq (by ring))

/-- Derivative of one retained factor. -/
theorem single_factor {b : BallId T} {f : ℝ → Phase} {a c : ℝ}
    (hm : 0 ≤ M) (h1 : ∀ v, |deriv radial v| ≤ M)
    (h2 : ∀ v, |deriv (window P (T.radius b.1) (T.radius_pos _)) v| ≤ M)
    (hσ : 0 < σ) (h3 : HasDerivAt (fun t => tanH (T.ctr b.1 b.2) (T.radius b.1) (f t)) a u)
    (h4 : HasDerivAt (fun t => -tanS (T.ctr b.1 b.2) (f t)) c u)
    (ha : |a| ≤ C) (hc : |c| ≤ L/σ) :
    ∃ v, HasDerivAt (factor T P σ b ∘ f) v u ∧ |v| ≤ M*(C+L)/σ := by
  obtain ⟨i,hi,hi'⟩ := bump_deriv radial h1 (h3.div_const σ)
  obtain ⟨j,hj,hj'⟩ := bump_deriv _ h2 h4
  refine ⟨_,(hi.mul hj).const_sub 1,?_⟩
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg radial.nonneg,abs_of_nonneg (ContDiffBump.nonneg _)]
  rw [abs_div,abs_of_pos hσ] at hi'
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (ContDiffBump.le_one _)).trans hi')
    ((mul_le_of_le_one_left (abs_nonneg _) radial.le_one).trans hj')).trans ?_
  rw [mul_add,add_div,mul_div_assoc,mul_div_assoc]
  gcongr

/-- Shifted derivative at fixed impact parameter. -/
theorem cut_deriv (T : Table) (P : Params) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S : Finset (BallId T)) {σ R L u dv : ℝ} {q p : ℝ → E3}
      {v : ℝ → ℝ} {dq dp : E3}, 0 < σ → σ ≤ 1 → 0 ≤ R →
      (∀ t, ‖p t‖ = 1) → HasDerivAt q dq u → HasDerivAt p dp u → HasDerivAt v dv u →
      ‖dq‖ ≤ L → ‖dp‖ ≤ L → |dv| ≤ L/σ → (∀ b ∈ S, ‖q u-T.ctr b.1 b.2‖ ≤ R) →
      let f := fun t => cut P σ S (flow0 (v t) (q t,p t))
      DifferentiableAt ℝ f u ∧
        |deriv f u| ≤ S.card*M*(2*(R*L+R*(R*L+L))+(R*L+2*L))/σ := by
  obtain ⟨M,hm,h1,h2⟩ := bump_uniform T P
  refine ⟨M,hm,?_⟩
  intro S σ R L u dv q p v dq dp hσ hσ' hR hp hq hd hv hq' hd' hv' hr f
  let X := fun t => flow0 (v t) (q t,p t)
  let D := 2*(R*L+R*(R*L+L))
  let A := R*L+2*L
  have hL := (norm_nonneg _).trans hq'
  have h (b : BallId T) (hb : b ∈ S) :
      ∃ w, HasDerivAt (factor T P σ b ∘ X) w u ∧ |w| ≤ M*(D+A)/σ := by
    let o := T.ctr b.1 b.2
    have ha := hasDerivAt_tanH (c := o) (r := T.radius b.1) hp hq hd
    have hc := ((((hq.sub_const o).inner ℝ hd).add hv).neg)
    have eq1 : (fun t => tanH o (T.radius b.1) (X t)) =
        (fun t => tanH o (T.radius b.1) (q t,p t)) := funext fun t =>
      tanH_flow0 (y := (q t,p t)) (hp t) _
    have eq2 : (fun t => -tanS o (X t)) =
        (fun t => -(⟪q t-o,p t⟫+v t)) :=
      funext fun t => congrArg Neg.neg (tanS_flow0 (y := (q t,p t)) (hp t) _)
    have h3 := (abs_real_inner_le_norm (q u-o) dp).trans
      (mul_le_mul (hr b hb) hd' (norm_nonneg _) hR)
    have h4 := abs_real_inner_le_norm dq (p u)
    rw [hp,mul_one] at h4
    have h5 := (abs_add_le _ _).trans (add_le_add h3 (h4.trans hq'))
    have h6 := abs_real_inner_le_norm (q u-o) (p u)
    rw [hp,mul_one] at h6
    refine single_factor hm h1 (h2 _) hσ (eq1.symm ▸ ha) (hc.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq eq2)) ?_ ?_
    · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hr b hb) hq' (norm_nonneg _) hR)) ?_)
      rw [abs_mul]
      exact mul_le_mul (h6.trans (hr b hb)) h5 (abs_nonneg _) hR
    · rw [abs_neg]
      refine ((abs_add_le _ _).trans (add_le_add h5 hv')).trans ?_
      unfold A
      rw [add_div',div_le_div_iff_of_pos_right hσ]
      nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ R*L+L) hσ']
      exact hσ.ne'
  obtain ⟨b,hb,hc⟩ := product_deriv S (fun i => factor T P σ i ∘ X) h
    (fun i _ => factor_range _ _ _ i (X u))
  have he : HasDerivAt f b u := hb
  rw [he.deriv]
  exact ⟨he.differentiableAt,hc.trans (le_of_eq (by unfold D A; ring))⟩

/-- Derivative of the preceding flight time. -/
theorem return_shift {o : E3} {r s : ℝ} (j : Hit o r (q u,-p u))
    (hr : 0 < r) (hσ : 0 < σ) (hi : σ ≤ -⟪-p u,j.normal⟫) (ht : j.τ ≤ R)
    (hq : HasDerivAt q dq u) (hp : HasDerivAt p dp u) (h1 : ‖dq‖ ≤ L) (h2 : ‖dp‖ ≤ L) :
    ∃ b, HasDerivAt (fun t => s-colTime o r (q t,-p t)) b u ∧ |b| ≤ (1+R)*L/σ := by
  have h0 : ⟪-p u,j.normal⟫ < 0 := by linarith
  obtain ⟨hd,he⟩ := j.fderiv_colTime hr h0
  have h3 := (hd.hasFDerivAt.comp_hasDerivAt u (hq.prodMk hp.neg)).const_sub s
  refine ⟨_,h3,?_⟩
  rw [abs_neg,he,abs_div,abs_neg,abs_of_neg h0]
  refine div_le_div₀ ?_ ?_ hσ hi
  · have := (norm_nonneg _).trans h1
    have := j.τ_nonneg.trans ht
    positivity
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [j.norm_normal hr,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg j.τ_nonneg,add_mul,one_mul]
  exact add_le_add h1 (mul_le_mul ht (by simpa using h2 : ‖-dp‖ ≤ L)
    (norm_nonneg _) (j.τ_nonneg.trans ht))

end Flows.Billiards3D.Front.Guard
