module

public import Flows.Anosov.Scales.ScalesNested

/-! # Persistence of large circuit values -/

@[expose] public section
open Real Set
noncomputable section
namespace Flows.Anosov.Scales

/-- Neighboring interval.
Keep a prescribed length near an endpoint. -/
theorem subinterval {a b x r : ℝ} (hx : x ∈ Icc a b) (hr : 0 ≤ r) (hl : r ≤ b-a) :
    ∃ u, Icc u (u+r) ⊆ Icc a b ∧ x ∈ Icc u (u+r) ∧
      ∀ z ∈ Icc u (u+r), |z-x| ≤ r := by
  let u := min x (b-r)
  have hu : u ≤ x := min_le_left _ _
  have hv : u ≤ b-r := min_le_right _ _
  have hw : x ≤ u+r := by
    rw [← sub_le_iff_le_add]
    exact le_min (by linarith) (by linarith [hx.2])
  refine ⟨u,Icc_subset_Icc (le_min hx.1 (by linarith)) (by linarith),⟨hu,hw⟩,?_⟩
  intro z hz
  exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

/-- Scale bound.
Combine the two width estimates with the estimate on the full circuit. -/
theorem maximum_bound {w s T M K : ℝ}
    (hw : w ≤ K*M) (hs : s ≤ K*M) (ht : |T| ≤ K*(M + K*(w+s))) :
    scale w s T ≤ (3*K + 2*K^3)*M := by
  have h := mul_le_mul_of_nonneg_left (add_le_add hw hs) (sq_nonneg K)
  unfold scale
  linarith

/-- Additivity.
Require subdivision in both pairs of endpoints. -/
structure Additive (T : ℝ → ℝ → ℝ → ℝ → ℝ) (I J : Set ℝ) : Prop where
  first : ∀ x ∈ I, ∀ z ∈ I, ∀ u ∈ I, ∀ y ∈ J, ∀ v ∈ J,
    T x z y v = T x u y v + T u z y v
  second : ∀ x ∈ I, ∀ z ∈ I, ∀ y ∈ J, ∀ v ∈ J, ∀ u ∈ J,
    T x z y v = T x z y u + T x z u v

/-- Change of four endpoints.
Expand the resulting difference into four circuits. -/
theorem Additive.change {T : ℝ → ℝ → ℝ → ℝ → ℝ} {I J : Set ℝ}
    (h : Additive T I J) {x z u w y v p q : ℝ}
    (hx : x ∈ I) (hz : z ∈ I) (hu : u ∈ I) (hw : w ∈ I)
    (hy : y ∈ J) (hv : v ∈ J) (hp : p ∈ J) (hq : q ∈ J) :
    T x z y v - T u w p q =
      T x u y v + T w z y v + T u w y p + T u w q v := by
  linarith only [h.first _ hx _ hz _ hu _ hy _ hv,h.first _ hu _ hz _ hw _ hy _ hv,
    h.second _ hu _ hw _ hy _ hv _ hp,h.second _ hu _ hw _ hp _ hv _ hq]

/-- Persistence.
Keep half the initial bound on a product of intervals. -/
theorem Additive.persist {T : ℝ → ℝ → ℝ → ℝ → ℝ} {a b c d r m : ℝ}
    (h : Additive T (Icc a b) (Icc c d)) (hr : 0 < r)
    (hab : r ≤ b-a) (hcd : r ≤ d-c)
    (hs : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, ∀ k ∈ Icc c d, ∀ l ∈ Icc c d,
      |j-i| ≤ r ∨ |l-k| ≤ r → |T i j k l| ≤ m/8)
    {x z y v : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc a b)
    (hy : y ∈ Icc c d) (hv : v ∈ Icc c d) (ht : m ≤ |T x z y v|) :
    ∃ i j k l : ℝ,
      Icc i (i+r) ⊆ Icc a b ∧ Icc j (j+r) ⊆ Icc a b ∧
      Icc k (k+r) ⊆ Icc c d ∧ Icc l (l+r) ⊆ Icc c d ∧
      ∀ u ∈ Icc i (i+r), ∀ w ∈ Icc j (j+r), ∀ p ∈ Icc k (k+r), ∀ q ∈ Icc l (l+r),
        m/2 ≤ |T u w p q| := by
  obtain ⟨i,hi,_,hi'⟩ := subinterval hx hr.le hab
  obtain ⟨j,hj,_,hj'⟩ := subinterval hz hr.le hab
  obtain ⟨k,hk,_,hk'⟩ := subinterval hy hr.le hcd
  obtain ⟨l,hl,_,hl'⟩ := subinterval hv hr.le hcd
  refine ⟨i,j,k,l,hi,hj,hk,hl,?_⟩
  intro u hu w hw p hp q hq
  have h₁ := hs x hx u (hi hu) y hy v hv (Or.inl (hi' _ hu))
  have h₂ := hs w (hj hw) z hz y hy v hv (Or.inl (by rw [abs_sub_comm]; exact hj' _ hw))
  have h₃ := hs u (hi hu) w (hj hw) y hy p (hk hp) (Or.inr (hk' _ hp))
  have h₄ := hs u (hi hu) w (hj hw) q (hl hq) v hv (Or.inr (by rw [abs_sub_comm]; exact hl' _ hq))
  have hm := abs_sub_abs_le_abs_sub (T x z y v) (T u w p q)
  rw [h.change hx hz (hi hu) (hj hw) hy hv (hk hp) (hl hq)] at hm
  have hd := hm.trans ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄))
  linarith

/-- Four intervals of fixed width.
Use one perturbation radius for all sufficiently large circuits. -/
theorem four_intervals {m H K η c : ℝ} (hm : 0 < m)
    (hK : 0 ≤ K) (he : 0 < η) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ a b d e : ℝ, m ≤ b-a → m ≤ e-d →
      (b-a)^η ≤ H → (e-d)^η ≤ H →
      ∀ T : ℝ → ℝ → ℝ → ℝ → ℝ, Additive T (Icc a b) (Icc d e) →
      ∀ Ω : ℝ, 0 ≤ Ω →
      (∀ x ∈ Icc a b, ∀ z ∈ Icc a b, ∀ y ∈ Icc d e, ∀ v ∈ Icc d e,
        |T x z y v| ≤ K * Ω * |z-x|^η * |v-y|^η) →
      ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, ∀ y ∈ Icc d e, ∀ v ∈ Icc d e, c*Ω ≤ |T x z y v| →
      ∃ i j k l : ℝ,
        Icc i (i+r) ⊆ Icc a b ∧ Icc j (j+r) ⊆ Icc a b ∧
        Icc k (k+r) ⊆ Icc d e ∧ Icc l (l+r) ⊆ Icc d e ∧
        ∀ u ∈ Icc i (i+r), ∀ w ∈ Icc j (j+r), ∀ p ∈ Icc k (k+r), ∀ q ∈ Icc l (l+r),
          c*Ω/2 ≤ |T u w p q| := by
  have hf : Continuous (fun s : ℝ => K * s^η * H) :=
    (continuous_const.mul (continuous_id.rpow_const (fun _ => Or.inr he.le))).mul continuous_const
  have hz : K * (0:ℝ)^η * H < c/8 := by
    rw [zero_rpow he.ne',mul_zero,zero_mul]
    positivity
  obtain ⟨s,hs,hs'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hf.continuousAt
    (isOpen_Iio.mem_nhds (show K * (0:ℝ)^η * H ∈ Iio (c/8) from hz)))
  let r := min m s
  have hr : 0 < r := lt_min hm hs
  have hsmall : K * r^η * H < c/8 :=
    @hs' r (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_of_pos hr]
               exact min_le_right _ _)
  refine ⟨r,hr,?_⟩
  intro a b d e hab hde ha hd T ht Ω ho h x hx z hz y hy v hv hl
  refine ht.persist hr ((min_le_left _ _).trans hab) ((min_le_left _ _).trans hde) ?_
    hx hz hy hv hl
  intro i hi j hj k hk l hl' hsep
  have hu : |j-i|^η ≤ H := (rpow_le_rpow (abs_nonneg _)
    (show |j-i| ≤ b-a from abs_le.mpr ⟨by linarith [hi.2,hj.1],
      by linarith [hi.1,hj.2]⟩) he.le).trans ha
  have hw : |l-k|^η ≤ H := (rpow_le_rpow (abs_nonneg _)
    (show |l-k| ≤ e-d from abs_le.mpr ⟨by linarith [hk.2,hl'.1],
      by linarith [hk.1,hl'.2]⟩) he.le).trans hd
  have hd' : K*Ω*r^η*H ≤ c*Ω/8 := by
    convert mul_le_mul_of_nonneg_right hsmall.le ho using 1 <;> ring
  refine (h i hi j hj k hk l hl').trans ?_
  rcases hsep with hs₁|hs₂
  · exact le_trans (by gcongr) hd'
  rw [mul_right_comm]
  exact le_trans (by gcongr) hd'

end Flows.Anosov.Scales
