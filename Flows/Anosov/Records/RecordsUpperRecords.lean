module

public import Flows.Anosov.Records.RecordsAssignment
public import Flows.Anosov.Scales.VisitsDisplacement

/-! # Upper bounds along stopping intervals -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Scales ArcPartitions
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {U : Passage.Box A}
    {V : Volume M} {v : Reference A V} {x y t T u w l l' B δ : ℝ}
    {Q I : ArcCell} {n K : ℕ}

/-- Upper circuit.
Apply the main term estimate to a paired passage. -/
theorem upper_circuit (P : Parameters A) (P' : Parameters A.backward)
    (v : Reference A V) (T : ℝ) (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B)
    (he : P.q * exp (2*δ) < 1) (he' : P'.q * exp (2*δ) < 1) :
    ∃ C > 0, ∀ n (U : Passage.Box A) u w Q (R : CellPair P P' U u w l l' n Q),
      R.forward.bothEnds v B δ T →
      ∀ i ∈ Q.labels, ∀ j ∈ Q.labels, ∀ z ∈ Icc u w, ∀ r ∈ Icc u w,
      let η := min P.α P'.α
      let τ := (A.coefficients U.b).time i j z r
      |τ| ≤ C*R.size*|z-r|^η ∧ |τ| ≤ C*R.size := by
  obtain ⟨C,hC,g⟩ := main_term P P' v T hl hl' hB he he'
  refine ⟨16*C,by positivity,?_⟩
  intro n U u w Q R hg i hi j hj z hz r hr η τ
  have hi' : i ∈ Icc R.forward.a R.forward.b := by
    rw [R.onCell.left,R.onCell.right]
    exact Ico_subset_Icc_self hi
  have hj' : j ∈ Icc R.forward.a R.forward.b := by
    rw [R.onCell.left,R.onCell.right]
    exact Ico_subset_Icc_self hj
  have hz' : z ∈ Icc R.forward.c R.forward.d := by rwa [R.onCell.bottom,R.onCell.top]
  have hr' : r ∈ Icc R.forward.c R.forward.d := by rwa [R.onCell.bottom,R.onCell.top]
  obtain ⟨a,ha,hai⟩ := R.paired.horizontal.ge hi'
  obtain ⟨b,hb,hbj⟩ := R.paired.horizontal.ge hj'
  have h := (g n R.forward R.reverse R.paired hg a ha b hb z hz' r hr').2
  unfold circuit at h
  rw [hai,hbj,R.onCell.chart,abs_sub_comm r] at h
  change |τ| ≤ C*R.size*|b-a|^η*|z-r|^η at h
  have hη : 0 < η := lt_min P.interval P'.interval
  have hη' : η ≤ 1 := (min_le_left _ _).trans (P.smaller.trans P.unit).le
  have hw := R.reverse.power hη hη' ha hb
  have hv := R.forward.power hη hη' hr' hz'
  have hs := (sub_pos.mpr Q.lt).trans_le R.width
  have hh : |τ| ≤ C*R.size*4*|z-r|^η := h.trans (by gcongr)
  exact ⟨hh.trans (mul_le_mul_of_nonneg_right (by linarith only [mul_pos hC hs]) (by positivity)),
    hh.trans ((mul_le_mul_of_nonneg_left hv (by positivity)).trans_eq (by ring))⟩

/-- Cell estimates.
Collect width and displacement bounds. -/
structure CellUpper (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (J : Set ℝ) (η C s : ℝ)
    (Q : ArcCell) : Prop where
  size : s ≤ C
  width : ∀ i ∈ Q.labels, ∀ j ∈ Q.labels, |i-j| ≤ C*s^η
  stable : ∀ i ∈ Q.labels, ∀ j ∈ Q.labels, ∀ z ∈ J, ∀ r ∈ J,
    |τ i j z r| ≤ C*s*|z-r|^η
  absolute : ∀ i ∈ Q.labels, ∀ j ∈ Q.labels, ∀ z ∈ J, ∀ r ∈ J, |τ i j z r| ≤ C*s

/-- Movement.
Read the displacement estimates at a larger scale. -/
theorem CellUpper.movement {τ : ℝ → ℝ → ℝ → ℝ → ℝ} {J : Set ℝ}
    {η C s d M i j : ℝ} (h : CellUpper τ J η C s Q)
    (hc : 0 ≤ C) (he : 0 ≤ η) (hs : 0 ≤ s) (hl : s ≤ d*M) (hu : d*M ≤ C)
    (hi : i ∈ Q.labels) (hj : j ∈ Q.labels) : Movement τ J η C d i j M := by
  refine ⟨hu,(h.width i hi j hj).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hs hl he) hc),?_⟩
  intro z hz r hr
  rw [mul_assoc C d M]
  exact (h.stable _ hi _ hj _ hz _ hr).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hl hc) (by positivity))

variable {ν : Measure ℝ} {b b₁ D C c L₀ W H a : ℝ}

/-- Upper estimate on records.
Choose a uniform constant at every admissible time. -/
theorem upper_records {U : Passage.Box A} {x y t T u w L L' : ℝ}
    {F : ArcPartitions I (fun i => travelled A (A.act t ∘ arc U x y) I.left (K*i)) l}
    (R : CellPairs F P P' U u w L L' K)
    (g : Estimates v δ b b₁ D C c ν (A.act t ∘ arc U x y) F)
    (hb : F.Bounds (height K δ (logJac v (A.act t ∘ arc U x y))) R.value
      (level A (signed (divergence v) δ true) I (A.act t ∘ arc U x y) b₁) K L₀ W H a)
    (hH : 0 < H) (ha : 0 < a) (hD : 0 < D)
    (hl : 0 < L) (hl' : 0 < L') (he : P.q * exp (2*δ) < 1)
    (he' : P'.q * exp (2*δ) < 1) (ht : |t| ≤ T)
    (hx : x ∈ ball (0:ℝ) U.r) (hy : y ∈ Icc u w) :
    let γ := A.act t ∘ arc U x y
    let h := height K δ (logJac v γ)
    let Z := level A (signed (divergence v) δ true) I γ b₁
    ∃ C₀ ≥ 1, ∀ n, ∀ Q ∈ (F.atBlock n).cells, Record h n Q.labels →
      (Q.labels ∩ Z).Nonempty → CellUpper (A.coefficients U.b).time (Icc u w)
        (min P.α P'.α) C₀ (R.value n Q) Q := by
  intro γ h Z
  obtain ⟨G,hG,hg⟩ := upper_circuit P P' v (T+1) hl hl' hD.le he he'
  let C₀ := max (max 1 G) (H*R.value 0 I)
  have h₁ : 1 ≤ C₀ := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : G ≤ C₀ := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C₀,h₁,?_⟩
  intro n Q hq hr hz
  have h₀ : I ∈ (F.atBlock 0).cells := by rw [F.start]; exact rfl
  have hu := R.positive h₀
  have hs := R.positive hq
  have hm : R.value n Q ≤ C₀ := by
    obtain ⟨z,hz',hz''⟩ := hz
    have hsub := (F.atBlock n).sub Q hq
    have hi := F.first_record (h := h) (hsub hz')
    rw [cell,(F.atBlock 0).containing_eq h₀ (hsub hz')] at hi
    have hg' := (hb 0 n (Nat.zero_le _) I h₀ hi ⟨z,hsub hz',hz''⟩ Q hq hsub).2
    exact hg'.trans (le_trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hH.le (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) hu.le)
      (le_max_right _ _))
  have hη : 0 < min P.α P'.α := lt_min P.interval P'.interval
  have hη' : min P.α P'.α ≤ 1 := (min_le_left _ _).trans (P.smaller.trans P.unit).le
  have h₃ := hg (K*n) U u w Q (R.get n Q hq)
    ((R.get n Q hq).onCell.both_ends v ht hx hy (g.ends n Q hq hz hr))
  have hw := (R.get n Q hq).width
  rw [← R.value_eq hq] at h₃ hw
  refine ⟨hm,?_,?_,?_⟩
  · intro i hi j hj
    have hv : |i-j| ≤ R.value n Q := (abs_le.mpr
      ⟨by linarith [hi.1,hj.2],by linarith [hi.2,hj.1]⟩ : |i-j| ≤ Q.right-Q.left).trans hw
    rcases le_total (R.value n Q) 1 with hl|hl
    · exact (hv.trans (self_le_rpow_of_le_one hs.le hl hη')).trans
        (le_mul_of_one_le_left (by positivity) h₁)
    exact (hv.trans hm).trans (le_mul_of_one_le_right (zero_le_one.trans h₁)
      (one_le_rpow hl hη.le))
  · intro i hi j hj z hz r hr
    exact (h₃ i hi j hj z hz r hr).1.trans (by gcongr)
  intro i hi j hj z hz r hr
  exact (h₃ i hi j hj z hz r hr).2.trans (by gcongr)

end Flows.Anosov.Records
