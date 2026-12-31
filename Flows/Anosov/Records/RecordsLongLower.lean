module

public import Flows.Anosov.Records.RecordsOriginImages
public import Flows.Anosov.Scales.ScalesBothWitnesses

/-! # Subintervals with large temporal displacement -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {U : Passage.Box A}
    {u w l l' r i : ℝ} {Q : ArcCell} {n : ℕ}

/-- Terminal pullback.
Order the two inverse images and retain their interior. -/
theorem CellPair.pullback (R : CellPair P P' U u w l l' n Q) (hr : 0 < r)
    (hi : Icc i (i+r) ⊆ Icc R.reverse.c R.reverse.d) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Q.labels ∧
      exp (-P'.D)/exp P'.D * (r/4) ≤ (b-a)/(Q.right-Q.left) ∧
      Ioo a b ⊆ coord R.reverse.S.g n '' Icc i (i+r) := by
  let f := coord R.reverse.S.g n
  let a := min (f i) (f (i+r))
  let b := max (f i) (f (i+r))
  have he : b-a = |f (i+r)-f i| := by
    rcases le_total (f i) (f (i+r)) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact congrArg₂ (·-·) (max_eq_right h) (min_eq_left h)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact congrArg₂ (·-·) (max_eq_left h) (min_eq_right h)
  have h₀ : i ≤ i+r := le_add_of_nonneg_right hr.le
  have hx := hi (left_mem_Icc.mpr h₀)
  have hy := hi (right_mem_Icc.mpr h₀)
  have hh := R.reverse.stable_diameter (left_mem_Icc.mpr R.reverse.ver.le)
    (right_mem_Icc.mpr R.reverse.ver.le)
  rw [abs_of_pos (sub_pos.mpr R.reverse.ver)] at hh
  obtain ⟨h₁,h₂⟩ := R.reverse.subinterval hx hy
  rw [R.paired.widths.1,R.onCell.left,R.onCell.right] at h₂
  rw [add_sub_cancel_left,abs_of_pos hr] at h₁
  have hf : exp (-P'.D)/exp P'.D * (r/4) ≤ (b-a)/(Q.right-Q.left) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr.le
      (sub_pos.mpr R.reverse.ver) hh) (by positivity)).trans (h₁.trans_eq h₂)
  have hab : a < b := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr Q.lt)).mp
    ((by positivity : 0 < exp (-P'.D)/exp P'.D*(r/4)).trans_le hf))
  have hsub : Icc a b ⊆ f '' Icc i (i+r) := by
    have hc : ContinuousOn f (Icc i (i+r)) := fun _ hv =>
      (R.reverse.regular.derivative le_rfl (hi hv)).1.continuousAt.continuousWithinAt
    have h := intermediate_value_uIcc (a := i) (b := i+r) (f := f)
      (by rwa [uIcc_of_le h₀])
    rw [uIcc_of_le h₀] at h
    exact h
  have hm : Icc a b ⊆ Icc Q.left Q.right := by
    rw [← R.onCell.left,← R.onCell.right,← R.paired.horizontal]
    exact hsub.trans (image_mono hi)
  refine ⟨a,b,hab,?_,hf,Ioo_subset_Icc_self.trans hsub⟩
  intro z hz
  exact ⟨(hm (Ioo_subset_Icc_self hz)).1,
    hz.2.trans_le (hm (right_mem_Icc.mpr hab.le)).2⟩

/-- Interval portion.
Measure the relative size by diameter. -/
structure Portion (D J : Set ℝ) (e : ℝ) : Prop where
  order : OrdConnected D
  measurable : MeasurableSet D
  subset : D ⊆ J
  inside : (interior D).Nonempty
  length : e ≤ volume.real D / volume.real J

/-- Cell lower bound.
Require a uniform displacement on four interval portions. -/
def CellLower (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (J : Set ℝ) (c e s : ℝ) (Q : ArcCell) :=
  ∃ D E G H : Set ℝ, Portion D Q.labels e ∧ Portion E Q.labels e ∧
    Portion G J e ∧ Portion H J e ∧
    ∀ x ∈ D, ∀ y ∈ E, ∀ z ∈ G, ∀ u ∈ H, c*s ≤ |τ x y z u|

/-- Horizontal portions.
Pull back a terminal interval and compare diameters. -/
theorem CellPair.portion (R : CellPair P P' U u w l l' n Q) (hr : 0 < r)
    (hi : Icc i (i+r) ⊆ Icc R.reverse.c R.reverse.d) {e : ℝ}
    (he : e ≤ exp (-P'.D)/exp P'.D * (r/4)) :
    ∃ D : Set ℝ, Portion D Q.labels e ∧ D ⊆ coord R.reverse.S.g n '' Icc i (i+r) := by
  obtain ⟨a,b,hab,h₁,h₂,h₃⟩ := R.pullback hr hi
  refine ⟨Ioo a b,⟨ordConnected_Ioo,measurableSet_Ioo,h₁,?_,?_⟩,h₃⟩
  · rwa [isOpen_Ioo.interior_eq,nonempty_Ioo]
  rw [volume_real_Ioo_of_le hab.le,ArcCell.labels,volume_real_Ico_of_le Q.lt.le]
  exact he.trans h₂

variable {V : Volume M} {δ B p q : ℝ}

/-- Large circuit on a cell.
Transfer the two witnesses to portions in the initial coordinates. -/
theorem lower_circuit (P : Parameters A) (P' : Parameters A.backward)
    (v : Reference A V) (T : ℝ) (hl : 0 < l) (hl' : 0 < l') (hB : 0 ≤ B)
    (he : P.q * exp (2*δ) < 1) (he' : P'.q * exp (2*δ) < 1)
    (hf : Carries P v δ) (hg : Carries P' (reverse_reference v) δ)
    (hpq : p < q) :
    ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∃ N : ℕ, ∀ n > N,
      ∀ (U : Passage.Box A) u w, Icc p q ⊆ Icc u w →
      ∀ Q (R : CellPair P P' U u w l l' n Q), R.forward.bothEnds v B δ T →
      CellLower (A.coefficients U.b).time (Icc p q) c e R.size Q := by
  have hw := sub_pos.mpr hpq
  obtain ⟨c,hc,r,hr,hlarge⟩ := large_of_carries P P' v T hl hl' hB he he' hf hg hw
  obtain ⟨N,hN⟩ := eventually_atTop.1 hlarge
  let e := min (exp (-P'.D)/exp P'.D*(r/4)) (r/(q-p))
  have hh : 0 < e := lt_min (by positivity) (div_pos hr hw)
  refine ⟨c,e,hc,hh,N,?_⟩
  intro n hn U u w hi Q R hR
  have hi' : Icc p q ⊆ Icc R.forward.c R.forward.d := by
    rwa [R.onCell.bottom,R.onCell.top]
  obtain ⟨i,j,k,t,h₁,h₂,h₃,h₄,h⟩ := hN n hn.le R.forward R.reverse R.paired hR
    p (hi' (left_mem_Icc.mpr hpq.le)) q (hi' (right_mem_Icc.mpr hpq.le)) le_rfl
  obtain ⟨D,hD,hD'⟩ := R.portion hr h₁ (min_le_left _ (r/(q-p)))
  obtain ⟨E,hE,hE'⟩ := R.portion hr h₂ (min_le_left _ (r/(q-p)))
  have hs (z : ℝ) (hz : Icc z (z+r) ⊆ Icc p q) : Portion (Ioo z (z+r)) (Icc p q) e := by
    have hz' : z < z+r := lt_add_of_pos_right z hr
    refine ⟨ordConnected_Ioo,measurableSet_Ioo,Ioo_subset_Icc_self.trans hz,?_,?_⟩
    · rwa [isOpen_Ioo.interior_eq,nonempty_Ioo]
    rw [volume_real_Ioo_of_le hz'.le,volume_real_Icc_of_le hpq.le,add_sub_cancel_left]
    exact min_le_right _ _
  refine ⟨D,E,_,_,hD,hE,hs k h₃,hs t h₄,?_⟩
  intro x hx y hy z hz a ha
  obtain ⟨X,hX,rfl⟩ := hD' hx
  obtain ⟨Y,hY,rfl⟩ := hE' hy
  have hu := h X hX Y hY z (Ioo_subset_Icc_self hz) a (Ioo_subset_Icc_self ha)
  unfold circuit at hu
  rw [R.onCell.chart] at hu
  exact hu

end Flows.Anosov.Records
