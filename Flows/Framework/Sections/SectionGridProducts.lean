module

public import Flows.Framework.Sections.SectionGridAffine

/-! # Volumes and both marginal bounds for an inner grid -/

@[expose] public section
open Flows.Framework.SectionCube (Tests)
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

/-- Removing null chart images. Restrict to the
positive section product before undoing the normalization. -/
theorem Region.ae_point {M : Type*} [MeasurableSpace M] {S : Surface M} (A : Region S) [IsFiniteMeasure (area S)] {P : A.I × A.J → Prop}
    (h : ∀ᵐ z ∂A.mass, P z) : ∀ᵐ x ∂area S, ∀ z, A.point z = x → P z := by
  rw [ae_iff,A.area_image] at h
  have hh := (mul_eq_zero.mp h).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  rw [ae_iff]
  refine measure_mono_null ?_ hh
  intro x hx
  obtain ⟨z,hz⟩ := not_forall.mp hx
  exact ⟨z,(not_imp.mp hz).2,(not_imp.mp hz).1⟩

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d}
    {f : Affine d K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {I : Set A.I} {J : Set A.J} {κ e L δ b s t : ℝ} {u v : Fin d → ℝ}

/-- Bounds common to a product of two cubes.
The diameter condition is imposed on the first cube only. -/
theorem Region.Patch.grid (h : A.Patch U p κ e f X Y I J)
    (u v : Fin d → ℝ) (hb : 0 ≤ b) (he : d*b ≤ e) :
    A.Comparison U (10*K^2) κ e b X Y u v (portion I X u b) (portion J Y v b) := by
  have hk := h.chart
  have h₁ : 2*K ≤ 10*K^2 := by nlinarith
  refine ⟨hk,by linarith,fun _ hx => hx.2,fun _ hy => hy.2,⟨f,?_⟩,?_⟩
  · intro x hx y hy
    obtain ⟨ha,hb⟩ := h.coordinates x hx.1 y hy.1
    exact ⟨ha,hb.trans (mul_le_mul_of_nonneg_right h₁ (rpow_nonneg h.scale.le _))⟩
  intro x hx x' hx' y hy y' hy'
  exact h.estimate x hx.1 x' hx'.1 y hy.1 y' hy'.1
    ((cell_diameter hb hx.2 hx'.2).trans he)

/-- Outer inclusion for a test product. -/
theorem Region.Patch.outer (h : A.Patch U p κ e f X Y I J)
    (hS : admissible S ⊆ carrier S) (u v : Fin d → ℝ)
    (hs : 2*K*e^(1+κ) ≤ s/4) (ht : 2*K*e^(1+κ) ≤ t/4) :
    A.point '' (portion I X u s ×ˢ portion J Y v t) ⊆
      U.onSection (f.coord ⁻¹' (doubleCell u s ×ˢ doubleCell v t)) := by
  rintro z ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  obtain ⟨ha,hb⟩ := h.coordinates x hx.1 y hy.1
  rw [dist_comm,Prod.dist_eq,max_le_iff] at hb
  exact ⟨⟨ha,hS (A.inside (A.chart (x,y)).property)⟩,double_transfer hx.2 (hb.1.trans hs),
    double_transfer hy.2 (hb.2.trans ht)⟩

/-- Lower inclusion up to a null set.
Only the exceptional points in the current cube are discarded. -/
theorem Region.Patch.inner (h : A.Patch U p κ e f X Y I J)
    (u v : Fin d → ℝ) {E : Set M}
    (hs : 2*K*e^(1+κ) ≤ s/4) (ht : 2*K*e^(1+κ) ≤ t/4)
    (hi : f.coord ⁻¹' (middle u s ×ˢ middle v t) ⊆ cube p e)
    (hr : ∀ᵐ x ∂area S, x ∈ admissible S)
    (hf : ∀ x ∈ admissible S ∩ U.domain, x ∉ E → U.coord x ∈ cube p e → x ∈ A.Q)
    (ha : ∀ᵐ x ∂area S, ∀ z, A.point z = x → z ∈ A.patch U p e → z ∈ I ×ˢ J) :
    U.onSection (f.coord ⁻¹' (middle u s ×ˢ middle v t)) ≤ᵐ[area S]
      (A.point '' (portion I X u s ×ˢ portion J Y v t)) ∪ (U.onSection (cube p e) ∩ E) := by
  filter_upwards [hr,ha] with x hx hz
  intro hy
  have hc := hi hy.2
  by_cases he : x ∈ E
  · exact Or.inr ⟨⟨hy.1,hc⟩,he⟩
  have hq := hf x ⟨hx,hy.1.1⟩ he hc
  let z := A.chart.symm ⟨x,hq⟩
  have hzx : A.point z = x := congrArg Subtype.val (A.chart.apply_symm_apply _)
  obtain ⟨hi,hj⟩ := hz z hzx (show U.coord (A.point z) ∈ cube p e by rwa [hzx])
  have hd := (h.coordinates _ hi _ hj).2
  rw [Prod.mk.eta,hzx,Prod.dist_eq,max_le_iff] at hd
  exact Or.inl ⟨z,⟨⟨hi,middle_transfer hy.2.1 (hd.1.trans hs)⟩,
    ⟨hj,middle_transfer hy.2.2 (hd.2.trans ht)⟩⟩,hzx⟩

end Flows.Framework.SectionGrid
end

open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d}
    {f : Affine d K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {I : Set A.I} {J : Set A.J} {κ e L δ b s t : ℝ} {u v : Fin d → ℝ}

variable [IsFiniteMeasure (area S)]

/-- Absolute measure of a testing product.
The available allowance for exceptional points is the same in every
test. One of the two cubes has the full side. -/
theorem Region.Patch.product (h : A.Patch U p κ e f X Y I J)
    (hS : admissible S ⊆ carrier S) (hd : 0 < d) (hv : U.Density L) (hL : 0 < L)
    (hδ : 0 < δ) (hb : 0 ≤ b) (hs : δ/(200*d) ≤ s) (ht : δ/(200*d) ≤ t)
    (he : s = b ∨ t = b) {E : Set M}
    (hε : 2*K*e^(1+κ) ≤ δ/(800*d))
    (herr : (area S).real (U.onSection (cube p e) ∩ E) ≤ allowance d L K * (δ^d*b^d))
    (hi : f.coord ⁻¹' (doubleCell u s ×ˢ doubleCell v t) ⊆ cube p e)
    (hu : cube p e ⊆ U.target)
    (hr : ∀ᵐ x ∂area S, x ∈ admissible S)
    (hf : ∀ x ∈ admissible S ∩ U.domain, x ∉ E → U.coord x ∈ cube p e → x ∈ A.Q)
    (ha : ∀ᵐ x ∂area S, ∀ z, A.point z = x → z ∈ A.patch U p e → z ∈ I ×ˢ J) :
    (area S).real (A.point '' (portion I X u s ×ˢ portion J Y v t)) ∈
      Icc (massLower d L K * (s^d*t^d)) (massUpper d L K * (s^d*t^d)) := by
  have hK := zero_lt_one.trans_le h.chart
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hs
  have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
  rw [show δ/(800*d) = δ/(200*d)/4 by ring] at hε
  have h₁ : 2*K*e^(1+κ) ≤ s/4 := by linarith only [hε,hs]
  have h₂ : 2*K*e^(1+κ) ≤ t/4 := by linarith only [hε,ht]
  have hm : f.coord ⁻¹' (middle u s ×ˢ middle v t) ⊆ cube p e := by
    intro x hx
    apply hi
    exact ⟨double_transfer (middle_transfer hx.1 (by rw [dist_self]; positivity))
        (by rw [dist_self]; positivity),
      double_transfer (middle_transfer hx.2 (by rw [dist_self]; positivity))
        (by rw [dist_self]; positivity)⟩
  apply raw_product hd hL hK hδ hb hs ht he herr
  · have ho := h.inner u v h₁ h₂ hm hr hf ha
    have hz := (hv.affine hK hL f (fun i => u i+s/4) (fun i => v i+t/4)
      (show 0 ≤ s/2 by positivity) (show 0 ≤ t/2 by positivity) (hm.trans hu)).1
    exact hz.trans ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ho)).trans
      (measureReal_union_le _ _))
  · exact (measureReal_mono (h.outer hS u v h₁ h₂)).trans
      (hv.affine hK hL f (fun i => u i-s/2) (fun i => v i-t/2)
        (show 0 ≤ 2*s by positivity) (show 0 ≤ 2*t by positivity) (hi.trans hu)).2

end Flows.Framework.SectionGrid
end

open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionGrid

variable {M : Type*} [MeasurableSpace M] [MetricSpace M] {S : Surface M} {d : ℕ} {K : ℝ}
    {U : CoordinatesMap d S K} {A : Region S} {p : Space d}
    {f : Affine d K} {X : A.I → Axis d} {Y : A.J → Axis d}
    {I : Set A.I} {J : Set A.J} {κ e L δ b s t : ℝ} {u v : Fin d → ℝ}
    {H : A.I × A.J → ℝ} {C c D : ℝ}

variable [IsFiniteMeasure (area S)]

omit [MetricSpace M] in
/-- Section density relative to the two marginals.
The block mass is restored before taking the ratio for a test cube. -/
theorem Region.Density.on_product (h : A.Density H C) (hc : 1 ≤ C)
    (hi : MeasurableSet I) (hj : MeasurableSet J) :
    let y := A.second.real J * (area S).real A.Q
    let m := (area S).real (A.point '' (I ×ˢ J))
    C⁻¹ * (A.first.real I * y) ≤ m ∧ m ≤ C * (A.first.real I * y) := by
  obtain ⟨h₁,h₂,_,hh,hm⟩ := h
  have : IsFiniteMeasure A.first := ⟨by rw [h₁]; simp⟩
  have : IsFiniteMeasure A.second := ⟨by rw [h₂]; simp⟩
  have hp := zero_lt_one.trans_le hc
  have hu : A.mass (I ×ˢ J) ≤ ENNReal.ofReal C * (A.first I * A.second J) := by
    rw [hm,withDensity_apply _ (hi.prod hj),← Measure.prod_prod,← setLIntegral_const]
    exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hh x).2)
  have hl : ENNReal.ofReal (C⁻¹) * (A.first I * A.second J) ≤ A.mass (I ×ˢ J) := by
    rw [hm,withDensity_apply _ (hi.prod hj),← Measure.prod_prod,← setLIntegral_const]
    exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hh x).1)
  have hf : ENNReal.ofReal C * (A.first I * A.second J) ≠ ∞ := by finiteness
  have h₃ := ENNReal.toReal_mono hf hu
  have h₄ := ENNReal.toReal_mono (ne_top_of_le_ne_top hf hu) hl
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)] at h₃ h₄
  have hq : 0 < (area S).real A.Q := ENNReal.toReal_pos A.positive.ne' (measure_ne_top _ _)
  change A.mass.real _ ≤ _ at h₃
  change _ ≤ A.mass.real _ at h₄
  rw [A.normalized_area,inv_mul_le_iff₀ hq] at h₃
  rw [A.normalized_area,le_inv_mul_iff₀ hq] at h₄
  exact ⟨(le_of_eq (by simp only [measureReal_def]; ring)).trans h₄,
    h₃.trans_eq (by simp only [measureReal_def]; ring)⟩

/-- Both test bounds from one family of section estimates.
The first test keeps the second cube unchanged. The second test
keeps the first cube unchanged. -/
theorem Region.Patch.prepare (h : A.Patch U p κ e f X Y I J)
    (hq : A.Density H C) (hC : 1 ≤ C) (hd : 0 < d) (hδ : 0 < δ)
    (hb : δ/(200*d) ≤ b) (he : d*b ≤ e) (hc : 0 < c) (hD : 0 < D)
    (hv : ∀ u' v' s t, δ/(200*d) ≤ s → δ/(200*d) ≤ t → s = b ∨ t = b →
      (∀ j, u j ≤ u' j ∧ u' j+s ≤ u j+b) → (∀ j, v j ≤ v' j ∧ v' j+t ≤ v j+b) →
      (area S).real (A.point '' (portion I X u' s ×ˢ portion J Y v' t)) ∈
        Icc (c*(s^d*t^d)) (D*(s^d*t^d))) :
    A.ProductCell U κ e b δ (c/D/C^2) (D/c*C^2) X Y u v (portion I X u b) (portion J Y v b) := by
  have : IsFiniteMeasure A.first := ⟨by rw [hq.1]; simp⟩
  have : IsFiniteMeasure A.second := ⟨by rw [hq.2.1]; simp⟩
  have hi : MeasurableSet (portion I X u b) := h.fst.inter (h.future (cell_borel u b))
  have hj : MeasurableSet (portion J Y v b) := h.snd.inter (h.past (cell_borel v b))
  refine ⟨h.grid u v (le_trans (by positivity) hb) he,hi,hj,?_,?_⟩
  · exact measure_tests hd hδ hb hc hD hC h.fst h.future
      (fun V => (area S).real (A.point '' (V ×ˢ portion J Y v b)))
      (y := A.second.real (portion J Y v b) * (area S).real A.Q)
      (mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ _ hm => hq.on_product hC hm hj)
      (fun q s hs he => hv q v s b hs hb (.inr rfl) he (fun _ => ⟨le_rfl,le_rfl⟩))
  refine measure_tests hd hδ hb hc hD hC h.snd h.past
    (fun V => (area S).real (A.point '' (portion I X u b ×ˢ V)))
    (y := A.first.real (portion I X u b) * (area S).real A.Q)
    (mul_nonneg measureReal_nonneg measureReal_nonneg) ?_ ?_
  · intro V _ hm
    rw [mul_left_comm (A.second.real V)]
    exact hq.on_product hC hi hm
  intro q s hs he
  rw [mul_comm (s^d)]
  exact hv u q b s hb hs (.inl rfl) (fun _ => ⟨le_rfl,le_rfl⟩) he

/-- A retained product.
The same two restrictions give the test bounds and the coordinate
estimates. The absolute section lower bound controls the number of products. -/
theorem Region.Patch.retained (h : A.Patch U p κ e f X Y I J)
    (hS : admissible S ⊆ carrier S) (hd : 0 < d) (hv : U.Density L) (hL : 0 < L)
    (hq : A.Density H C) (hC : 1 ≤ C) (hδ : 0 < δ) (hb : δ/(200*d) ≤ b)
    (he : d*b ≤ e) {E : Set M}
    (hε : 2*K*e^(1+κ) ≤ δ/(800*d))
    (herr : (area S).real (U.onSection (cube p e) ∩ E) ≤ allowance d L K * (δ^d*b^d))
    (hi : f.coord ⁻¹' (doubleCell u b ×ˢ doubleCell v b) ⊆ cube p e)
    (hu : cube p e ⊆ U.target)
    (hr : ∀ᵐ x ∂area S, x ∈ admissible S)
    (hf : ∀ x ∈ admissible S ∩ U.domain, x ∉ E → U.coord x ∈ cube p e → x ∈ A.Q) :
    let l := massLower d L K
    let r := massUpper d L K
    (area S).real (A.point '' (portion I X u b ×ˢ portion J Y v b)) ∈
      Icc (l*b^(2*d)) (r*b^(2*d)) ∧
      A.ProductCell U κ e b δ (l/r/C^2) (r/l*C^2) X Y u v (portion I X u b) (portion J Y v b) := by
  intro l r
  have hk := zero_lt_one.trans_le h.chart
  have hl : 0 < l := by unfold l massLower; positivity
  have ht : 0 < r := by unfold r massUpper; positivity
  have hb' : 0 ≤ b := le_trans (by positivity) hb
  constructor
  · rw [two_mul,pow_add]
    exact h.product hS hd hv hL hδ hb' hb hb (.inl rfl) hε herr hi hu hr hf (A.ae_point h.inside)
  refine h.prepare hq hC hd hδ hb he hl ht ?_
  intro u' v' s t hs ht he h₁ h₂
  have hi' : f.coord ⁻¹' (doubleCell u' s ×ˢ doubleCell v' t) ⊆ cube p e :=
    fun _ hx => hi ⟨double_subset hd h₁ hx.1,double_subset hd h₂ hx.2⟩
  exact h.product hS hd hv hL hδ hb' hs ht he hε herr hi' hu hr hf (A.ae_point h.inside)

end Flows.Framework.SectionGrid
end
