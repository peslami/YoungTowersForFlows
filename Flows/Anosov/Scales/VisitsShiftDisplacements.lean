module

public import Flows.Anosov.Scales.VisitsEnlarge
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Displacements with a fixed first point -/

@[expose] public section
open Set MeasureTheory Real Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits.Shift
variable {ν σ : Measure ℝ} [IsFiniteMeasure ν] {I J Z : Set ℝ}
    {τ : ℝ → ℝ → ℝ → ℝ → ℝ} {w : ℝ → ℝ → ℝ} {η ε₀ C : ℝ}

/-- Room for the translated interval.
Use compact containment in the interior. -/
theorem room (hz : IsCompact Z) (hi : Z ⊆ interior I) :
    ∃ δ > (0:ℝ), ∀ d ∈ Ioc 0 δ, ∀ x ∈ Z, Icc (x-2*d) (x+4*d) ⊆ I := by
  obtain ⟨r,hr,hr'⟩ := hz.exists_thickening_subset_open isOpen_interior hi
  refine ⟨r/5,by positivity,?_⟩
  intro d hd x hx u hu
  apply interior_subset (s := I)
  apply hr'
  exact mem_thickening_iff.mpr ⟨x,hx,by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hu.1,hu.2,hd.2]⟩

/-- For Lemma 14.3. Fixed first label.
Require the specified translated family at every sufficiently small scale. -/
def FixedFirst (τ : ℝ → ℝ → ℝ → ℝ → ℝ) (I J Z : Set ℝ)
    (ν σ : Measure ℝ) (w : ℝ → ℝ → ℝ) :=
  ∃ η ε₀ d₀ c C : ℝ, 0 < η ∧ 0 < ε₀ ∧ 0 < d₀ ∧ 0 < c ∧ 0 < C ∧
    ∀ d ∈ Ioc (0:ℝ) d₀,
      (∀ x ∈ Z, triples ν d x univ = 1 ∧ ∀ᵐ p ∂triples ν d x, p.1 = x ∧
        p.2.1 ∈ Icc (x+d) (x+2*d) ∧ p.2.1 ∈ I ∧ p.2.2 = 1) ∧
      AtScale τ I J Z ν σ w η 1 ε₀ c C d (triples ν d)

omit [IsFiniteMeasure ν] in
/-- Restriction to dyadic scales.
Read the general displacement conditions from this family. -/
theorem FixedFirst.displacements (h : FixedFirst τ I J Z ν σ w) :
    Displacements τ I J Z ν σ w := by
  obtain ⟨η,ε,s,c,D,hη,hε,hs,hc,hD,g⟩ := h
  exact ⟨η,1,ε,s,c,D,hη,one_pos,hε,hs,hc,hD,fun d hd _ => ⟨triples ν d,(g d hd).2⟩⟩

/-- Fixed-first construction.
Combine the geometric bounds with both image estimates. -/
theorem fixed_displacements (hν : IntervalBounds ν I) (hI : MeasurableSet I)
    (hz : IsCompact Z) (hi : Z ⊆ interior I)
    (hη : 0 < η) (hε : 0 < ε₀) (hC : 0 ≤ C)
    (hw : ∀ ε ∈ Ioc 0 ε₀,
      Integrable (w ε) ν ∧ Integrable (fun x => w ε x ^ 2) ν ∧
      (∀ᵐ x ∂ν, 0 < w ε x) ∧
      ∀ᵐ v ∂ν, ∀ a b : ℝ, a < b → Icc a b ⊆ I → v ∈ Icc a b →
        (∫ x in Icc a b, w ε x ^ 2 ∂ν) ≤ C * w ε v ^ 2 * ν.real (Icc a b))
    (hg : ∃ d₀ > (0:ℝ), ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ d ∈ Ioc 0 d₀, ∀ x ∈ Z,
      ∀ S : Measure (ℝ × ℝ × ℝ), S univ = 1 →
      (∀ᵐ p ∂S, p.1 = x ∧ p.2.1 ∈ Icc (x+d) (x+2*d) ∧ p.2.1 ∈ I ∧ p.2.2 = 1) →
      (∀ᵐ p ∂S, Movement τ J η H d x p.1 p.2.2 ∧ Movement τ J η H d p.1 p.2.1 1) ∧
      let R := S.prod (σ.prod σ)
      let f := fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => τ p.1.1 p.1.2.1 p.2.1 p.2.2
      (∀ᵐ p ∂R, |f p| ≤ H*d) ∧ c*d^2 ≤ ∫ p, f p ^ 2 ∂R) :
    FixedFirst τ I J Z ν σ w := by
  obtain ⟨δ,hδ,hr⟩ := room hz hi
  obtain ⟨B,hB,hb⟩ := reciprocal hν
  obtain ⟨d₀,h₀,H,hH,c,hc,hu⟩ := hg
  let K := 1 + 2*(1 + B*(C+1))
  refine ⟨η,ε₀,min d₀ δ,c,max H K,hη,hε,lt_min h₀ hδ,hc,
    hH.trans_le (le_max_left _ _),?_⟩
  intro d hd
  have hr' := hr d ⟨hd.1,hd.2.trans (min_le_right _ _)⟩
  have hg := hu d ⟨hd.1,hd.2.trans (min_le_left _ _)⟩
  have hS (x : ℝ) (hx : x ∈ Z) :
      triples ν d x univ = 1 ∧ ∀ᵐ p ∂triples ν d x, p.1 = x ∧
        p.2.1 ∈ Icc (x+d) (x+2*d) ∧ p.2.1 ∈ I ∧ p.2.2 = 1 := by
    have hv : x+d ∈ interval d x := left_mem_Icc.mpr (by linarith [hd.1])
    have hp := (hb d hd.1 x (hr' x hx) _ hv).1
    have h' := window_labels hd.1 (hr' x hx) hv
    exact triples_at (ENNReal.toReal_pos_iff.mp hp).1.ne' (h'.2.1.trans h'.2.2) hI
  refine ⟨hS,triples_measurable,?_,?_,?_,?_⟩
  · filter_upwards [ae_restrict_mem hz.measurableSet] with x hx
    refine ⟨(hS x hx).1,?_⟩
    filter_upwards [(hS x hx).2] with p hp
    exact ⟨hp.1.symm ▸ interior_subset (hi hx),hp.2.2.1,hp.2.2.2.ge⟩
  · filter_upwards [ae_restrict_mem hz.measurableSet] with x hx
    have h := (hg x hx _ (hS x hx).1 (hS x hx).2).2
    exact ⟨h.1.mono fun _ hp => hp.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) hd.1.le),h.2⟩
  · filter_upwards [ae_restrict_mem hz.measurableSet] with x hx
    have h := (hg x hx _ (hS x hx).1 (hS x hx).2).1
    filter_upwards [h,(hS x hx).2] with p hp hq
    exact ⟨hp.1.enlarge hd.1.le (by rw [hq.2.2.2]; exact zero_le_one) (le_max_left _ _),
      hp.2.enlarge hd.1.le zero_le_one (le_max_left _ _)⟩
  intro ε he E _ hE m hm μ
  obtain ⟨hw₁,hw₂,hn,hh⟩ := hw ε he
  have hu : 0 ≤ ∫ x in E, w ε x ∂ν :=
    integral_nonneg_of_ae (ae_restrict_of_ae (hn.mono fun _ hx => hx.le))
  have hh' : ∀ᵐ v ∂ν, window d v ⊆ I →
      (∫ x in window d v, w ε x ^ 2 ∂ν) ≤ C * w ε v ^ 2 * ν.real (window d v) := by
    filter_upwards [hh] with v hv
    intro h
    exact hv _ _ (by linarith [hd.1] : v-2*d < v+2*d) h
      ⟨by linarith [hd.1],by linarith [hd.1]⟩
  obtain ⟨h₁,h₂⟩ := images hd.1 hz.measurableSet hr' hB
    (fun x hx v hv => (hb d hd.1 x (hr' x hx) v hv).2) hw₁ hw₂ hn hC hh' hE hm 1
  exact ⟨image_enlarge h₁ hu (le_max_right _ _),image_enlarge h₂ hu (le_max_right _ _)⟩

/-- One-sided displacements.
Apply the fixed-first construction at all small dyadic scales. -/
theorem displacements (hν : IntervalBounds ν I) (hI : MeasurableSet I)
    (hz : IsCompact Z) (hi : Z ⊆ interior I)
    (hη : 0 < η) (hε : 0 < ε₀) (hC : 0 ≤ C)
    (hw : ∀ ε ∈ Ioc 0 ε₀,
      Integrable (w ε) ν ∧ Integrable (fun x => w ε x ^ 2) ν ∧
      (∀ᵐ x ∂ν, 0 < w ε x) ∧
      ∀ᵐ v ∂ν, ∀ a b : ℝ, a < b → Icc a b ⊆ I → v ∈ Icc a b →
        (∫ x in Icc a b, w ε x ^ 2 ∂ν) ≤ C * w ε v ^ 2 * ν.real (Icc a b))
    (hg : ∃ d₀ > (0:ℝ), ∃ H > (0:ℝ), ∃ c > (0:ℝ), ∀ d ∈ Ioc 0 d₀, ∀ x ∈ Z,
      ∀ S : Measure (ℝ × ℝ × ℝ), S univ = 1 →
      (∀ᵐ p ∂S, p.1 = x ∧ p.2.1 ∈ Icc (x+d) (x+2*d) ∧ p.2.1 ∈ I ∧ p.2.2 = 1) →
      (∀ᵐ p ∂S, Movement τ J η H d x p.1 p.2.2 ∧ Movement τ J η H d p.1 p.2.1 1) ∧
      let R := S.prod (σ.prod σ)
      let f := fun p : (ℝ × ℝ × ℝ) × ℝ × ℝ => τ p.1.1 p.1.2.1 p.2.1 p.2.2
      (∀ᵐ p ∂R, |f p| ≤ H*d) ∧ c*d^2 ≤ ∫ p, f p ^ 2 ∂R) :
    Displacements τ I J Z ν σ w :=
  (fixed_displacements hν hI hz hi hη hε hC hw hg).displacements

end Flows.Anosov.Visits.Shift
