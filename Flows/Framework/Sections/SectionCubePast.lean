module

public import Flows.Framework.Sections.SectionCubeMass

/-! # Opposite past cubes and the displacement bound -/

@[expose] public section
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Framework.SectionCube
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} {I : Set X} {J : Set Y} {C c b ρ δ w D l : ℝ} {n : ℕ}
    {F : X → EuclideanSpace ℝ (Fin n)} {G : Y → EuclideanSpace ℝ (Fin n)}
    {u v : Fin n → ℝ} {s : X → Y → ℝ} {d : X → X → Y → ℝ}
open Boxes

/-- Testing two opposite past cubes. The first
measure has unit mass. The two past restrictions use a product. -/
theorem past_pair [IsFiniteMeasure ν] (hu : μ univ = 1)
    {S T : Set Y} {a : ℝ≥0∞} (hs : a ≤ ν S) (ht : a ≤ ν T)
    {P : X → Y → Y → Prop}
    (h : ∀ᵐ p ∂μ, ∀ y ∈ S, ∀ z ∈ T, P p y z) :
    a*a ≤ (μ.prod (ν.prod ν)) {p | P p.1 p.2.1 p.2.2} := by
  let W := {p | ∀ y ∈ S, ∀ z ∈ T, P p y z}
  have hm : 1 ≤ μ W := by
    rw [← hu]
    exact measure_mono_ae (h.mono fun _ hp _ => hp)
  have hi : W ×ˢ (S ×ˢ T) ⊆ {p : X × Y × Y | P p.1 p.2.1 p.2.2} :=
    fun _ hx => hx.1 _ hx.2.1 _ hx.2.2
  apply le_trans _ (measure_mono hi)
  rw [Measure.prod_prod,Measure.prod_prod]
  exact le_trans (mul_le_mul' hs ht) (le_mul_of_one_le_left' hm)

/-- Past corner. Use a half-open cube of side
one tenth the original side. -/
def corner (G : Y → EuclideanSpace ℝ (Fin n)) (v : Fin n → ℝ)
    (b : ℝ) (J : Set Y) := {y ∈ J | ∀ j, G y j ∈ Ico (v j) (v j+b/10)}

/-- Relative mass at a past corner. The lower bound
is independent of the scale of the ambient cube. -/
theorem Tests.corner_mass [IsFiniteMeasure ν] (h : Tests (ν.restrict J) G v b δ c D)
    {p : Fin n → ℝ} (hp : ∀ j, v j ≤ p j ∧ p j+b/10 ≤ v j+b)
    (hj : MeasurableSet J) (hn : 0 < n) (hb : 0 < b) (hd : δ ≤ b) :
    ENNReal.ofReal (c*(1/10)^n) ≤ pastMeasure ν J (corner G p b J) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : δ/(200*n) ≤ b/10 := by
    refine (div_le_div_of_nonneg_right hd (by positivity : 0 ≤ (200:ℝ)*n)).trans ?_
    exact div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
  have he := (h.bounds p _ hl hp).1
  rw [show b/10/b = 1/10 by field_simp,Measure.restrict_apply_univ] at he
  have hJ : 0 < ν J := by simpa using h.positive
  unfold pastMeasure
  rw [smul_apply,smul_eq_mul]
  have he' : ν.restrict J (corner G p b J) =
      ν.restrict J {y | ∀ j, G y j ∈ Ico (p j) (p j+b/10)} := by
    apply measure_congr
    filter_upwards [ae_restrict_mem hj] with y hy
    exact ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩
  rw [he']
  refine le_trans ?_ (mul_le_mul_right he _)
  rw [mul_comm _ (ν J),← mul_assoc,ENNReal.inv_mul_cancel hJ.ne' (measure_ne_top _ _),one_mul]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- A lower bound from opposite past corners. The
other coordinates together cost at most one hundredth of the main
scale. The affine approximation can cost a further tenth. -/
theorem large_circuit (i : Fin n) (hw : 0 < w) (hb : 0 < b) (hr : ρ = w*b)
    {x z : X} {y t : Y} (hx : (z,x) ∈ steps F i u b w)
    (hy : y ∈ corner G v b J) (ht : t ∈ corner G (fun j => v j + 9*b/10) b J)
    (he : |displacement s z x y t + inner ℝ (F x-F z) (G t-G y)| ≤ ρ/10) :
    ρ/2 ≤ |displacement s z x y t| := by
  have hq (j) : 8*b/10 ≤ |(G t-G y) j| ∧ |(G t-G y) j| ≤ b := by
    change 8*b/10 ≤ |G t j-G y j| ∧ |G t j-G y j| ≤ b
    have hu := hy.2 j
    have hv := ht.2 j
    dsimp only at hv
    rw [abs_of_nonneg (by linarith only [hu.2,hv.1,hb] : 0 ≤ G t j-G y j)]
    constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
  have hp : |(F x-F z) i| ∈ Icc w (w+w/100) :=
    directed_abs hw.le (show directed (u i) b w w (F z i) (F x i) from by simpa using hx i)
  have hs (j) (hj : j ≠ i) : |(F x-F z) j| ≤ w/(100*n) := by
    have h' : directed (u j) b (w/n) 0 (F z j) (F x j) := by simpa [hj] using hx j
    exact (directed_abs le_rfl h').2.trans_eq (by ring)
  have hi := (pairing hw hb hp hs (fun j => (hq j).2)).2 (hq i).1
  have hl := abs_sub (displacement s z x y t + inner ℝ (F x-F z) (G t-G y))
    (displacement s z x y t)
  rw [add_sub_cancel_left] at hl
  linarith only [hi,he,hl,hr,mul_pos hw hb]

/-- Displacement on the endpoint product. The two
past measures are normalized on the original past cube. -/
theorem large_mass [IsFiniteMeasure ν] (i : Fin n)
    (h : Tests (ν.restrict J) G v b δ c D) (hj : MeasurableSet J)
    (hw : 0 < w) (hb : 0 < b) (hd : δ ≤ b) (hr : ρ = w*b)
    (hc : 0 < c) (hl : l ≤ (c*(1/10)^n)^2) (hl' : l ≤ 1/2)
    {z : X} (hz : z ∈ I) (hm : μ univ = 1)
    (hx : ∀ᵐ x ∂μ, x ∈ I ∧ (z,x) ∈ steps F i u b w)
    (he : ∀ z ∈ I, ∀ x ∈ I, ∀ y ∈ J, ∀ t ∈ J,
      |displacement s z x y t + inner ℝ (F x-F z) (G t-G y)| ≤ ρ/10) :
    ENNReal.ofReal l ≤ (μ.prod ((pastMeasure ν J).prod (pastMeasure ν J)))
      {p | l*ρ ≤ |displacement s z p.1 p.2.1 p.2.2|} := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hs := h.corner_mass (p := v) (fun j => ⟨le_rfl, by linarith⟩) hj hn hb hd
  have ht := h.corner_mass (p := fun j => v j + 9*b/10) (fun j => by
    constructor <;> linarith) hj hn hb hd
  have hJ : 0 < ν J := by simpa using h.positive
  let _ : IsFiniteMeasure (pastMeasure ν J) := ⟨(past_mass hJ).trans_lt ENNReal.one_lt_top⟩
  have hh := ENNReal.ofReal_le_ofReal hl
  rw [sq,ENNReal.ofReal_mul (by positivity)] at hh
  refine hh.trans (past_pair (P := fun x y t => l*ρ ≤ |displacement s z x y t|) hm hs ht ?_)
  filter_upwards [hx] with x h'
  intro y hy t ht'
  have hi := large_circuit i hw hb hr h'.2 hy ht' (he z hz x h'.1 y hy.1 t ht'.1)
  exact le_trans (mul_le_mul_of_nonneg_right hl' (hr.symm ▸ (mul_pos hw hb).le))
    (by linarith only [hi])

end Flows.Framework.SectionCube
