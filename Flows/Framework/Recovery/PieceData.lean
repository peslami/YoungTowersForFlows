module

public import Flows.Framework.Recovery.PastKernelIntegral

/-! # Height data for the localized recovery series -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework.Recovery
noncomputable section
variable {N k e : ℕ} {p : ℕ × ℕ} {A B C c q : ℝ}
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {U : ℕ → Z → ℝ → ℝ}

/-- Data for the shell expansion.
At additional return count zero use the initial mean. At each
positive count use the difference after one more return. -/
structure PieceData (μ : Measure Z) (U : ℕ → Z → ℝ → ℝ) (A B C c q : ℝ) : Prop where
  params : Parameters C c A B
  scale : 1 ≤ q
  measurable : ∀ j, Measurable (uncurry (U j))
  integrable : ∀ j, Integrable (uncurry (U j)) (μ.prod volume)
  finite : ∀ j, ∀ᵐ y ∂μ, MemLp (U j y) 2 volume
  size : ∀ j, Integrable (fun y => heightSize (U j y)) μ
  estimates : PieceBounds (pieceSize μ B ⌈A*q⌉₊ U) C c q B ⌈A*q⌉₊

/-- Section estimates at one label.
The same radius bounds every past at the assigned depth. -/
theorem PieceData.section_bounds (h : PieceData μ U A B C c q) (p : ℕ × ℕ) :
    let F := localized B ⌈A*q⌉₊ U p
    let R := (B*(A+1)+2)*(q+(place ⌈A*q⌉₊ p).1)
    1 ≤ R ∧ Measurable (uncurry F) ∧ Integrable (fun y => heightSize (F y)) μ ∧
    ∀ᵐ y ∂μ, MemLp (F y) 2 volume ∧ ∀ s, R ≤ |s| → F y s = 0 := by
  have hb := h.params.radius
  have ha := h.params.initial
  have hr : 1 ≤ q+(place ⌈A*q⌉₊ p).1 := h.scale.trans (le_add_of_nonneg_right (by positivity))
  let r := B*((⌈A*q⌉₊ : ℝ)+p.1)
  have hg := (HeightPartition.smooth r p.2).continuous.measurable
  have hf (j) : ∀ᵐ y ∂μ, ∃ K, HeightBound (U j y) K :=
    (h.finite j).mono fun _ hy => ⟨_,height_of_memLp hy⟩
  refine ⟨one_le_mul_of_one_le_of_one_le (by nlinarith) hr,
    (hg.comp measurable_snd).mul (h.measurable _),
    (localized_size hb.le _ h.measurable hf h.size p).1,?_⟩
  filter_upwards [h.finite p.1] with y hy
  refine ⟨(SobolevLine.bounded_mul hy hg zero_le_one ?_).1,h.params.localized_support h.scale U p y⟩
  intro s
  obtain ⟨hl,hu⟩ := HeightPartition.range_piece (show 0 ≤ r by unfold r; positivity) p.2 s
  rwa [abs_of_nonneg hl]

/-- Height functions at the grouped labels.
Fill every unused label with the zero function. -/
def groupedHeight (A B q : ℝ) (U : ℕ → Z → ℝ → ℝ) :=
  grouped ⌈A*q⌉₊ 0 (localized B ⌈A*q⌉₊ U)

omit [MeasurableSpace Z] in
/-- Evaluation at grouped labels.
Any evaluation vanishing on the zero family commutes with
assignment of the localized pieces to their depths. -/
theorem grouped_eval (A B q : ℝ) (U : ℕ → Z → ℝ → ℝ)
    (E : (Z → ℝ → ℝ) → ℝ) (hz : E 0 = 0) (k e : ℕ) :
    E (groupedHeight A B q U k e) =
      grouped ⌈A*q⌉₊ 0 (fun p => E (localized B ⌈A*q⌉₊ U p)) k e := by
  unfold groupedHeight
  by_cases h : (k,e) ∈ range (place ⌈A*q⌉₊)
  · obtain ⟨p,hp⟩ := h
    have he := congrArg E (assigned ⌈A*q⌉₊ 0 (localized B ⌈A*q⌉₊ U) p)
    rw [hp] at he
    rw [he]
    simpa only [hp] using (assigned ⌈A*q⌉₊ 0 (fun p => E (localized B ⌈A*q⌉₊ U p)) p).symm
  rw [unused _ _ h,unused _ _ h,hz]

/-- Grouped norm estimate.
The unused labels do not change the sum of the norms. -/
theorem PieceData.grouped_norm (h : PieceData μ U A B C c q) (k : ℕ) :
    level μ (fun k e y => heightSize (groupedHeight A B q U k e y)) k ≤
      C*Real.exp c*(4/c)*Real.exp (-(c/4)*(q+k)) := by
  refine le_trans (le_of_eq ?_) (h.params.group_le h.scale h.estimates k)
  apply Finset.sum_congr rfl
  intro e _
  exact grouped_eval A B q U (fun F => ∫ y, heightSize (F y) ∂μ)
    (by simp [heightSize]) k e

end
end Flows.Framework.Recovery
