module

public import Flows.Anosov.Records.RecordsUnitArc
public import Flows.Anosov.Sections.SectionHorizontal
public import Flows.Anosov.Sections.SectionArcRates
public import Flows.Anosov.Scales.ScalesBand
public import Flows.Anosov.RelativeMotion.RelativeChain

/-! # Width of a cell in disk coordinates -/

@[expose] public section
open Set Real Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Expansion for a short phase.
Obtain a positive lower bound on the unstable factor. -/
theorem shift_lower (A : Flow M) : ∃ D > 0, ∀ t : ℝ, |t| ≤ 2 → ∀ p, D ≤ A.un t p := by
  obtain ⟨B,c,hB,hc,h⟩ := A.forward_rate
  obtain ⟨a,_,ha⟩ := A.factor_lower A.unstable_line (fun s x v => (A.invariant s x v).2.mp) (-2)
  refine ⟨B * exp (-a),by positivity,?_⟩
  intro t ht p
  have hu : 0 ≤ t+2 := by linarith [(abs_le.mp ht).1]
  have hv := (le_mul_of_one_le_right hB.le (Real.one_le_exp_iff.mpr (mul_nonneg hc.le hu))).trans
    (h _ hu (A.act (-2) p))
  have hw : exp (-a) ≤ A.un (-2) p := by simpa [un] using ha 1 p
  have he := mul_le_mul hv hw (exp_pos _).le (A.factor_pos A.unstable_line _ _).le
  unfold un at he ⊢
  rwa [← A.factor_add A.unstable_line (fun s x v => (A.invariant s x v).2.mp),
    show t + 2 + -2 = t by ring] at he

/-- Comparison with the disk width.
Apply the coordinate estimate at the terminal time. -/
theorem cell_width (P : Parameters A) : ∃ H > 0, ∀ (I Q : ArcCell) (γ : ℝ → M),
    A.UnstableSegment γ I.left I.right → Q.closed ⊆ I.closed → ∀ n : ℕ, ∀ U : Passage.Box A,
    ∀ (R : Slice U n P.r) (S : Itinerary A n), R.Tracks P.s S → R.I = Q.closed →
    ∀ y ∈ R.J, (∀ z ∈ Q.closed, R.point z y = γ z) →
    Q.width (travelled A γ I.left n) ≤ H * |coord S.f n Q.right - coord S.f n Q.left| := by
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  obtain ⟨D,hD,hd⟩ := shift_lower A
  have hC' := zero_lt_one.trans_le hC
  refine ⟨C/D,by positivity,?_⟩
  rintro I Q γ hγ hi n U R S ⟨hU,hW,t,ht,h⟩ hI y hy hg
  have g : A.UnstableSegment γ Q.left Q.right :=
    ⟨Q.lt,fun z hz => hγ.smooth z (hi hz),fun z hz => hγ.tangent z (hi hz),
      fun z hz => hγ.positive z (hi hz)⟩
  let φ := A.act n ∘ γ
  have hf (z : ℝ) (hz : z ∈ Q.closed) :
      A.act t (φ z) ∈ (S.W n).outerBox ∧
      ((S.W n).b (A.act t (φ z))).1.1 = coord S.f n z := by
    obtain ⟨hu,he,_⟩ := h z (hI.ge hz) y hy
    rw [hg z hz] at hu he
    have hh := S.read hu le_rfl
    rw [hU,he] at hh
    have he' : A.act t (φ z) = A.act n (A.act t (γ z)) := by
      simp only [φ,Function.comp_apply,A.add,add_comm t]
    rw [he']
    exact ⟨hu.1 _ le_rfl,congrArg Prod.fst hh⟩
  have hx := left_mem_Icc.mpr Q.lt.le
  have hy' := right_mem_Icc.mpr Q.lt.le
  have hφ : A.UnstableSegment φ Q.left Q.right := g.transport n
  have hb := (hφ.transport t).horizontal_bound (S.W n).adapted
    (fun z hz => (hf z hz).1.1) (fun z hz => hc _ (hW n le_rfl) _ (hf z hz).1) hx hy' Q.lt
  obtain ⟨z,_,he⟩ := hφ.total t
  rw [Function.comp_apply,Function.comp_apply,(hf _ hy').2,(hf _ hx).2,
    (hφ.transport t).difference hx hy',he] at hb
  rw [ArcCell.width,travelled,(hγ.transport n).difference (hi hx) (hi hy'),
    div_mul_eq_mul_div,le_div_iff₀' hD]
  have hp := hφ.coord_strict hx hy' Q.lt
  rw [show A.arcCoord φ Q.left Q.left = 0 by simp [arcCoord]] at hp
  exact (mul_le_mul_of_nonneg_right (hd t ht (φ z)) hp.le).trans hb

end Flows.Anosov.Records
