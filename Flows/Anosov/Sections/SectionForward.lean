module

public import Flows.Anosov.Sections.SectionTransfer
public import Flows.Anosov.Sections.SectionReverseBox
public import Flows.Anosov.Sections.SectionLongTime

/-! # Selection of forward endpoints -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

/-- The two allowed endpoint intervals.
The enclosing interval on the other axis remains fixed throughout. -/
def EndBand (r : ℝ) (I : Set ℝ) := I = Icc (-2*r) (-r) ∨ I = Icc r (2*r)

/-- Both endpoint intervals lie in the outer interval. -/
theorem EndBand.bound {r x : ℝ} {I : Set ℝ} (h : EndBand r I)
    (hr : 0 < r) (hx : x ∈ I) : x ∈ Icc (-2*r) (2*r) := by
  rcases h with rfl|rfl <;> constructor <;> linarith [hx.1,hx.2]

/-- Late avoidance on each of the two initial arcs.
The threshold may depend on the radius coefficient and the chosen time. -/
def lateArcs (A : Flow M) (b : Chart M) :=
  ∀ B : ℝ, 0 < B → ∃ T a : ℝ, 0 < T ∧ 0 < a ∧ ∀ r : ℝ, 0 < r → r ≤ a →
    ∀ I, EndBand r I → ∃ x ∈ I, ∀ t, T ≤ t →
      A.act t (A.fromCenter b (x,0)) ∉ closedBall (disk b 0) (B*r)

/-- The outer interval product lies in the closed square. -/
theorem in_outer {r x y : ℝ} (hx : x ∈ Icc (-2*r) (2*r))
    (hy : y ∈ Icc (-2*r) (2*r)) : (x,y) ∈ closedBall (0:ℝ × ℝ) (2*r) := by
  simp only [mem_closedBall,Prod.dist_eq,Prod.fst_zero,Prod.snd_zero,Real.dist_eq,sub_zero]
  exact max_le (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩) (abs_le.mpr ⟨by linarith [hy.1],hy.2⟩)

/-- One full side from a point on the lifted arc.
The other coordinate ranges throughout the outer interval. -/
theorem forward_sides (hb : A.Adapted b) (h₀ : (0:Coordinates) ∈ b.target)
    (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0) (hl : A.lateArcs b) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → ∀ I, EndBand r I →
      ∃ x ∈ I, ∀ y ∈ Icc (-2*r) (2*r), ∀ t : ℝ, 0 < t →
        A.act t (disk b (x,y)) ∉ diskSquare b r := by
  obtain ⟨B,d,hB,hd,h⟩ := return_to_ball hb h₀
  obtain ⟨T,a,_,ha,hl'⟩ := hl B hB
  obtain ⟨c,hc,hc'⟩ := square_exclusion hb h₀ hp T
  refine ⟨min d (min a c),lt_min hd (lt_min ha hc),?_⟩
  intro r hr hr' I hi
  obtain ⟨rd,ra⟩ := le_min_iff.mp hr'
  obtain ⟨x,hx,hx'⟩ := hl' r hr (le_min_iff.mp ra).1 I hi
  refine ⟨x,hx,?_⟩
  intro y hy t ht hm
  have hh := in_outer (hi.bound hr hx) hy
  rcases le_total t T with ht'|ht'
  · exact hc' r hr (le_min_iff.mp ra).2 _ (mem_image_of_mem _ hh) t ⟨ht,ht'⟩ hm
  exact hx' t ht' (h r hr rd _ hh t ht.le hm)

end Flows.Anosov.Flow
