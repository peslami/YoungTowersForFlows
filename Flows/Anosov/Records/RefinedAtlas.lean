module

public import Flows.Anosov.Records.ScalesDirection

/-! # A common finite atlas for the cutoff visit estimates -/

@[expose] public section
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Restricted flow box.
Keep the labels and clock of the original disk. Intersecting the open
square with the original labels permits centers near the edge. -/
structure Subbox (A : Flow M) where
  U : Passage.Box A
  center : M
  inside : center ∈ U.core
  radius : ℝ
  pos : 0 < radius

namespace Subbox

/-- Restricted coordinates.
Each label lies in the corresponding interval of the smaller disk. -/
def interval (D : Subbox A) (x : ℝ) : Set ℝ :=
  ball (0:ℝ) D.U.r ∩ ball x D.radius

/-- Open flow box.
The time coordinate ranges over the full height of the original core. -/
def carrier (D : Subbox A) : Set M :=
  D.U.core ∩ D.U.b ⁻¹' {z | z.1 ∈ ball (D.U.b D.center).1 D.radius}

/-- Coordinate membership.
The two labels vary independently of one another and of the height. -/
theorem mem_carrier (D : Subbox A) (p : M) :
    p ∈ D.carrier ↔ p ∈ D.U.b.source ∧
      (D.U.b p).1.1 ∈ D.interval (D.U.b D.center).1.1 ∧
      (D.U.b p).1.2 ∈ D.interval (D.U.b D.center).1.2 ∧
      (D.U.b p).2 ∈ ball (0:ℝ) D.U.r := by
  change (p ∈ D.U.b.source ∧ D.U.b p ∈ ball (0:Coordinates) D.U.r) ∧
      (D.U.b p).1 ∈ ball (D.U.b D.center).1 D.radius ↔ _
  simp only [interval,mem_inter_iff,mem_ball,Prod.dist_eq,max_lt_iff,Prod.fst_zero,Prod.snd_zero]
  tauto

/-- Full rectangular image.
Every allowed pair of labels is realized at every allowed height. -/
theorem image_carrier (D : Subbox A) :
    D.U.b '' D.carrier =
      (D.interval (D.U.b D.center).1.1 ×ˢ D.interval (D.U.b D.center).1.2) ×ˢ
        ball (0:ℝ) D.U.r := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨_,hx,hy,ht⟩ := (D.mem_carrier p).mp hp
    exact ⟨⟨hx,hy⟩,ht⟩
  rintro ⟨⟨hx,hy⟩,ht⟩
  have hz : z ∈ ball (0:Coordinates) D.U.r := by
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
    exact ⟨⟨mem_ball.mp hx.1,mem_ball.mp hy.1⟩,mem_ball.mp ht⟩
  have hm := D.U.outer (closedBall_subset_closedBall
    (by linarith [D.U.pos] : D.U.r ≤ 2*D.U.r) (ball_subset_closedBall hz))
  refine ⟨D.U.b.symm z,(D.mem_carrier _).mpr ⟨D.U.b.map_target hm,?_⟩,D.U.b.right_inv hm⟩
  rw [D.U.b.right_inv hm]
  exact ⟨hx,hy,ht⟩

/-- Openness and center. -/
theorem neighborhood (D : Subbox A) : IsOpen D.carrier ∧ D.center ∈ D.carrier := by
  refine ⟨?_,D.inside,mem_ball_self D.pos⟩
  have ho := D.U.b.isOpen_inter_preimage
    (isOpen_ball.preimage (continuous_fst :
      Continuous (Prod.fst : Coordinates → ℝ × ℝ)) :
      IsOpen (Prod.fst ⁻¹' ball (D.U.b D.center).1 D.radius))
  have h := D.U.toWindow.open_core.inter ho
  unfold carrier
  rw [show D.U.core ∩ D.U.b ⁻¹' {z | z.1 ∈ ball (D.U.b D.center).1 D.radius} =
    D.U.core ∩ (D.U.b.source ∩ (Prod.fst ∘ D.U.b) ⁻¹' ball (D.U.b D.center).1 D.radius) by
      ext p
      exact ⟨fun hp => ⟨hp.1,hp.1.1,hp.2⟩,fun hp => ⟨hp.1,hp.2.2⟩⟩]
  exact h

/-- A uniform bound on each subinterval. -/
theorem within {D : Subbox A} {x y e : ℝ} {I : Set ℝ} (he : 2*D.radius < e)
    (hi : I ⊆ D.interval x) (hy : y ∈ I) :
    I ⊆ ball (0:ℝ) D.U.r ∧ I ⊆ ball y e := by
  refine ⟨fun _ h => (hi h).1,?_⟩
  intro z hz
  exact mem_ball.mpr ((dist_triangle_right z y x).trans_lt
    ((add_lt_add (mem_ball.mp (hi hz).2) (mem_ball.mp (hi hy).2)).trans (by linarith)))

end Subbox

variable [MeasurableSpace M] {μ : Measure M} {V : Volume M} {δ L : ℝ}
    {P : Parameters A} {v : Reference A V} {B : ∀ U ∈ P.s, MeasuredBox μ U}

/-- For Proposition 12.6. Uniform choice of the distinguished boxes.
Select a finite atlas first. Every subrectangle of its disks and every
reference point in the corresponding core use the same visit type.
The label measures are the two normalized marginals of the selected
rectangle. The measures on triples are common to all small weights. -/
theorem CutoffDisplacements.refined (h : CutoffDisplacements v δ L P B)
    (hc : InitialCover P L) :
    ∃ s : Finset (Subbox A), (∀ p, ∃ D ∈ s, p ∈ D.carrier) ∧
      ∀ D ∈ s, IsOpen D.carrier ∧ ∃ hU : D.U ∈ P.s,
      ∀ (I : ArcCell) (a d p q : ℝ), a < d → p < q → Icc p q ⊆ Icc a d →
      I.closed ⊆ D.interval (D.U.b D.center).1.1 →
      Icc a d ⊆ D.interval (D.U.b D.center).1.2 →
      ∀ z ∈ D.carrier,
      let x := (D.U.b z).1.1
      let y := (D.U.b z).1.2
      let t := referenceTime D.U z
      x ∈ I.closed → y ∈ Icc p q →
      let F := signed (divergence v) δ true
      let γ := fun r => strong (outer_origin D.U) ((r,y),t)
      let ν := firstMarginal (B D.U hU).m I.closed (Icc p q) I.closed
      let σ := secondMarginal (B D.U hU).m I.closed (Icc p q) (Icc p q)
      γ x = z ∧
      ∀ K : ℝ≥0, ∀ φ : ℝ → ℝ, Cutoff K φ → (∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) →
      ∃ C₀ > 0, ∀ c ≥ C₀, ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) →
      tsupport χ ⊆ D.carrier →
      let X := fun r => (D.U.b r).1.1
      MapsTo X (tsupport χ) (interior I.closed) →
      let Z := X '' (tsupport χ ∩ {w | improper A F w ≤ ENNReal.ofReal c})
      IsCompact Z ∧ X '' {w | 0 < visits A F χ φ w} ⊆ Z ∧
        ∀ a₀ > 0, a₀ < (∫ w, visits A F χ φ w ∂μ)/3 →
          Displacements (A.coefficients D.U.b).time I.closed (Icc a d) Z ν σ
            (fun ε => realWeight A (visits A F χ φ) a₀ ε γ) := by
  classical
  let := A.compact
  obtain ⟨e,he,hh⟩ := h 1
  choose U hU hL hz using hc
  let W (z : M) : Subbox A := ⟨U z,z,hz z,e/3,by positivity⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun z => (W z).carrier)
    (fun z => (W z).neighborhood.1) (fun z _ => mem_iUnion.mpr ⟨z,(W z).neighborhood.2⟩)
  refine ⟨s.image W,?_,?_⟩
  · intro p
    obtain ⟨z,hz',hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
    exact ⟨W z,Finset.mem_image_of_mem W hz',hp⟩
  intro D hD
  obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hD
  refine ⟨(W o).neighborhood.1,hU o,?_⟩
  intro I a d p q had hpq hj hI hJ z hZ x y t hx hy F γ ν σ
  have hr : 2*(W o).radius < e := by change 2*(e/3) < e; linarith
  obtain ⟨hi,hi'⟩ := Subbox.within hr hI hx
  obtain ⟨hj₁,hj₂⟩ := Subbox.within hr hJ (hj hy)
  obtain ⟨_,_,ht,hγ⟩ := through_core hZ.1
  refine ⟨hγ,?_⟩
  intro K φ hφ h₀
  obtain ⟨C,hC,hc'⟩ := hh (U o) (hU o) (hL o) t I x y a d p q had hpq hj ht
    hx (hj hy) hi hj₁ hi' hj₂ K φ hφ h₀
  refine ⟨C,hC,?_⟩
  intro c hc χ hχ hG hs' X hX Z
  obtain ⟨h₁,h₂,h₃⟩ := hc' c hc χ hχ hG (fun _ h => (hs' h).1)
  exact ⟨h₁,h₂,h₃ (image_subset_iff.mpr fun _ h => hX h.1)⟩

end Flows.Anosov.Records
