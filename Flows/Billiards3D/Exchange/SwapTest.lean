import Flows.Billiards3D.Exchange.SwapLimit

/-! # Compare a finite exchange with the exact exchange in the cylinder -/

open Set Billiard3D Real MeasureTheory Metric
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature Orbit

variable {T : Table} {w u x y : Orbit T} {n : ℕ} {a b : Word T}

/-- Splice labels. -/
theorem splice_labels (hw : Matches a n w) (hu : Matches b n u) (i : ℤ)
    (hi : Inside (some n) i) : splice w u i = switched a b i := by
  rw [splice,switched,hw _ hi,hu _ hi]

/-- Permuted endpoints in the target chart.
Only the labels within the window enter the regularity conditions. -/
theorem crossed_range (hT : T.FiniteHorizon)
    (hw : Matches a n w) (hu : Matches b n u)
    (h : ∃ p, Crossed (some n) w u p) :
    (w.q (-(n:ℤ)),u.q n) ∈ endRange (switched a b) n := by
  obtain ⟨p,hp⟩ := h
  rw [endRange_eq hT]
  obtain ⟨hl,hr⟩ := hp.ends n rfl
  exact ⟨p,⟨fun i hi => by rw [← splice_labels hw hu i hi]; exact hp.sphere _ hi,
    hp.outgoing,hp.hit,hp.clear,hp.step⟩,Prod.ext hl hr⟩

/-- Swapped of positions. -/
theorem swapped_of_positions (hw : Matches a n w) (hu : Matches b n u)
    (hx : Matches (switched a b) n x) (hy : Matches (switched b a) n y)
    (h : (positions x n,positions y n) = permute (positions w n,positions u n)) :
    Swapped w u n x ∧ Swapped u w n y := by
  simp only [positions,permute,Prod.mk.injEq] at h
  exact ⟨⟨fun i hi => (hx i hi).trans (splice_labels hw hu i hi).symm,h.1.1,h.1.2⟩,
    ⟨fun i hi => (hy i hi).trans (splice_labels hu hw i hi).symm,h.2.1,h.2.2⟩⟩

end Flows.Billiards3D.Section.Polygon

namespace Flows.Billiards3D.Section.Coded
open Orbit Polygon Curvature

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z w u x : Orbit T} {β C lam B c ε : ℝ} {n₀ N n m : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- Middle canonical. -/
theorem middle_canonical {p : d.block.Domain} (he : d.block.point p = w.point S 0)
    (h₀ : w.ball 0 = z.ball 0) : Canonical z β n₀ N w := by
  have hq : w.InQ z β n₀ N := (cylinder_inQ d.horizon (S := S)).mp (he ▸
    (show d.block.point p ∈ cylinder S z β n₀ N from (d.block.chart p).property))
  obtain ⟨a,ha⟩ := agree_iff.mp hq.1
  have ht := (ha 0 (by simp)).2
  rw [h₀] at ht
  have hz : a = 0 := add_left_cancel (ht.symm.trans (add_zero _).symm)
  subst a
  exact ⟨fun i hi => Prod.ext (ha i hi).1.symm ((ha i hi).2.trans (add_zero _)).symm,hq.2⟩

/-- Middle agree. -/
theorem middle_agree {p : d.block.Domain} (he : d.block.point p = w.point S 0)
    (A : Set ℤ) : Agree (d.block.orbitAt p) w A :=
  (agree_of_point d.horizon (S := S) ((d.block.orbit_point p).trans he)).mono (subset_univ A)

/-- The two half-words determine the limiting point. -/
theorem middle_close (h : ∀ w u x y : Orbit T, Swapped w u n x →
    y.ball = splice w u → dist (x.point S 0) (y.point S 0) < ε)
    {p q : d.block.Domain} (hw : Canonical z β n₀ N w) (hu : Canonical z β n₀ N u)
    (he : d.block.point p = w.point S 0) (hf : d.block.point q = u.point S 0)
    (hx : Swapped w u n x) :
    dist (x.point S 0) (d.block.point (q.1,p.2)) < ε := by
  let r : d.block.Domain := (q.1,p.2)
  obtain ⟨y,hy,hr⟩ := (canonical_iff d.horizon (S := S) (z := z) (β := β) (n₀ := n₀)
    (N := N) (p := d.block.point r)).mp (d.block.chart r).property
  change dist _ (d.block.point r) < _
  rw [← hr]
  exact h _ _ _ _ hx (splice_of_halves hw hu hy
    ((d.middle_agree he _).symm.trans (((d.same_second p r).mp rfl).trans (d.middle_agree hr.symm _)))
    ((d.middle_agree hf _).symm.trans (((d.same_first q r).mp rfl).trans (d.middle_agree hr.symm _))))

/-- Word comparison for a model test.
Thus every regular extension at the exchanged endpoints lands in the thickened test. -/
theorem word_test
    (hc : ∀ w u : Orbit T, Canonical z β n₀ N w → Canonical z β n₀ N u →
      ∃ p, Crossed (some n) w u p)
    (hr : ∀ w u x y : Orbit T, Canonical z β n₀ N w → Canonical z β n₀ N u →
      Agree w u (Icc 0 m) → Swapped w u n x → Swapped u w n y →
      endDensity w n * endDensity u n ≤ (1+B*exp (-c*m)) * (endDensity x n * endDensity y n))
    (h : ∀ w u x y : Orbit T, Swapped w u n x →
      y.ball = splice w u → dist (x.point S 0) (y.point S 0) < ε)
    {E : Set (d.block.Domain × d.block.Domain)}
    (hE : ∀ p ∈ E, Agree (d.block.orbitAt p.1) (d.block.orbitAt p.2) (Icc 0 m))
    (s : Set (M × M)) (a b : Word T) (ha : a 0 = z.ball 0) (hb : b 0 = z.ball 0) :
    WordComparison a b n (1+B*exp (-c*m))
      (Prod.map S.project S.project ⁻¹' (d.block.points ''
        (Section.exchange ⁻¹' (d.block.points ⁻¹' s) ∩ E)))
      (Prod.map S.project S.project ⁻¹' thickening ε s) := by
  rintro w u hw hu ⟨p,⟨hs,hp⟩,he⟩
  have he₁ : d.block.point p.1 = w.point S 0 :=
    (congrArg Prod.fst he).trans (project_middle d.horizon S a w)
  have he₂ : d.block.point p.2 = u.point S 0 :=
    (congrArg Prod.snd he).trans (project_middle d.horizon S b u)
  have h₀ : Inside (some n) 0 := inside_iff.mpr (by simp)
  have h₁ := d.middle_canonical he₁ ((hw _ h₀).trans ha)
  have h₂ := d.middle_canonical he₂ ((hu _ h₀).trans hb)
  have h₃ := (d.middle_agree he₁ _).symm.trans ((hE p hp).trans (d.middle_agree he₂ _))
  refine ⟨crossed_range d.horizon hw hu (hc w u h₁ h₂),
    crossed_range d.horizon hu hw (hc u w h₂ h₁),?_⟩
  intro x y hx hy hxy
  obtain ⟨hx',hy'⟩ := swapped_of_positions hw hu hx hy hxy
  refine ⟨?_,hr w u x y h₁ h₂ h₃ hx' hy'⟩
  apply mem_thickening_iff.mpr
  refine ⟨d.block.points (Section.exchange p),hs,?_⟩
  rw [Prod.dist_eq]
  simp only [Prod.map_fst,Prod.map_snd,project_middle d.horizon]
  exact max_lt (d.middle_close h h₁ h₂ he₁ he₂ hx') (d.middle_close h h₂ h₁ he₂ he₁ hy')

end Flows.Billiards3D.Section.Coded
