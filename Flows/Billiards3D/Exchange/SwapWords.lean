import Flows.Billiards3D.Exchange.SwapFlux

/-! # Sum the endpoint comparison over the finite words -/

open Set Billiard3D Real MeasureTheory Function
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature

variable {T : Table} {z v : Word T} {n : ℕ} {A B : Set ((E3 × E3) × (E3 × E3))}

/-- A shared section point identifies the finite word.
The middle ball is given with its integer translation. -/
theorem window_labels (hT : T.FiniteHorizon) (h₀ : z 0 = v 0) {x : E3 × E3}
    (hz : x ∈ finiteWindow z n) (hv : x ∈ finiteWindow v n) :
    ∀ i : ℤ, Inside (some n) i → z i = v i := by
  obtain ⟨p,hp,rfl⟩ := hz
  obtain ⟨q,hq,he⟩ := hv
  have hh : q 0 = p 0 := by
    apply Function.LeftInverse.injective (unroll_periodic v)
    rw [he,periodic,periodic,h₀]
  have hm : q (-(n:ℤ)) = p (-(n:ℤ)) := strict_iterate_inj hT n
    (hq.outgoing _ (inside_left _)) (hp.outgoing _ (inside_left _))
    (by rw [hq.middle hT,hp.middle hT,hh])
  intro i hi
  have hc : q i = p i := by rw [← hq.record_eq hT hi,← hp.record_eq hT hi,hm]
  exact Table.onO_unique (show p i ∈ T.onO (z i) from hp.sphere i hi)
    (by rw [← hc]; exact hq.sphere i hi)

/-- Labels of a finite word with a prescribed middle ball.
Only the finite restriction contributes to the countable index. -/
def zeroIndex (n : ℕ) : Icc (-(n:ℤ)) (n:ℤ) := ⟨0,by simp⟩
/-- Pattern. -/
abbrev Pattern (o : Label T) (n : ℕ) :=
  {f : Icc (-(n:ℤ)) (n:ℤ) → Label T // f (zeroIndex n) = o}

variable {o : Label T}

/-- Restore. -/
def restore (f : Pattern o n) : Word T :=
  fun i => if h : i ∈ Icc (-(n:ℤ)) (n:ℤ) then f.val ⟨i,h⟩ else o

/-- Restore val. -/
theorem restore_val (f : Pattern o n) (i : Icc (-(n:ℤ)) (n:ℤ)) :
    restore f i = f.val i := dite_eq_left i.property

/-- Restore zero. -/
theorem restore_zero (f : Pattern o n) : restore f 0 = o :=
  (restore_val f (zeroIndex n)).trans f.property

/-- Restore cover. -/
theorem restore_cover (w : Orbit T) (hw : w.ball 0 = o) (n : ℕ) :
    ∃ f : Pattern o n, periodic w.ball (w.col 0) ∈ finiteWindow (restore f) n := by
  let f : Pattern o n := ⟨fun i => w.ball i,hw⟩
  have h : Matches (restore f) n w :=
    fun i hi => (restore_val f ⟨i,inside_iff.mp hi⟩).symm
  exact ⟨f,w.col,h.segment,by rw [periodic,periodic,restore_zero,hw]⟩

/-- Switched unique. -/
theorem switched_unique (hT : T.FiniteHorizon)
    {a b f g : Pattern o n} {x y : E3 × E3}
    (h₁ : x ∈ finiteWindow (switched (restore a) (restore b)) n)
    (h₂ : y ∈ finiteWindow (switched (restore b) (restore a)) n)
    (h₃ : x ∈ finiteWindow (switched (restore f) (restore g)) n)
    (h₄ : y ∈ finiteWindow (switched (restore g) (restore f)) n) :
    a = f ∧ b = g := by
  have h₅ := window_labels hT (by simp [switched,restore_zero]) h₁ h₃
  have h₆ := window_labels hT (by simp [switched,restore_zero]) h₂ h₄
  have h (i : Icc (-(n:ℤ)) (n:ℤ)) : a.val i = f.val i ∧ b.val i = g.val i := by
    have hu := h₅ i (inside_iff.mpr i.property)
    have hv := h₆ i (inside_iff.mpr i.property)
    by_cases hi : (i:ℤ) ≤ 0
    · simp only [switched,hi,ite_true,restore_val] at hu hv
      exact ⟨hu,hv⟩
    simp only [switched,hi,ite_false,restore_val] at hu hv
    exact ⟨hv,hu⟩
  exact ⟨Subtype.ext (funext fun i => (h i).1),Subtype.ext (funext fun i => (h i).2)⟩

/-- Lifted representatives over a fixed middle ball. -/
def overBall (o : Label T) (x : E3 × E3) :=
  ∃ w : Orbit T, w.ball 0 = o ∧ periodic w.ball (w.col 0) = x

/-- Sum over all prescribed pairs.
Every image pair belongs to at most one pair of exchanged words. -/
theorem sum_words (hT : T.FiniteHorizon) (hn : 0 < n) (F : ∀ z : Word T, EndFormula z n)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hc : ∀ᵐ p ∂(T.muFlat (offset T)).prod (T.muFlat (offset T)), p ∈ A →
      overBall o p.1 ∧ overBall o p.2)
    {K : ℝ} (h : ∀ z v : Word T, z 0 = o → v 0 = o → WordComparison z v n K A B) :
    let μ := (T.muFlat (offset T)).prod (T.muFlat (offset T))
    μ A ≤ ENNReal.ofReal K * μ B := by
  intro μ
  let I := Pattern o n × Pattern o n
  have : Countable I := by unfold I Pattern; infer_instance
  let U := fun j : I => A ∩ finiteWindow (restore j.1) n ×ˢ finiteWindow (restore j.2) n
  let W := fun j : I => finiteWindow (switched (restore j.1) (restore j.2)) n
  let V := fun j : I => B ∩ W j ×ˢ W j.swap
  have hs : μ A ≤ μ (⋃ j, U j) := by
    apply measure_mono_ae
    filter_upwards [hc] with p hp
    intro ha
    obtain ⟨⟨w,hw,he⟩,⟨u,hu,hf⟩⟩ := hp ha
    obtain ⟨a,h₁⟩ := restore_cover w hw n
    obtain ⟨b,h₂⟩ := restore_cover u hu n
    rw [he] at h₁
    rw [hf] at h₂
    exact mem_iUnion.mpr ⟨(a,b),ha,h₁,h₂⟩
  have hv : Pairwise (Disjoint on V) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro p ⟨_,ha,hb⟩ ⟨_,hf,hg⟩
    obtain ⟨he,he'⟩ := switched_unique hT ha hb hf hg
    exact hij (Prod.ext he he')
  have hm (j : I) : MeasurableSet (V j) :=
    hB.inter ((finiteWindow_measurable hT _ _).prod (finiteWindow_measurable hT _ _))
  have hb : (⋃ j, V j) ⊆ B := iUnion_subset (fun _ => inter_subset_left)
  have hl (j : I) : μ (U j) ≤ ENNReal.ofReal K * μ (V j) :=
    (h _ _ (restore_zero j.1) (restore_zero j.2)).measure hT hn (F _) (F _) (F _) (F _) hA hB
  refine hs.trans ((measure_iUnion_le _).trans ((tsum_le_tsum hl).trans ?_))
  rw [ENNReal.tsum_mul_left,← measure_iUnion hv hm]
  exact mul_le_mul_right (measure_mono hb) _


variable {M : Type} [MetricSpace M] [MeasurableSpace M]

/-- Project middle. -/
theorem project_middle (hT : T.FiniteHorizon) (S : Projection T M)
    (z : Word T) (w : Orbit T) :
    S.project (periodic z (w.col 0)) = w.point S 0 := by
  have he := w.translate_point hT S (-(z 0).2) 0
  rwa [Orbit.point,(w.translate _).shifted hT] at he

/-- Multiplicity one over the projected section.
The cell normalization fixes the lattice shift at the middle collision. -/
theorem projected_lift (hT : T.FiniteHorizon) (S : Projection T M)
    (h : ∀ᵐ x ∂T.mu, x ∈ realized T) :
    ∀ᵐ p ∂T.muFlat (offset T), ∀ w : Orbit T, S.project p = w.point S 0 →
      periodic w.ball (w.col 0) = p := by
  have hc : ∀ᵐ x ∂T.mu, ∃ i : Fin T.k, x ∈ T.onO (i,0) := by
    apply Measure.ae_smul_measure
    rw [Table.cellMeasure,Measure.ae_sum_iff]
    intro i
    exact (Table.ae_outO (i,0)).mono fun x hx => ⟨i,hx.2⟩
  rw [Table.muFlat_eq (offset_separation hT) (offset_lt hT)]
  have hi : Function.Injective (flow0 (offset T) : E3 × E3 → E3 × E3) := by
    intro x y he
    have hh := congrArg (flow0 (-offset T)) he
    rwa [flow0_flow0,flow0_flow0,add_neg_cancel,flow0_zero',flow0_zero'] at hh
  apply ((continuous_flow0 _).measurableEmbedding hi).ae_map_iff.mpr
  filter_upwards [hc,h] with x hx hx'
  obtain ⟨i,hx⟩ := hx
  obtain ⟨u,rfl⟩ := hx'
  intro w hw
  have he : w.point S 0 = u.point S 0 := by
    exact hw.symm.trans (by rw [Orbit.point,u.shifted hT])
  obtain ⟨a,ha⟩ := Orbit.lift_unique hT he
  have h₁ := Table.onO_unique
    (show (w.translate a).col 0 ∈ T.onO ((w.translate a).ball 0) from (w.translate a).sphere 0)
    (show (w.translate a).col 0 ∈ T.onO (i,0) from by rw [ha]; exact hx)
  rw [Orbit.translate_ball] at h₁
  have h₂ : (w.ball 0).2 + a = 0 := congrArg Prod.snd h₁
  have h₃ : -(w.ball 0).2 = a := by rw [← neg_eq_iff_add_eq_zero.mpr h₂]
  rw [periodic,h₃,← ha]
  rfl
end Flows.Billiards3D.Section.Polygon
