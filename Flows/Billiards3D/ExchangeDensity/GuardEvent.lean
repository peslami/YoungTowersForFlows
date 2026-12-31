import Flows.Billiards3D.Minimizers.UniformConstants
import Flows.Billiards3D.ExchangeDensity.MeasureSwap
import Flows.Billiards3D.Endpoints.Clean
import Flows.Billiards3D.Endpoints.EndpointChart

/-! # A measurable domain for finite guards on the shifted collision section -/

open Set Billiard3D Real MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {o : Label T} {n : ℕ} {e α k : ℝ} {w : Orbit T}
local notation "X" => E3 × E3

namespace GuardChart

/-- Incidence computed using a prescribed sphere, including off the section. -/
def inc (o : Label T) (p : X) :=
  ⟪p.2,(T.radius o.1)⁻¹ • (p.1 - T.ctr o.1 o.2)⟫

/-- Clipping the line parameter gives a closed test for every fixed pair of labels. -/
def fixed (a b : Label T) (m : ℝ) : Set (X × X) :=
  {p | ‖p.1.1 - T.ctr a.1 a.2‖ = T.radius a.1 ∧
       ‖p.2.1 - T.ctr b.1 b.2‖ = T.radius b.1 ∧
       m ≤ T.radius a.1 ^ 2 * inc a p.1 ^ 2 ∧
       m ≤ T.radius b.1 ^ 2 * inc b p.2 ^ 2 ∧
       ∀ z : Label T, z ≠ a → z ≠ b → ∀ t : ℝ,
       m ≤ ‖p.1.1 + min (max 0 t) ‖p.2.1 - p.1.1‖ • p.1.2 -
         T.ctr z.1 z.2‖^2 - T.radius z.1 ^ 2}

theorem closed_fixed (a b : Label T) (m : ℝ) : IsClosed (fixed a b m) := by
  unfold fixed inc
  simp only [ofPred_and,ofPred_forall]
  refine (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_le continuous_const (by fun_prop)).inter
    ((isClosed_le continuous_const (by fun_prop)).inter ?_)))
  refine isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun t => ?_
  exact isClosed_le continuous_const (by fun_prop)

theorem fixed_iff (w : Orbit T) (i : ℤ) (m : ℝ) :
    (∃ a b : Label T, (w.col i,w.col (i+1)) ∈ fixed a b m) ↔ Margins w i m := by
  have hl : ‖(w.col (i+1)).1 - (w.col i).1‖ = w.length i := by
    change ‖w.q (i+1) - w.q i‖ = _
    rw [w.flight,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (w.length_pos i),
      w.v_unit,mul_one]
  constructor
  · rintro ⟨a,b,ha,hb,hs,hf,h⟩
    have he : w.ball i = a := Table.obstacle_unique (w.sphere i) ha
    have he' : w.ball (i+1) = b := Table.obstacle_unique (w.sphere (i+1)) hb
    subst a
    subst b
    refine ⟨hs,hf,?_⟩
    intro z hz hz' t ht
    have h' := h z hz hz' t
    dsimp only at h'
    rw [hl,max_eq_right ht.1,min_eq_left ht.2] at h'
    exact h'
  intro h
  refine ⟨w.ball i,w.ball (i+1),w.sphere _,w.sphere _,h.start,h.finish,?_⟩
  intro z hz hz' t
  dsimp only
  rw [hl]
  exact h.third z hz hz' _ ⟨le_min (le_max_left _ _) (w.length_pos i).le,min_le_right _ _⟩

theorem atIndex (T : Table) (i : ℤ) : Measurable fun p => Section.bilateral T p i := by
  cases i with
  | ofNat n => exact Table.measurable_F.iterate n
  | negSucc n =>
    exact Table.measurable_star.comp ((Table.measurable_F.iterate (n+1)).comp Table.measurable_star)

theorem atOrbit (w : Orbit T) (i : ℤ) : Section.bilateral T (w.col 0) i = w.col i := by
  cases i with
  | ofNat n =>
    change T.F^[n] (w.col 0) = w.col (n:ℤ)
    rw [w.iterate,zero_add]
  | negSucc n =>
    have h := w.rev.iterate 0 (n+1)
    simp only [Orbit.rev, neg_zero,zero_add] at h
    rw [Section.bilateral,h,Table.star_star (Table.MPos_subset_M (w.outgoing _))]
    rfl

/-- Both labels may vary from flight to flight. -/
def interval (T : Table) (l r : ℤ) (α k : ℝ) : Set X :=
  {p | ∀ i ∈ Ico l r, ∃ a b : Label T,
    (Section.bilateral T p i,Section.bilateral T p (i+1)) ∈ fixed a b (k*scale α i)}

theorem interval_meas (T : Table) (l r : ℤ) (α k : ℝ) :
    MeasurableSet (interval T l r α k) := by
  unfold interval
  simp only [ofPred_forall,ofPred_exists]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => ?_
  exact (closed_fixed a b _).measurableSet.preimage
    ((atIndex T i).prodMk (atIndex T (i+1)))

theorem interval_iff (l r : ℤ) :
    w.col 0 ∈ interval T l r α k ↔ Guarded w l r α k := by
  simp only [interval, mem_ofPred_eq, atOrbit, fixed_iff, Guarded]

end GuardChart

open GuardChart

/-- A Borel subset of the shifted section for one fixed central lift. -/
def guardEvent (o : Label T) (n : ℕ) (e α k : ℝ) : Set X :=
  unroll (fun _ => o) ⁻¹' (clearBoth T ∩
    {p : X | ‖p.1 - T.ctr o.1 o.2‖ = T.radius o.1} ∩
    {p : X | e ≤ inc o p} ∩ interval T (-n) 0 α k ∩ interval T 0 n α k)

theorem guardEvent_measurable (hT : T.FiniteHorizon) (o : Label T) (n : ℕ) (e α k : ℝ) :
    MeasurableSet (guardEvent o n e α k) := by
  have hu : Continuous (unroll (fun _ => o)) := by unfold unroll tshift flow0; fun_prop
  unfold guardEvent
  refine MeasurableSet.preimage ?_ hu.measurable
  refine ((((clear_meas hT).inter ?_).inter ?_).inter (interval_meas _ _ _ _ _)).inter
    (interval_meas _ _ _ _ _)
  · exact measurableSet_eq_fun (by fun_prop) measurable_const
  · exact measurableSet_le measurable_const (by unfold inc; fun_prop)

theorem guardEvent_over {p : X} (hT : T.FiniteHorizon) (hp : p ∈ guardEvent o n e α k) :
    overBall o p := by
  obtain ⟨w,hw⟩ := (clear_iff hT _).mp hp.1.1.1.1
  have ho : w.ball 0 = o := Table.obstacle_unique (w.sphere 0) (by rw [hw]; exact hp.1.1.1.2)
  refine ⟨w,ho,?_⟩
  rw [hw]
  have he : periodic w.ball = periodic (fun _ => o) := by
    funext x
    rw [periodic,ho]
    rfl
  rw [he,periodic_unroll]

theorem mem_guardEvent (hw : w.ball 0 = o) :
    midState w ∈ guardEvent o n e α k ↔
    e ≤ w.cosine 0 ∧ Guarded w (-n) 0 α k ∧ Guarded w 0 n α k := by
  have he : midState w = periodic (fun _ => o) (w.col 0) := by
    rw [midState,periodic,hw]
    rfl
  rw [guardEvent,mem_preimage,he,unroll_periodic]
  subst o
  simp only [mem_inter_iff,mem_ofPred_eq,orbit_clear,w.sphere,interval_iff,true_and,and_assoc]
  rfl

end Flows.Billiards3D.Section.Polygon
end
