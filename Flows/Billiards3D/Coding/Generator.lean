import Flows.Billiards3D.Coding.Measurability
/-! # Generation on the regular central section -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {x y : X}

/-- Relative lattice increments fix all lifted labels up to one translation. -/
theorem agree_of_code (hT : T.FiniteHorizon) (h : code hT (w.col 0) = code hT (u.col 0)) :
    Agree w u univ := by
  rw [code_col,code_col] at h
  have hv (i : ℤ) : mark w i = mark u i := congrArg Subtype.val (congrFun h i)
  let d (i : ℤ) := (u.ball i).2 - (w.ball i).2
  have step (i : ℤ) : d (i+1) = d i := by
    have he : latticeIncrement w i = latticeIncrement u i := congrArg (fun b => b.2.2) (hv i)
    unfold latticeIncrement at he
    unfold d
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact he.symm
  have hd (j : ℤ) : d j = d 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (step _).trans ih
    | pred i ih =>
      have g := step (-(i:ℤ)-1)
      rw [sub_add_cancel] at g
      exact g.symm.trans ih
  have hh (i : ℤ) := congrArg Prod.fst (hv i).symm
  exact agree_iff.mpr ⟨d 0, fun i _ => ⟨hh i,
    by rw [← hd i]; exact (add_sub_cancel _ _).symm⟩⟩

def base (T : Table) := clearBoth T ∩ Central T

theorem base_meas (hT : T.FiniteHorizon) : MeasurableSet (base T) :=
  (clear_meas hT).inter (MeasurableSet.iUnion fun _ => Table.measurableSet_onO _)

theorem base_ae (hT : T.FiniteHorizon) : ∀ᵐ x ∂T.mu, x ∈ base T :=
  ((ae_orbit hT).mono fun x hx => (clear_iff hT x).mpr hx).and (central_ae hT)

theorem code_inj (hT : T.FiniteHorizon) : InjOn (code hT) (base T) := by
  intro x hx y hy h
  obtain ⟨w,rfl⟩ := (clear_iff hT x).mp hx.1
  obtain ⟨u,rfl⟩ := (clear_iff hT y).mp hy.1
  obtain ⟨a,ha⟩ := (agree_of_code hT h).unique hT
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy.2
  rw [ha] at hj
  have e : (i,0+a) = (j,(0 : Fin 3 → ℤ)) := Table.obstacle_unique (Visibility.on_lift hi a) hj
  have ea : a = 0 := by simpa using congrArg Prod.snd e
  rw [ha,ea]
  simp [tshift,lattice_zero]

/-- Every measurable set has a representative in the code algebra modulo
the normalized central measure. -/
theorem recover (hT : T.FiniteHorizon) {A : Set (X)} (hm : MeasurableSet A) :
    ∃ S : Set (ℤ → Alphabet T), MeasurableSet S ∧ code hT ⁻¹' S =ᵐ[T.mu] A := by
  refine ⟨code hT '' (A ∩ base T),
    (hm.inter (base_meas hT)).image_of_measurable_injOn (code_meas hT)
      ((code_inj hT).mono inter_subset_right),?_⟩
  filter_upwards [base_ae hT] with x hx
  constructor
  · rintro ⟨y,hy,he⟩
    exact (code_inj hT hy.2 hx he) ▸ hy.1
  exact fun h => ⟨x,⟨h,hx⟩,rfl⟩

end Flows.Billiards3D.Section.Polygon.Coding
end
