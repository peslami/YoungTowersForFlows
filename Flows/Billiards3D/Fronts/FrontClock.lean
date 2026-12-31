import Flows.Billiards3D.Fronts.FrontGrazing
import Billiard3D.Coupling.Counts
import Billiard3D.Coupling.GrowChain

/-! # Collision counts and the common physical duration -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {w : WParams} {k : ℕ} {C B : ℝ}
  {ℓ m : StdPair} {G : Coll}

/-- Front height. -/
def height (T : Table) (P : Params) (ℓ : StdPair) (u : E2) :=
  T.back (ℓ.phase u) - P.sf

/-- Return time and its sums on the shifted section. -/
def roof (T : Table) (P : Params) (x : E3 × E3) := T.tau1 x + P.sf

/-- Elapsed. -/
def elapsed (T : Table) (P : Params) (n : ℕ) (x : E3 × E3) :=
  ∑ i ∈ Finset.range n, roof T P ((T.Fb P.sf)^[i] x)

/-- Roof bounds. -/
theorem roof_bounds (hT : T.Adm P) {x} (hx : x ∈ T.Sigma P.sf) :
    P.τmin ≤ roof T P x ∧ roof T P x ≤ P.τmax := by
  obtain ⟨z,hz,rfl⟩ := hx
  have h := hT.const.flight z (Table.M_subset_Omega hz)
  rw [roof, hT.const.sep.flow_eq P.sf_lt_τmin hz, Table.tau1_flow0 P.sf_pos.le (hT.const.sep.not_colBy hz P.sf_lt_τmin) h.1,
    sub_add_cancel]
  exact ⟨hT.const.sep.le_tau1 hz h.1,h.2⟩

/-- Elapsed bounds. -/
theorem elapsed_bounds (hT : T.Adm P) {x} (hx : x ∈ T.Sigma P.sf) (n : ℕ) :
    n * P.τmin ≤ elapsed T P n x ∧ elapsed T P n x ≤ n * P.τmax := by
  have mem (i : ℕ) : (T.Fb P.sf)^[i] x ∈ T.Sigma P.sf := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact (hT.Fb_eq ih).2
  unfold elapsed
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => (roof_bounds hT (mem i)).1)
  · simpa using Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => (roof_bounds hT (mem i)).2)

/-- Height bounds. -/
theorem height_bounds (hT : T.Adm P) (h : T.IsPair P ℓ) {u} (hu : u ∈ ℓ.D) :
    height T P ℓ u ∈ Icc 0 P.τmax := by
  obtain ⟨h1,h2,_⟩ := h.flat_point hT hu
  exact ⟨sub_nonneg.mpr h1, (sub_le_self _ P.sf_pos.le).trans h2⟩

/-- Collision clock. -/
private theorem collision_clock (hT : T.Adm P) (h : T.HasPast P ℓ)
    {u v : E2} {t : ℝ} (hc : T.IsChild P ℓ t m) (hm : P.IsGenStdPairOf T m)
    (hu : u ∈ ℓ.D) (hv : v ∈ m.D) (he : m.phase v = T.flow t (ℓ.phase u))
    (hit : T.ColBy (ℓ.phase u) t) :
    roof T P (T.xf P.sf ℓ.toStdGraph u) + height T P m v = height T P ℓ u + t := by
  obtain ⟨i,z,D,st,sub⟩ := hc.exists_starStep hT
  obtain ⟨u',hu',e⟩ := sub v hv
  obtain rfl := st.eq_of_flow_eq hu' hu (he.symm.trans e)
  have hb := (st.child_col hm sub hv hu' he hit).2.back_eq P.sf_pos
  obtain ⟨y,hy,hf,hp,hn,hl⟩ := h.base hu
  have hcol := hT.hasCol hy
  have ht := Table.tau1_flow0 (P.sf_pos.le.trans hl) hn hcol
  rw [← hp] at ht
  rw [roof, hf, Table.tau1_flow0 P.sf_pos.le (fun k => hn (k.mono hl)) hcol,
    height, height, hb]
  linarith

/-- Follow every step, including steps with no collision. Each cut has a
single collision count and duration shared by all its points. -/
private theorem history (hT : T.Adm P) (h : T.HasPast P ℓ) {t : ℝ}
    (hd : T.Descends P ℓ t m) (hm : P.IsGenStdPairOf T m) :
    T.HasPast P m ∧ ∃ (n : ℕ) (Y : E2 → E2), ∀ v ∈ m.D,
      Y v ∈ ℓ.D ∧ m.phase v = T.flow t (ℓ.phase (Y v)) ∧
      T.xf P.sf m.toStdGraph v = (T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph (Y v)) ∧
      elapsed T P n (T.xf P.sf ℓ.toStdGraph (Y v)) + height T P m v =
        height T P ℓ (Y v) + t := by
  induction hd with
  | refl =>
    refine ⟨h,0,id,fun v hv => ⟨hv,(Table.flow_zero _).symm,rfl,?_⟩⟩
    simp [elapsed]
  | @child s t l m hd hc ih =>
    obtain ⟨hp,n,Y,hy⟩ := ih hc.gen
    obtain ⟨hp',ht,X,hX,_⟩ := hc.exists_back hT hp hm
    have ph (v) (hv : v ∈ m.D) : m.phase v = T.flow (s+t) (ℓ.phase (Y (X v))) := by
      rw [(hX v hv).2,(hy _ (hX v hv).1).2.1,
        Table.flow_add_const hT.const (x := ℓ.phase _) (ℓ.norm_vel _) hd.time_nonneg ht]
    rcases hc.cases hT with free | hit
    · refine ⟨hp',n,Y ∘ X,fun v hv => ?_⟩
      obtain ⟨hv',he⟩ := hX v hv
      have hf := free v hv _ hv' he
      obtain ⟨hu,_,hs,ha⟩ := hy _ hv'
      obtain ⟨w,Θ,hw⟩ := hp.past _ hv'
      have hb := (hw.free_flight P.sf_pos.le ht hf).back_eq P.sf_pos
      rw [← Table.flow_eq_flow0 hf, ← he] at hb
      rcases hp.flat_child hT hc hm hv hv' he with ⟨_,e,_⟩ | ⟨k,_⟩
      · refine ⟨hu,ph v hv,e.trans hs,?_⟩
        simp only [Function.comp_apply, height] at ha ⊢
        linarith
      · exact (hf k).elim
    · refine ⟨hp',n+1,Y ∘ X,fun v hv => ?_⟩
      obtain ⟨hv',he⟩ := hX v hv
      have hf := hit v hv _ hv' he
      obtain ⟨hu,_,hs,ha⟩ := hy _ hv'
      rcases hp.flat_child hT hc hm hv hv' he with ⟨k,_⟩ | ⟨_,e,_⟩
      · exact (k hf).elim
      refine ⟨hu,ph v hv,?_,?_⟩
      · rw [e,hs,Function.iterate_succ_apply']; rfl
      · have hb := collision_clock hT hp hc hm hv' hv he hf
        simp only [Function.comp_apply,elapsed,Finset.sum_range_succ,← hs] at ha ⊢
        linarith

/-- Elapsed time of the actual descent.
The count determined by the history equals the prescribed count, even
if a particular point is periodic. Use CCL's exclusion of a common period. -/
theorem ancestor_descent_clock (hT : T.Adm P) (h : T.IsPair P ℓ) (hm : T.IsPair P m)
    {n : ℕ} (ha : T.IsAncestor P n ℓ m) {Y} (hy : T.BackTo P n Y ℓ m) :
    ∃ t, T.Descends P ℓ t m ∧ 0 ≤ t ∧ t ≤ (n+1 : ℝ) * P.τmax ∧ ∀ v ∈ m.D,
      m.phase v = T.flow t (ℓ.phase (Y v)) ∧
      elapsed T P n (T.xf P.sf ℓ.toStdGraph (Y v)) + height T P m v =
        height T P ℓ (Y v) + t := by
  obtain ⟨t,hd,hor⟩ := ha
  obtain ⟨_,q,Z,hz⟩ := history hT (h.hasPast hT) hd hm.std.isGen
  have mem (u) (hu : u ∈ ℓ.D) : ℓ.phase u ∈ T.Omega := by
    obtain ⟨w,hw,_,e,hn,hl⟩ := (h.hasPast hT).base hu
    rw [e]
    exact Table.flow0_mem_Omega (Table.M_subset_Omega (Table.MPos_subset_M hw))
      (P.sf_pos.le.trans hl) hn
  have p (v) (hv : v ∈ m.D) : T.xf P.sf m.toStdGraph v =
      (T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph (Z v)) := by
    obtain ⟨u,hu,e,k⟩ := hor v hv
    have eq := ℓ.phase_injective (hT.flow_inj (mem u hu) (mem _ (hz v hv).1)
      hd.time_nonneg (e.symm.trans (hz v hv).2.1))
    rw [← eq,k]
  obtain rfl : q = n := by
    rcases lt_trichotomy q n with lt | eq | gt
    · exact (hm.not_periodic hT (p := n-q) (by omega) fun v hv => by
        conv_lhs => rw [(hz v hv).2.2.1]
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel lt.le,← p v hv]).elim
    · exact eq
    · exact (hm.not_periodic hT (p := q-n) (by omega) fun v hv => by
        conv_lhs => rw [p v hv]
        rw [← Function.iterate_add_apply,Nat.sub_add_cancel gt.le,← (hz v hv).2.2.1]).elim
  refine ⟨t,hd,hd.time_nonneg,?_,fun v hv => ?_⟩
  · have hv : (0:E2) ∈ m.D := hm.std.isGen.graph.zero_mem
    have hu := (hz 0 hv).1
    have hb := (elapsed_bounds hT (h.flat_point hT hu).2.2.1 q).2
    linarith [(hz 0 hv).2.2.2,(height_bounds hT hm hv).2,(height_bounds hT h hu).1]
  · have eq := h.eq_of_xf_eq hT (hy v hv).1 (hz v hv).1
      (h.eq_of_iterate hT (hy v hv).1 (hz v hv).1 ((hy v hv).2.1.symm.trans (p v hv)))
    rw [eq]
    exact ⟨(hz v hv).2.1,(hz v hv).2.2.2⟩

/-- Time bounds from the ancestry of a chart. -/
theorem ancestor_clock (hT : T.Adm P) (h : T.IsPair P ℓ) (hm : T.IsPair P m)
    {n : ℕ} (ha : T.IsAncestor P n ℓ m) {Y} (hy : T.BackTo P n Y ℓ m) :
    ∃ t, 0 ≤ t ∧ t ≤ (n+1 : ℝ) * P.τmax ∧ ∀ v ∈ m.D,
      m.phase v = T.flow t (ℓ.phase (Y v)) ∧
      elapsed T P n (T.xf P.sf ℓ.toStdGraph (Y v)) + height T P m v =
        height T P ℓ (Y v) + t := by
  obtain ⟨t,_,ht⟩ := ancestor_descent_clock hT h hm ha hy
  exact ⟨t,ht⟩

end Flows.Billiards3D.Front
