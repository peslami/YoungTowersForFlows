import Flows.Billiards3D.Transport.EndLocalWeighted
import Flows.Billiards3D.Rotation.RotationOrbitSupport

/-! # Compact sections compatible with retained returns -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "D" => E2 × ℝ
variable {T : Table} {P : Params} {F : Plane} {τ : E2 → ℝ} {g : E2 → E2}
    {z a : E2} {d e ε θ t σ : ℝ} {n : ℕ} {K B : Set J} {initial : Bool}

/-- Restriction of a section. -/
theorem slice_subset (h : EndLocal.Slice T P initial t σ K) (hs : B ⊆ K) :
    EndLocal.Slice T P initial t σ B := by
  cases initial
  · exact fun y hy => h y (hs hy)
  obtain ⟨v,u,hv,hk⟩ := h
  exact ⟨v,u,hv,fun y hy => hk y (hs hy)⟩

/-- Return from the closure of a section.
Near a retained point the cutoff stays nonzero within the section,
and the return agrees there with a continuous map. -/
theorem closure_step (ha : T.Adm P) (h : EndLocal.Slice T P initial t σ (closure K))
    (hs : σ ∈ Ioc (0:ℝ) (1/2))
    (hk : ∀ y ∈ K, globalCut T P σ y.1 ≠ 0 → (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) ∈ B)
    {y : J} (hy : y ∈ closure K) (hc : globalCut T P σ y.1 ≠ 0) :
    (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) ∈ closure B := by
  obtain ⟨f,hf,he⟩ := wall_matches h ha hs hy
  obtain ⟨q,hq,hg⟩ := h.extension ha hs ⟨hy,subset_closure ⟨hy,hc⟩⟩
  have hn : f y ≠ 0 := (he.self_of_nhdsWithin hy).1.trans_ne hc
  rw [← (hg.self_of_nhdsWithin hy hc).1]
  refine mem_closure_of_frequently_of_tendsto ?_ hq.continuousAt
  apply (((mem_closure_iff_frequently.mp hy).and_eventually
    (hf.continuousAt.eventually_ne hn)).and_eventually
      (eventually_nhdsWithin_iff.mp (he.and hg))).mono
  rintro w ⟨⟨hw,hfw⟩,hh⟩
  obtain ⟨h₁,h₂⟩ := hh (subset_closure hw)
  have hw' : globalCut T P σ w.1 ≠ 0 := h₁.1.symm.trans_ne hfw
  rw [(h₂ hw').1]
  exact hk w hw hw'

/-- Lifted section with the preceding cutoff.
The time translation is allowed throughout the closed interval. -/
def liftedSection (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z : E2) (d e θ : ℝ) (n : ℕ) : Set J :=
  {y | ∃ a : E2, ‖a‖ ≤ e ∧ ∃ p : D,
    (0 < n → χ T P F τ g z a d e θ (n-1) p ≠ 0) ∧
    ∃ s : ℝ, |s| ≤ d ∧ y = liftLabel T P F τ g z a d n p s}

/-- The same time translation at consecutive returns. -/
theorem lift_step (ha : T.Adm P) (hd : 0 < d) (hε : 0 < ε)
    (hgeo : OrbitMargin T P F τ g z d e ε) (hb : ‖a‖ ≤ e) (n : ℕ) (p : D) (s : ℝ) :
    let y := liftLabel T P F τ g z a d n p s
    (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) = liftLabel T P F τ g z a d (n+1) p s := by
  dsimp only
  obtain ⟨hp,hh,ht⟩ := hgeo.rays hε hb _ (diskCoord_mem z hd p).1 _ (diskCoord_mem z hd p).2
  simp only [liftLabel,Guard.point,arrivalAt_succ,state_step ha hp hh ht,Prod.mk.injEq,true_and]
  ring


/-- Section step at a fixed time translation. -/
theorem lifted_step (ha : T.Adm P) (hd : 0 < d) (hε : 0 < ε)
    (hgeo : OrbitMargin T P F τ g z d e ε)
    (y : J) (hy : y ∈ liftedSection T P F τ g z d e θ n)
    (hc : globalCut T P (width d e θ n) y.1 ≠ 0) :
    (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) ∈ liftedSection T P F τ g z d e θ (n+1) := by
  obtain ⟨a,hb,p,_,s,hs,rfl⟩ := hy
  refine ⟨a,hb,p,fun _ => hc,s,hs,?_⟩
  exact lift_step ha hd hε hgeo hb n p s

/-- A family of compatible compact sections. -/
theorem compact_slices (ha : T.Adm P) (hd : 0 < d) (he : 0 < e) (hw : θ ∈ Ioo (0:ℝ) 1)
    (h₀ : width d e θ 0 ≤ min (1/2) (P.κ^2)) (ht : P.sf+d ≤ t) (hε : 0 < ε)
    (hgeo : OrbitMargin T P F τ g z d e ε) :
    ∃ K : ℕ → Set J, ∀ n, IsCompact (K n) ∧
      EndLocal.Slice T P (decide (n=0)) t (width d e θ n) (K n) ∧
      (∀ a : E2, ‖a‖ ≤ e → ∀ p : D, (0 < n → χ T P F τ g z a d e θ (n-1) p ≠ 0) →
        ∀ s : ℝ, |s| ≤ d → liftLabel T P F τ g z a d n p s ∈ K n) ∧
      ∀ y ∈ K n, globalCut T P (width d e θ n) y.1 ≠ 0 →
        (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) ∈ K (n+1) := by
  refine ⟨fun n => closure (liftedSection T P F τ g z d e θ n),fun n => ?_⟩
  obtain ⟨K,hK,hS,hk⟩ := compact_orbit ha hd he hw (le_min_iff.mp h₀).2 ht hε hgeo n
  have hsub : closure (liftedSection T P F τ g z d e θ n) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    rintro _ ⟨a,hb,p,h,s,hs,rfl⟩
    exact hk a hb p h s hs
  have h := slice_subset hS hsub
  exact ⟨hK.of_isClosed_subset isClosed_closure hsub,h,
    fun a hb p hc s hs => subset_closure ⟨a,hb,p,hc,s,hs,rfl⟩,
    fun _ hy => closure_step ha h
      ⟨width_pos hd he hw.1 n,(width_le hd he hw n).1.trans (le_min_iff.mp h₀).1⟩
      (lifted_step ha hd hε hgeo) hy⟩

/-- Section for the entire retained history at fixed tilt. -/
def historySlice (T : Table) (P : Params) (F : Plane) (τ : E2 → ℝ) (g : E2 → E2)
    (z a : E2) (d e θ : ℝ) (n : ℕ) : Set J :=
  closure {y | ∃ p : D, (∀ i < n, χ T P F τ g z a d e θ i p ≠ 0) ∧
    ∃ s : ℝ, |s| ≤ d ∧ y = liftLabel T P F τ g z a d n p s}

/-- Extension of the free derivative identity by closure. -/
theorem flat_history {H : J → ℝ} (hH : ContDiff ℝ 1 H)
    (hh : ∀ x : D × ℝ, (∀ i < n, χ T P F τ g z a d e θ i x.1 ≠ 0) → |x.2| ≤ d →
      Smoothing.FlatAt H (Function.uncurry (liftLabel T P F τ g z a d n) x)) :
    ∀ y ∈ historySlice T P F τ g z a d e θ n, Smoothing.FlatAt H y := by
  have hc : IsClosed {y | Smoothing.FlatAt H y} :=
    isClosed_eq ((hH.continuous_fderiv one_ne_zero).clm_apply (by fun_prop)) continuous_const
  intro y hy
  refine closure_minimal ?_ hc hy
  rintro _ ⟨p,hp,s,hs,rfl⟩
  exact hh (p,s) hp hs

/-- Compatible compact sections at fixed tilt.
Membership at the next step imposes all the preceding cutoffs. -/
theorem compact_histories (ha : T.Adm P) (hd : 0 < d) (he : 0 < e) (hw : θ ∈ Ioo (0:ℝ) 1)
    (h₀ : width d e θ 0 ≤ min (1/2) (P.κ^2)) (ht : P.sf+d ≤ t) (hε : 0 < ε)
    (hgeo : OrbitMargin T P F τ g z d e ε) (hb : ‖a‖ ≤ e) (n : ℕ) :
    let K := historySlice T P F τ g z a d e θ
    IsCompact (K n) ∧ EndLocal.Slice T P (decide (n=0)) t (width d e θ n) (K n) ∧
      (∀ p : D, (∀ i < n, χ T P F τ g z a d e θ i p ≠ 0) →
        ∀ s : ℝ, |s| ≤ d → liftLabel T P F τ g z a d n p s ∈ K n) ∧
      ∀ y ∈ K n, globalCut T P (width d e θ n) y.1 ≠ 0 →
        (T.Fb P.sf y.1,y.2+T.tau1 y.1+P.sf) ∈ K (n+1) := by
  obtain ⟨K,hK,hS,hk⟩ := compact_orbit ha hd he hw (le_min_iff.mp h₀).2 ht hε hgeo n
  have hsub : historySlice T P F τ g z a d e θ n ⊆ K := by
    apply closure_minimal _ hK.isClosed
    rintro _ ⟨p,h,s,hs,rfl⟩
    exact hk a hb p (fun hn => h _ (by omega)) s hs
  have h := slice_subset hS hsub
  refine ⟨hK.of_isClosed_subset isClosed_closure hsub,h,
    fun p hc s hs => subset_closure ⟨p,hc,s,hs,rfl⟩,?_⟩
  intro y hy hc
  refine closure_step ha h
    ⟨width_pos hd he hw.1 n,(width_le hd he hw n).1.trans (le_min_iff.mp h₀).1⟩ ?_ hy hc
  rintro _ ⟨p,hp,s,hs,rfl⟩ hcut
  refine ⟨p,?_,s,hs,lift_step ha hd hε hgeo hb n p s⟩
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hi
  · exact hcut
  exact hp i hi

end Flows.Billiards3D.Front.Rotation.Transport
