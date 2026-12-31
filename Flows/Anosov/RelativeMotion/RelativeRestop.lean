module

public import Flows.Anosov.RelativeMotion.RelativePrepared
public import Flows.Anosov.RelativeMotion.RelativeStopped

/-! # Stopping before the prescribed terminal time -/

@[expose] public section
open Set Filter Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage Flow.Adapted
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Box A} {n : ℕ} {S : Itinerary A n}
    {p : M} {R : Slice U n P.r} {C a b y l r : ℝ}

/-- Initial width bound.
Control expansion by the spatial scale. -/
theorem first_upper (hC : 0 ≤ C) (hp : S.follows p)
    (h₀ : Compares A (S.W 0).b C p) (h₁ : Compares A (S.W n).b C (A.act n p)) :
    |deriv (coord S.f n) ((S.W 0).b p).1.1| ≤ C^2 * A.un n p := by
  obtain ⟨U,v,_,hu,_,hv⟩ := A.unstable_line p
  obtain ⟨hn,hu'⟩ := hv _ hu
  have hm : v p ∈ A.unstable p := by rw [hu']; exact Submodule.mem_span_singleton_self _
  have hq := hp.1 n le_rfl
  obtain ⟨hf,hg⟩ := S.diff hp le_rfl
  have he : (chartVector (S.W n).b (A.act n p) (A.push n p (v p))).1.1 =
      deriv (coord S.f n) ((S.W 0).b p).1.1 * (chartVector (S.W 0).b p (v p)).1.1 :=
    congrArg Prod.fst (first_deriv (S.W 0).adapted (S.start hp).1 (S.W n).adapted hq.1
      hf hg (S.iterate hp le_rfl) (v p))
  have hh := (h₁ (A.push n p (v p)) ((A.invariant n p (v p)).2.mp hm)).2
  rw [he,abs_mul,A.factor_spec A.unstable_line n p (v p) hm] at hh
  have hz := ((S.W 0).adapted.unstable_slope (S.start hp).1 hn hm).1
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hz)
  refine hh.trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h₀ _ hm).1 (A.factor_pos A.unstable_line _ _).le) hC).trans_eq ?_
  unfold un
  ring

/-- Crossing the width threshold.
Use the final width of the tracked rectangle. -/
theorem Reached.crossing (h : Reached (P := P) R S a b l) (ht : R.Tracks P.s S)
    (hy : y ∈ R.J) (hC : 0 < C)
    (hc : ∀ W ∈ P.s, ∀ q ∈ W.outerBox, Compares A W.b C q) :
    Reaches A (arc U a y '' Icc a b) (b-a) (l / (exp P.osc * C^2)) n := by
  have ha := left_mem_Icc.mpr h.order.le
  refine ⟨_,mem_image_of_mem _ ha,?_⟩
  rw [← lifted_arc,lifted_disk,abs_of_pos (sub_pos.mpr h.order)]
  obtain ⟨_,_,hp⟩ := ht.2.2
  obtain ⟨hf,he⟩ := (hp a (h.inside ha) y hy).2.2
  have hu := first_upper hC.le hf
    (hc _ (ht.2.1 0 (Nat.zero_le _)) _ (S.start hf))
    (hc _ (ht.2.1 n le_rfl) _ (hf.1 n le_rfl))
  rw [ht.1,he] at hu
  have hw := (width (P.regular ht).1 h.order h.inside (h.inside ha)
    (P.distortion ht le_rfl)).1
  apply (div_le_iff₀ (by positivity : 0 < exp P.osc * C^2)).mpr
  refine (h.final.trans hw).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h.order.le)) (exp_pos _).le).trans_eq
      (by ring)

/-- Earlier stopping.
Choose a stopping time no later than the original one. -/
theorem Parameters.stop_before (P : Parameters A) (hl : 0 < l) (hr : 0 < r) :
    ∃ ρ > 0, ∀ m : ℕ, ∀ᶠ w in 𝓝[≠] (0:ℝ),
    ∀ U : Box A, ∀ n (R : Slice U n P.r) (S : Itinerary A n), R.Tracks P.s S →
    ∀ a b : ℝ, Reached (P := P) R S a b l → b-a = w → ∀ y ∈ R.J,
    let D := arc U a y '' Icc a b
    ∃ k > m, k ≤ n ∧ Reaches A D w ρ k ∧ ∀ p ∈ D, |w| * A.un k p ≤ r := by
  obtain ⟨C,hC,hc⟩ := arc_scale P.s P.nonempty
  have hp := zero_lt_one.trans_le hC
  let u := l / (exp P.osc * C^2)
  have hu : 0 < u := by unfold u; positivity
  obtain ⟨ρ,hρ,hs⟩ := stopping A (lt_min hr hu)
  refine ⟨ρ,hρ,fun m => ?_⟩
  filter_upwards [hs m] with w hw
  intro U n R S ht a b ha he y hy D
  have hd : D.Nonempty := (nonempty_Icc.mpr ha.order.le).image _
  obtain ⟨k,hk,hg,hf,hb⟩ := hw D hd
  have hρu : ρ ≤ u := by
    obtain ⟨p,hp,hu⟩ := hg
    exact hu.trans ((hb p hp).trans (min_le_right _ _))
  refine ⟨k,hk,?_,hg,fun p hp => (hb p hp).trans (min_le_left _ _)⟩
  by_contra! hn
  apply hf n hn
  obtain ⟨p,hp',hb'⟩ := ha.crossing ht hy hp hc
  rw [he] at hb'
  exact ⟨p,hp',hρu.trans hb'⟩

end Flows.Anosov.Relative
