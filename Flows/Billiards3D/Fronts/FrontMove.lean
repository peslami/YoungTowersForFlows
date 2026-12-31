import Flows.Billiards3D.Fronts.FrontSpread

/-! # Composition of timed inverse charts -/

open Billiard3D MeasureTheory Set
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {ℓ m p : StdPair} {t s L K : ℝ} {n r : ℕ}

/-- A timed inverse chart.
Both the physical time and the number of collisions are fixed
over the descendant. Distances use positions in the lift. -/
structure Move (T : Table) (P : Params) (ℓ m : StdPair) (n : ℕ) (t K : ℝ) : Prop where
  descent : T.Descends P ℓ t m
  inverse : ∃ Y : E2 → E2, ∀ v ∈ m.D, Y v ∈ ℓ.D ∧
    m.phase v = T.flow t (ℓ.phase (Y v)) ∧
    T.xf P.sf m.toStdGraph v = (T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph (Y v)) ∧
    ∀ u ∈ m.D, ‖ℓ.pos (Y v) - ℓ.pos (Y u)‖ ≤ K * ‖m.pos v - m.pos u‖

/-- Composition of two inverse charts. -/
theorem Move.trans (ha : T.Adm P) (h : Move T P ℓ m n t K)
    (h' : Move T P m p r s L) (hk : 0 ≤ K) :
    Move T P ℓ p (n+r) (t+s) (K*L) := by
  obtain ⟨hd,Y,hy⟩ := h
  obtain ⟨he,Z,hz⟩ := h'
  refine ⟨hd.trans he,Y ∘ Z,fun v hv => ?_⟩
  obtain ⟨hv',hp,hf,hl⟩ := hz v hv
  obtain ⟨hx,hp',hf',hl'⟩ := hy _ hv'
  refine ⟨hx,?_,?_,fun u hu => ?_⟩
  · rw [hp,hp',Table.flow_add_const ha.const (x := ℓ.phase _) (ℓ.norm_vel _)
      hd.time_nonneg he.time_nonneg]
    rfl
  · rw [hf,hf',add_comm n,Function.iterate_add_apply]
    rfl
  rw [mul_assoc]
  exact (hl' _ (hz _ hu).1).trans (mul_le_mul_of_nonneg_left (hl u hu) hk)

/-- The inverse chart of a single step. -/
theorem move_child (ha : T.Adm P) (hc : T.IsChild P ℓ t m)
    (h : ∀ v ∈ m.D, ∀ u ∈ ℓ.D, m.phase v = T.flow t (ℓ.phase u) →
      T.xf P.sf m.toStdGraph v = (T.Fb P.sf)^[n] (T.xf P.sf ℓ.toStdGraph u)) :
    Move T P ℓ m n t 1 := by
  obtain ⟨Y,hy⟩ := hc.exists_origin ha
  refine ⟨by simpa only [zero_add] using Table.Descends.refl.child hc,Y,fun v hv => ?_⟩
  obtain ⟨hx,hp,hl⟩ := hy v hv
  exact ⟨hx,hp,h v hv _ hx hp,fun u hu => (hl u hu).trans_eq (one_mul _).symm⟩

/-- The first collision in a given child. -/
theorem move_hit (ha : T.Adm P) (h : T.IsPre P ℓ) (hc : T.IsChild P ℓ t m)
    (hit : ∀ v ∈ m.D, ∀ u ∈ ℓ.D, m.phase v = T.flow t (ℓ.phase u) → T.ColBy (ℓ.phase u) t) :
    Move T P ℓ m 1 t 1 := by
  apply move_child ha hc
  intro v hv u hu e
  exact (h.flat_child ha hc hu e).2 (hit v hv u hu e)

/-- A child reached before the first collision. -/
theorem move_free (ha : T.Adm P) (h : T.IsPre P ℓ) (hc : T.IsChild P ℓ t m)
    (free : ∀ v ∈ m.D, ∀ u ∈ ℓ.D, m.phase v = T.flow t (ℓ.phase u) → ¬ T.ColBy (ℓ.phase u) t) :
    Move T P ℓ m 0 t 1 := by
  apply move_child ha hc
  intro v hv u hu e
  exact (h.flat_child ha hc hu e).1 (free v hv u hu e)

end Flows.Billiards3D.Front
