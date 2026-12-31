import Flows.Billiards3D.Visibility.SimpleConnected
import Flows.Billiards3D.Connectivity.TransportOpen
/-! # A retained transverse departure pointing strictly away from a prescribed lift -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Curvature Pencil Passage
local notation "X" => E3 × E3
variable {T : Table} {b c : Label T} {m : Fin T.k} {u v w x : X} {s t : ℝ}

theorem outward_diagonal (m : Fin T.k) (a : E3) :
    ∃ u ∈ Ω, 0 < ⟪(out T m u).2,(out T m u).1-a⟫ := by
  obtain ⟨p,hp⟩ := exists_ne (0:E3)
  obtain ⟨q,hq,h⟩ : ∃ q : E3, q ≠ 0 ∧ 0 ≤ ⟪q,T.ctr m 0-a⟫ := by
    rcases le_total 0 ⟪p,T.ctr m 0-a⟫ with h|h
    · exact ⟨p,hp,h⟩
    exact ⟨-p,neg_ne_zero.mpr hp,by rw [inner_neg_left];exact neg_nonneg.mpr h⟩
  refine ⟨(q,q),diag_Ω hq,?_⟩
  change 0 < ⟪direct q,T.ctr m 0 + T.radius m • direct q - a⟫
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    direct_norm hq,one_pow,mul_one]
  refine add_pos_of_nonneg_of_pos ?_ (T.radius_pos _)
  rw [direct,real_inner_smul_left]
  exact mul_nonneg (by positivity) h

theorem away (m : Fin T.k) (a : E3) :
    ∃ u ∈ retained T m, 0 < ⟪(out T m u).2,(out T m u).1-a⟫ := by
  obtain ⟨p,hp,h⟩ := outward_diagonal m a
  have hc := (out_cont T m p hp).continuousAt (open_Ω.mem_nhds hp)
  have hg : ContinuousAt (fun v => ⟪(out T m v).2,(out T m v).1-a⟫) p :=
    hc.snd.inner (hc.fst.sub continuousAt_const)
  have ht : ∀ᶠ v in 𝓝 p, 0 < ⟪(out T m v).2,(out T m v).1-a⟫ :=
    hg.eventually_const_lt h
  exact (mem_closure_iff_frequently.mp ((connected_retained m).2 hp)).and_eventually ht |>.exists

theorem lifts_split (hT : T.FiniteHorizon) {S : Set (X)} (hs : S ⊆ T.MPos)
    (hc : IsPreconnected S) (hv : v ∈ S) (hb : v ∈ T.onO b) : S ⊆ T.onO b := by
  let f := fun y : X => ‖y.1-T.ctr b.1 b.2‖
  let A := {y | f y ≤ T.radius b.1}
  let B := {y | T.radius b.1+4*offset T ≤ f y}
  have hf : Continuous f := by unfold f; fun_prop
  have hd (y : X) (hy : y ∈ S) : y ∈ T.onO b ∨ y ∈ B := by
    obtain ⟨_,i,d,hi,_⟩ := hs hy
    by_cases h : (i,d) = b
    · subst b;exact Or.inl hi
    exact Or.inr ((offset_separation hT).far hi h)
  have hn (y : X) (ha : y ∈ A) (hb' : y ∈ B) : False := by
    change f y ≤ _ at ha
    change _ ≤ f y at hb'
    linarith [offset_pos hT]
  have ho : S ⊆ A ∪ B := by
    intro y hy
    exact (hd y hy).imp (fun h => le_of_eq (show f y = _ from h)) id
  have he : S ∩ (A ∩ B) = ∅ := eq_empty_of_forall_notMem fun _ h => hn _ h.2.1 h.2.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hc A B (isClosed_le hf continuous_const)
    (isClosed_le continuous_const hf) ho he with h|h
  · exact fun y hy => (hd y hy).resolve_right (hn y (h hy))
  exact (hn v (le_of_eq (show f v = T.radius b.1 from hb)) (h hv)).elim
end Flows.Billiards3D.Section.Polygon.Visibility
end
