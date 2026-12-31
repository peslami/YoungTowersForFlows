import Flows.Billiards3D.GrazingLimits.Isolated
/-! # A single incoming test accounts for both possible markings -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

open Pencil
variable {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ} {b : Label T}

def Sole (T : Table) (x : Positions) (i : ℤ) (b : Label T) :=
  ∃ t, 0 < t ∧ TangentAt T x i t b ∧ FreeBoth T (flow0 t (state x i))

namespace Converges
theorem at_previous (h : Converges a x z) (ht : TangentAt T x i 0 b) :
    TangentAt T x (i-1) (length x (i-1)) b ∧
      flow0 (length x (i-1)) (state x (i-1)) = state x i := by
  have hs := ht.sphere
  have hg := ht.perp
  rw [zero_smul,add_zero] at hs hg
  have hz : ⟪velocity x i,T.nrm (x i)⟫ = 0 := by
    rw [Table.nrm_eq hs,real_inner_smul_right,hg,mul_zero]
  have hn : ⟪velocity x (i-1),T.nrm (x i)⟫ = 0 := by
    apply tendsto_nhds_unique ((h.direction (i-1)).inner (h.normal i))
    have hh := (h.cosine i).neg
    rw [hz,neg_zero] at hh
    exact hh.congr fun n => by simpa only [sub_add_cancel] using ((a n).incoming_cosine (i-1)).symm
  have hv := h.straight (i-1) (by rw [sub_add_cancel];exact hn)
  rw [sub_add_cancel] at hv
  have hp := h.positive (i-1)
  refine ⟨⟨⟨hp.le,le_rfl⟩,?_,?_⟩,Prod.ext ?_ hv.symm⟩
  · rwa [← flight hp,sub_add_cancel]
  · rwa [← flight hp,sub_add_cancel,← hv]
  · exact (flight hp).symm.trans (by rw [sub_add_cancel];rfl)

theorem normalize_mark (h : Converges a x z) (ht : TangentAt T x i t b)
    (hf : FreeBoth T (flow0 t (state x i))) :
    (0 < t ∧ Sole T x i b) ∨ (t = 0 ∧ Sole T x (i-1) b) := by
  rcases ht.time.1.eq_or_lt with e|l
  · subst t
    obtain ⟨hm,he⟩ := h.at_previous ht
    rw [flow0_zero'] at hf
    exact Or.inr ⟨rfl,_,h.positive _,hm,he.symm ▸ hf⟩
  exact Or.inl ⟨l,_,l,ht,hf⟩

theorem on_leg (h : Converges a x z) (ht : TangentAt T x i t b)
    (hf : FreeBoth T (flow0 t (state x i))) {u : ℝ} {c : Label T} (hu : TangentAt T x i u c) :
    u = t ∧ c = b := by
  obtain ⟨hr,he⟩ := h.reverse_mark ht
  have hn : NoMore T (flow0 (length x i-t) (state (fun j => x (-j)) (-i-1))) := by
    rw [he];exact hf.2
  rcases lt_trichotomy u t with l|e|g
  · exact ((h.reverse_mark hu).1.after (sub_lt_sub_left l _) (velocity_unit
      (h.reversed.positive _)) hn).elim
  · subst u
    exact ⟨rfl,Table.obstacle_unique hu.sphere ht.sphere⟩
  exact (hu.after g (velocity_unit (h.positive _)) hf.1).elim

theorem only_mark (h : Converges a x z) (hm : Sole T x i b) {j : ℤ} {c : Label T}
    (hj : IncomingMark T x j c) : j = i ∧ c = b := by
  obtain ⟨t,hp,ht,hf⟩ := hm
  rcases lt_trichotomy j i with l|e|g
  · obtain ⟨u,hu,hs,hg⟩ := hj
    have hc : TangentAt T x j u c := ⟨⟨hu.1.le,hu.2⟩,hs,hg⟩
    obtain ⟨hr,he⟩ := h.reverse_mark ht
    have hn : FreeBoth T (flow0 (length x i-t) (state (fun k => x (-k)) (-i-1))) := by
      rw [he]
      exact ⟨hf.2,by simp only [neg_neg];exact hf.1⟩
    have hv := (h.reverse_mark hc).1
    rcases hv.time.1.eq_or_lt with eq|lt
    · rw [← eq] at hv
      have hh := (h.reversed.at_previous hv).1
      by_cases hj' : -j-1-1 = -i-1
      · rw [hj'] at hh
        have e := (h.reversed.on_leg hr hn hh).1
        rw [(h.reverse_values i).1] at e
        linarith
      exact (h.reversed.later_unmarked hr hn.1 (j:=-j-1-1) (by omega) c
        ⟨_,⟨h.reversed.positive _,le_rfl⟩,hh.sphere,hh.perp⟩).elim
    exact (h.reversed.later_unmarked hr hn.1 (j:=-j-1) (by omega) c
      ⟨_,⟨lt,hv.time.2⟩,hv.sphere,hv.perp⟩).elim
  · subst j
    obtain ⟨u,hu,hs,hg⟩ := hj
    exact ⟨rfl,(h.on_leg ht hf (u:=u) (c:=c) ⟨⟨hu.1.le,hu.2⟩,hs,hg⟩).2⟩
  exact (h.later_unmarked ht hf.1 g c hj).elim
end Converges
end Flows.Billiards3D.Section.Polygon
end
