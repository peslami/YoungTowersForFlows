import Flows.Billiards3D.Transport.EndLocalLipResult

/-! # The active open set and its weights in a spatial chart -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}
open History
variable {U : Bounds}

/-- A single cutoff near a retained parameter. -/
theorem Ready.cut_smooth (h : D.Ready U) (hl : p.2 ∈ Ioo (0:ℝ) 1) (hp : p ∈ D.live k) :
    ContDiffAt ℝ 1 (D.cut k) p := by
  have hw : width D.δ D.e D.θ k ∈ Ioc (0:ℝ) (1/2) :=
    ⟨width_pos h.radius.1 h.aperture.1 h.decay.1 k,
      (width_le h.radius.1 h.aperture.1 h.decay k).1.trans (le_min_iff.mp h.small).1⟩
  have he := global_smooth h.adm (h.omega hp.1 hl k).1.2.1 hw
  have hs : ContDiffAt ℝ 1 (D.pos k) p := (h.smooth hp.1 hl (subset_closure hp)).1.fst
  exact (he.of_le (by simp)).comp p hs

/-- An active history and its weight.
The nonzero cutoffs remain nonzero on a common neighborhood. -/
theorem Ready.live_weight (h : D.Ready U) (hm : ContDiff ℝ 1 D.m)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) (hp : p ∈ D.live k) :
    D.live k ∈ 𝓝 p ∧ ContDiffAt ℝ 1 (D.weight k) p := by
  induction k with
  | zero =>
    refine ⟨?_,?_⟩
    · filter_upwards [continuousAt_fst.eventually (isOpen_ball.mem_nhds hp.1),
        continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hl)] with q hq hq'
      exact ⟨hq,h.inside hq',fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
    unfold weight
    simp only [Finset.range_zero,Finset.prod_empty,mul_one]
    exact contDiffAt_const.mul (hm.contDiffAt.comp p contDiffAt_fst)
  | succ n ih =>
    have hp' : p ∈ D.live n := retained_mono (Nat.le_succ n) hp
    obtain ⟨h₁,h₂⟩ := ih hp'
    have hc := h.cut_smooth hl hp'
    refine ⟨?_,?_⟩
    · have hn : D.cut n p ≠ 0 := hp.2.2 n (Nat.lt_succ_self n)
      filter_upwards [h₁,hc.continuousAt.eventually_ne hn] with q hq hq'
      refine ⟨hq.1,hq.2.1,?_⟩
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|ht
      · exact hq'
      exact hq.2.2 i ht
    rw [show D.weight (n+1) = fun q => D.weight n q * D.cut n q from funext (next_weight D n)]
    exact h₂.mul hc

/-- Active region in a spatial chart.
The tilt is held fixed and all preceding cutoffs are included. -/
theorem Ready.active_chart (h : D.Ready U) (hm : ContDiff ℝ 1 D.m)
    {l : ℝ} (hl : l ∈ Ioo (0:ℝ) 1) {S : Set E2} {ψ : E2 → E2}
    (hc : Change S ψ) (n : ℕ) :
    IsOpen {x ∈ S | (ψ x,l) ∈ D.live n} ∧
    LocallyLipschitzOn {x ∈ S | (ψ x,l) ∈ D.live n} (fun x => D.weight n (ψ x,l)) := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro u hu
    have hs := (h.live_weight hm (p := (ψ u,l)) hl hu.2).1
    have hv : ContinuousAt (fun x => (ψ x,l)) u :=
      (hc.smooth u hu.1).continuousAt.prodMk_nhds continuousAt_const
    exact inter_mem (hc.domain.mem_nhds hu.1) (hv hs)
  intro u hu
  have ht := (h.live_weight hm (p := (ψ u,l)) hl hu.2).2
  have hv : ContDiffAt ℝ 1 (fun x => (ψ x,l)) u := (hc.smooth u hu.1).prodMk contDiffAt_const
  obtain ⟨C,T,hT,hC⟩ := (ht.comp u hv).exists_lipschitzOnWith
  exact ⟨C,T,mem_nhdsWithin_of_mem_nhds hT,hC⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk
