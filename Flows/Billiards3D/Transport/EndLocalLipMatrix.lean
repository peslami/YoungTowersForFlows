import Flows.Billiards3D.Transport.EndLocalLipRay

/-! # Matrix expressions on a fixed collision branch -/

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

/-- Operator agreement at an incident label.
The outgoing normal factor includes the input orthogonal projection. -/
theorem Ready.agreement (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live (k+1)))
    {i : Fin D.T.k} {z : Fin 3 → ℤ}
    (hi : D.T.IsCol (D.pos k p) i z (D.T.tau1 (D.pos k p))) :
    let x := fromState U.Q (D.T.ctr i z) (D.T.radius i) (D.pos k p,D.K k p)
    let r := (D.T.radius i)⁻¹
    D.N k p = (Reflection.normal r x).comp (Reflection.project (D.pos k p).2) ∧
    D.displacement k p =
      recover (D.A k p) (Reflection.coefficient r x (D.angle k p)) := by
  intro x r
  have hx : x = Angular.ray U.Q (hit hi) (D.K k p) := (h.data hu hl hc i z hi).1
  have hh : D.T.nrm (D.contact k p) = (hit hi).normal := nrm_eq hi.2.1
  have hk : obstacleK D.T (D.contact k p) = r := obstacleK_eq hi.2.1
  have hs : U.Q.sf = D.P.sf := by rw [U.sf,h.params]
  have hr : 0 < r := inv_pos.mpr (D.T.radius_pos _)
  have hdom : (((hit hi).normal,(D.pos k p).2,(hit hi).τ,U.Q.sf),
      liftMat (D.K k p).toLinearMap) ∈ Reflection.domain U.Q := h.ray hu hl hc hi
  obtain ⟨hn,ht⟩ := Reflection.matrix_agreement hr hi.inner_normal_neg hdom
  have hback : liftMat (D.K k p).toLinearMap = D.K k p := rfl
  rw [hback] at hn ht
  have he : Reflection.normal r x =
      liftMat (normalMap r (hit hi).normal (D.pos k p).2 (hit hi).τ U.Q.sf (D.K k p)) := by
    rw [hx]; exact hn
  have hv : Reflection.coefficient r x (D.angle k p) =
      tangent r (hit hi).normal (D.pos k p).2 (hit hi).τ U.Q.sf (D.K k p) (D.angle k p) := by
    rw [hx]
    unfold Angular.ray
    rw [ht]
  rw [hs] at he hv
  constructor
  · unfold N
    rw [hh,hk,he]
    rfl
  unfold displacement
  rw [hh,hk,hv]
  rfl

/-- Smooth operators extending the retained values. -/
theorem Ready.operators (h : D.Ready U) (hu : p.1 ∈ ball D.z D.δ) (hl : p.2 ∈ Ioo (0:ℝ) 1)
    (hc : p ∈ closure (D.live (k+1))) :
    ∃ R : Label → End3, ∃ S : Label → E3 →L[ℝ] E2,
      LocalLip R p ∧ LocalLip S p ∧
      ∀ᶠ q in 𝓝 p, q ∈ D.live (k+1) →
        D.N k q = R q ∧ D.displacement k q = S q (D.angle k q) := by
  obtain ⟨i,z,hi⟩ := h.obstacle hu hl hc
  have hj := hi.self_of_nhds
  obtain ⟨hp,hr,_⟩ := h.maps hu hl (closure_mono
    (show D.live (k+1) ⊆ D.live k from retained_mono (Nat.le_succ k)) hc)
  let f := fun q => fromState U.Q (D.T.ctr i z) (D.T.radius i) (D.pos k q,D.K k q)
  obtain ⟨hx,hf⟩ := h.data hu hl hc i z hj
  let r := (D.T.radius i)⁻¹
  have hd : f p ∈ Reflection.domain U.Q := by
    change f p = _ at hx
    rw [hx]
    exact h.ray hu hl hc hj
  have hk : 0 < r := inv_pos.mpr (D.T.radius_pos i)
  have hn : LocalLip (Reflection.normal r ∘ f) p :=
    (of_c1 ((Reflection.smooth_normal hk hd).of_le (by simp))).comp hf
  have ht : LocalLip (Reflection.coefficient r ∘ f) p :=
    (of_c1 ((Reflection.smooth_coefficient hk hd).of_le (by simp))).comp hf
  have hm : LocalLip (fun q => Reflection.project (D.pos k q).2) p := by
    have he : ContDiffAt ℝ 1 (fun y : X => Reflection.project y.2) (D.pos k p) :=
      ((Reflection.proj_smooth _).of_le (by simp)).comp _ contDiffAt_snd
    exact (of_c1 he).comp hp
  refine ⟨_,_,hn.clm hm,hr.clm ht,?_⟩
  filter_upwards [hi,continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hl)] with q hq hq'
  intro ha
  simpa only [Function.comp_apply,ContinuousLinearMap.comp_apply,f,r] using! h.agreement (k := k) (p := q) ha.1 hq' (subset_closure ha) hq

end Flows.Billiards3D.Front.Rotation.Transport.Disk
