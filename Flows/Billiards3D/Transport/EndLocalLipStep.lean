import Flows.Billiards3D.Transport.EndLocalLipMatrix

/-! # Regularity of the weighted angular and tangent vectors -/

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

/-- A zero weight makes both vectors vanish. -/
theorem zero_vectors (hn : D.weight (k+1) p = 0) :
    D.v (k+1) p = 0 ∧ D.Y k p = 0 := by simp [v,Y,hn]

/-- One step for the two vector densities. -/
theorem vectors (hl : p.2 ∈ Ioo (0:ℝ) 1)
    {R : End3} {S : E3 →L[ℝ] E2}
    (hf : D.weight (k+1) p ≠ 0 →
      D.N k p = R ∧ D.displacement k p = S (D.angle k p)) :
    D.v (k+1) p = R (D.cut k p • D.v k p) ∧ D.Y k p = S (D.cut k p • D.v k p) := by
  by_cases hn : D.weight (k+1) p = 0
  · have hz := zero_vectors hn
    rw [hz.1,hz.2,v,ite_eq_left hl,smul_smul,mul_comm,← next_weight,hn,zero_smul,map_zero,map_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨hr,hs⟩ := hf hn
  simp only [v,Y,hl,↓reduceIte,next_weight,angle,hr,hs,map_smul,smul_smul]
  rw [mul_comm]
  exact ⟨rfl,rfl⟩

/-- Joint local bounds after weighting.
The collision branch is needed only where the new weight does not vanish. -/
theorem Ready.lip_step (h : D.Ready U) (hs : tsupport D.m ⊆ ball D.z D.δ)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) (hv : LocalLip (D.v k) p) :
    LocalLip (D.v (k+1)) p ∧ LocalLip (D.Y k) p := by
  have hl' : ∀ᶠ q : Label in 𝓝 p, q.2 ∈ Ioo (0:ℝ) 1 :=
    continuousAt_snd.eventually (isOpen_Ioo.mem_nhds hl)
  by_cases hm : p.1 ∈ tsupport D.m ∧ p ∈ closure (D.live (k+1))
  · have hu := hs hm.1
    obtain ⟨R,S,hr,ht,hf⟩ := h.operators hu hl hm.2
    have h₁ := h.maps hu hl (closure_mono
      (show D.live (k+1) ⊆ D.live k from retained_mono (Nat.le_succ k)) hm.2)
    have hw : width D.δ D.e D.θ k ∈ Ioc (0:ℝ) (1/2) :=
      ⟨width_pos h.radius.1 h.aperture.1 h.decay.1 k,
        (width_le h.radius.1 h.aperture.1 h.decay k).1.trans (le_min_iff.mp h.small).1⟩
    have he := global_smooth h.adm (h.omega hu hl k).1.2.1 hw
    have hc : LocalLip (D.cut k) p :=
      (of_c1 (he.of_le (by simp))).comp h₁.1
    have hx := lip_smul hc hv
    have eq : ∀ᶠ q in 𝓝 p, D.v (k+1) q = R q (D.cut k q • D.v k q) ∧
        D.Y k q = S q (D.cut k q • D.v k q) := by
      filter_upwards [hl',hf] with q hq hg
      exact vectors hq (fun hn => hg (Classical.byContradiction fun ha => hn (weight_zero h hs hq ha)))
    exact ⟨(lip_apply hr hx).congr (eq.mono fun _ he => he.1.symm),
      (lip_apply ht hx).congr (eq.mono fun _ he => he.2.symm)⟩
  have hc : IsClosed {q : Label | q.1 ∈ tsupport D.m ∧ q ∈ closure (D.live (k+1))} :=
    ((isClosed_tsupport D.m).preimage continuous_fst).inter isClosed_closure
  have hz : ∀ᶠ q in 𝓝 p, D.v (k+1) q = 0 ∧ D.Y k q = 0 := by
    filter_upwards [hl',hc.isOpen_compl.mem_nhds hm] with q hq hh
    apply zero_vectors
    by_cases hq' : q ∈ D.live (k+1)
    · have hy : q.1 ∉ tsupport D.m := fun hy => hh ⟨hy,subset_closure hq'⟩
      rw [weight,image_eq_zero_of_notMem_tsupport hy,mul_zero,zero_mul]
    exact weight_zero h hs hq hq'
  exact ⟨(of_c1 contDiffAt_const).congr (hz.mono fun _ he => he.1.symm),
    (of_c1 contDiffAt_const).congr (hz.mono fun _ he => he.2.symm)⟩

/-- Joint regularity at interior tilts. -/
theorem Ready.lip_vectors (h : D.Ready U) (hm : ContDiff ℝ 1 D.m)
    (hs : tsupport D.m ⊆ ball D.z D.δ) (k : ℕ)
    (hl : p.2 ∈ Ioo (0:ℝ) 1) : LocalLip (D.v k) p ∧ LocalLip (D.Y k) p := by
  have hv (i : ℕ) : LocalLip (D.v i) p := by
    induction i with
    | zero => exact h.lip_initial hm hs hl
    | succ i ih => exact (h.lip_step hs hl ih).1
  exact ⟨hv k,(h.lip_step hs hl (hv k)).2⟩

end Flows.Billiards3D.Front.Rotation.Transport.Disk
