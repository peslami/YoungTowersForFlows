module

public import Flows.Anosov.Sections.SectionDisk
public import Flows.Anosov.Visits.ReverseTime

/-! # Flow boxes in reversed time -/

@[expose] public section
open Set Metric Manifold
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M}

/-- Coordinates for the reversed flow.
Exchange the stable and unstable labels and negate the time coordinate. -/
def reverseLabels : Coordinates ≃L[ℝ] Coordinates where
  toFun z := (z.1.swap,-z.2)
  invFun z := (z.1.swap,-z.2)
  left_inv z := by simp
  right_inv z := by simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' t x := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Chart with reversed time. -/
def reverseBox (b : Chart M) := b.trans reverseLabels.toHomeomorph.toOpenPartialHomeomorph

omit [ChartedSpace Space M] in
/-- The transverse disk is unchanged. -/
theorem reverse_disk (b : Chart M) (u : ℝ × ℝ) : disk (reverseBox b) u = disk b u.swap := by
  change b.symm (u.swap,-(0:ℝ)) = b.symm (u.swap,0)
  rw [neg_zero]

/-- The adapted coordinates for reversed time. -/
theorem reverse_adapted (hb : A.Adapted b) : A.backward.Adapted (reverseBox b) := by
  obtain ⟨r,s,h,hr,hs,hh,he⟩ := hb.1
  have hf : ContMDiff Iᶜ Iᶜ 1 reverseLabels := reverseLabels.contDiff.contMDiff
  have hg : ContMDiff Iᶜ Iᶜ 1 reverseLabels.symm := reverseLabels.symm.contDiff.contMDiff
  refine ⟨⟨s,r,h,hs,hr,hh,?_⟩,(hf.comp_contMDiffOn hb.2.1).mono inter_subset_left,
    hb.2.2.1.comp hg.contMDiffOn (fun z hz => hz.2),?_,?_⟩
  · ext ⟨⟨x,y⟩,t⟩
    change (((x,y),t) ∈ (univ : Set Coordinates) ∧ ((y,x),-t) ∈ b.target) ↔ _
    rw [he]
    simp only [mem_univ,true_and,mem_prod,mem_Ioo]
    exact and_congr and_comm (by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith)
  · intro u t ht
    change b.symm (u.swap,-t) = A.act (-t) (b.symm (u.swap,-(0:ℝ)))
    rw [neg_zero]
    exact hb.2.2.2.1 _ _ ht.2
  intro p hp
  have hd (v : TangentSpace I₃ p) : mfderiv I₃ Iᶜ (reverseBox b) p v =
      reverseLabels (mfderiv I₃ Iᶜ b p v) := by
    have hm := mfderiv_comp_apply p (hf.mdifferentiable one_ne_zero (b p)) (hb.forward hp.1) v
    rw [mfderiv_eq_fderiv,reverseLabels.hasFDerivAt.fderiv] at hm
    exact hm
  constructor
  · intro v hv
    rw [hd]
    exact (hb.2.2.2.2 _ hp.1).2 v hv
  intro v hv
  rw [hd]
  exact (hb.2.2.2.2 _ hp.1).1 v hv

omit [ChartedSpace Space M] in
/-- The same outer square in the two time directions. -/
theorem reverse_square (b : Chart M) (r : ℝ) :
    diskSquare (reverseBox b) r = diskSquare b r := by
  have h {u : ℝ × ℝ} (hu : u ∈ closedBall 0 (2*r)) : u.swap ∈ closedBall 0 (2*r) := by
    simp only [mem_closedBall,Prod.dist_eq,Prod.fst_swap,Prod.snd_swap,
      Prod.fst_zero,Prod.snd_zero] at hu ⊢
    rwa [max_comm]
  apply Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨u.swap,h hu,(reverse_disk b u).symm⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u.swap,h hu,reverse_disk b u.swap⟩

/-- Nonperiodicity in the reversed chart. -/
theorem reverse_nonperiodic (hp : ∀ t, 0 < t → A.act t (disk b 0) ≠ disk b 0) :
    ∀ t, 0 < t → A.backward.act t (disk (reverseBox b) 0) ≠ disk (reverseBox b) 0 := by
  intro t ht he
  rw [reverse_disk,backward_act] at he
  have hh := congrArg (A.act t) he
  rw [A.add,add_neg_cancel,A.zero] at hh
  exact hp t ht hh.symm

end Flows.Anosov.Flow
