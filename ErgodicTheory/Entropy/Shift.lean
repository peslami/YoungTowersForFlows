module

public import ErgodicTheory.Entropy.Names

/-! # Bilateral shifts and eventual agreement -/

@[expose] public section

open MeasureTheory MeasurableSpace Set
open Filter (atTop)
noncomputable section
namespace FlowEntropy

/-- The bilateral shift that places the next symbol at the origin. -/
def shift (D : Type*) [MeasurableSpace D] : (ℤ → D) ≃ᵐ (ℤ → D) where
  toFun w i := w (i+1)
  invFun w i := w (i-1)
  left_inv w := by ext i; simp
  right_inv w := by ext i; simp
  measurable_toFun := measurable_pi_iff.mpr fun i => measurable_pi_apply _
  measurable_invFun := measurable_pi_iff.mpr fun i => measurable_pi_apply _

variable {D : Type*} [MeasurableSpace D]

theorem shift_iter (w : ℤ → D) (n : ℕ) (i : ℤ) :
    (shift D)^[n] w i = w (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift D)^[n] w (i+1) = _
    rw [ih]
    congr 1
    omega

theorem shift_symm_iter (w : ℤ → D) (n : ℕ) (i : ℤ) :
    (shift D).symm^[n] w i = w (i-n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (shift D).symm^[n] w (i-1) = _
    rw [ih]
    congr 1
    omega

/-- The symbol at time zero. -/
abbrev origin (w : ℤ → D) := w 0

private theorem both_gen (e : (ℤ → D) ≃ᵐ (ℤ → D))
    (h : ∀ i : ℤ, (∃ n : ℕ, (fun w : ℤ → D => w i) = origin ∘ e.symm^[n]) ∨
      (∃ n : ℕ, (fun w : ℤ → D => w i) = origin ∘ e^[n+1])) :
    (⨆ n : ℕ, (alg origin ⊔ future e origin).comap (e.symm^[n])) = (inferInstance : MeasurableSpace (ℤ → D)) := by
  have ha : Measurable (origin (D := D)) := measurable_pi_apply _
  apply le_antisymm
  · exact iSup_le fun n => (comap_mono (sup_le ha.comap_le (future_le e.measurable ha))).trans
      (e.symm.measurable.iterate n).comap_le
  · change (⨆ i : ℤ, alg (fun w : ℤ → D => w i)) ≤ _
    apply iSup_le
    intro i
    change alg (fun w : ℤ → D => w i) ≤ _
    rcases h i with ⟨n,hn⟩|⟨n,hn⟩
    · rw [hn]
      refine le_iSup_of_le n ?_
      rw [comap_sup,alg,alg,comap_comp]
      exact le_sup_left
    · rw [hn]
      refine le_iSup_of_le 0 ?_
      rw [Function.iterate_zero,comap_id]
      exact le_sup_of_le_right (mem_future e origin n)

theorem shift_gen (D : Type*) [MeasurableSpace D] :
    (⨆ n : ℕ, (alg origin ⊔ future (shift D) origin).comap ((shift D).symm^[n])) =
      (inferInstance : MeasurableSpace (ℤ → D)) := by
  apply both_gen
  intro i
  by_cases h : i ≤ 0
  · left
    refine ⟨(-i).toNat,funext fun w => ?_⟩
    simp only [Function.comp_apply,origin,shift_symm_iter]
    congr 1
    omega
  · right
    refine ⟨(i-1).toNat,funext fun w => ?_⟩
    simp only [Function.comp_apply,origin,shift_iter]
    congr 1
    omega

theorem shift_symm_gen (D : Type*) [MeasurableSpace D] :
    (⨆ n : ℕ, (alg origin ⊔ future (shift D).symm origin).comap ((shift D)^[n])) =
      (inferInstance : MeasurableSpace (ℤ → D)) := by
  apply both_gen (shift D).symm
  intro i
  by_cases h : 0 ≤ i
  · left
    refine ⟨i.toNat,funext fun w => ?_⟩
    simp only [Function.comp_apply,origin,MeasurableEquiv.symm_symm,shift_iter]
    congr 1
    omega
  · right
    refine ⟨(-i-1).toNat,funext fun w => ?_⟩
    simp only [Function.comp_apply,origin,shift_symm_iter]
    congr 1
    omega

theorem eventual_events {X : Type*} (f : X → X) (a : X → D) {x y : X}
    (h : ∀ᶠ n : ℕ in atTop, a (f^[n] x) = a (f^[n] y)) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Set X, MeasurableSet[(future f a).comap (f^[k])] s →
      (x ∈ s ↔ y ∈ s) := by
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨N,fun k hk s hs => ?_⟩
  let p : X → ℕ → D := fun z i => a (f^[i+1] z)
  have hp : future f a = alg p := by
    unfold alg
    rw [MeasurableSpace.pi,comap_iSup]
    apply iSup_congr
    intro i
    rw [comap_comp]
    rfl
  rw [hp,alg,comap_comp] at hs
  obtain ⟨S,_,rfl⟩ := hs
  have he : p (f^[k] x) = p (f^[k] y) := by
    funext i
    simp only [p,← Function.iterate_add_apply]
    exact hN _ (by omega)
  simp only [mem_preimage,Function.comp_apply,he]

end FlowEntropy
end
