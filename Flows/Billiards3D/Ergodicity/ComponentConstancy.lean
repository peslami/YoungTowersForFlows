import Flows.Billiards3D.Ergodicity.MultipleSampling

/-! # Componentwise constancy for indicators invariant under a positive power -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Patch ChartFlux Table Hopf
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {n : ℕ} {A : Set (X)}

theorem consistent_set {f : (X) → (X)} (hf : Measurable f) (hm : MeasurableSet A) :
    MeasurableSet {x | f x ∈ A ↔ x ∈ A} := by
  have e : {x | f x ∈ A ↔ x ∈ A} = (f ⁻¹' A ∩ A) ∪ (f ⁻¹' Aᶜ ∩ Aᶜ) := by
    ext x
    simp only [mem_inter_iff,mem_union,mem_preimage,mem_compl_iff,mem_ofPred_eq]
    tauto
  rw [e]
  exact ((hm.preimage hf).inter hm).union ((hm.compl.preimage hf).inter hm.compl)

/-- One core serves every link, regardless of its rate, sign or lift alignment. -/
theorem power_core (hT : T.FiniteHorizon) (hn : 0 < n)
    (hm : MeasurableSet A) (hp : IsPeriodic A) (hi : ∀ᵐ x ∂T.mu, T.F^[n] x ∈ A ↔ x ∈ A) :
    ∃ Y : Set (X), MeasurableSet Y ∧ (∀ᵐ x ∂T.mu, x ∈ Y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, Link T x y → (x ∈ A ↔ y ∈ A) := by
  have := Table.isProbabilityMeasure_mu hT
  obtain ⟨ε,he,hε⟩ := ENNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  choose W hw hwp hs δ hδ hd using fun l =>
    approx_set (μ:=T.mu) hm hp (ENNReal.coe_pos.mpr (he l)).ne'
  have hf : (∑' l, T.mu (W l)ᶜ) ≠ ∞ :=
    ((tsum_le_tsum (show (fun l => T.mu (W l)ᶜ) ≤ fun l => (ε l : ℝ≥0∞) from hs)).trans_lt
      (hε.trans ENNReal.one_lt_top)).ne
  obtain ⟨J,hJ⟩ := sample_multiples hn hδ
  obtain ⟨Z,hz,hza,hzw⟩ := sample_collision hT (fun l => J l * n) hw hwp hf
  obtain ⟨Y,hsub,hy,hya,hrep,hall⟩ := invariant_core hT
    (hz.inter (consistent_set (measurable_F.iterate n) hm)) (hza.and hi)
  refine ⟨Y,hy,hya,?_⟩
  intro x hx y hy' hxy
  obtain ⟨v,rfl⟩ := hrep x hx
  obtain ⟨u,rfl⟩ := hrep y hy'
  obtain ⟨back,d,D,r,hD,hr,he,_⟩ := link_names hT hxy
  obtain ⟨l,⟨hv,hu⟩,ho⟩ := (((hzw v (hsub hx).1.1 back).and
    (hzw u (hsub hy').1.1 back)).and (hJ D r hD hr)).exists
  have hv' := invariant_samples (w:=v) (n:=n) hp (fun i => (hsub (hall v hx i)).1.2) back (J l)
  have hu' := invariant_samples (w:=u) (n:=n) hp (fun i => (hsub (hall u hy' i)).1.2) back (J l)
  let i := signedIndex back (J l * n)
  have hc := hd l _ hv (tshift d (u.col i)) ((hwp l d _).mpr hu) ((he _).trans_lt ho)
  exact hv'.symm.trans (hc.trans ((hp d _).trans hu'))

theorem power_component (hT : T.FiniteHorizon) (hn : 0 < n)
    (hm : MeasurableSet A) (hp : IsPeriodic A) (hi : ∀ᵐ x ∂T.mu, T.F^[n] x ∈ A ↔ x ∈ A)
    (i : Fin T.k) : ∃ P : Prop, ∀ᵐ x ∂T.mu, x ∈ T.onO (i,0) → (x ∈ A ↔ P) := by
  obtain ⟨Y,hy,hf,hg⟩ := power_core hT hn hm hp hi
  obtain ⟨P,hP⟩ := along_links ((collision_chains hT hy hf).2 i) (f:=fun x => x ∈ A)
    (fun _ h₁ _ h₂ e => propext (hg _ h₁ _ h₂ e))
  exact ⟨P,hP.mono fun _ h hx => Iff.of_eq (h hx)⟩
end Flows.Billiards3D.Section.Polygon.Visibility
end
