import Billiard3D.CLT.Setup
import Billiard3D.CLT.EquiClass

/-! # Equidistribution for the lifted CCL section.
The cited mixing of the collision map is an explicit premise -/

open Billiard3D MeasureTheory Set

namespace Flows.Billiards3D.Collision

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- Decay for lifted section measures at each class index.
The difference in the exponent is real, including before the last prescribed block. -/
def ClassDecay (T : Table) (P : Params) (w : WParams) (B : ℝ) (Nc : ℕ)
    (α C θ : ℝ) : Prop :=
  ∀ (f : E3 × E3 → ℝ) (L : ℝ), Measurable f → HolderOn (T.Sigma P.sf) α L f →
    ∀ r : ℕ, ∀ ν ∈ T.cls P w B Nc r, ∀ n : ℕ,
      |∫ x, f ((T.Fb P.sf)^[n] x) ∂ν - ∫ x, f x ∂(T.muFlat P.sf)| ≤
        C * L * θ ^ ((n : ℝ) - r * Nc)

/-- One setup works for every Hölder exponent of the test.
The family exponent γ is chosen before this setup. -/
theorem exists_class_decay (T : Table) (ht : T.FiniteHorizon) (hm : T.Mixing)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ (P : Params) (w : WParams) (k₀ : ℕ) (C₀ B : ℝ) (Nc : ℕ),
      P.γ = γ ∧ T.Setup P w k₀ C₀ B Nc ∧ 1 ≤ Nc ∧
      ∀ α : ℝ, 0 < α → α ≤ 1 → ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ClassDecay T P w B Nc α C θ := by
  obtain ⟨P, w, k, C, B, N, he, h⟩ := T.exists_setup ht hm hγ hγ'
  exact ⟨P, w, k, C, B, N, he, h, h.one_le_k₀.trans h.Nc_ge,
    fun _ ha hb => h.equi_holder ha hb⟩

/-- The projected measure of a CCL standard family lies in class zero.
For the mass computation see CCL Lean, CLT/Conditioning.lean, lines 17–23. -/
theorem family_mem_zero (h : T.Adm P) (G : Coll) (hg : P.IsStdFamily w B G)
    (hp : ∀ i, T.IsPair P (G.pair i)) (N : ℕ) :
    T.flatMeasColl P.sf G ∈ T.cls P w B N 0 := by
  refine ⟨⟨?_⟩, h.ae_sigma_coll hp, G, hg, hp, by simp⟩
  rw [← Table.wMeas_one h hp, Table.wMeas_const_univ h hg.toIsGenFamily hp fun _ => 1,
    ENNReal.ofReal_one]
  simp_rw [mul_one]
  exact Table.Coll.sum_p_eq hg.toIsGenFamily

/-- The Lipschitz test is bounded and periodic on the section.
Values outside the section do not enter the estimate. -/
structure SectionTest (T : Table) (P : Params) (f : E3 × E3 → ℝ) (L : ℝ) : Prop where
  periodic : ∀ v x, x ∈ T.Sigma P.sf → f (tshift v x) = f x
  bound : ∀ x ∈ T.Sigma P.sf, |f x| ≤ L
  lip : ∀ x ∈ T.Sigma P.sf, ∀ y ∈ T.Sigma P.sf, |f x - f y| ≤ L * ‖x - y‖

/-- Zero extension gives a measurable periodic test for CCL. -/
theorem SectionTest.extend {f : E3 × E3 → ℝ} {L : ℝ} (hf : SectionTest T P f L)
    (h : T.Adm P) :
    Measurable ((T.Sigma P.sf).indicator f) ∧
      HolderOn (T.Sigma P.sf) 1 L ((T.Sigma P.sf).indicator f) := by
  have hh : HolderOn (T.Sigma P.sf) 1 L ((T.Sigma P.sf).indicator f) := by
    constructor
    · intro v x
      by_cases hx : x ∈ T.Sigma P.sf
      · rw [indicator_of_mem hx, indicator_of_mem ((Table.mem_sigma_tshift h v x).2 hx),
          hf.periodic v x hx]
      · rw [indicator_of_notMem hx,
          indicator_of_notMem (mt (Table.mem_sigma_tshift h v x).1 hx)]
    · intro x hx
      rw [indicator_of_mem hx]
      exact hf.bound x hx
    · intro x hx y hy
      rw [indicator_of_mem hx, indicator_of_mem hy, Real.rpow_one]
      exact hf.lip x hx y hy
  refine ⟨measurable_of_restrict_of_restrict_compl h.measurableSet_sigma ?_ ?_, hh⟩
  · exact (continuousOn_iff_continuous_domRestrict.mp (hh.continuousOn zero_lt_one)).measurable
  · have e : (T.Sigma P.sf)ᶜ.domRestrict ((T.Sigma P.sf).indicator f) = fun _ => 0 :=
      funext fun x => indicator_of_notMem x.2 _
    rw [e]
    exact measurable_const

/-- Lemma 20.5(ii) on the lifted section for class zero. -/
theorem equi_zero (h : T.Setup P w k₀ C₀ B Nc) {C θ : ℝ} (hd : ClassDecay T P w B Nc 1 C θ)
    {ν : Measure (E3 × E3)} (hν : ν ∈ T.cls P w B Nc 0) {f : E3 × E3 → ℝ} {L : ℝ}
    (hf : SectionTest T P f L) (n : ℕ) :
    |∫ x, f ((T.Fb P.sf)^[n] x) ∂ν - ∫ x, f x ∂(T.muFlat P.sf)| ≤ C * θ ^ n * L := by
  obtain ⟨hm, hh⟩ := hf.extend h.adm
  have hs := h.adm.const.sep
  have hμ := Table.ae_muFlat_sigma (T := T) hs P.sf_lt_τmin
  have h1 : ∫ x, (T.Sigma P.sf).indicator f ((T.Fb P.sf)^[n] x) ∂ν =
      ∫ x, f ((T.Fb P.sf)^[n] x) ∂ν :=
    integral_congr_ae (hν.2.1.mono fun _ hx =>
      indicator_of_mem (Table.Fb_iterate_mem h.hor hs P.sf_pos P.sf_lt_τmin hx n) f)
  have h2 : ∫ x, (T.Sigma P.sf).indicator f x ∂(T.muFlat P.sf) =
      ∫ x, f x ∂(T.muFlat P.sf) :=
    integral_congr_ae (hμ.mono fun _ hx => indicator_of_mem hx f)
  have key := hd _ _ hm hh 0 ν hν n
  rw [h1, h2, Nat.cast_zero, zero_mul, sub_zero, Real.rpow_natCast, mul_right_comm] at key
  exact key

/-- Equidistribution for projected CCL families at a fixed family exponent.
All constants precede the choice of family, test and collision count. -/
theorem equi_family (T : Table) (ht : T.FiniteHorizon) (hm : T.Mixing)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ < 1 / 4) :
    ∃ (P : Params) (w : WParams) (k : ℕ) (C₀ B : ℝ) (N : ℕ),
      P.γ = γ ∧ T.Setup P w k C₀ B N ∧ 1 ≤ N ∧
      ∃ C > 0, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
        ∀ G : Coll, P.IsStdFamily w B G → (∀ i, T.IsPair P (G.pair i)) →
          ∀ (f : E3 × E3 → ℝ) (L : ℝ), SectionTest T P f L → ∀ n : ℕ,
            |∫ x, f ((T.Fb P.sf)^[n] x) ∂(T.flatMeasColl P.sf G) -
              ∫ x, f x ∂(T.muFlat P.sf)| ≤ C * θ ^ n * L := by
  obtain ⟨P, w, k, C₀, B, N, he, h, hN, hd⟩ :=
    exists_class_decay T ht hm hγ (hγ'.trans (by norm_num))
  obtain ⟨C, hC, θ, hθ, hθ', hc⟩ := hd 1 zero_lt_one le_rfl
  exact ⟨P, w, k, C₀, B, N, he, h, hN, C, hC, θ, hθ, hθ', fun G hg hp _ _ hf =>
    equi_zero h hc (family_mem_zero h.adm G hg hp N) hf⟩

end Flows.Billiards3D.Collision
