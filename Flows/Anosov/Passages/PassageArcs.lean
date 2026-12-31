module

public import Flows.Anosov.Passages.PassageLength

/-! # Passages determined by short arcs -/

@[expose] public section
open Set Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} {T t r K c : ℝ}

/-- Strong arc estimates.
Contract backward from the final unstable arc and forward from the initial stable arc. -/
theorem contraction (A : Flow M) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ T t : ℝ, t ∈ Icc 0 T →
      ∀ γ σ : ℝ → M, Tangent A.unstable γ → Tangent A.stable σ →
      length A (A.act (t-T) ∘ γ) ≤ ENNReal.ofReal (K * exp (-c*(T-t))) * length A γ ∧
      length A (A.act t ∘ σ) ≤ ENNReal.ofReal (K * exp (-c*t)) * length A σ := by
  obtain ⟨K,c,hK,hc,h⟩ := Plante.rates A
  refine ⟨K,c,hK,hc,?_⟩
  intro T t ht γ σ hγ hσ
  rw [← neg_sub T t]
  exact ⟨hγ.contract (h _ (sub_nonneg.mpr ht.2)).2,hσ.contract (h t ht.1).1⟩

/-- Link by two short curves.
Join two orbit segments through a third using the two strong directions. -/
def joined (A : Flow M) (T r : ℝ) (p q : M) :=
  ∃ (z : M) (γ σ : ℝ → M), Tangent A.unstable γ ∧ Tangent A.stable σ ∧
    γ 0 = A.act T p ∧ γ 1 = A.act T z ∧ σ 0 = z ∧ σ 1 = q ∧
    length A γ ≤ ENNReal.ofReal r ∧ length A σ ≤ ENNReal.ofReal r

/-- Distance along the passage.
Combine both endpoint estimates by the triangle inequality. -/
theorem joined.bound (h : joined A T r p q) (hr : 0 ≤ r) (ht : t ∈ Icc 0 T)
    (hK : 0 < K) (hc : 0 < c)
    (hb : ∀ u : ℝ, 0 ≤ u →
      Plante.Contracts A A.stable u (K*exp (-c*u)) ∧
      Plante.Contracts A A.unstable (-u) (K*exp (-c*u))) :
    dist (A.act t q) (A.act t p) ≤ 2*K*r := by
  obtain ⟨z,γ,σ,hγ,hσ,hp,hz,hz',hq,hg,hs⟩ := h
  have hu := hγ.distance (hb _ (sub_nonneg.mpr ht.2)).2 hr hg
  have hv := hσ.distance (hb t ht.1).1 hr hs
  rw [hp,hz,A.add,A.add,neg_sub,sub_add_cancel] at hu
  rw [hz',hq] at hv
  have he (u : ℝ) (hu : 0 ≤ u) : K * exp (-c*u) * r ≤ K*r := by
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hu))) hr
  rw [dist_comm]
  refine (dist_triangle _ (A.act t z) _).trans ?_
  rw [two_mul,add_mul]
  exact add_le_add (hu.trans (he _ (sub_nonneg.mpr ht.2))) (hv.trans (he _ ht.1))

/-- Common itinerary from small lengths.
Use the distance bounds at integer times and the uniform domain radius. -/
theorem from_lengths (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ r > 0, ∀ U ∈ s, ∀ p ∈ U.core, ∀ n : ℕ, ∃ S : Itinerary A n,
      S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧ S.follows p ∧
      ∀ q : M, joined A n r p q → S.follows q := by
  obtain ⟨δ,hδ,hh⟩ := common s hn hc
  obtain ⟨K,c,hK,hc,hb⟩ := Plante.rates A
  let r := δ/(4*K)
  have hr : 0 < r := by unfold r; positivity
  have hl : 2*K*r < δ := by unfold r; field_simp; linarith
  refine ⟨r,hr,?_⟩
  intro U hu p hp n
  obtain ⟨S,he,hm,hs⟩ := hh U hu p hp n
  refine ⟨S,he,hm,hs p (by intro i _; simpa using hδ),?_⟩
  intro q h
  apply hs
  intro i hi
  exact (h.bound hr.le ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hi⟩ hK hc hb).trans_lt hl

end Flows.Anosov.Passage
