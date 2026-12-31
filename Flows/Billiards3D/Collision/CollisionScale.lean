import Flows.Billiards3D.Collision.Collision

/-! # CollisionScale -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Flows.Billiards3D.Collision

variable {T : Table} {P : Params} {w : WParams} {k₀ Nc : ℕ} {C₀ B : ℝ}

/-- Search radius for the full tangency cutoff, including
the two endpoint margins and the shift back to the graph. -/
noncomputable def radius (c : TableConst) : ℝ := 2 * c.κ⁻¹ + 2 * c.τmax + 2 * c.sf + 3

/-- The two scale conditions for the tangency slabs. -/
structure Small (T : Table) (P : Params) : Prop where
  bounds : T.MassSmall P
  slope : 2 * (slopeC P.b (radius P.toTableConst) * (1 + P.Z) * (2 * P.δ) ^ P.γ) ≤
    T.massm P.toTableConst / 2

/-- Both conditions hold throughout a final interval of graph sizes. -/
theorem small_scale (T : Table) (P₀ : Params) :
    ∃ δ₀ > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ δ₀ → Small T P := by
  obtain ⟨d, hd, hb⟩ := T.exists_massSmall P₀
  have hp : Tendsto (fun δ : ℝ => (2 * δ) ^ P₀.γ) (𝓝 0) (𝓝 0) := by
    have := ((continuous_const.mul continuous_id).rpow_const (f := fun δ : ℝ => 2 * δ)
      (p := P₀.γ) fun _ => .inr P₀.γ_pos.le).tendsto 0
    simpa [Real.zero_rpow P₀.γ_pos.ne'] using this
  have hs : Tendsto (fun δ : ℝ => 2 * (slopeC P₀.b (radius P₀.toTableConst) *
      (1 + P₀.Z) * (2 * δ) ^ P₀.γ)) (𝓝 0) (𝓝 0) := by
    simpa using (hp.const_mul (slopeC P₀.b (radius P₀.toTableConst) * (1 + P₀.Z))).const_mul 2
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (hs.eventually_le_const (half_pos (T.massm_pos P₀.toTableConst)))
  refine ⟨min d (r / 2), lt_min hd (by positivity), fun P hP hδ =>
    ⟨hb P hP (le_min_iff.mp hδ).1, ?_⟩⟩
  obtain ⟨e1, _, e3, e4, e5, _⟩ := hP
  rw [e1, e3, e4, e5]
  apply h (y := P.δ)
  rw [Real.dist_eq, sub_zero, abs_of_pos P.δ_pos]
  linarith [(le_min_iff.mp hδ).2]

/-- For Lemma 20.5. Select one setup for all three clauses.
Adapted from Billiard3D, CLT/Setup.lean (Apache License 2.0), with an extra smallness condition on the scale. -/
theorem exists_small_setup_at (T : Table) {c : TableConst} (hc : T.IsConst c)
    (hT : T.FiniteHorizon) (hmix : T.Mixing) {γ : ℝ} (h0 : 0 < γ)
    (h1 : γ < 1 / 2) : ∃ (P : Params) (w : WParams) (k₀ : ℕ) (C₀ B : ℝ) (Nc : ℕ),
      P.toTableConst = c ∧ P.γ = γ ∧ T.Setup P w k₀ C₀ B Nc ∧ Small T P := by
  have ha : 0 < c.χ ^ (c.M + 1) * c.aplus := mul_pos (pow_pos c.χ_pos _) c.aplus_pos
  have hb : 0 < 3 / 16 * c.τmin := by have := c.τmin_pos; positivity
  set a := c.χ ^ (c.M + 1) * c.aplus
  set b := 3 / 16 * c.τmin
  set Z := max (T.Zflat c a b γ) (max (2 * c.sf⁻¹) ((1 + √(1 - 4 * a * b)) / (2 * b)))
  have hZ0 : 0 ≤ Z :=
    le_trans (by have := c.sf_pos; positivity) ((le_max_left _ _).trans (le_max_right _ _))
  set cc := 2 * |T.cflat c a b Z γ| + 1
  set δ := min (b / 8) (T.δstd c a b Z γ)
  have hδ : 0 < δ := lt_min (by positivity) (Table.δstd_pos ha hb hZ0)
  have hcc : 2 * T.cflat c a b Z γ ≤ cc := by
    have := le_abs_self (T.cflat c a b Z γ); linarith
  have hcc' : T.cflat c a b Z γ ≤ cc := by
    have := le_abs_self (T.cflat c a b Z γ); have := abs_nonneg (T.cflat c a b Z γ); linarith
  let P₀ : Params := Params.mk c a b δ Z γ cc ha le_rfl hb le_rfl hδ (min_le_left _ _)
    ((le_max_right _ _).trans (le_max_right _ _)) h0 h1 (by positivity)
  -- the smallness of `δ`, as in `decay_of_mixing`
  obtain ⟨w, k₀, C₀, hk₀, hC₀, h⟩ := sources T c ha
  obtain ⟨δ₁, hδ₁, hs⟩ := h P₀ rfl rfl
  obtain ⟨δ₂, hδ₂, h2f⟩ := two_families T P₀
  obtain ⟨δ₃, hδ₃, hE⟩ := equi_of_mixing T P₀
  obtain ⟨δ₄, hδ₄, h4⟩ := small_scale T P₀
  have hδ' : 0 < min δ (min δ₁ (min δ₂ (min δ₃ δ₄))) := lt_min hδ (lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ hδ₄)))
  let P : Params := Params.mk c a b (min δ (min δ₁ (min δ₂ (min δ₃ δ₄)))) Z γ cc ha le_rfl hb le_rfl hδ'
    ((min_le_left _ _).trans (min_le_left _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) h0 h1 (by positivity)
  have hP : P.SameBut P₀ := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hδm : P.δ ≤ min δ₁ (min δ₂ (min δ₃ δ₄)) := min_le_right _ _
  have hδ1 : P.δ ≤ δ₁ := hδm.trans (min_le_left _ _)
  have hδ2 : P.δ ≤ δ₂ := hδm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h34 : P.δ ≤ min δ₃ δ₄ := hδm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ3 := h34.trans (min_le_left _ _)
  have hδ4 := h34.trans (min_le_right _ _)
  have hA : T.Adm P := ⟨hc, le_max_left _ _, hcc', (min_le_left _ _).trans (min_le_right _ _)⟩
  have hZ : 2 * P.sf⁻¹ ≤ P.Z := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨hev, hsrc⟩ := hs P hP hδ1 hA hcc hZ
  have hB : 2 * C₀ ≤ 2 * C₀ := le_rfl
  have hEq := hE P hP hδ3 hA hcc hZ hmix w k₀ C₀ (2 * C₀) hk₀ hC₀ hB hev (1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨ε', hε', h2f⟩ := h2f P hP hδ2 hA hcc w k₀ C₀ (2 * C₀) (1 / 2) hk₀ hC₀ hB
    (by norm_num) (by norm_num) hev
  obtain ⟨N₀, hN₀⟩ := h2f ε' hε' le_rfl (hEq ε' hε')
  obtain ⟨CR, hCR, hreg⟩ := regular T P w hk₀ hC₀ hB
  exact ⟨P, w, k₀, C₀, 2 * C₀, max N₀ k₀, rfl, rfl,
    { hor := hT
      adm := hA
      c_ge := hcc
      Z_ge := hZ
      one_le_k₀ := hk₀
      C₀_pos := hC₀
      B_ge := hB
      Nc_ge := le_max_right _ _
      evolves := hev
      two := hN₀ _ (le_max_left _ _)
      sources := hsrc _ _ hB (le_max_right _ _)
      regular := ⟨CR, hCR, (hreg P ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hA hcc hev).2⟩ }, h4 P hP hδ4⟩

/-- Without a prescribed section, use any valid table constants. -/
theorem exists_small_setup (T : Table) (hT : T.FiniteHorizon) (hmix : T.Mixing) {γ : ℝ} (h0 : 0 < γ)
    (h1 : γ < 1 / 2) : ∃ (P : Params) (w : WParams) (k₀ : ℕ) (C₀ B : ℝ) (Nc : ℕ),
      P.γ = γ ∧ T.Setup P w k₀ C₀ B Nc ∧ Small T P := by
  obtain ⟨c,hc⟩ := Table.exists_isConst hT
  obtain ⟨P,w,k,C,B,N,_,h⟩ := exists_small_setup_at T hc hT hmix h0 h1
  exact ⟨P,w,k,C,B,N,h⟩

end Flows.Billiards3D.Collision
