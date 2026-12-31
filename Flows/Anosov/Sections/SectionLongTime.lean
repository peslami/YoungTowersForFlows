module

public import Flows.Anosov.Sections.SectionWindows

/-! # Time windows for an expansion step -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
    {T : ℝ} {B S : Set M}

/-- The short time windows for one expansion step. -/
def window {n : ℕ} (h : ℝ) (j : Fin (n+1)) : Set ℝ :=
  Icc (j.val*h) (j.val*h + h)

/-- Coverage including the final time. -/
theorem cover_windows {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∀ t ∈ Icc 0 (n*h), ∃ j : Fin (n+1), t ∈ window h j := by
  intro t ht
  have hl := Nat.floor_le (div_nonneg ht.1 hh.le)
  have hn : ⌊t/h⌋₊ ≤ n := by exact_mod_cast hl.trans ((div_le_iff₀ hh).mpr ht.2)
  refine ⟨⟨_,Nat.lt_succ_of_le hn⟩,(le_div_iff₀ hh).mp hl,?_⟩
  have hu := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t/h))
  rw [add_mul,one_mul] at hu
  exact hu.le

/-- Long-time part of Lemma 16.1.
The constants for length expansion and the diameter of the excluded
parameters are fixed before the time step. The size threshold for
the geometric estimates may then depend on that step. -/
theorem uniform_avoidance {h c δ C K : ℝ} (hh : 0 < h) (hc : 0 < c)
    (hd : 0 < δ) (hC : 0 ≤ C) (hK : 0 < K)
    (P : ℝ → Set M → Prop) (ball : ℝ → Set M)
    (compact : ∀ r > 0, ∀ U, P r U → IsCompact U ∧ U.Nonempty)
    (geo : ∀ n : ℕ, 0 < n → ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U, P r U → ∃ (γ : ℝ → M) (L : ℝ),
        K * exp (c*(n*h)) * (δ*r) ≤ L ∧
        MapsTo γ (Icc 0 L) (A.act (n*h) '' U) ∧
        (∀ z : ℝ, 0 ≤ z → z+δ*r ≤ L → P r (γ '' Icc z (z+δ*r))) ∧
        ∀ j : Fin (n+1), ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 L,
          ∀ t ∈ window h j, ∀ u ∈ window h j,
            A.act t (γ x) ∈ ball r → A.act u (γ y) ∈ ball r → y-x ≤ C*r) :
    ∃ T > 0, ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ U, P r U → ∃ x ∈ U, ∀ t, T ≤ t → A.act t x ∉ ball r := by
  obtain ⟨n,hn,hw⟩ := window_count hh hc hd hC hK
  obtain ⟨r₀,hr₀,hg⟩ := geo n hn
  refine ⟨n*h,by positivity,r₀,hr₀,?_⟩
  intro r hr hr' U hU
  apply A.avoid_late (by positivity) (P r) hU (compact r hr)
  intro V hV
  obtain ⟨γ,L,hl,hs,hp,ht⟩ := hg r hr hr' V hV
  exact A.select_arc (P r) (n+1) (window h) (cover_windows hh n) γ (mul_pos hd hr)
    (mul_nonneg hC hr.le) ((hw r hr).trans hl) hs hp ht

end Flows.Anosov.Flow
