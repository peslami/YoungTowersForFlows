module

public import Flows.Anosov.Scales.ScalesNestedPassages
public import Flows.Anosov.Scales.ScalesExchangeParameters
public import Flows.Anosov.Scales.ScalesPairPassages

/-! # Circuit estimates from the forward band -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    {δ l l' : ℝ} {n : ℕ}

/-- Scale of a band.
Use the terminal stable width of the original passage. -/
def Band.omega (Q : Band P n l) :=
  scale (Q.b-Q.a) |coord Q.S.g n Q.d - coord Q.S.g n Q.c| Q.whole

/-- Positive scale.
Use the strictly positive initial width. -/
theorem Band.omega_pos (Q : Band P n l) : 0 < Q.omega := by
  unfold Band.omega scale
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sub_pos.mpr Q.hor) (abs_nonneg _))
    (abs_nonneg _)

/-- Scale of a paired passage.
Read the terminal width in reversed coordinates. -/
theorem Paired.omega {Q : Band P n l} {R : Band P' n l'} (h : Paired Q R) :
    Q.omega = scale (Q.b-Q.a) (R.b-R.a) Q.whole := by
  rw [Band.omega,h.widths.2]

/-- Leading term for one forward passage.
Use margins to construct the paired band. -/
theorem forward_main_term (hs : Exchanged P P') (h : Reference A V)
    (hq : P.q * exp (2*δ) < 1) (hq' : P'.q * exp (2*δ) < 1) :
    ∃ η > 0, ∀ l > 0, ∀ l' > 0, ∀ B ≥ 0, ∀ T : ℝ, ∃ C > 0,
    ∀ n (Q : Band P n l), Margins Q η → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
    ∃ R : Band P' n l', Paired Q R ∧
      ∀ i ∈ Icc R.c R.d, ∀ j ∈ Icc R.c R.d, ∀ z ∈ Icc Q.c Q.d, ∀ u ∈ Icc Q.c Q.d,
        let α := min P.α P'.α
        let s := |coord Q.S.g n Q.d - coord Q.S.g n Q.c|
        |circuit Q R i j z u - R.fraction i j * Q.fraction z u * (orientation Q R * Q.whole)| ≤
          C*(Q.b-Q.a+s)*|j-i|^α*|u-z|^α ∧
        |circuit Q R i j z u| ≤ C*Q.omega*|j-i|^α*|u-z|^α := by
  obtain ⟨η,hη,hp⟩ := pair_passages P P' hs.1
  refine ⟨η,hη,?_⟩
  intro l hl l' hl' B hB T
  obtain ⟨C,hC,hf⟩ := main_term P P' h T hl hl' hB hq hq'
  refine ⟨C,hC,?_⟩
  intro n Q hm hv hg
  obtain ⟨R,hr⟩ := hp _ _ _ Q hm hv
  refine ⟨R,hr,?_⟩
  rw [hr.omega,hr.widths.2]
  exact hf _ Q R hr hg

/-- Nested comparison for forward passages.
Apply the comparison to both paired bands. -/
theorem forward_nested (hs : Exchanged P P') (h : Reference A V)
    (hq : P.q * exp (2*δ) < 1) (hq' : P'.q * exp (2*δ) < 1) :
    ∃ η > 0, ∀ l > 0, ∀ l' > 0, ∀ B ≥ 0, ∀ T : ℝ, ∃ C > 0, ∃ c > 0,
    ∀ n k (Q : Band P n l) (D : Band P (n+k) l), Within Q D →
      Margins Q η → Margins D η → l' ≤ Q.d-Q.c → Q.bothEnds h B δ T →
      C⁻¹ * exp (-(C*k)) * Q.omega ≤ D.omega ∧
      D.omega ≤ C * exp (-(c*k)) * Q.omega := by
  obtain ⟨η,hη,hp⟩ := pair_passages P P' hs.1
  refine ⟨η,hη,?_⟩
  intro l hl l' hl' B hB T
  obtain ⟨L,F,H,c,hL,hF,_,hc,hf⟩ := nested P P' h T hl hl' hB hq hq'
  let C := max F (max H L⁻¹)
  have h₁ : F ≤ C := le_max_left _ _
  have h₂ : H ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC := hF.trans_le h₁
  have h₃ : C⁻¹ ≤ L := (inv_le_comm₀ hC hL).mpr
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C,hC,c,hc,?_⟩
  intro n k Q D hw hu hv hlq hg
  have hld : l' ≤ D.d-D.c := by rwa [hw.top,hw.bottom]
  obtain ⟨R,hr⟩ := hp _ _ _ Q hu hlq
  obtain ⟨E,he⟩ := hp _ _ _ D hv hld
  have hh := hf _ _ _ _ hw R E hr he hg
  simp only [Nat.add_sub_cancel_left,← hr.omega,← he.omega] at hh
  have h₄ := Q.omega_pos
  constructor
  · refine le_trans ?_ hh.1
    gcongr
  refine le_trans hh.2 ?_
  gcongr

end Flows.Anosov.Scales
