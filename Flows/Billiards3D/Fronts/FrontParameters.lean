import Flows.Billiards3D.Collision.CollisionScale
import Flows.Billiards3D.Rotation.RotationSelection

/-! # Choice of the class of single wave fronts -/

open Billiard3D
noncomputable section
namespace Flows.Billiards3D.Front

variable {T : Table} {c : TableConst} {a b h γ : ℝ}

/-- Parameters for single fronts.
Fix the table, the graph parameters and the advance before choosing the
initial pair or heir. The reduction and the estimates at all collision
counts may use different constants. -/
structure FrontClass (T : Table) (P : Params) (h : ℝ) : Prop where
  adm : T.Adm P
  cone : P.b ≤ P.sf/8
  advance : Rotation.room P h
  radius : P.δ ≤ h/8
  small : Collision.Small T P
  growth : ∃ A B D : ℝ, 0 < A ∧ 0 < B ∧ 0 < D ∧ Growth T P A B D
  reduction : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ Rotation.Reduction T P A B

/-- Common radius threshold.
Keep all parameters except the radius fixed. Intersect the three
ranges for the tangency estimates, growth and the recent heirs. -/
theorem front_threshold {P₀ : Params} (ha : T.Adm P₀) (hb : P₀.b ≤ P₀.sf/8)
    (hh : 0 < h) (hh' : h ≤ P₀.sf/8) :
    ∃ r > 0, ∀ P : Params, P.SameBut P₀ → P.δ ≤ r → FrontClass T P h := by
  obtain ⟨d₁,h₁,hs⟩ := Collision.small_scale T P₀
  obtain ⟨d₂,h₂,hg⟩ := growth T P₀
  obtain ⟨d₃,h₃,hr⟩ := Rotation.reductions T P₀
  have hd := P₀.δ_pos
  refine ⟨min P₀.δ (min (h/8) (min d₁ (min d₂ d₃))),by positivity,?_⟩
  intro P hP hδ
  simp only [le_min_iff] at hδ
  obtain ⟨hd',hu,hs',hg',hr'⟩ := hδ
  obtain ⟨e₀,e₁,e₂,e₃,e₄,e₅⟩ := id hP
  have ha' : T.Adm P := by
    constructor
    · rw [e₀]
      exact ha.const
    · rw [e₀,e₁,e₂,e₃,e₄]
      exact ha.Z_ge
    · rw [e₀,e₁,e₂,e₃,e₄,e₅]
      exact ha.c_ge
    · rw [e₀,e₁,e₂,e₃,e₄]
      exact hd'.trans ha.δ_le
  exact ⟨ha',by rwa [e₀,e₂],⟨hh,by rwa [e₀],by rw [e₀,e₂]; linarith⟩,
    hu,hs P hP hs',hg P hP hg' ha',hr P hP hr' ha'⟩

/-- Prescribed cones and exponent.
For any sufficiently large curvature bound choose the lower threshold
for the logarithmic density bound. Every larger bound then admits a
whole interval of chart radii, with the chosen cone and exponent. -/
theorem front_parameters_at (hc : T.IsConst c) (ha : 0 < a)
    (ha' : a ≤ c.χ^(c.M+1)*c.aplus) (hb : 0 < b) (hb' : b ≤ c.sf/8)
    (hh : 0 < h) (hh' : h ≤ c.sf/8) (hg : 0 < γ) (hg' : γ < 1/2) :
    ∃ Z₀ > 0, ∀ Z : ℝ, Z₀ ≤ Z → ∃ D₀ > 0, ∀ D : ℝ, D₀ ≤ D →
      ∃ r > 0, ∀ δ : ℝ, 0 < δ → δ ≤ r → ∃ P : Params,
        P.toTableConst = c ∧ P.a = a ∧ P.b = b ∧ P.γ = γ ∧ P.Z = Z ∧ P.c = D ∧
        P.δ = δ ∧ FrontClass T P h := by
  have hu : b ≤ 3/16*c.τmin := by
    unfold TableConst.sf at hb'
    linarith [c.τmin_pos]
  let Z₀ := max (T.Zflat c a b γ) ((1 + Real.sqrt (1-4*a*b))/(2*b))
  have hZ₀ : 0 < Z₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨Z₀,hZ₀,fun Z hZ => ⟨max 1 (T.cflat c a b Z γ),by positivity,?_⟩⟩
  intro D hD
  have hD' := zero_lt_one.trans_le ((le_max_left _ _).trans hD)
  let d := min (b/8) (T.δstd c a b Z γ)
  have hd : 0 < d := lt_min (by positivity) (Table.δstd_pos ha hb (hZ₀.le.trans hZ))
  let Q (δ : ℝ) (hδ : 0 < δ) (he : δ ≤ d) : Params :=
    ⟨c,a,b,δ,Z,γ,D,ha,ha',hb,hu,hδ,he.trans (min_le_left _ _),
      (le_max_right _ _).trans hZ,hg,hg',hD'⟩
  have hadm : T.Adm (Q d hd le_rfl) :=
    ⟨hc,(le_max_left _ _).trans hZ,(le_max_right _ _).trans hD,min_le_right _ _⟩
  obtain ⟨r,hr,hw⟩ := front_threshold hadm hb' hh hh'
  refine ⟨min d r,lt_min hd hr,fun δ hδ he => ?_⟩
  exact ⟨Q δ hδ (he.trans (min_le_left _ _)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    hw _ ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ (he.trans (min_le_right _ _))⟩

/-- A class for every permitted exponent.
Use the largest allowed cone constants and advance. -/
theorem front_parameters (hT : T.FiniteHorizon) (hγ : 0 < γ) (hγ' : γ < 1/2) :
    ∃ h : ℝ, ∃ P : Params, P.γ = γ ∧ FrontClass T P h := by
  obtain ⟨c,hc⟩ := Table.exists_isConst hT
  have ha := mul_pos (pow_pos c.χ_pos (c.M+1)) c.aplus_pos
  have hb : 0 < c.sf/8 := div_pos c.sf_pos (by norm_num)
  obtain ⟨Z,_,hZ⟩ := front_parameters_at hc ha le_rfl hb le_rfl hb le_rfl hγ hγ'
  obtain ⟨D,_,hD⟩ := hZ Z le_rfl
  obtain ⟨r,hr,h⟩ := hD D le_rfl
  obtain ⟨P,_,_,_,hg,_,_,_,hp⟩ := h r hr le_rfl
  exact ⟨_,P,hg,hp⟩

end Flows.Billiards3D.Front
