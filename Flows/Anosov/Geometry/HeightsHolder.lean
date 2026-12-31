module

public import Flows.Anosov.Geometry.HeightsDouble

/-! # Hölder regularity of the reference circuit -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Flow.Heights
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} {α B C : ℝ} (R : Heights A b)

/-- Repeated doubling.
Extend the side and constant bounds by equal powers of two. -/
theorem repeated (h : SideEstimate A b (R.I ×ˢ R.J) α B C) (n : ℕ) :
    SideEstimate A b (R.I ×ˢ R.J) α (2^n*B) (2^n*C) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ',mul_assoc,mul_assoc]
    exact R.double ih

/-- Comparison on the whole rectangle.
Choose enough doublings to exceed the diameter. -/
theorem entire (hs : IsCompact (R.I ×ˢ R.J)) (hB : 0 < B) (hC : 0 < C)
    (h : SideEstimate A b (R.I ×ˢ R.J) α B C) :
    ∃ K : ℝ, 0 < K ∧ ∀ u ∈ R.I ×ˢ R.J, ∀ v ∈ R.I ×ˢ R.J,
      ∀ u' ∈ R.I ×ˢ R.J, ∀ v' ∈ R.I ×ˢ R.J, Parallel u v u' v' →
      ∀ d : ℝ, dist u u' ≤ d → dist v v' ≤ d →
        |A.advance b u v 0 - A.advance b u' v' 0| ≤ K * d ^ α := by
  obtain ⟨D,hD⟩ := isBounded_iff.mp hs.isBounded
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D/B) (show (1:ℝ) < 2 by norm_num)
  have h' := ((div_lt_iff₀ hB).mp hn).le
  refine ⟨2^n*C,by positivity,?_⟩
  intro u hu v hv u' hu' v' hv' hp
  exact R.repeated h n _ hu _ hv _ hu' _ hv' hp ((hD hu hv).trans h') ((hD hu' hv').trans h')

/-- Signed side expression.
Use the four directed advances in the order of the circuit. -/
theorem signed (x y : ℝ) :
    R.D x y = A.advance b (R.a,R.d) (x,R.d) 0 + A.advance b (x,R.d) (x,y) 0 -
      A.advance b (R.a,y) (x,y) 0 - A.advance b (R.a,R.d) (R.a,y) 0 := by
  simp only [D,Circulation.Form.D,Circulation.Form.time,advance,height,integral_x,integral_y]
  ring

/-- Hölder regularity on a compact rectangle.
Compare corresponding sides of the two reference circuits. -/
theorem holder (A : Flow M) :
    ∃ α : ℝ, 0 < α ∧ ∀ {b : Chart M} (R : Heights A b), IsCompact (R.I ×ˢ R.J) →
      ∃ K : ℝ, 0 < K ∧ ∀ u ∈ R.I ×ˢ R.J, ∀ v ∈ R.I ×ˢ R.J,
        |R.D u.1 u.2 - R.D v.1 v.2| ≤ K * dist u v ^ α := by
  obtain ⟨α,ha,h⟩ := compact_sides A
  refine ⟨α,ha,?_⟩
  intro b R hs
  obtain ⟨B,C,hB,hC,h'⟩ := h b R.adapted _ hs ⟨(R.a,R.d),R.ha,R.hd⟩ R.target
  obtain ⟨K,hK,g⟩ := R.entire hs hB hC h'
  refine ⟨4*K,by positivity,?_⟩
  intro u hu v hv
  have h₀ : (R.a,R.d) ∈ R.I ×ˢ R.J := ⟨R.ha,R.hd⟩
  have h₁ : (u.1,R.d) ∈ R.I ×ˢ R.J := ⟨hu.1,R.hd⟩
  have h₂ : (v.1,R.d) ∈ R.I ×ˢ R.J := ⟨hv.1,R.hd⟩
  have h₃ : (R.a,u.2) ∈ R.I ×ˢ R.J := ⟨R.ha,hu.2⟩
  have h₄ : (R.a,v.2) ∈ R.I ×ˢ R.J := ⟨R.ha,hv.2⟩
  have hx : dist (u.1,R.d) (v.1,R.d) ≤ dist u v := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact le_max_left _ _
  have hy : dist (R.a,u.2) (R.a,v.2) ≤ dist u v := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
    exact le_max_right _ _
  have hz : dist (R.a,R.d) (R.a,R.d) ≤ dist u v := by rw [dist_self]; exact dist_nonneg
  have p := abs_le.mp (g _ h₀ _ h₁ _ h₀ _ h₂ (Or.inr ⟨rfl,rfl⟩) _ hz hx)
  have q := abs_le.mp (g _ h₁ _ hu _ h₂ _ hv (Or.inl ⟨rfl,rfl⟩) _ hx le_rfl)
  have r := abs_le.mp (g _ h₃ _ hu _ h₄ _ hv (Or.inr ⟨rfl,rfl⟩) _ hy le_rfl)
  have s := abs_le.mp (g _ h₀ _ h₃ _ h₀ _ h₄ (Or.inl ⟨rfl,rfl⟩) _ hz hy)
  rw [R.signed,R.signed]
  apply abs_le.mpr
  constructor <;> linarith only [p,q,r,s]

end Flows.Anosov.Flow.Heights
