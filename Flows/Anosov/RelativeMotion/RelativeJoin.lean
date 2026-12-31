module

public import Flows.Anosov.RelativeMotion.RelativeUniform

/-! # Joining limits across a stable label -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {I J J₁ J₂ : Set ℝ}
    {r D B q y z c a b u v : ℝ} {l k : ℝ → ℝ → ℝ} {f g : ℝ → ℝ}

/-- Product bounds.
Add the two logarithmic distortion bounds. -/
theorem range_mul (ha : a ∈ Icc (exp (-D)) (exp D))
    (hb : b ∈ Icc (exp (-D)) (exp D)) :
    a*b ∈ Icc (exp (-(D+D))) (exp (D+D)) := by
  rw [neg_add,exp_add,exp_add]
  exact ⟨mul_le_mul ha.1 hb.1 (exp_pos _).le ((exp_pos _).le.trans ha.1),
    mul_le_mul ha.2 hb.2 ((exp_pos _).le.trans hb.1) (exp_pos _).le⟩

/-- Difference of products.
Estimate both changes with the same decay rate. -/
theorem dist_mul (ha : a ∈ Icc (exp (-D)) (exp D))
    (hv : v ∈ Icc (exp (-D)) (exp D)) :
    dist (a*b) (u*v) ≤ exp D * (dist b v + dist a u) := by
  have h₁ := (exp_pos _).le.trans ha.1
  have h₂ := (exp_pos _).le.trans hv.1
  rw [mul_add]
  refine (dist_triangle _ (a*v) _).trans (add_le_add ?_ ?_)
  · rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg h₁,← Real.dist_eq]
    exact mul_le_mul_of_nonneg_right ha.2 dist_nonneg
  rw [Real.dist_eq,← sub_mul,abs_mul,abs_of_nonneg h₂,← Real.dist_eq,mul_comm]
  exact mul_le_mul_of_nonneg_right hv.2 dist_nonneg

/-- Renormalization.
Cancel the common derivative at the intermediate label. -/
theorem split_rho {d : ℕ → ℝ → ℝ} {i : ℕ}
    (he : a = z ∧ b = c ∨ a = c ∧ b = z)
    (hp : 0 < rho d i c b) :
    rho d i y z = rho d i y a * rho d i c b := by
  have hn : deriv (coord d i) c ≠ 0 := by
    intro h
    simp [rho,h] at hp
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [rho,hn]
  unfold rho
  rw [mul_comm,div_mul_div_cancel₀ hn]

/-- Joined limit.
Multiply the two limits after restricting to the corresponding intervals. -/
theorem Limit.join (h₁ : Limit s U I J₁ y r D B q l)
    (h₂ : Limit s U I J₂ c r D B q k)
    (hf : Continuous f) (hg : Continuous g)
    (h₁' : J₁ ⊆ J) (h₂' : J₂ ⊆ J)
    (hf' : MapsTo f J J₁) (hg' : MapsTo g J J₂)
    (he : ∀ z ∈ J, f z = z ∧ g z = c ∨ f z = c ∧ g z = z)
    (hy : f y = y ∧ g y = c) :
    Limit s U I J y r (D+D) (2*exp D*B) q (fun x z => l x (f z)*k x (g z)) := by
  constructor
  · intro x hx ε hε
    let δ := ε/(2*exp D)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [h₁.uniform x hx δ hδ,h₂.uniform x hx δ hδ,self_mem_nhdsWithin] with w hw hw' hw''
    intro z hz
    refine (dist_mul (h₁.range w hw'' _ (hf' hz)) (h₂.range x hx _ (hg' hz))).trans_lt ?_
    exact (mul_lt_mul_of_pos_left (add_lt_add (hw' _ (hg' hz)) (hw _ (hf' hz)))
      (exp_pos D)).trans_eq (by unfold δ; field_simp; ring)
  · intro x hx
    exact ((h₁.continuous x hx).comp hf.continuousOn hf').mul
      ((h₂.continuous x hx).comp hg.continuousOn hg')
  · intro x hx
    rw [hy.1,hy.2,h₁.unit x hx,h₂.unit x hx,mul_one]
  · intro x hx z hz
    exact range_mul (h₁.range x hx _ (hf' hz)) (h₂.range x hx _ (hg' hz))
  intro x hx n R S hS hx' hJ i hi z hz
  obtain ⟨ha,ha'⟩ := h₁.finite x hx n R S hS hx' (h₁'.trans hJ) i hi _ (hf' hz)
  obtain ⟨hb,hb'⟩ := h₂.finite x hx n R S hS hx' (h₂'.trans hJ) i hi _ (hg' hz)
  rw [split_rho (y := y) (he z hz) ((exp_pos _).trans_le hb.1)]
  refine ⟨range_mul ha hb,(dist_mul ha (h₂.range x hx _ (hg' hz))).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add hb' ha') (exp_pos D).le).trans_eq (by ring)

end Flows.Anosov.Relative
