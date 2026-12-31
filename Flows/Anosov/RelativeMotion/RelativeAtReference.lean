module

public import Flows.Anosov.RelativeMotion.RelativeParameters

/-! # Uniform estimates at a reference point -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {V : Volume M} {n i : ℕ}

/-- Tracked passage at a reference point.
Fix the reference labels for the Jacobian and all relative ratios. -/
structure AtReference (P : Parameters A) (R : Slice U n P.r) (S : Itinerary A n)
    (x y : ℝ) (J : Set ℝ) (w : ℝ → ℝ) (j : ℕ → ℝ) (G : ℝ) : Prop where
  tracked : R.Tracks P.s S
  initial : x ∈ R.I
  stable : y ∈ J
  inside : J ⊆ R.J
  ratios : ∀ i ≤ n, ∀ z ∈ J, rho S.g i y z ∈ Icc (exp (-P.D)) (exp P.D) ∧
    dist (rho S.g i y z) (w z) ≤ P.B*P.q^i
  positive : ∀ i, 0 < j i
  bound : 0 < G
  product : ∀ i ≤ n, |deriv (coord S.f i) x * deriv (coord S.g i) y| ≤ G*j i

/-- Choice of reference height.
Allow any initial time shift within the stated range. -/
theorem Parameters.at_reference (P : Parameters A) (h : Reference A V) (T : ℝ) :
    ∃ G > 0, ∀ U : Box A, ∀ (I J : Set ℝ) (y : ℝ) (l : ℝ → ℝ → ℝ),
      Limit P.s U I J y P.r P.D P.B P.q l → y ∈ J → ∀ x ∈ I, ∀ t : ℝ, |t| ≤ T →
      ∀ n (R : Slice U n P.r) (S : Itinerary A n), R.Tracks P.s S →
      x ∈ R.I → J ⊆ R.J →
      AtReference P R S x y J (l x) (fun i => h.jac i (A.act t (disk U.b (x,y)))) G := by
  obtain ⟨G,hG,hj⟩ := shifted_product P.s P.nonempty h T
  refine ⟨G,hG,?_⟩
  intro U I J y l hl hy x hx t ht n R S hS hx' hJ
  exact ⟨hS,hx',hy,hJ,hl.finite x hx n R S hS hx' hJ,fun _ => h.jac_pos _ _,hG,
    hj _ U n R S hS x hx' y (hJ hy) t ht⟩

variable {P : Parameters A} {R : Slice U n P.r} {S : Itinerary A n}
    {x y u G : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Uniform regularity.
Use the scalar derivative bounds on all realized labels. -/
theorem Parameters.regular (P : Parameters A) {R : Slice U n P.r} (hS : R.Tracks P.s S) :
    Passage.Regular S.f R.I n P.m P.K P.η ∧ Passage.Regular S.g R.J n P.m P.K P.η := by
  obtain ⟨hW,hw,_,_,hp⟩ := hS
  refine S.steps P.lower P.upper P.exponent (fun i hi =>
    P.estimates _ (hw i hi.le) _ (hw (i+1) hi)) ⟨_,R.hx⟩ ⟨_,R.hy⟩ ?_
  intro x hx y hy
  obtain ⟨hf,he⟩ := (hp _ hx _ hy).2.2
  exact ⟨_,hf,by rw [hW,he]⟩

/-- Distortion constant.
Use one upper bound for logarithmic distortion. -/
def Parameters.osc (P : Parameters A) := distortionBound P.m P.K P.η P.ν P.L

/-- Distortion along the passage.
Compare the unstable derivatives at two initial labels. -/
theorem Parameters.distortion (P : Parameters A) {R : Slice U n P.r}
    (hS : R.Tracks P.s S) (hi : i ≤ n) :
    ∀ x ∈ R.I, ∀ u ∈ R.I,
      |log |deriv (coord S.f i) x| - log (|deriv (coord S.f i) u|)| ≤ P.osc := by
  obtain ⟨hf,hg⟩ := P.regular hS
  have h := P.widths U n R S hS
  exact (Passage.distortion hf hg P.rate P.length
    (fun _ hk => (h _ hk.le).1) (fun _ hk => (h _ hk.le).2) hi).1

/-- Changing the unstable label.
Keep the reference Jacobian fixed. -/
theorem AtReference.product_at (h : AtReference P R S x y J w j G)
    (hi : i ≤ n) (hu : u ∈ R.I) :
    |deriv (coord S.f i) u * deriv (coord S.g i) y| ≤ exp P.osc * G * j i := by
  have hf := (P.regular h.tracked).1
  have ht := ratio (hf.derivative hi hu).2.1 (hf.derivative hi h.initial).2.1
    (le_of_abs_le (P.distortion h.tracked hi u hu x h.initial))
  rw [abs_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans ?_
  rw [mul_assoc,← abs_mul]
  exact mul_le_mul_of_nonneg_left (h.product i hi) (exp_pos _).le

end Flows.Anosov.Relative
