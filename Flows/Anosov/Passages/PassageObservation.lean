module

public import Flows.Anosov.Passages.PassageIntegrals
public import Flows.Anosov.Plante.PlanteLift
public import Flows.Framework.Plaques.HolderEnvelope

/-! # Comparison along strong lifts -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} {f : M → ℝ} {H η C ν T U : ℝ}

/-- Time integral.
Integrate the observable from the initial point to the prescribed time. -/
def observation (A : Flow M) (f : M → ℝ) (T : ℝ) (p : M) :=
  ∫ t in (0:ℝ)..T, f (A.act t p)

/-- Continuity along orbits.
Compose with the continuous trajectory. -/
theorem along_continuous (A : Flow M) (hf : Continuous f) (p : M) :
    Continuous (fun t => f (A.act t p)) :=
  hf.comp (A.joint.comp (continuous_id.prodMk continuous_const))

/-- Integral difference for close orbits.
Integrate the Hölder bound with exponential separation measured from either endpoint. -/
theorem together (hf : Flows.Framework.HolderControl f η H) (he : 0 < η) (hT : 0 ≤ T)
    (hC : 0 ≤ C) (hν : 0 < ν) {k : ℝ → ℝ} (hk : k = id ∨ k = fun t => T-t)
    (hd : ∀ t ∈ Icc 0 T, dist (A.act t p) (A.act t q) ≤ C * exp (-ν*k t)) :
    |observation A f T p - observation A f T q| ≤ H * C^η * (ν*η)⁻¹ := by
  have hc := along_continuous A (hf.continuous he)
  have hH := hf.nonneg
  have hu := difference (s := 0) (hc p) (hc q) (fun t => hf.bound _)
    (show 0 ≤ H * C^η by positivity) (mul_pos hν he) hT hk
  simp only [add_zero,abs_zero,mul_zero] at hu
  apply hu
  intro t ht
  refine (hf.variation _ _).trans ((mul_le_mul (le_refl H)
    (rpow_le_rpow dist_nonneg (hd t ht) he.le) (by positivity) hH).trans_eq ?_)
  rw [mul_rpow hC (exp_pos _).le,← exp_mul,show -ν * k t * η = -(ν*η) * k t by ring,mul_assoc]

/-- Shift of the initial point.
Bound the two short integrals at the endpoints. -/
theorem shifted (hf : Flows.Framework.HolderControl f η H) (he : 0 < η) (A : Flow M)
    (p : M) (T s : ℝ) :
    |observation A f T (A.act s p) - observation A f T p| ≤ 2 * H * |s| := by
  simp only [observation,A.add]
  exact translate (along_continuous A (hf.continuous he) p) (fun t => hf.bound _) T s

/-- Link by a lifted side.
Allow uniformly bounded time shifts at the contracting endpoint. -/
def Linked (A : Flow M) (T U : ℝ) (p q : M) : Prop :=
  ∃ (b : Chart M) (u v : ℝ × ℝ) (h s r : ℝ),
    A.Adapted b ∧ Plante.ShortLift A b u v h ∧ |s| ≤ U ∧ |r| ≤ U ∧
    ((v.1 = u.1 ∧ A.act s p = b.symm (u,h) ∧
        A.act r q = b.symm (v,A.advance b u v h)) ∨
      (v.2 = u.2 ∧ A.act T (A.act s p) = b.symm (u,h) ∧
        A.act T (A.act r q) = b.symm (v,A.advance b u v h)))

/-- Uniform integral difference on linked points.
Remove the shifts and apply the estimate along the contracting pair. -/
theorem linked (A : Flow M) (hf : Flows.Framework.HolderControl f η H) (he : 0 < η) (U : ℝ) :
    ∃ B : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ p q, Linked A T U p q →
      |observation A f T p - observation A f T q| ≤ B := by
  obtain ⟨C,ν,hC,hν,h⟩ := Plante.rates A
  refine ⟨H * C^η * (ν*η)⁻¹ + 4*H*U,?_⟩
  rintro T hT p q ⟨b,u,v,a,s,r,hb,hl,hs,hr,hpq⟩
  have hg : |observation A f T (A.act s p) - observation A f T (A.act r q)| ≤
      H * C^η * (ν*η)⁻¹ := by
    rcases hpq with ⟨hv,hp,hq⟩|⟨hv,hp,hq⟩
    · apply together hf he hT hC.le hν (Or.inl rfl)
      intro t ht
      rw [hp,hq]
      exact hl.stable hb (h t ht.1).1 hv
    apply together hf he hT hC.le hν (Or.inr rfl)
    intro t ht
    have HH := hl.unstable hb (h (T-t) (sub_nonneg.mpr ht.2)).2 hv
    rw [← hp,← hq,A.add (-(T-t)),A.add (-(T-t)),show -(T-t)+T = t by ring] at HH
    exact HH
  have hH := hf.nonneg
  have hs' := (shifted hf he A p T s).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hr' := (shifted hf he A q T r).trans (mul_le_mul_of_nonneg_left hr (by positivity))
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp hs',abs_le.mp hr',abs_le.mp hg]

/-- Two successive links.
Use the triangle inequality at the intermediate point. -/
theorem rectangle (A : Flow M) (hf : Flows.Framework.HolderControl f η H) (he : 0 < η) (U : ℝ) :
    ∃ B : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ p q, (∃ z, Linked A T U p z ∧ Linked A T U z q) →
      |observation A f T p - observation A f T q| ≤ B := by
  obtain ⟨B,h⟩ := linked A hf he U
  refine ⟨B+B,?_⟩
  rintro T ht p q ⟨z,hp,hq⟩
  exact (abs_sub_le _ (observation A f T z) _).trans
    (add_le_add (h T ht _ _ hp) (h T ht _ _ hq))

end Flows.Anosov.Passage
