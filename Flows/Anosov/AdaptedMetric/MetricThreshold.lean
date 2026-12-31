module

public import Flows.Anosov.AdaptedMetric.MetricIntegrated
public import Flows.Anosov.AdaptedMetric.MetricSigns

/-! # Strict contraction under uniform approximation -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Smoothing
open Flows.Anosov.Equilibrium
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
local notation "TM" => (fun x : M => TangentSpace I₃ x)
local notation "T" => TangentBundle I₃ M

variable {a r : ℝ} {q : Forms M}

/-- Both infinitesimal contraction estimates refer to
the derivative under the forward flow. -/
def bounds (q : Forms M) (a : ℝ) (z : T) :=
  0 < square q z ∧ ∃ d : ℝ, HasDerivAt (along A q z) d 0 ∧
    (z.2 ∈ A.stable z.1 → d ≤ -a * square q z) ∧
    (z.2 ∈ A.unstable z.1 → -d ≤ -a * square q z)

/-- The minimum of the averaged energy is positive
on the original unit bundle. -/
theorem lower_energy (hr : 0 < r) :
    ∃ m : ℝ, 0 < m ∧ ∀ z ∈ unitVectors A, m ≤ A.averagedEnergy r z.1 z.2 := by
  let := A.smooth
  by_cases h : (unitVectors A).Nonempty
  · obtain ⟨z,hz,hm⟩ := (compact_units A).exists_isMinOn h (A.average_continuous r).continuousOn
    have hn : z.2 ≠ 0 := by
      let := A.metric
      change A.len z.1 z.2 = 1 at hz
      intro he
      simp [Flow.len,he] at hz
    exact ⟨_,A.average_positive hr hn,fun _ hw => hm hw⟩
  exact ⟨1,one_pos,fun z hz => False.elim (h ⟨z,hz⟩)⟩

/-- Approximation in both components gives a
positive form with a common rate on the two unit directions. -/
theorem unit_bounds [IsManifold I₃ ∞ M]
    (h : ∀ t, (values A).curry t ∈ (realizable A).topologicalClosure) :
    ∃ q : Forms M, smooth A q ∧ ∃ a : ℝ, 0 < a ∧ ∀ z ∈ unitVectors A, bounds A q a z := by
  obtain ⟨r,a,hr,ha,hs⟩ := endpoint_signs A
  obtain ⟨m,hm,hl⟩ := lower_energy A hr
  obtain ⟨q,hq,hq'⟩ := integrated A h r (lt_min (half_pos hm)
    (by positivity : 0 < a*m/4))
  refine ⟨q,hq,a/2,half_pos ha,fun z hz => ?_⟩
  obtain ⟨he,d,hd,hf⟩ := hq' z hz
  have hu := abs_lt.mp (lt_min_iff.mp he).1
  have hv := abs_lt.mp (lt_min_iff.mp hf).2
  have hh := hl z hz
  have h₁ := mul_le_mul_of_nonneg_left hh ha.le
  have h₂ := mul_lt_mul_of_pos_left hu.2 ha
  obtain ⟨hs',hu'⟩ := hs z.1 z.2
  refine ⟨by linarith only [hu.1,hm,hh],d,hd,fun h' => ?_,fun h' => ?_⟩
  · linarith only [hs' h',hv.2,h₁,h₂]
  · linarith only [hu' h',hv.1,h₁,h₂]

/-- Homogeneity gives the same bounds on every nonzero vector. -/
theorem scale_bounds (h : ∀ z ∈ unitVectors A, bounds A q a z)
    (x : M) (v : TangentSpace I₃ x) (hv : v ≠ 0) :
    bounds A q a ⟨x,v⟩ := by
  let c := A.len x v
  have hc := A.len_pos x hv
  let w := c⁻¹ • v
  have hw : A.len x w = 1 := by
    unfold w
    rw [A.len_smul,abs_of_pos (inv_pos.mpr hc)]
    exact inv_mul_cancel₀ hc.ne'
  have he : v = c • w := (smul_inv_smul₀ hc.ne' v).symm
  obtain ⟨hp,d,hd,hs,hu⟩ := h ⟨x,w⟩ hw
  have he' : square q ⟨x,v⟩ = c^2 * square q ⟨x,w⟩ := by
    change q x v v = c^2 * q x w w
    rw [he]
    simp only [map_smul,smul_apply,smul_eq_mul,sq,mul_assoc]
  have he'' : along A q ⟨x,v⟩ = fun t => c^2 * along A q ⟨x,w⟩ t := by
    funext t
    rw [he]
    simp only [along,map_smul,smul_apply,smul_eq_mul,sq,mul_assoc]
  have hc' : 0 < c^2 := sq_pos_of_pos hc
  refine ⟨he'.symm ▸ mul_pos hc' hp,c^2*d,by rw [he'']; exact hd.const_mul _,?_,?_⟩
  · intro hs'
    have h₁ := mul_le_mul_of_nonneg_left (hs ((A.stable x).smul_mem c⁻¹ hs')) hc'.le
    rw [he']
    linarith only [h₁]
  · intro hu'
    have h₂ := mul_le_mul_of_nonneg_left (hu ((A.unstable x).smul_mem c⁻¹ hu')) hc'.le
    rw [he']
    linarith only [h₂]

end Flows.Anosov.Smoothing
end
