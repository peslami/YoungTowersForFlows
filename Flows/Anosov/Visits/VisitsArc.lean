module

public import Flows.Anosov.Visits.VisitsFuture

/-! # Exponential decay on short unstable arcs -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse Metric
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {H : ℝ × ℝ → ℝ}
    {c C α : ℝ} {z : ℝ × ℝ} {r L K : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure μ]

/-- Lower mass bound.
Use one lower bound on the product of the masses to remove the prefactor. -/
theorem remove_mass {W X : ℝ≥0∞} {u v : ℝ} (hl : 0 < L) (hk : 0 < K)
    (hw : ENNReal.ofReal L ≤ W) (h : W * X ≤ ENNReal.ofReal K * ENNReal.ofReal u)
    (he : u ≤ v) : X ≤ ENNReal.ofReal (L⁻¹ * (K * v)) := by
  have hd : ENNReal.ofReal L⁻¹ * ENNReal.ofReal L = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hl.ne',ENNReal.ofReal_one]
  have hh := (mul_le_mul_left hw X).trans (h.trans
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hk.le]
  have hm := mul_le_mul_right hh (ENNReal.ofReal L⁻¹)
  rwa [← mul_assoc,hd,one_mul] at hm

/-- Decay on short arcs.
Apply the integral decay estimate to every short arc with the specified mass bound. -/
theorem arc_exponential (ht : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hb : ∀ p, Nonempty (ProductChart A μ p))
    (R : Heights A b) (h : InBox μ b m) (hd : Density m ν σ R.I R.J H c C)
    (N : Heights.Neighborhood A b z r) (ha : 0 < α) (hF : Framework.HolderControl F α B)
    (hm : (∫ x, F x ∂μ) < 0) (hl : 0 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∃ D d : ℝ, 0 < D ∧ 0 < d ∧
    ∀ t, 0 ≤ t → ∀ Q ⊆ R.I, ∀ V ⊆ R.J, ∀ T : Set ℝ,
    MeasurableSet Q → MeasurableSet V → MeasurableSet T →
    ENNReal.ofReal L ≤ ENNReal.ofReal c * ν Q * σ V * volume T →
    Q ×ˢ V ⊆ ball z N.ρ →
    MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target →
    ∀ y ∈ V, ∀ s ∈ T,
      (∫⁻ p, ENNReal.ofReal (future A F ρ t p)
         ∂arcMeasure ν Q (fun x => strong R ((x,y),s))) ≤ ENNReal.ofReal (D * exp (-d*t)) := by
  obtain ⟨ε,hε,hε'⟩ := exponential ht he hμ hb ha hF hm
  obtain ⟨K,hk,hK⟩ := arc_future R h hd N ha hF
  refine ⟨min ε 1,lt_min hε one_pos,?_⟩
  intro ρ hr
  obtain ⟨D,d,hD,hd',ht'⟩ := hε' ρ ⟨hr.1,hr.2.trans (min_le_left _ _)⟩
  refine ⟨L⁻¹ * (K*D),d,by positivity,hd',?_⟩
  intro t ht'' Q hQ V hV T hq hv hT hw hs hz y hy s hs'
  have hp : ν Q ≠ 0 := by
    intro he'
    have hh := (ENNReal.ofReal_pos.mpr hl).trans_le hw
    simp [he'] at hh
  have hu := hK ρ ⟨hr.1,hr.2.trans (min_le_right _ _)⟩ t ht'' Q hQ V hV T
    hq hv hT hp hs hz y hy s hs'
  rw [mul_assoc,mul_assoc]
  exact remove_mass hl hk hw hu (ht' t ht'')


end Flows.Anosov.Visits
