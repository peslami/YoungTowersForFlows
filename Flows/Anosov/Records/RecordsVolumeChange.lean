module

public import Flows.Anosov.Visits.RelativeJacContinuous

/-! # Comparison of two reference volumes -/

@[expose] public section
open Set Filter Manifold Bundle Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Records
open Flow Passage
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {V W : Volume M}

/-- Ratio of volumes.
Evaluate the two forms on a common frame and take absolute values. -/
def volumeRatio (V W : Volume M) (p : M) :=
  let e : Module.Basis (Fin 3) ℝ (TangentSpace I₃ p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  |W p e| / |V p e|

/-- Positivity of the ratio.
Use nonvanishing on the chosen basis. -/
theorem ratio_positive (h : Reference A V) (g : Reference A W) (p : M) :
    0 < volumeRatio V W p := by
  let e : Module.Basis (Fin 3) ℝ (TangentSpace I₃ p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  exact div_pos (abs_pos.mpr (g.nonzero p e e.linearIndependent))
    (abs_pos.mpr (h.nonzero p e e.linearIndependent))

/-- Comparison on arbitrary frames.
Include triples that are linearly dependent. -/
theorem volume_eval (h : Reference A V) (W : Volume M) (p : M)
    (v : Fin 3 → TangentSpace I₃ p) : |W p v| = volumeRatio V W p * |V p v| := by
  let e : Module.Basis (Fin 3) ℝ (TangentSpace I₃ p) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  exact ratio_basis LinearMap.id (V p) (W p) e (h.nonzero p e e.linearIndependent) v

/-- Continuity of the volume ratio.
Divide the two continuous coordinate densities. -/
theorem ratio_continuous (h : Reference A V) (g : Reference A W) :
    Continuous (volumeRatio V W) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨U,hu,_⟩ := Box.around A p
  obtain ⟨hp,hc⟩ := h.chart U.adapted (U.b.map_source hu.1)
  have hw := (g.chart U.adapted (U.b.map_source hu.1)).2
  apply ((hw.div hc hp.ne').comp (U.b.continuousAt hu.1)).congr
  filter_upwards [U.b.open_source.mem_nhds hu.1] with y hy
  change chartDensity W U.b (U.b y) / chartDensity V U.b (U.b y) = volumeRatio V W y
  apply (div_eq_iff (h.chart U.adapted (U.b.map_source hy)).1.ne').mpr
  have he := volume_eval h W _ (frame U.b (U.b y))
  exact he.trans (congrArg (fun q => volumeRatio V W q * chartDensity V U.b (U.b y))
    (U.b.left_inv hy))

/-- Change of the Jacobian.
Take the ratio of the two volume factors at the endpoints. -/
theorem jac_change (h : Reference A V) (g : Reference A W) (t : ℝ) (p : M) :
    g.jac t p = volumeRatio V W (A.act t p) / volumeRatio V W p * h.jac t p := by
  apply g.jac_eq
  intro v
  rw [volume_eval h W,volume_eval h W,h.jac_spec t p v]
  field_simp [(ratio_positive h g p).ne']

/-- Logarithmic change.
Separate the two endpoint contributions. -/
theorem log_change (h : Reference A V) (g : Reference A W) (t : ℝ) (p : M) :
    log (g.jac t p) =
      log (volumeRatio V W (A.act t p)) - log (volumeRatio V W p) + log (h.jac t p) := by
  have hp := (ratio_positive h g p).ne'
  have ht := (ratio_positive h g (A.act t p)).ne'
  rw [jac_change h g,log_mul (div_ne_zero ht hp) (h.jac_pos t p).ne',log_div ht hp]

end Flows.Anosov.Records
