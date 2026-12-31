import Flows.Billiards3D.Tiles.TileRegionVolume

/-! # TileMassBounds -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}

/-- If the exceptional mass fits in half the lower
estimate, the product of the two areas controls the flat mass
above and below with constants independent of both sides. -/
theorem mass_bounds {m z : ℝ≥0∞} (hk : 0 < K) (hb : 0 < b) (hd : 0 < d)
    (hu : r ≠ ∞) (hz : z ≠ ∞)
    (he : z.toReal ≤ l.toReal / (32*K^4) * (b^2*d^2))
    (h₁ : l * (ENNReal.ofReal (b/2) ^ 2 * ENNReal.ofReal (d/2) ^ 2) ≤
      ENNReal.ofReal (K^4) * (m + z))
    (h₂ : m ≤ r * (ENNReal.ofReal (K^4) *
      (ENNReal.ofReal (2*b) ^ 2 * ENNReal.ofReal (2*d) ^ 2))) :
    m.toReal ∈ Icc (l.toReal / (32*K^4) * (b^2*d^2))
      (16*r.toReal*K^4 * (b^2*d^2)) := by
  have hf : r * (ENNReal.ofReal (K^4) *
      (ENNReal.ofReal (2*b) ^ 2 * ENNReal.ofReal (2*d) ^ 2)) ≠ ∞ := by finiteness
  have hm := ne_top_of_le_ne_top hf h₂
  have h₃ := ENNReal.toReal_mono (by finiteness) h₁
  have h₄ := ENNReal.toReal_mono hf h₂
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_add hm hz,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ K^4),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ b/2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ d/2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*b),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*d)] at h₃ h₄
  constructor
  · field_simp at he ⊢
    linarith only [h₃,he]
  exact h₄.trans_eq (by ring)

end Flows.Billiards3D.Section.Tiles
