import Flows.Billiards3D.Endpoints.EndProduct

/-! # The positive-radius statements at the manuscript indices -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

variable {p : States} {i j k : ℤ}

namespace FiniteSource
/-- Jacobian between two collision indices.
Only the ordered case i < j is used. -/
def between (z : Word T) (p : States) (i j : ℤ) :=
  jacobian z p i (j-i-1).toNat

end FiniteSource

/-- Signed product and split at integer indices. -/
theorem Segment.between (hT : T.FiniteHorizon) (hp : Segment (some n) T z p)
    (hl : -(n:ℤ) ≤ i) (hij : i < j) (hr : j ≤ n) :
    0 < FiniteSource.between z p i j ∧
    ∀ k ∈ Ioo i j, FiniteSource.between z p i j =
      FiniteSource.between z p i k * FiniteSource.between z p k j *
        FiniteSource.gap z p k (k-i-1).toNat (j-k-1).toNat := by
  obtain ⟨ha,hb⟩ := hp.jacobian_pos hT (m := (j-i-1).toNat) hl (by omega)
  refine ⟨ha.trans_le hb,?_⟩
  rintro k ⟨hk,hk'⟩
  have he := hp.jacobian_split hT (m := (k-i-1).toNat) (k := (j-k-1).toNat)
    hl (by omega)
  dsimp only at he
  rw [show i+↑(k-i-1).toNat+1 = k by omega,
    show (k-i-1).toNat + 1 + (j-k-1).toNat = (j-i-1).toNat by omega] at he
  exact he

/-- For Lemma 19.6. The symmetric integral, including the empty product. -/
theorem endpoint_bound (hT : T.FiniteHorizon) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (∫⁻ x, ENNReal.ofReal (sectionBoth T n x) ∂T.muFlat (offset T)) ≤ ENNReal.ofReal (C^n) ∧
      ∀ u : Orbit T, sectionBoth T n (u.atSection 0) =
        ∏ j ∈ Finset.range n, √((u.cosine (↑j+1) * u.cosine (-(↑j+1)))⁻¹) := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  obtain ⟨C,hC,h⟩ := section_integral_both hT d
  exact ⟨C,hC,fun n => ⟨h n,fun u => sectionBoth_eq hT u n⟩⟩

/-- Endpoints at every positive radius.
The two chart domains are relatively open. Both directions are
continuously differentiable. The continuous positive density
uses the signed determinant product on every finite segment. -/
theorem positive_endpoints (hT : T.FiniteHorizon) (z : Word T) (hn : 0 < n) :
    (∀ x ∈ finiteWindow z n, x ∈ T.Sigma (offset T) ∧
      finiteWindow z n ∈ 𝓝[T.Sigma (offset T)] x) ∧
    (∀ y ∈ endRange z n, y ∈ walls z n ∧ endRange z n ∈ 𝓝[walls z n] y) ∧
    BijOn (endpointChart z n) (finiteWindow z n) (endRange z n) ∧
    ContDiffOn ℝ 1 (endpointChart z n) (finiteWindow z n) ∧
    ∃ (W : E3 × E3 → E3 × E3) (D : E3 × E3 → ℝ),
      Measurable W ∧ Measurable D ∧
      InvOn W (endpointChart z n) (finiteWindow z n) (endRange z n) ∧
      ContDiffOn ℝ 1 W (endRange z n) ∧ ContinuousOn D (endRange z n) ∧
      (∀ y ∈ endRange z n, 0 < D y) ∧
      (∀ p, Segment (some n) T z p →
        W ((p (-(n:ℤ))).1,(p n).1) = periodic z (p 0) ∧
        D ((p (-(n:ℤ))).1,(p n).1) = FiniteSource.cosine T p (-(n:ℤ)) *
          FiniteSource.cosine T p n / FiniteSource.between z p (-(n:ℤ)) n ∧
        0 < FiniteSource.between z p (-(n:ℤ)) n ∧
        ∀ k ∈ Ioo (-(n:ℤ)) n, FiniteSource.between z p (-(n:ℤ)) n =
          FiniteSource.between z p (-(n:ℤ)) k * FiniteSource.between z p k n *
            FiniteSource.gap z p k (k- -(n:ℤ)-1).toNat ((n:ℤ)-k-1).toNat) ∧
      ∀ f : E3 × E3 → ℝ≥0∞, Measurable f →
        (∫⁻ x in finiteWindow z n, f x ∂T.muFlat (offset T)) =
          (T.cellMeasure univ)⁻¹ * ∫⁻ y in endRange z n,
            ENNReal.ofReal (D y) * f (W y) ∂endArea z n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨ha,hb,hc,hd,_⟩ := endpoint_coordinates hT z m
  obtain ⟨W,D,⟨hw,hD,_,hi,_,hf⟩,h₁,h₂,h₃,h₄,h₅⟩ := endpoint_product hT z m
  refine ⟨ha,hb,hc,hd,W,D,hw,hD,h₁,h₂,h₃,h₄,?_,hf⟩
  intro p hp
  refine ⟨?_,?_,hp.between hT le_rfl (by omega) le_rfl⟩
  · simpa only [Nat.cast_succ] using hi p hp
  rw [h₅ p hp,FiniteSource.between]
  rw [show (↑(m+1:ℕ)- -(↑(m+1:ℕ):ℤ)-1).toNat = m+1+m by omega]

end Flows.Billiards3D.Section.Polygon
