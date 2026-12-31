import Flows.Billiards3D.Visits.VisitChoice
import Flows.Billiards3D.Visits.VisitTail

/-! # VisitFinite -/

open Billiard3D MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {z : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}

/-- The first assertion in (Q5) holds everywhere on the
regular section, independently of the cylinder length. -/
theorem PairRates.short_word (hp : PairRates T C lam) (hT : T.FiniteHorizon)
    {M : Type} [MetricSpace M] [MeasurableSpace M] (S : Projection T M) (n : ℕ)
    (x y : regular S) (ha : Agree (orbit S x) (orbit S y) (Icc (-(n:ℤ)) n)) :
    dist x.val y.val ≤ (2*(1+offset T)*C)*exp (-lam*n) := by
  have hl : -(n:ℤ) ≤ 0 := by omega
  have hr : (0:ℤ) ≤ n := by omega
  have hd := ha.projected (mem_Icc.mpr ⟨hl,hr⟩) hT S
  rw [orbit_zero,orbit_zero] at hd
  have h := hp.interval _ _ _ _ _ hl hr ha
  push_cast at h
  simp only [zero_sub,neg_neg,sub_zero] at h
  exact hd.trans ((mul_le_mul_of_nonneg_left h
    (add_nonneg zero_le_one (offset_pos hT).le)).trans_eq (by ring))

/-- The exceptional sets deciding membership in (Q5)
have a rate fixed before the length of the central cylinder. -/
theorem Coded.membership (d : Coded (periodic hT) z β n₀ N C lam)
    (hβ : 0 < β) (hb : β < lam/2) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set (Phase T), MeasurableSet E ∧
      flat (periodic hT) E ≤ ENNReal.ofReal (exp (-(β/40)*n)) ∧
      ∀ x y : regular (periodic hT), x.val ∉ E → y.val ∉ E →
        Agree (orbit (periodic hT) x) (orbit (periodic hT) y) (Icc (-(n:ℤ)) n) →
        (x.val ∈ d.block.Q ↔ y.val ∈ d.block.Q) := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp (tail_tests hT d.rates hβ hb)
  filter_upwards [eventually_ge_atTop (2*N+10*l+20)] with n hn
  obtain ⟨E,he,hm,hg⟩ := hl (n/10) (by omega)
  refine ⟨E,he,hm.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)),?_⟩
  · have hx : (n:ℝ) ≤ 20*((n/10:ℕ):ℝ) := by exact_mod_cast (show n ≤ 20*(n/10) by omega)
    nlinarith [mul_le_mul_of_nonneg_left hx hβ.le]
  have hq (x : regular (periodic hT)) :
      x.val ∈ d.block.Q ↔ (orbit (periodic hT) x).InQ z β n₀ N := by
    rw [← Orbit.cylinder_inQ (S := periodic hT) hT,orbit_zero]
    rfl
  have hc (x : regular (periodic hT)) (hx : x.val ∉ E) :
      (orbit (periodic hT) x).Good β (n/10+1) :=
    hg _ (by rw [orbit_zero]; exact hx)
  intro x y hx hy ha
  rw [hq,hq]
  have hs : Icc (-((N+5*(n/10):ℕ):ℤ)) ((N+5*(n/10):ℕ):ℤ) ⊆ Icc (-(n:ℤ)) n := by
    intro i hi
    simp only [mem_Icc] at hi ⊢
    omega
  exact ⟨fun h => h.fill (ha.mono hs) (hc _ hy),fun h => h.fill (ha.symm.mono hs) (hc _ hx)⟩

/-- Fix the pair constants before the exponent. For every
admissible exponent choose the center before the minimum return time. -/
theorem positive_blocks (hT : T.FiniteHorizon) :
    ∃ C lam : ℝ, PairRates T C lam ∧ ∀ β : ℝ, 0 < β → β < lam/2 →
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          d.block.Spaced k := by
  obtain ⟨C,lam,hp,he⟩ := exchange_table (M := Phase T) hT
  refine ⟨C,lam,hp,?_⟩
  intro β hβ hb
  obtain ⟨n₀,hn,z,hg,hr,hz⟩ := choose_center hT hp hβ hb
  refine ⟨n₀,hn,z,hg,fun k => ?_⟩
  have hx := (he _ hβ hb.le _ (exp_pos (-β*(n₀+1))) (periodic hT)).1
  exact Orbit.spaced_block hT hp hx hβ.le k (fun n hn _ => hr n hn) hz

end Flows.Billiards3D.Section
