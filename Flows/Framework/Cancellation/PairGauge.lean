module

public import Flows.Framework.Cancellation.PairContinuation

/-! # Bounds along paired inverse returns -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}

/-- Finite sequence of paired returns.
At each step use a single past to determine both inverse
branches. Only the entries up to the indicated depth matter. -/
structure PairSegment (D : Boxes.Data X Y) (C b β r : ℝ) (n : ℕ)
    (l l' : ℕ → X) (s u : ℕ → ℕ → ι) : Prop where
  initial : V.PairReady D C b β r (l 0) (l' 0) (s 0)
  step : ∀ k < n, V.PairStep D C b β r (l k) (l' k) (s k) (u k)
  first : ∀ k < n, l (k+1) = T.B.inverse (u k 0) (l k)
  second : ∀ k < n, l' (k+1) = T.B.inverse (u k 0) (l' k)
  past : ∀ k < n, s (k+1) = tail (u k)

namespace PairSegment
variable {V : T.Realization} {n k : ℕ} {l l' : ℕ → X} {s u : ℕ → ℕ → ι}
    (h : V.PairSegment D C b β r n l l' s u) {R : ℝ}
include h

/-- Admissibility at each depth.
The last permitted step supplies the full set estimates
for the next pair. -/
theorem ready (hk : k ≤ n) : V.PairReady D C b β r (l k) (l' k) (s k) := by
  cases k with
  | zero => exact h.initial
  | succ k =>
    have he : k < n := hk
    rw [h.first k he,h.second k he,h.past k he]
    exact (h.step k he).ready

/-- Contraction of the futures.
Changing the common past does not change either future
before applying the inverse branch. -/
theorem distance (hk : k ≤ n) : dist (l k) (l' k) ≤ T.lam ^ k := by
  induction k with
  | zero => simpa using T.distortion.diameter (l 0) (l' 0)
  | succ k ih =>
    have he : k < n := hk
    rw [h.first k he,h.second k he,pow_succ']
    exact (T.distortion.contracts _ _ _).trans
      (mul_le_mul_of_nonneg_left (ih he.le) T.distortion.factor.le)

/-- Gauge estimate at every depth.
The geometric sum of the additive errors is independent
of the number of initial steps without replacement. -/
theorem gauge (hk : k ≤ n) (hb : b < 1) (hc : 0 ≤ C) (hr : 0 < r) (hR : 0 ≤ R)
    (h₀ : D.gauge (l 0) (l' 0) (V.π (s 0)) ≤ ENNReal.ofReal R) :
    D.gauge (l k) (l' k) (V.π (s k)) ≤
      ENNReal.ofReal ((max b 0)^k * R + C*r^(1+2*β)/(1-max b 0)) := by
  apply Boxes.iterate (u := fun j => D.gauge (l j) (l' j) (V.π (s j)))
    hb (by positivity) hR h₀
  intro j hj
  have he := hj.trans_le hk
  rw [h.first j he,h.second j he,h.past j he]
  exact (h.step j he).gauge

/-- Relative height translation.
The same gauge bound controls the mismatch of the two
height translations at the next common replacement. -/
theorem phase (hk : k < n) (hb : b < 1) (hc : 0 ≤ C) (hr : 0 < r) (hR : 0 ≤ R)
    (h₀ : D.gauge (l 0) (l' 0) (V.π (s 0)) ≤ ENNReal.ofReal R) :
    |displacement T.B.shift (l k) (l' k) (V.π (s k)) (V.π (u k))| ≤
      C * ((max b 0)^k * R + C*r^(1+2*β)/(1-max b 0)) := by
  have he := (h.step k hk).phase.trans (mul_le_mul_right (h.gauge hk.le hb hc hr hR h₀) _)
  rw [← ENNReal.ofReal_mul hc] at he
  have ht := sub_pos.mpr (max_lt hb zero_lt_one)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

omit h in
/-- Scale threshold for separation.
Use the upper band endpoint and the cutoff on the initial
factor. Both powers have a positive gap from the threshold. -/
theorem separation_scale (hb : b < 1) (hc : 0 ≤ C) (hβ : 0 < β) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (ρ L : ℝ), 0 ≤ ρ → ρ ≤ r^(1-β) →
      0 ≤ L → L ≤ r^(-β/2) → ∀ k : ℕ,
      (max b 0)^k * (C*ρ*L) + C*r^(1+2*β)/(1-max b 0) ≤ r^(1-2*β) := by
  filter_upwards [power_gap C (by linarith : 1-2*β < (1-β)+(-β/2)),
    power_gap (C/(1-max b 0)) (by linarith : 1-2*β < 1+2*β),
    self_mem_nhdsWithin] with r hx hy hr
  have hr' : 0 < r := hr
  intro ρ L hρ hρ' hL hL' k
  have he : (max b 0)^k ≤ 1 :=
    pow_le_one₀ (le_max_right _ _) (max_lt hb zero_lt_one).le
  have ht : (max b 0)^k * (C*ρ*L) ≤ C * r^((1-β)+(-β/2)) := by
    rw [Real.rpow_add hr',← mul_assoc C (r^(1-β))]
    exact (mul_le_of_le_one_left (by positivity) he).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hρ' hc) hL' hL (by positivity))
  rw [show C*r^(1+2*β)/(1-max b 0) = C/(1-max b 0)*r^(1+2*β) by ring]
  linarith

/-- Stopping forces an exceptional endpoint.
A pair with gauge below the separation threshold can fail
both continuation tests only at the exceptional set. -/
theorem stopped (hk : k ≤ n)
    (hg : D.gauge (l k) (l' k) (V.π (s k)) ≤ ENNReal.ofReal (r^(1-2*β)))
    (hp : ¬ ∃ P ∈ D.boxes, (l k,V.π (s k)) ∈ P.1 ×ˢ P.2 ∧
      (l' k,V.π (s k)) ∈ P.1 ×ˢ P.2)
    (hu : ¬ ((l k,V.π (s k)) ∉ D.covered ∧ (l' k,V.π (s k)) ∉ D.covered)) :
    (l k,V.π (s k)) ∈ D.bad ∨ (l' k,V.π (s k)) ∈ D.bad :=
  (((h.ready hk).now.separation hg).resolve_left hp).resolve_left hu

end PairSegment

end
end Flows.Framework.YoungStructure.Realization
