module

public import Flows.Anosov.RelativeMotion.RelativeCrossDifference

/-! # Stable coefficient at the end of a passage -/

@[expose] public section
open Set Real Metric Filter
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {C η x y u z r ν L q : ℝ}
    {i n : ℕ} {R : Slice U n r} {S : Itinerary A n}

/-- Realized labels.
Keep the terminal point in the full coordinate rectangle. -/
theorem full_coord (hS : R.Tracks s S) (hi : i ≤ n) (hx : x ∈ R.I) (hy : y ∈ R.J) :
    (coord S.f i x,coord S.g i y) ∈ full (S.W i) := by
  obtain ⟨p,hp,h⟩ := hS.realized hi hx hy
  rw [← h]
  have hh := ((S.W i).in_disk (hp.1 _ hi)).1
  rw [mem_closedBall,Prod.dist_eq] at hh
  exact max_le_iff.mp hh

/-- Direct bound.
Use variation in the terminal unstable label. -/
theorem terminal_direct (hf : Coefficients s η C) (hS : R.Tracks s S)
    (hx : x ∈ R.I) (hu : u ∈ R.I) (hz : z ∈ R.J) :
    |difference S n x u z| ≤ C * dist (coord S.f n u) (coord S.f n x) ^ η := by
  have h := (hf _ (hS.2.1 n le_rfl) _ (full_coord hS le_rfl hu hz) _
    (full_coord hS le_rfl hx hz)).2
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h
  exact h

/-- Geometric gain.
Raise the contracted stable separation to the chosen exponent. -/
theorem contracted_power {a b : ℝ} (hL : 0 ≤ L) (he : 0 < η)
    (hq : exp (-ν*η) ≤ q) (h : dist a b ≤ L * exp (-ν*n)) :
    dist a b ^ η ≤ L^η * q^n := by
  have h' := Real.rpow_le_rpow dist_nonneg h he.le
  rw [Real.mul_rpow hL (exp_pos _).le,← exp_mul,show -ν*(n:ℝ)*η = n*(-ν*η)
    by ring,exp_nat_mul] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le hq _) (by positivity))

/-- Subtracted terminal bound.
Combine the cross difference and the geometric gain. -/
theorem terminal_discount (hf : Coefficients s (2*η) C) (hC : 0 ≤ C)
    (hS : R.Tracks s S) (hx : x ∈ R.I) (hu : u ∈ R.I) (hz : z ∈ R.J) (hy : y ∈ R.J)
    (hL : 0 ≤ L) (he : 0 < η) (hq : exp (-ν*η) ≤ q)
    (hd : dist (coord S.g n z) (coord S.g n y) ≤ L * exp (-ν*n)) :
    |difference S n x u z - difference S n x u y| ≤
      2*C*L^η * q^n * dist (coord S.f n u) (coord S.f n x) ^ η := by
  have ha := full_coord hS le_rfl hx hz
  have hb := full_coord hS le_rfl hu hy
  have hh := cross_bound hC he (f := vertical (S.W n))
    (fun _ h _ k => (hf _ (hS.2.1 n le_rfl) _ h _ k).2) ha.1 hb.1 ha.2 hb.2
  exact hh.trans ((mul_le_mul_of_nonneg_left (contracted_power hL he hq hd)
    (by positivity)).trans_eq (by ring))

end Flows.Anosov.Relative
