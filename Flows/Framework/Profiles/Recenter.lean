module

public import Flows.Framework.Profiles.RecenterPiece

/-! # Reduction of centered observations to unit amplitudes -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile
variable [MeasurableSpace Y] [MeasurableSpace M] {ψ : BorelFlow M} {o : X × Y → M}
    {ν : Measure X} {g : M → ℝ}
variable [MetricSpace X] {w : Profile X Y}

omit [MetricSpace X] in
/-- Centered additivity. Subtract the same
reference observation with the sum of the masses at index zero. -/
theorem sum_centered {n : ℕ} {p : ℕ → Profile X Y} (hp : ∀ k < n, (p k).past = u.past)
    (he : ∀ x s, ∑ k ∈ Finset.range n, (p k).value x s = u.value x s)
    (w : Profile X Y) (ψ : BorelFlow M) (ho : Measurable o) (hn : ν univ = 1)
    (Q : ℝ) (i : ℕ) (t : ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ L) :
    ∑ k ∈ Finset.range n, (p k).centered w ψ o ν Q i t g =
      u.centered w ψ o ν Q i t g := by
  simp only [centered,Finset.sum_sub_distrib,sum_observe_output hp he ψ ho hn Q i t hg hb]
  by_cases hi : i = 0
  · simp only [hi,ite_true,← Finset.sum_mul,sum_mass hp he ψ ho hn]
  simp [hi]

/-- Lemma 5.3 (Reduction to unit amplitudes, first assertion).
Index the finite sum by the height interval and the term of its
reference correction. All data are chosen before the time, scale
and bounded measurable test. -/
theorem Reference.recenter (hw : w.Reference) (ψ : BorelFlow M) (ho : Measurable o)
    (hn : ν univ = 1) (γ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ u : Profile X Y, u.Amplitude γ R → ∀ i : ℕ,
      ∃ (n : ℕ) (m : ℕ → ℕ) (a : ℕ → ℕ → Profile X Y) (c v : ℕ → ℕ → ℝ),
        (∀ k < n, ∀ j < m k, ((a k j).past = u.past ∨ (a k j).past = w.past) ∧
          (a k j).Amplitude γ 1 ∧ |v k j| ≤ R) ∧
        (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m k), |c k j|) ≤ C*R^2 ∧
        ∀ (Q t : ℝ) (g : M → ℝ) (L : ℝ), Measurable g → (∀ z, |g z| ≤ L) →
          u.centered w ψ o ν Q i t g = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (m k),
            c k j * (a k j).centered w ψ o ν Q i (t+v k j) g := by
  obtain ⟨D,hd,hs⟩ := hw.piece ψ ho hn γ
  refine ⟨3*D,by positivity,fun R hr u hu i => ?_⟩
  obtain ⟨n,p,b,hN,hp,he⟩ := hu.partition hr
  have h (k : ℕ) (hk : k < n) :=
    hs R hr (p k) (b k) (hp k hk).2.1 (hp k hk).2.2 i
  let : Nonempty (Profile X Y) := ⟨u⟩
  choose! m a c v ha hc hv using h
  refine ⟨n,m,a,c,v,?_,?_,?_⟩
  · intro k hk j hj
    simpa only [(hp k hk).1] using ha k hk j hj
  · refine (Finset.sum_le_sum (s := Finset.range n)
      (fun k hk => hc k (Finset.mem_range.mp hk))).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hr' : 0 < R := by linarith
    exact (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ D*R)).trans_eq (by ring)
  · intro Q t g L hg hb
    rw [← sum_centered (fun k hk => (hp k hk).1) he w ψ ho hn Q i t hg hb]
    exact Finset.sum_congr rfl fun k hk => hv k (Finset.mem_range.mp hk) Q t g

end Profile
end
end Flows.Framework
