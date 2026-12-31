import Flows.Billiards3D.Visits.VisitGuard

/-! # VisitUpperSection -/

open Billiard3D MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Visits
variable {T : Table} {P : Params} {w : WParams} {B C θ K β lam D : ℝ} {N : ℕ}
    {hT : T.FiniteHorizon} {f : ℝ → Phase T → ℝ}

/-- A counted index in Lemma 20.6(i) is precisely a failure
of one of the tests with scale strictly greater than the cutoff. -/
def Orbit.badIndices (u : Orbit T) (β : ℝ) (k n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun j => ¬ (u.shift j).Good β (k+1)

/-- Mem bad indices. -/
theorem Orbit.mem_badIndices {u : Orbit T} {k n j : ℕ} :
    j ∈ u.badIndices β k n ↔ j < n ∧
      ∃ l : ℕ, k < l ∧ ∃ i : ℤ, |i| ≤ 4*(l:ℤ) ∧ ¬ (u.shift (j+i)).Pass β l := by
  classical
  simp only [badIndices,Finset.mem_filter,Finset.mem_range,Good,shift_shift]
  push Not
  rfl

/-- A bad word gives a marked center either at that
collision or one step earlier. -/
theorem detected (h : Cutoff.Bounds hT K f) {l : ℕ} (hl : 0 < l)
    (hs : Visits.radius β l ∈ Ioo (0:ℝ) 1) (u : Orbit T) (j : ℕ) (i : ℤ) (hi : |i| ≤ 4*(l:ℤ))
    (hb : ¬ (u.shift (j+i)).Clearance (Visits.radius β l)) :
    ∃ a : ℤ, (j:ℤ) ∈ Visits.window 5 (a,l) ∧
      guard f (Visits.radius β l) (iterate hT a (u.point (periodic hT) 0)) = 1 := by
  have hpoint : (u.shift (j+i)).point (periodic hT) 0 = u.point (periodic hT) (j+i) := by
    simp [Orbit.point,Orbit.atSection,Orbit.shift]
  have hd := h.detects _ hs _ hb
  rw [hpoint] at hd
  have hprev := (return_orbit hT u (j+i-1)).2
  rw [sub_add_cancel] at hprev
  rw [hprev] at hd
  have hi' := abs_le.mp hi
  rcases hd with hd|hd
  · refine ⟨j+i,?_,?_⟩
    · simp only [Visits.window,Finset.mem_Icc]; omega
    rw [guard,iterate_orbit,hd,max_eq_right hs.2.le]
  refine ⟨j+i-1,?_,?_⟩
  · simp only [Visits.window,Finset.mem_Icc]; omega
  rw [guard,iterate_orbit,hd,max_eq_right hs.2.le]

/-- For Lemma 20.6. Upper bound on bad indices. One cutoff and rate work for every observation length.
The exceptional set includes all choices of regular lift. -/
theorem upper_visits (hT : T.FiniteHorizon) (hm : T.Mixing)
    (hp : PairRates T D lam) (hβ : 0 < β) (hb : β < lam/2) {η : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n →
      flat (periodic hT) {x | ∃ u : Orbit T, u.point (periodic hT) 0 = x ∧
        η*n < ((u.badIndices β k n).card:ℝ)} ≤ ENNReal.ofReal (exp (-c*n)) := by
  obtain ⟨P,w,B,N,C,θ,f,_,e⟩ := projected_estimates hT hm (γ := 1/8) (by norm_num) (by norm_num)
  obtain ⟨K,h⟩ := e.clearance
  obtain ⟨A,k,_,ha⟩ := e.guard_steps h hβ
  obtain ⟨l₀,hl₀,hd⟩ := hp.bad_three hβ hb
  have hc : 0 ≤ 3*(C+1) := by linarith [e.constant]
  have hu := flat_one hT (periodic hT)
  have : IsFiniteMeasure (flat (periodic hT)) := ⟨by rw [hu]; simp⟩
  let g := fun l => guard f (Visits.radius β l)
  have he (s : Finset Mark) (hs : ∀ p ∈ s, max k l₀ < p.2)
      (hsep : (s : Set Mark).Pairwise (Apart A)) :
      flat (periodic hT) (hits (iterate hT) g s) ≤
        ENNReal.ofReal (∏ p ∈ s, (3*(C+1))*exp (-(2*(β/2))*p.2)) :=
    separated (a := fun l => (3*(C+1))*exp (-(2*(β/2))*l)) hu (sectionMap_meas hT P)
      (iterate_flat hT) e.forward (fun _ _ => e.average)
      (fun p h' => (ha _ ((le_max_left _ _).trans_lt (hs p h'))).2) hsep

  obtain ⟨k',hk,c,hc',hcount⟩ := Visits.count hc (half_pos hβ) hη (max k l₀) he
  refine ⟨k',c,hc',fun n hn => (measure_mono ?_).trans (hcount n hn)⟩
  rintro _ ⟨u,rfl,hu⟩
  refine ⟨u.badIndices β k' n,fun j hj =>
    Finset.mem_range.mpr (Orbit.mem_badIndices.mp hj).1,hu,?_⟩
  intro j hj
  obtain ⟨_,l,hl,i,hi,hb'⟩ := Orbit.mem_badIndices.mp hj
  have h₀ := hk.trans_lt hl
  have hl' := (le_max_right k l₀).trans h₀.le
  obtain ⟨a,hj',ha'⟩ := detected h (hl₀.trans hl') (ha l ((le_max_left _ _).trans_lt h₀)).1
    u j i hi (hd _ hl' _ hb')
  exact ⟨(a,l),hl,hj',ha'⟩

end Flows.Billiards3D.Section
