import Flows.Billiards3D.Exchange.Tests

/-! # The tested central cylinder is closed under crossing and
the times of visits agree in each direction of the itinerary -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} {w u v z : Orbit T} {β : ℝ} {n₀ N : ℕ}

namespace InQ

/-- The central itinerary of a crossing.
The two translations agree because both words include collision zero. -/
theorem central (hw : w.InQ z β n₀ N) (hu : u.InQ z β n₀ N)
    (hp : Agree w v (Iic 0)) (hf : Agree u v (Ici 0)) :
    Agree v z (Icc (-(N:ℤ)) N) := by
  let A := Icc (-(N:ℤ)) N
  have ha := (hp.symm.mono (inter_subset_left (t := A))).trans
    (hw.1.mono inter_subset_right)
  have hb := (hf.symm.mono (inter_subset_left (t := A))).trans
    (hu.1.mono inter_subset_right)
  refine (ha.union hb ⟨0,by simp [A]⟩).mono ?_
  intro i hi
  exact (le_total i 0).imp (fun h => ⟨h,hi⟩) (fun h => ⟨h,hi⟩)

/-- Closure under exchange.
A shorter radius at a fixed center places the entire test on the known
side of the itinerary together with the common central word. -/
theorem cross (hw : w.InQ z β n₀ N) (hu : u.InQ z β n₀ N)
    (hβ : 0 ≤ β) (hN : 2*n₀ ≤ N)
    (hp : Agree w v (Iic 0)) (hf : Agree u v (Ici 0)) :
    v.InQ z β n₀ N := by
  have hv := hw.central hu hp hf
  have hp' := hp.union (hw.1.trans hv.symm) ⟨0,by simp⟩
  have hf' := hf.union (hu.1.trans hv.symm) ⟨0,by simp⟩
  refine ⟨hv,fun n hn i hi => ?_⟩
  rw [abs_le] at hi
  let m := min n (max n₀ i.natAbs)
  have hn₀ : n₀ ≤ m := by unfold m; omega
  have hm : m ≤ n := min_le_left _ _
  have hi' : |i| ≤ 4*(m:ℤ) := by rw [abs_le]; unfold m; omega
  rcases le_total i 0 with h | h
  · refine (hw.2 m hn₀ i hi').extend hβ hm (hp'.shift i ?_)
    intro j hj
    simp only [mem_union,mem_Iic,mem_Icc] at hj ⊢
    unfold m at hj
    omega
  refine (hu.2 m hn₀ i hi').extend hβ hm (hf'.shift i ?_)
  intro j hj
  simp only [mem_union,mem_Ici,mem_Icc] at hj ⊢
  unfold m at hj
  omega

/-- Closure under returns, earlier visit.
The center of a test across the join is covered by the original tests. -/
theorem earlier (hw : w.InQ z β n₀ N) (hu : u.InQ z β n₀ N)
    (hβ : 0 ≤ β) (hp : Agree w u (Iic 0)) {a : ℤ} (ha : a ≤ 0)
    (h : (w.shift a).InQ z β n₀ N) : (u.shift a).InQ z β n₀ N := by
  have hp' := hp.union (hw.1.trans hu.1.symm) ⟨0,by simp⟩
  constructor
  · refine (hp'.symm.shift a ?_).trans h.1
    intro j hj
    simp only [mem_union,mem_Iic,mem_Icc] at hj ⊢
    omega
  intro n hn i hi
  rw [shift_shift]
  have hh := h.2 n hn i hi
  rw [shift_shift] at hh
  rw [abs_le] at hi
  by_cases hj : a+i+n ≤ 0
  · refine hh.extend hβ le_rfl (hp.shift _ ?_)
    intro j h'
    simp only [mem_Icc,mem_Iic] at h' ⊢
    omega
  exact hu.2 n hn _ (by rw [abs_le]; omega)

/-- For Lemma 20.3. Closure under returns, later visit. -/
theorem later (hw : w.InQ z β n₀ N) (hu : u.InQ z β n₀ N)
    (hβ : 0 ≤ β) (hf : Agree w u (Ici 0)) {a : ℤ} (ha : 0 ≤ a)
    (h : (w.shift a).InQ z β n₀ N) : (u.shift a).InQ z β n₀ N := by
  have hf' := hf.union (hw.1.trans hu.1.symm) ⟨0,by simp⟩
  constructor
  · refine (hf'.symm.shift a ?_).trans h.1
    intro j hj
    simp only [mem_union,mem_Ici,mem_Icc] at hj ⊢
    omega
  intro n hn i hi
  rw [shift_shift]
  have hh := h.2 n hn i hi
  rw [shift_shift] at hh
  rw [abs_le] at hi
  by_cases hj : 0 ≤ a+i-n
  · refine hh.extend hβ le_rfl (hf.shift _ ?_)
    intro j h'
    simp only [mem_Icc,mem_Ici] at h' ⊢
    omega
  exact hu.2 n hn _ (by rw [abs_le]; omega)

end InQ
end Flows.Billiards3D.Section.Orbit
