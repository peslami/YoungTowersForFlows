import Flows.Billiards3D.GrazingLimits.MarkedWindow
/-! # Compare the remaining pieces of two legs after an isolated mark -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a d : ℕ → Orbit T} {x y : Positions} {z u : Word T} {i k : ℤ}
variable {b : Label T} {j : ℕ} {s t : ℝ}
namespace Converges

theorem resume_at (hx : Converges a x z) (ht : TangentAt T x i t b) :
    ∃ k : ℤ, ∃ s : ℝ, (k = i ∧ s = t ∨ k = i+1 ∧ s = 0) ∧
      0 ≤ s ∧ s < length x k ∧ flow0 s (state x k) = flow0 t (state x i) := by
  rcases ht.time.2.eq_or_lt with e|l
  · subst t
    have hs := ht.sphere
    have hp := ht.perp
    rw [← flight (hx.positive i)] at hs hp
    have hg : ⟪velocity x i,T.nrm (x (i+1))⟫ = 0 := by
      rw [Table.nrm_eq hs,real_inner_smul_right,hp,mul_zero]
    refine ⟨i+1,0,Or.inr ⟨rfl,rfl⟩,le_rfl,hx.positive _,?_⟩
    rw [flow0_zero',state,hx.straight _ hg,flight (hx.positive i)]
    rfl
  exact ⟨i,t,Or.inl ⟨rfl,rfl⟩,ht.time.1,l,rfl⟩

theorem resume_sync (hx : Converges a x z) (hy : Converges d y u)
    (hs : 0 ≤ s) (hs' : s < length x i) (ht : 0 ≤ t) (ht' : t < length y k)
    (he : flow0 s (state x i) = flow0 t (state y k))
    (hn : ∀ v : ℝ, s < v → ∀ c : Label T, ¬ TangentAt T x i v c) :
    state x (i+1) = state y (k+1) ∧
    ∀ v : ℝ, t < v → ∀ c : Label T, ¬ TangentAt T y k v c := by
  have hq : x i + s • velocity x i = y k + t • velocity y k := congrArg Prod.fst he
  have hv : velocity x i = velocity y k := congrArg Prod.snd he
  have eq (v : ℝ) : x i + (s+v) • velocity x i = y k + (t+v) • velocity y k := by
    rw [add_smul,add_smul,← add_assoc,← add_assoc,hq,hv]
  have hl : length x i - s = length y k - t := by
    rcases lt_trichotomy (length x i - s) (length y k - t) with l|l|l
    · have hb := hx.sphere (i+1)
      rw [flight (hx.positive i)] at hb
      refine (hn _ hs' _ ⟨⟨(hx.positive _).le,le_rfl⟩,hb,?_⟩).elim
      have e := eq (length x i-s)
      rw [add_sub_cancel] at e
      rw [e] at hb
      rw [e,hv]
      exact hy.interior_tangent ⟨by linarith,by linarith⟩ _ hb
    · exact l
    have hb := hy.sphere (k+1)
    rw [flight (hy.positive k)] at hb
    have e := eq (length y k-t)
    rw [add_sub_cancel] at e
    rw [← e] at hb
    exact (hn _ (by linarith : s < s + (length y k-t)) _
      ⟨⟨by linarith,by linarith⟩,hb,hx.interior_tangent ⟨by linarith,by linarith⟩ _ hb⟩).elim
  have he' := eq (length x i-s)
  rw [add_sub_cancel,hl,add_sub_cancel,← flight (hx.positive i),← flight (hy.positive k)] at he'
  constructor
  · rw [state,state,hx.reflection,hy.reflection,he',hv]
  intro v h c hc
  have e := eq (v-t)
  rw [add_sub_cancel] at e
  have hu := hc.time.2
  exact hn (s+(v-t)) (by linarith) c ⟨⟨by linarith,by linarith⟩,
    by rw [e];exact hc.sphere,by rw [e,hv];exact hc.perp⟩

end Converges
end Flows.Billiards3D.Section.Polygon
end
