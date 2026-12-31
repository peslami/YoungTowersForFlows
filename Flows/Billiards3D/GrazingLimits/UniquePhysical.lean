import Flows.Billiards3D.GrazingLimits.PostMark
/-! # Uniqueness on a single physical limit suffices -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a d : ℕ → Orbit T} {x y : Positions} {z u : Word T} {i k : ℤ}
variable {b : Label T} {j : ℕ} {s t : ℝ}
namespace Converges
end Converges

structure UniquePhysical (T : Table) (x : Positions) (j : ℕ) (b : Label T) : Prop where
  mark : IncomingMark T x j b
  forward : ∀ l : ℕ, ∀ c : Label T, IncomingMark T x l c → l = j ∧ c = b
  backward : ∀ l : ℕ, ∀ c : Label T, ¬ IncomingMark T (fun i => x (-i)) l c

namespace Converges
theorem physical_of_sole (hx : Converges a x z) (hm : Sole T x j b) :
    UniquePhysical T x j b := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨t,h,ht,_⟩ := hm
    exact ⟨t,⟨h,ht.time.2⟩,ht.sphere,ht.perp⟩
  · intro l c h
    obtain ⟨e,f⟩ := hx.only_mark hm h
    exact ⟨by omega,f⟩
  intro l c h
  obtain ⟨i,hi,hh⟩ := opposite_sole hx hm
  have := (hx.reversed.only_mark hh h).1
  omega

theorem transfer_unique (hx : Converges a x z) (hy : Converges d y u)
    (h0 : state x 0 = state y 0) (hm : UniquePhysical T x j b) :
    ∀ l : ℕ, ∀ c : Label T, IncomingMark T y l c → l = j ∧ c = b := by
  obtain ⟨hym,hclear,hpre⟩ := hx.sync hy h0 hm.mark
    (fun l hl c hc => hl.ne (hm.forward l c hc).1) (fun c hc => (hm.forward j c hc).2)
  have he := hpre j le_rfl
  have hq : x j = y j := congrArg Prod.fst he
  have hv : velocity x j = velocity y j := congrArg Prod.snd he
  obtain ⟨t,ht,hs,hp⟩ := hm.mark
  have hxg : TangentAt T x j t b := ⟨⟨ht.1.le,ht.2⟩,hs,hp⟩
  obtain ⟨s,hs',hs₁,hp₁⟩ := hym
  rw [hq,hv] at hp
  have est : s = t := by
    rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      velocity_unit (hy.positive _)] at hp hp₁
    linarith
  subst s
  have hyg : TangentAt T y j t b := ⟨⟨hs'.1.le,hs'.2⟩,hs₁,hp₁⟩
  obtain ⟨i,s,hi,hs₀,hsl,hxe⟩ := hx.resume_at hxg
  obtain ⟨k,r,hk,hr₀,hrl,hye⟩ := hy.resume_at hyg
  have hij : (j:ℤ) ≤ i := by rcases hi with h|h <;> omega
  have hkj : (j:ℤ) ≤ k := by rcases hk with h|h <;> omega
  have hn : ∀ v : ℝ, s < v → ∀ c : Label T, ¬ TangentAt T x i v c := by
    intro v hv' c hc
    have hh := hm.forward i.toNat c (by
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ i)]
      exact ⟨v,⟨hs₀.trans_lt hv',hc.time.2⟩,hc.sphere,hc.perp⟩)
    rcases hi with ⟨rfl,rfl⟩|h
    · rw [hh.2] at hc
      exact hv'.ne (hxg.same hc (velocity_unit (hx.positive _)))
    omega
  rw [he] at hxe
  obtain ⟨heq,hno⟩ := hx.resume_sync hy hs₀ hsl hr₀ hrl (hxe.trans hye.symm) hn
  have future (n : ℕ) : state x (i+1+n) = state y (k+1+n) ∧
      ∀ c : Label T, ¬ IncomingMark T y (k+1+n) c := by
    have clear (m : ℕ) : ∀ c : Label T, ¬ IncomingMark T x (i+1+m) c := by
      intro c hc
      have := (hm.forward (i+1+m).toNat c (by
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ i+1+(m:ℤ))]; exact hc)).1
      omega
    have same (m : ℕ) : state x (i+1+m) = state y (k+1+m) := by
      induction m with
      | zero => simpa using heq
      | succ m ih =>
        rw [Nat.cast_succ,← add_assoc,← add_assoc]
        exact (hx.resume_sync hy le_rfl (hx.positive (i+1+m)) le_rfl (hy.positive (k+1+m))
          (by rw [flow0_zero',flow0_zero']; exact ih)
          (fun v hv c hc => clear m c ⟨v,⟨hv,hc.time.2⟩,hc.sphere,hc.perp⟩)).1
    refine ⟨same n,?_⟩
    rintro c ⟨v,hv,hc,hp⟩
    exact (hx.resume_sync hy le_rfl (hx.positive (i+1+n)) le_rfl (hy.positive (k+1+n))
      (by rw [flow0_zero',flow0_zero']; exact same n)
      (fun v hv c hc => clear n c ⟨v,⟨hv,hc.time.2⟩,hc.sphere,hc.perp⟩)).2
        v hv.1 c ⟨⟨hv.1.le,hv.2⟩,hc,hp⟩
  intro l c hc
  by_cases hl : l < j
  · exact (hclear _ hl c hc).elim
  by_cases hkl : k < l
  · have hf := (future ((l:ℤ)-k-1).toNat).2
    rw [show k+1+(((l:ℤ)-k-1).toNat:ℤ) = l by omega] at hf
    exact (hf c hc).elim
  obtain ⟨v,hv',hsc,hpc⟩ := hc
  have ht' : TangentAt T y l v c := ⟨⟨hv'.1.le,hv'.2⟩,hsc,hpc⟩
  by_cases hlj : l = j
  · subst l
    by_cases hvt : v ≤ t
    · rw [← hq,← hv] at hsc hpc
      exact hm.forward _ _ ⟨v,⟨hv'.1,hvt.trans ht.2⟩,hsc,hpc⟩
    rcases hk with ⟨rfl,rfl⟩|h
    · exact (hno _ (lt_of_not_ge hvt) _ ht').elim
    have et : t = length y j := by
      by_contra e
      have eq := hye
      rw [h.2,flow0_zero',h.1] at eq
      have hpos : y (j+1) = y j + t • velocity y j := congrArg Prod.fst eq
      rw [flight (hy.positive _),add_right_inj] at hpos
      exact e (smul_left_injective ℝ (norm_ne_zero_iff.mp
        ((velocity_unit (hy.positive (j:ℤ))).trans_ne one_ne_zero)) hpos.symm)
    exact (hvt (hv'.2.trans_eq et.symm)).elim
  rcases hk with h|⟨h,rfl⟩
  · omega
  rw [show (l:ℤ) = k by omega] at ht'
  exact (hno _ hv'.1 _ ht').elim
end Converges
end Flows.Billiards3D.Section.Polygon
end
