import Flows.Billiards3D.Geometry.Resolvent
import Flows.Billiards3D.Geometry.Offset

/-! # Point sources at earlier collisions -/

open Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table}

/-- Point source at collision i-n-1.
K acts before the reflection at i, and out acts after the reflection. -/
def K (w : Orbit T) (i : ℤ) (n : ℕ) : Op :=
  match n with
  | 0 => (w.length (i-1))⁻¹ • (1 : Op)
  | m+1 => advance (w.length (i-1)) (theta w (i-1) (K w (i-1) m))

/-- Out. -/
def out (w : Orbit T) (i : ℤ) (n : ℕ) := theta w i (K w i n)
/-- Pull. -/
def pull (w : Orbit T) (i : ℤ) (n : ℕ) := V (w.length i) (out w i n)

variable (w : Orbit T) (i : ℤ)

/-- K step. -/
theorem K_step (n : ℕ) :
    K w (i+1) (n+1) = advance (w.length i) (out w i n) := by
  rw [K,add_sub_cancel_right,out]

/-- K initial. -/
theorem K_initial :
    K w (i+1) 0 = (w.length i)⁻¹ • (1 : Op) := by
  rw [K,add_sub_cancel_right]

/-- K form. -/
theorem K_form (n : ℕ) : Form (K w i n) := by
  induction n generalizing i with
  | zero =>
    rw [K]
    constructor
    · intro x y
      change ⟪(w.length (i-1))⁻¹ • x,y⟫ = ⟪x,(w.length (i-1))⁻¹ • y⟫
      rw [real_inner_smul_left,real_inner_smul_right]
    intro x
    change 0 ≤ ⟪x,(w.length (i-1))⁻¹ • x⟫
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_nonneg (inv_pos.mpr (w.length_pos _)).le (sq_nonneg _)
  | succ n ih =>
    rw [K]
    exact ((ih (i-1)).reflection w (i-1)).flight (w.length_pos _).le

/-- Out form. -/
theorem out_form (n : ℕ) : Form (out w i n) :=
  (K_form w i n).reflection w i

/-- K norm. -/
theorem K_norm (n : ℕ) : ‖K w i n‖ ≤ (w.length (i-1))⁻¹ := by
  cases n with
  | zero =>
    rw [K,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (w.length_pos _))]
    change (w.length (i-1))⁻¹ * ‖ContinuousLinearMap.id ℝ E3‖ ≤ _
    rw [ContinuousLinearMap.norm_id,mul_one]
  | succ n =>
    rw [K]
    exact (out_form w (i-1) n).upper (w.length_pos _)

/-- Linearized free flight at a point source. -/
theorem K_flight (n : ℕ) (x : E3) :
    pull w i n (x + w.length i • out w i n x) = x ∧
    K w (i+1) (n+1) (x + w.length i • out w i n x) = out w i n x := by
  have h := (out_form w i n).pullback (w.length_pos i).le x
  rw [K_step,advance,mul_apply_eq_comp,h]
  exact ⟨h,rfl⟩

end Flows.Billiards3D.Section.Curvature
end

/- An incidence in every block controls the reciprocal curvature. -/
open Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {A : Op} {s : ℝ}

/-- Weaken. -/
theorem Lower.weaken (h : Lower A s) (ha : Form A) {u : ℝ} (hu : s ≤ u) : Lower A u :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hu (ha.pos x))

variable (d : Control T) (w : Orbit T) (i : ℤ)

/-- A uniform reciprocal curvature and a contraction factor. -/
def bound := d.R/(2*d.c) + (d.K+1:ℝ)*d.L
/-- Factor. -/
def factor := bound d / (bound d + d.δ)

/-- Bound pos. -/
theorem bound_pos : 0 < bound d := by
  have := d.radius_pos
  have := d.incidence_pos
  have := d.upper_pos
  unfold bound
  positivity

/-- Factor pos. -/
theorem factor_pos : 0 < factor d :=
  div_pos (bound_pos d) (add_pos (bound_pos d) d.gap.1)

/-- Factor lt. -/
theorem factor_lt : factor d < 1 :=
  (div_lt_one (add_pos (bound_pos d) d.gap.1)).mpr (lt_add_of_pos_right _ d.gap.1)

/-- Initial lower. -/
theorem initial_lower : Lower (K w i 0) d.L := by
  intro x
  rw [K]
  change ‖x‖^2 ≤ d.L * ⟪x,(w.length (i-1))⁻¹ • x⟫
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,← mul_assoc,← div_eq_mul_inv]
  exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (w.length_pos _)).mpr (d.upper _ _))

/-- Propagating a lower bound for a finite number of flights. -/
theorem propagate (n : ℕ) (hs : 0 < s) (hl : Lower (K w i n) s) (m : ℕ) :
    Lower (K w (i+m) (n+m)) (s + m*d.L) := by
  induction m with
  | zero => simpa using hl
  | succ m ih =>
    have hu := d.upper_pos
    have hp : 0 < s + m*d.L := by positivity
    have hh := (out_form w (i+m) (n+m)).lower (w.length_pos (i+m)) hp
      (ih.reflection w (i+m) hp.le)
    rw [Nat.cast_succ,← add_assoc i,Nat.add_succ,K_step]
    refine hh.weaken ((out_form w (i+m) (n+m)).flight (w.length_pos (i+m)).le) ?_
    push_cast
    linarith only [d.upper w (i+m)]

/-- The jump at a definite incidence gives a new lower bound. -/
theorem reset (n : ℕ) (hi : d.c ≤ w.cosine i) :
    Lower (K w (i+1) (n+1)) (d.R/(2*d.c) + d.L) := by
  have hr := d.radius_pos
  have hc := d.incidence_pos
  have hh := (out_form w i n).lower (w.length_pos i) (by positivity : 0 < d.R/(2*d.c))
    ((K_form w i n).contact w i hc (d.radius _) hi)
  rw [K_step]
  exact hh.weaken ((out_form w i n).flight (w.length_pos _).le)
    (add_le_add_right (d.upper w i) _)

/-- Uniform lower curvature for every earlier point source. -/
theorem K_lower (n : ℕ) : Lower (K w i n) (bound d) := by
  have hr := d.radius_pos
  have hc := d.incidence_pos
  have hu := d.upper_pos
  rcases le_total n d.K with hn|hn
  · have hh := propagate d w (i-n) 0 hu (initial_lower d w (i-n)) n
    rw [sub_add_cancel,zero_add] at hh
    refine hh.weaken (K_form _ _ _) ?_
    unfold bound
    have ht := mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (n:ℝ) ≤ d.K) hu.le
    linarith only [ht,show 0 < d.R/(2*d.c) by positivity]
  obtain ⟨j,h₁,h₂,hj⟩ := d.hit w (i-1-d.K)
  let m := (i-j-1).toNat
  have hm : m < d.K := by unfold m; omega
  have hh := propagate d w (j+1) (n-m-1+1) (by positivity : 0 < d.R/(2*d.c) + d.L)
    (reset d w j (n-m-1) hj) m
  rw [show j+1+m = i by unfold m; omega,show n-m-1+1+m = n by omega] at hh
  refine hh.weaken (K_form _ _ _) ?_
  unfold bound
  linarith only [mul_le_mul_of_nonneg_right (by exact_mod_cast hm.le : (m:ℝ) ≤ d.K) hu.le]

/-- Pull bound. -/
theorem pull_bound (n : ℕ) : ‖pull w i n‖ ≤ factor d := by
  have hp := bound_pos d
  have he := (out_form w i n).contract (w.length_pos i) hp
    ((K_lower d w i n).reflection w i hp.le)
  exact he.trans (div_le_div_of_nonneg_left hp.le (add_pos hp d.gap.1)
    (add_le_add_right (d.lower w i) _))

end Flows.Billiards3D.Section.Curvature
end

/- Sources earlier than the reference collision. -/
open Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} (d : Control T) (w : Orbit T) (i : ℤ)

/-- K upper. -/
theorem K_upper (n : ℕ) : ‖K w i n‖ ≤ d.δ⁻¹ :=
  (K_norm w i n).trans (inv_anti₀ d.gap.1 (d.lower w (i-1)))

/-- K canonical. -/
theorem K_canonical (hT : T.FiniteHorizon) (n : ℕ) :
    ‖K w i n‖ ≤ (4*offset T)⁻¹ := by
  have hs := offset_separation hT
  exact (K_norm w i n).trans (inv_anti₀ hs.1
    (hs.le_tau1 (Table.MPos_subset_M (w.outgoing _)) (w.hit _)))

/-- Contraction of two curvatures along the same trajectory. -/
theorem step_contraction (n m : ℕ) :
    ‖K w (i+1) (n+1) - K w (i+1) (m+1)‖ ≤
      factor d ^ 2 * ‖K w i n - K w i m‖ := by
  rw [K_step,K_step]
  have hh := (out_form w i n).estimate (out_form w i m)
    (w.length_pos i) (w.length_pos i) (factor_pos d).le d.gap.1
    (d.lower w i) (d.lower w i) (pull_bound d w i n) (pull_bound d w i m)
  rw [sub_self,abs_zero,zero_mul,add_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (theta_difference _ _ _ _) (sq_nonneg _))

/-- Comparison with an arbitrary earlier source. -/
theorem K_compare {n m : ℕ} (hn : n ≤ m) :
    ‖K w i n - K w i m‖ ≤ (2*d.δ⁻¹) * factor d ^ n := by
  induction n generalizing i m with
  | zero =>
    rw [pow_zero,mul_one,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (K_upper d w i _) (K_upper d w i _))
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hh := step_contraction d w (i-1) n m
      rw [sub_add_cancel] at hh
      have hθ := factor_pos d
      have hx := (pow_le_of_le_one hθ.le (factor_lt d).le (by decide : (2:ℕ) ≠ 0))
      exact hh.trans ((mul_le_mul hx (ih (i-1) (by omega : n ≤ m)) (norm_nonneg _)
        hθ.le).trans_eq (by rw [pow_succ]; ring))

include d in
/-- The unstable curvature exists in operator norm. -/
theorem converges (n : ℤ) :
    ∃ U : Op, Tendsto (out w n) atTop (𝓝 U) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric (factor d) (2*d.δ⁻¹) (factor_lt d)
  intro j
  rw [dist_eq_norm]
  exact (theta_difference w n _ _).trans (K_compare d w n (Nat.le_succ j))

end Flows.Billiards3D.Section.Curvature
end

/- Restriction of the ambient operators to the transverse planes. -/
open Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {A : Op} {v : E3}

/-- Extension along the velocity line. -/
def Axis (A : Op) (v : E3) : Prop := ∃ a : ℝ, 0 ≤ a ∧ A v = a • v

/-- Perp. -/
theorem Axis.perp (ha : Axis A v) (hf : Form A) {x : E3} (hx : ⟪v,x⟫ = 0) :
    ⟪v,A x⟫ = 0 := by
  obtain ⟨a,_,he⟩ := ha
  rw [← hf.symm,he,real_inner_smul_left,hx,mul_zero]

/-- Flight. -/
theorem Axis.flight (ha : Axis A v) (hf : Form A) {t : ℝ} (ht : 0 ≤ t) :
    Axis (advance t A) v := by
  obtain ⟨a,hp,he⟩ := ha
  have hx : 0 < 1+t*a := by positivity
  have hu := hf.pullback ht v
  rw [he,smul_smul,show v + (t*a) • v = (1+t*a) • v by rw [add_smul,one_smul],map_smul] at hu
  have hv : V t A v = (1+t*a)⁻¹ • v := by
    simpa only [inv_smul_smul₀ hx.ne'] using congrArg (fun x => (1+t*a)⁻¹ • x) hu
  exact ⟨(1+t*a)⁻¹*a,by positivity,by rw [advance,mul_apply_eq_comp,hv,map_smul,he,smul_smul]⟩

variable {T : Table} (w : Orbit T) (i : ℤ)

/-- Rho in. -/
theorem rho_in : rho w (i+1) (w.v i) = w.v (i+1) := by
  rw [rho,reflect_apply,real_inner_comm (w.v i),w.incoming_cosine,mul_neg,neg_smul,sub_neg_eq_add]
  exact (w.reflection i).symm

/-- Rho out. -/
theorem rho_out : rho w (i+1) (w.v (i+1)) = w.v i := by
  rw [← rho_in w i]
  exact reflect_twice (w.normal_unit _) _

/-- Turn. -/
theorem Axis.turn (ha : Axis A (w.v i)) :
    Axis (theta w (i+1) A) (w.v (i+1)) := by
  obtain ⟨a,hp,he⟩ := ha
  have hc := w.cosine_pos (i+1)
  have hr := w.radius_pos (i+1)
  refine ⟨a + 2*w.cosine (i+1)/w.radius (i+1),by positivity,?_⟩
  rw [theta,add_apply,mul_apply_eq_comp,mul_apply_eq_comp,rho_out,he,map_smul,
    rho_in,J_velocity,add_smul]

/-- Transverse invariance along each flight. -/
theorem K_axis (n : ℕ) : Axis (K w (i+1) n) (w.v i) := by
  induction n generalizing i with
  | zero =>
    rw [K_initial]
    exact ⟨_,(inv_pos.mpr (w.length_pos i)).le,rfl⟩
  | succ n ih =>
    rw [K_step]
    have ha := (ih (i-1)).turn w (i-1)
    rw [sub_add_cancel] at ha
    exact ha.flight (out_form w i n) (w.length_pos i).le

/-- Out axis. -/
theorem out_axis (n : ℕ) : Axis (out w i n) (w.v i) := by
  have ha := (K_axis w (i-1) n).turn w (i-1)
  rw [sub_add_cancel] at ha
  exact ha

/-- Pull perp. -/
theorem pull_perp (n : ℕ) {x : E3} (hx : ⟪w.v i,x⟫ = 0) :
    ⟪w.v i,pull w i n x⟫ = 0 := by
  rw [pull,(out_form w i n).transport (w.length_pos i).le,sub_apply,smul_apply,
    inner_sub_right,real_inner_smul_right]
  have ha := ((out_axis w i n).flight (out_form w i n) (w.length_pos i).le).perp
    ((out_form w i n).flight (w.length_pos i).le) hx
  simp only [ha,mul_zero,sub_zero]
  exact hx

end Flows.Billiards3D.Section.Curvature
end

/- Bounds and convergence for point sources. Uniformity over all sources and collisions. -/
open Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} (d : Control T)

/-- K bound. -/
theorem K_bound (hT : T.FiniteHorizon) (w : Orbit T) (i : ℤ) (n : ℕ) (x : E3) :
    (bound d)⁻¹ * ‖x‖^2 ≤ ⟪x,K w i n x⟫ ∧
    ⟪x,K w i n x⟫ ≤ (4*offset T)⁻¹ * ‖x‖^2 := by
  constructor
  · rw [← div_eq_inv_mul,div_le_iff₀' (bound_pos d)]
    exact K_lower d w i n x
  have ht := ((K w i n).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (K_canonical w i hT n) (norm_nonneg _))
  exact ((le_abs_self _).trans (abs_real_inner_le_norm _ _)).trans
    ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq (by ring))

/-- Source bound. -/
theorem source_bound (w : Orbit T) (i : ℤ) (n m : ℕ) (h : n ≤ m) :
    ‖K w i n - K w i m‖ ≤ max 1 (2*d.δ⁻¹ / factor d) * factor d ^ (n+1) := by
  have hp := factor_pos d
  apply (K_compare d w i h).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg hp.le (n+1)))
  rw [pow_succ]
  field_simp

/-- Bounds and convergence for point sources.
The index difference from the source is n+1. The deeper source has
index difference m+1. The upper bound uses the exact minimum flight. -/
theorem uniform (hT : T.FiniteHorizon) (hc : Orbit.Incidence T) :
    ∃ k θ C : ℝ, 0 < k ∧ 0 < θ ∧ θ < 1 ∧ 1 ≤ C ∧
      ∀ (w : Orbit T) (i : ℤ),
        (∃ U : Op, Tendsto (out w i) atTop (𝓝 U)) ∧ ∀ n : ℕ,
          (∀ x : E3, k * ‖x‖^2 ≤ ⟪x,K w i n x⟫ ∧
            ⟪x,K w i n x⟫ ≤ (4*offset T)⁻¹ * ‖x‖^2) ∧
          ‖pull w i n‖ ≤ θ ∧
          ∀ m : ℕ, n ≤ m → ‖K w i n - K w i m‖ ≤ C * θ ^ (n+1) := by
  obtain ⟨e⟩ := Control.exists_of_incidence hT hc
  exact ⟨_,_,_,inv_pos.mpr (bound_pos e),factor_pos e,factor_lt e,le_max_left _ _,
    fun w i => ⟨converges e w i,fun n => ⟨K_bound e hT w i n,pull_bound e w i n,
      source_bound e w i n⟩⟩⟩

end Flows.Billiards3D.Section.Curvature
end
