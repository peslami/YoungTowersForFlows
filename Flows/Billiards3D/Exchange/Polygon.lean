import Flows.Billiards3D.Exchange.Metric

/-! # Minimizing broken lines with a prescribed word.
The constraints use closed balls. A minimizing vertex may lie
in the interior until the lower incidence estimate is proved -/

open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

/-- A lifted word and its full set of admissible positions. -/
abbrev Label (T : Table) := Fin T.k × (Fin 3 → ℤ)
/-- Word. -/
abbrev Word (T : Table) := ℤ → Label T
/-- Positions. -/
abbrev Positions := ℤ → E3

/-- Zone. -/
def zone (T : Table) (b : Label T) := Metric.closedBall (T.ctr b.1 b.2) (T.radius b.1)

/-- Sites. -/
def sites (T : Table) (b : Word T) : Set Positions := {x | ∀ i, x i ∈ zone T (b i)}

/-- Bridge. -/
def bridge (T : Table) (b : Word T) (l r : ℤ) (a z : E3) :=
  {x ∈ sites T b | x l = a ∧ x r = z}

/-- Length. -/
def length (x : Positions) (i : ℤ) := ‖x (i+1) - x i‖

/-- Total. -/
def total (l r : ℤ) (x : Positions) := ∑ i ∈ Finset.Ico l r, length x i

/-- Optimality at a single vertex. -/
def Corner (T : Table) (b : Word T) (x : Positions) (i : ℤ) : Prop :=
  ∀ y ∈ zone T (b i), length x (i-1) + length x i ≤ ‖y-x (i-1)‖ + ‖x (i+1)-y‖

variable {T : Table} {b : Word T} {x : Positions} {l i r : ℤ} {a z : E3}

/-- Compact sites. -/
theorem compact_sites (T : Table) (b : Word T) : IsCompact (sites T b) :=
  isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)

/-- Compact bridge. -/
theorem compact_bridge (T : Table) (b : Word T) (l r : ℤ) (a z : E3) :
    IsCompact (bridge T b l r a z) :=
  (compact_sites T b).inter_right ((isClosed_eq (continuous_apply l) continuous_const).inter
    (isClosed_eq (continuous_apply r) continuous_const))

/-- Bridge nonempty. -/
theorem bridge_nonempty (hl : l < r) (ha : a ∈ zone T (b l)) (hz : z ∈ zone T (b r)) :
    (bridge T b l r a z).Nonempty := by
  let x : Positions := fun i => if i = l then a else if i = r then z else T.ctr (b i).1 (b i).2
  refine ⟨x,?_,by simp [x],by simp [x,hl.ne']⟩
  intro i
  by_cases hi : i = l
  · simpa only [x,hi,ite_true] using ha
  by_cases hj : i = r
  · subst i
    simpa only [x,ite_eq_right hi,ite_true] using hz
  simp only [x,ite_eq_right hi,ite_eq_right hj,zone,Metric.mem_closedBall,dist_self]
  exact (T.radius_pos _).le

/-- Continuous length. -/
theorem continuous_length (i : ℤ) : Continuous (fun x : Positions => length x i) :=
  ((continuous_apply (i+1)).sub (continuous_apply i)).norm

/-- Continuous total. -/
theorem continuous_total (l r : ℤ) : Continuous (total l r) :=
  continuous_finsetSum _ (fun i _ => continuous_length i)

/-- Changing one vertex changes only its adjacent lengths. -/
theorem replace (hl : l < i) (hr : i < r) (x : Positions) (y : E3) :
    total l r (Function.update x i y) - total l r x =
      (‖y-x (i-1)‖ + ‖x (i+1)-y‖) - (length x (i-1) + length x i) := by
  let f (k : ℤ) := length (Function.update x i y) k - length x k
  have hs : ({i-1,i} : Finset ℤ) ⊆ Finset.Ico l r := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rw [Finset.mem_Ico]
    omega
  have he : (∑ j ∈ ({i-1,i} : Finset ℤ), f j) = ∑ j ∈ Finset.Ico l r, f j := by
    apply Finset.sum_subset hs
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    unfold f length
    rw [Function.update_of_ne (by omega : j+1 ≠ i),Function.update_of_ne (by omega : j ≠ i),
      sub_self]
  unfold total
  rw [← Finset.sum_sub_distrib,← he,Finset.sum_pair (by omega : i-1 ≠ i)]
  simp only [f,length,sub_add_cancel,Function.update_self,
    Function.update_of_ne (by omega : i-1 ≠ i),Function.update_of_ne (by omega : i+1 ≠ i)]
  ring

/-- Optimality of every interior vertex of a finite minimizer. -/
theorem finite (hl : l < r) (ha : a ∈ zone T (b l)) (hz : z ∈ zone T (b r)) :
    ∃ x ∈ bridge T b l r a z, ∀ i ∈ Ioo l r, Corner T b x i := by
  obtain ⟨x,hx,hm⟩ := (compact_bridge T b l r a z).exists_isMinOn
    (bridge_nonempty hl ha hz) (continuous_total l r).continuousOn
  refine ⟨x,hx,fun i hi y hy => ?_⟩
  have hs : Function.update x i y ∈ bridge T b l r a z := by
    refine ⟨?_,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · simpa only [hj,Function.update_self] using hy
      rw [Function.update_of_ne hj]
      exact hx.1 j
    · rw [Function.update_of_ne hi.1.ne]
      exact hx.2.1
    rw [Function.update_of_ne hi.2.ne']
    exact hx.2.2
  have ht : 0 ≤ total l r (Function.update x i y) - total l r x := sub_nonneg.mpr (hm hs)
  rw [replace hi.1 hi.2] at ht
  exact sub_nonneg.mp ht

end Flows.Billiards3D.Section.Polygon
end

/- A stationary polygon on a bilateral word. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {b : Word T} {i : ℤ}

/-- Closed corner. -/
theorem closed_corner (T : Table) (b : Word T) (i : ℤ) :
    IsClosed {x : Positions | Corner T b x i} := by
  unfold Corner
  simp only [ofPred_forall]
  refine isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_length (i-1)).add (continuous_length i))
    ((continuous_const.sub (continuous_apply (i-1))).norm.add
      ((continuous_apply (i+1)).sub continuous_const).norm)

/-- Existence of a bilateral stationary polygon.
Use a single subsequence for all integer positions. -/
theorem bilateral (T : Table) (b : Word T) :
    ∃ x ∈ sites T b, ∀ i, Corner T b x i := by
  let y (i : ℤ) := T.ctr (b i).1 (b i).2
  have hy (i : ℤ) : y i ∈ zone T (b i) := Metric.mem_closedBall_self (T.radius_pos _).le
  have he (n : ℕ) := finite (by omega : -(n:ℤ)-1 < n+1) (hy _) (hy _)
  choose f hf hc using he
  obtain ⟨x,hx,φ,hφ,hlim⟩ := (compact_sites T b).tendsto_subseq
    (x := f) (fun n => (hf n).1)
  refine ⟨x,hx,fun i => (closed_corner T b i).mem_of_tendsto hlim ?_⟩
  filter_upwards [eventually_ge_atTop i.natAbs] with n hn
  have hφn : n ≤ φ n := hφ.id_le n
  exact hc (φ n) i (by rw [mem_Ioo]; omega)

end Flows.Billiards3D.Section.Polygon
end

/- First variation in a closed ball. -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

/-- Unit flight direction and its change at a vertex. -/
def unit (x : E3) := ‖x‖⁻¹ • x
/-- Velocity. -/
def velocity (x : Positions) (i : ℤ) := unit (x (i+1) - x i)
/-- Jump. -/
def jump (x : Positions) (i : ℤ) := velocity x i - velocity x (i-1)

/-- Unit norm. -/
theorem unit_norm {x : E3} (hx : 0 < ‖x‖) : ‖unit x‖ = 1 := by
  rw [unit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne']

/-- Unit scale. -/
theorem unit_scale {x : E3} (hx : 0 < ‖x‖) : ‖x‖ • unit x = x := by
  rw [unit,smul_smul,mul_inv_cancel₀ hx.ne',one_smul]

/-- An upper bound for one perturbed length. -/
theorem increment {x : E3} (hx : 0 < ‖x‖) (z : E3) (t : ℝ) :
    ‖x + t • z‖ ≤ ‖x‖ + t*⟪unit x,z⟫ + t^2*(‖z‖^2/(2*‖x‖)) := by
  have hs := sq_nonneg (‖x + t • z‖ - ‖x‖)
  rw [sub_sq,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs] at hs
  rw [unit,real_inner_smul_left]
  field_simp
  linarith only [hs]

/-- The change of velocity is an outward normal, possibly zero. -/
theorem variation {T : Table} {b : Word T} {x : Positions} {i : ℤ}
    (h : Corner T b x i) (hx : x i ∈ zone T (b i))
    (hl : 0 < length x (i-1)) (hr : 0 < length x i) :
    ∀ y ∈ zone T (b i), 0 ≤ ⟪jump x i,x i-y⟫ := by
  intro y hy
  let p := x i - x (i-1)
  let q := x (i+1) - x i
  let z := y - x i
  have hp : 0 < ‖p‖ := by simpa only [length,sub_add_cancel] using hl
  have hq : 0 < ‖q‖ := hr
  let C := ‖z‖^2/(2*‖p‖) + ‖-z‖^2/(2*‖q‖)
  have hg (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) :
      0 ≤ ⟪unit p,z⟫ - ⟪unit q,z⟫ + t*C := by
    have hm : x i + t • z ∈ zone T (b i) := by
      have he : x i + t • z = (1-t) • x i + t • y := by
        unfold z
        rw [smul_sub,sub_smul,one_smul]
        abel
      rw [he]
      exact convex_closedBall _ _ hx hy (sub_nonneg.mpr ht') ht.le (sub_add_cancel _ _)
    have hb := h _ hm
    rw [length,length,sub_add_cancel,
      show x i + t • z - x (i-1) = p + t • z by unfold p; abel,
      show x (i+1) - (x i + t • z) = q + t • (-z) by unfold q; rw [smul_neg]; abel] at hb
    have h₁ := increment hp z t
    have h₂ := increment hq (-z) t
    rw [inner_neg_right] at h₂
    change ‖p‖ + ‖q‖ ≤ _ at hb
    apply nonneg_of_mul_nonneg_right _ ht
    unfold C
    linarith only [hb,h₁,h₂]
  have he : Tendsto (fun t : ℝ => ⟪unit p,z⟫ - ⟪unit q,z⟫ + t*C)
      (𝓝[>] 0) (𝓝 (⟪unit p,z⟫ - ⟪unit q,z⟫)) := by
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_mul,add_zero] using (hid.mul_const C).const_add
      (⟪unit p,z⟫ - ⟪unit q,z⟫)
  have ht := ge_of_tendsto he (b := 0) (by
    filter_upwards [self_mem_nhdsWithin,Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1)]
      with t ht hu
    exact hg t ht hu.2)
  rw [jump,velocity,velocity,sub_add_cancel,
    show x i - y = -z by unfold z; abel,inner_neg_right,inner_sub_left]
  change 0 ≤ -(⟪unit q,z⟫ - ⟪unit p,z⟫)
  linarith only [ht]

end Flows.Billiards3D.Section.Polygon
end

/- Positive changes of velocity give genuine reflections. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon

variable {T : Table} {b : Word T} {x : Positions} {i : ℤ}

/-- Distinct lifted balls separate consecutive vertices. -/
theorem separation {δ : ℝ} (hd : T.SepBound δ) (hx : x ∈ sites T b)
    (hi : b i ≠ b (i+1)) : δ ≤ length x i := by
  have hs := hd.2 _ _ _ _ (show ((b i).1,(b i).2) ≠ ((b (i+1)).1,(b (i+1)).2) from hi)
  have ha := Metric.mem_closedBall.mp (hx i)
  have hb := Metric.mem_closedBall.mp (hx (i+1))
  rw [dist_eq_norm] at ha hb
  let p := T.ctr (b i).1 (b i).2
  let q := T.ctr (b (i+1)).1 (b (i+1)).2
  have he : ‖p-q‖ ≤ ‖x i-p‖ + ‖x (i+1)-q‖ + ‖x (i+1)-x i‖ := by
    rw [show p-q = (x (i+1)-q) - (x i-p) - (x (i+1)-x i) by abel]
    exact (norm_sub_le _ _).trans (add_le_add_left
      ((norm_sub_le _ _).trans_eq (add_comm _ _)) _)
  unfold length
  unfold p q at he
  linarith only [hs,ha,hb,he]

/-- Velocity unit. -/
theorem velocity_unit (hl : 0 < length x i) : ‖velocity x i‖ = 1 := unit_norm hl

/-- Flight. -/
theorem flight (hl : 0 < length x i) : x (i+1) = x i + length x i • velocity x i := by
  unfold velocity length
  rw [unit_scale (show 0 < ‖x (i+1) - x i‖ from hl)]
  abel

/-- Supported. -/
theorem supported {a c v : E3} {r : ℝ} (hr : 0 < r) (hv : 0 < ‖v‖)
    (ha : a ∈ Metric.closedBall c r)
    (h : ∀ y ∈ Metric.closedBall c r, 0 ≤ ⟪v,a-y⟫) :
    a - c = r • unit v := by
  have hu := unit_norm hv
  have he : c + r • unit v ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      hu,mul_one,abs_of_pos hr]
  have ht := h _ he
  rw [show a - (c + r • unit v) = a - c - r • unit v by abel] at ht
  have hh : 0 ≤ ⟪unit v,a-c-r • unit v⟫ := by
    rw [show ⟪unit v,a-c-r • unit v⟫ = ‖v‖⁻¹ * ⟪v,a-c-r • unit v⟫ by
      unfold unit; rw [real_inner_smul_left]]
    exact mul_nonneg (inv_pos.mpr hv).le ht
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu] at hh
  rw [Metric.mem_closedBall,dist_eq_norm] at ha
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (unit v) (a-c),norm_smul,
    Real.norm_eq_abs,abs_of_pos hr,hu]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ha 2,mul_nonneg hr.le hh]

/-- An active vertex of a minimizing polygon. -/
theorem active (h : Corner T b x i) (hx : x ∈ sites T b)
    (hl : 0 < length x (i-1)) (hr : 0 < length x i) (hj : 0 < ‖jump x i‖) :
    x i - T.ctr (b i).1 (b i).2 = T.radius (b i).1 • unit (jump x i) ∧
    ⟪velocity x i,unit (jump x i)⟫ = ‖jump x i‖/2 ∧
    ⟪velocity x (i-1),unit (jump x i)⟫ = -(‖jump x i‖/2) := by
  have hp := velocity_unit hl
  have hq := velocity_unit hr
  refine ⟨supported (T.radius_pos _) hj (hx i) (variation h (hx i) hl hr),?_⟩
  have he : ‖jump x i‖^2 = 1 - 2*⟪velocity x i,velocity x (i-1)⟫ + 1 := by
    rw [jump,norm_sub_sq_real,hp,hq,one_pow]
  constructor
  · rw [unit,real_inner_smul_right,inv_mul_eq_div]
    apply (div_eq_iff hj.ne').mpr
    rw [show ⟪velocity x i,jump x i⟫ = 1 - ⟪velocity x i,velocity x (i-1)⟫ by
      rw [jump,inner_sub_right,real_inner_self_eq_norm_sq,hq,one_pow]]
    linarith only [he]
  rw [unit,real_inner_smul_right,inv_mul_eq_div]
  apply (div_eq_iff hj.ne').mpr
  rw [show ⟪velocity x (i-1),jump x i⟫ = ⟪velocity x i,velocity x (i-1)⟫ - 1 by
    rw [jump,inner_sub_right,real_inner_self_eq_norm_sq,hp,one_pow,real_inner_comm]]
  linarith only [he]

end Flows.Billiards3D.Section.Polygon
end
