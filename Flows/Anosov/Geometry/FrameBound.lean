module

public import Flows.Anosov.Geometry.Factors
public import Flows.Anosov.Geometry.ChartPatches

/-! # Uniform bounds for the projections of the invariant splitting -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow
/-- Frame coordinates.
Group the two strong components separately from the flow direction. -/
abbrev Coordinates := (ℝ × ℝ) × ℝ
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
 {v w : ∀ x : M, TangentSpace I₃ x} {p : M}

/-- Vector in a local frame.
Use stable, unstable and flow coefficients in that order. -/
def vector (A : Flow M) (v w : ∀ x : M, TangentSpace I₃ x) (x : M)
    (c : Coordinates) : TangentSpace I₃ x :=
  c.1.1 • v x + c.1.2 • w x + c.2 • A.X x

omit [ChartedSpace Space M] in
/-- Continuity of a combination.
Allow both the frame and the coefficients to vary. -/
theorem frame_sum {f g h : M → Space} {c : Coordinates}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (hh : ContinuousAt h p) :
    ContinuousAt (fun z : M × Coordinates =>
      z.2.1.1 • f z.1 + z.2.1.2 • g z.1 + z.2.2 • h z.1) (p,c) :=
  ((continuous_snd.fst.fst.continuousAt.smul
    (hf.comp (f := Prod.fst) continuous_fst.continuousAt)).add
    (continuous_snd.fst.snd.continuousAt.smul
    (hg.comp (f := Prod.fst) continuous_fst.continuousAt))).add
    (continuous_snd.snd.continuousAt.smul
    (hh.comp (f := Prod.fst) continuous_fst.continuousAt))

/-- Continuity of the frame norm.
Work in a tangent trivialization near the base point. -/
theorem vector_continuous (A : Flow M) {c : Coordinates}
    (hv : letI := A.smooth; ContinuousAt (fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) p)
    (hw : letI := A.smooth; ContinuousAt (fun x => (⟨x,w x⟩ : TangentBundle I₃ M)) p) :
    ContinuousAt (fun z : M × Coordinates => A.len z.1 (A.vector v w z.1 z.2)) (p,c) := by
  let := A.smooth
  apply A.len_continuous
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuous_fst.continuousAt,?_⟩
  let e := trivializationAt Space (fun x : M => TangentSpace I₃ x) p
  let H (u : ∀ x : M, TangentSpace I₃ x) (x : M) := (e ⟨x,u x⟩).2
  have h₁ : ContinuousAt (H v) p := (FiberBundle.continuousAt_totalSpace Space _).mp hv |>.2
  have h₂ : ContinuousAt (H w) p := (FiberBundle.continuousAt_totalSpace Space _).mp hw |>.2
  have h₃ : ContinuousAt (H A.X) p :=
    (FiberBundle.continuousAt_totalSpace Space _).mp (A.generator p).continuousAt |>.2
  apply (frame_sum (c := c) h₁ h₂ h₃).congr_of_eventuallyEq
  have h₅ : ∀ᶠ z : M × Coordinates in 𝓝 (p,c), z.1 ∈ e.baseSet :=
    continuous_fst.continuousAt (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt _ _ _))
  filter_upwards [h₅] with z hz
  change (e ⟨z.1,A.vector v w z.1 z.2⟩).2 = _
  unfold H vector
  simp only [(e.linear ℝ hz).1,(e.linear ℝ hz).2]

/-- Independence of the frame.
A surjective linear map between three-dimensional spaces is injective. -/
theorem vector_ne (A : Flow M)
    (hv : A.stable p = Submodule.span ℝ {v p})
    (hw : A.unstable p = Submodule.span ℝ {w p}) {c : Coordinates} (hc : c ≠ 0) :
    A.vector v w p c ≠ 0 := by
  let L : Coordinates →ₗ[ℝ] TangentSpace I₃ p :=
    { toFun := A.vector v w p
      map_add' := by intros; simp only [vector,Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intros; simp [vector,smul_add,smul_smul] }
  have hs : Function.Surjective L := by
    intro u
    have h : u ∈ A.stable p ⊔ A.unstable p ⊔ Submodule.span ℝ {A.X p} := by
      rw [sup_right_comm,A.splitting]
      exact Submodule.mem_top
    rw [hv,hw] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨d,hd,e,he,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp hd
    obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp he
    obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp hb
    exact ⟨((i,j),k),rfl⟩
  have hdim : Module.finrank ℝ Coordinates = Module.finrank ℝ (TangentSpace I₃ p) := by
    change Module.finrank ℝ Coordinates = Module.finrank ℝ Space
    simp [Space,Coordinates,Module.finrank_prod]
  have hi : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs
  exact fun h => hc (hi (h.trans (map_zero L).symm))

/-- Sum of component lengths.
Measure each coefficient in the length of the corresponding frame vector. -/
def components (A : Flow M) (v w : ∀ x : M, TangentSpace I₃ x) (x : M)
    (c : Coordinates) :=
  |c.1.1| * A.len x (v x) + |c.1.2| * A.len x (w x) + |c.2| * A.len x (A.X x)

/-- Continuity of the component sum.
Combine the three continuous lengths. -/
theorem components_continuous (A : Flow M) {c : Coordinates}
    (hv : letI := A.smooth; ContinuousAt (fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) p)
    (hw : letI := A.smooth; ContinuousAt (fun x => (⟨x,w x⟩ : TangentBundle I₃ M)) p) :
    ContinuousAt (fun z : M × Coordinates => A.components v w z.1 z.2) (p,c) := by
  let := A.smooth
  have h₁ := (A.len_continuous hv).comp (f := fun z : M × Coordinates => z.1)
    (x := (p,c)) continuous_fst.continuousAt
  have h₂ := (A.len_continuous hw).comp (f := fun z : M × Coordinates => z.1)
    (x := (p,c)) continuous_fst.continuousAt
  have h₃ := (A.len_continuous (A.generator p).continuousAt).comp
    (f := fun z : M × Coordinates => z.1) (x := (p,c)) continuous_fst.continuousAt
  exact ((continuous_snd.fst.fst.continuousAt.abs.mul h₁).add
    (continuous_snd.fst.snd.continuousAt.abs.mul h₂)).add (continuous_snd.snd.continuousAt.abs.mul h₃)

/-- Nonnegative length.
Use the norm in the given metric. -/
theorem len_nonneg (A : Flow M) (p : M) (v : TangentSpace I₃ p) : 0 ≤ A.len p v := by
  let := A.metric
  exact norm_nonneg v

/-- Uniform estimate on the unit sphere.
Compactness supplies a common bound near the chosen base point. -/
theorem local_frame (A : Flow M)
    (hv : letI := A.smooth; ContinuousAt (fun x => (⟨x,v x⟩ : TangentBundle I₃ M)) p)
    (hw : letI := A.smooth; ContinuousAt (fun x => (⟨x,w x⟩ : TangentBundle I₃ M)) p)
    (hs : A.stable p = Submodule.span ℝ {v p})
    (hu : A.unstable p = Submodule.span ℝ {w p}) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ x in 𝓝 p, ∀ c ∈ Metric.sphere (0 : Coordinates) 1,
      A.components v w x c ≤ C * A.len x (A.vector v w x c) := by
  refine Charts.uniform (isCompact_sphere _ _)
    (fun _ _ h x c h' => h'.trans (mul_le_mul_of_nonneg_right h (A.len_nonneg _ _))) ?_
  intro c hc
  have hn : c ≠ 0 := by
    rintro rfl
    simp at hc
  let d := A.len p (A.vector v w p c)
  let C := (A.components v w p c + 1) / d
  have hp : 0 < d := A.len_pos p (A.vector_ne hs hu hn)
  have h₀ : A.components v w p c < C * d := by
    unfold C
    rw [div_mul_cancel₀ _ hp.ne']
    linarith
  refine ⟨C,?_⟩
  rw [← nhds_prod_eq]
  have h₁ := A.components_continuous (c := c) hv hw
  have h₂ := (A.vector_continuous (c := c) hv hw).const_mul C
  exact (h₁.eventually_lt h₂ h₀).mono fun _ h => h.le

/-- Homogeneity of the estimate.
Normalize the coefficient vector and cancel the scaling factor. -/
theorem frame_all (A : Flow M) {C : ℝ}
    (h : ∀ c ∈ Metric.sphere (0 : Coordinates) 1,
      A.components v w p c ≤ C * A.len p (A.vector v w p c)) (c : Coordinates) :
    A.components v w p c ≤ C * A.len p (A.vector v w p c) := by
  by_cases hn : c = 0
  · let := A.metric
    simp [hn,components,vector,len]
  let r := ‖c‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hs : r • c ∈ Metric.sphere (0 : Coordinates) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hn).ne'
  have h₁ : A.vector v w p (r • c) = r • A.vector v w p c := by
    simp [vector,smul_add,smul_smul]
  have h₂ : A.components v w p (r • c) = r * A.components v w p c := by
    simp [components,abs_mul,abs_of_pos hr,mul_add,mul_assoc]
  have h₃ := h _ hs
  rw [h₂,h₁,A.len_smul,abs_of_pos hr,mul_left_comm C] at h₃
  exact le_of_mul_le_mul_left h₃ hr

/-- Bounded projections.
Compare the sum of component lengths with the length of the total vector. -/
def BoundedFrame (A : Flow M) (C : ℝ) (x : M) : Prop :=
  ∀ v ∈ A.stable x, ∀ w ∈ A.unstable x, ∀ r : ℝ,
    A.len x v + A.len x w + A.len x (r • A.X x) ≤
      C * A.len x (v+w+r • A.X x)

/-- Local projection bound.
Choose continuous spanning sections for both strong lines. -/
theorem local_bound (A : Flow M) (p : M) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 p, A.BoundedFrame C x := by
  let := A.smooth
  obtain ⟨U,v,ho,hp,hv,hs⟩ := A.stable_line p
  obtain ⟨V,w,ho',hp',hw,hu⟩ := A.unstable_line p
  obtain ⟨C,_,h⟩ := A.local_frame (hv.continuousAt (ho.mem_nhds hp))
    (hw.continuousAt (ho'.mem_nhds hp')) (hs p hp).2 (hu p hp').2
  refine ⟨C,?_⟩
  filter_upwards [ho.mem_nhds hp,ho'.mem_nhds hp',h] with x hx hx' h' a ha b hb r
  rw [(hs x hx).2] at ha
  rw [(hu x hx').2] at hb
  obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [A.len_smul,A.len_smul,A.len_smul]
  exact A.frame_all h' ((i,j),r)

/-- Uniform projection bound.
Combine the local estimates on the compact manifold. -/
theorem projections (A : Flow M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, A.BoundedFrame C x := by
  let := A.compact
  let P := fun C (_ : Unit) x => A.BoundedFrame C x
  have h : ∀ x ∈ (univ : Set M), ∃ C, ∀ᶠ z in (pure () ×ˢ 𝓝 x), P C z.1 z.2 := by
    intro x _
    obtain ⟨C,hC⟩ := A.local_bound x
    exact ⟨C,tendsto_snd.eventually hC⟩
  have hm : ∀ ⦃C D⦄, C ≤ D → ∀ x y, P C x y → P D x y := by
    intro C D h _ y h' v hv w hw r
    exact (h' v hv w hw r).trans (mul_le_mul_of_nonneg_right h (A.len_nonneg _ _))
  obtain ⟨C,hC,h'⟩ := Charts.uniform isCompact_univ hm h
  exact ⟨C,hC,fun x => (Filter.eventually_pure.mp h') x (mem_univ x)⟩

end Flows.Anosov.Flow
