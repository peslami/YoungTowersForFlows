module

public import Flows.Anosov.Plante.PlanteSheet

/-! # Periods of a primitive in lattice coordinates -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Torus
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}

/-- Parameter plane.
Use two real parameters for the section. -/
abbrev E := ℝ × ℝ
/-- Integer lattice.
Take two integer translation coordinates. -/
abbrev L := ℤ × ℤ

/-- Lattice inclusion.
Regard an integer pair as a planar translation. -/
def lattice : L →+ E where
  toFun z := (z.1,z.2)
  map_zero' := by simp
  map_add' x y := by simp

variable {π : E → G.level 0} {B : E → ℝ}

/-- Periodic parametrization.
Require continuity and invariance under lattice translation. -/
structure Param (π : E → G.level 0) : Prop where
  continuous : Continuous π
  shift : ∀ x z, π (x+lattice z) = π x

/-- Constant increments.
Compare translated primitives using connectedness of the plane. -/
theorem Param.difference (hp : Param π) (hb : F.Lifted (Subtype.val ∘ π) B)
    (x : E) (z : L) : B (x+lattice z) - B x = B (lattice z) - B 0 := by
  let f := fun u => B (u+lattice z) - B u
  have h : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro p
    obtain ⟨i,hi⟩ := F.covers (π p).val
    have hj : (Subtype.val ∘ π) (p+lattice z) ∈ F.U i := by
      rw [Function.comp_apply,hp.shift]; exact hi
    have hc : Continuous (fun u => u+lattice z) := continuous_id.add continuous_const
    filter_upwards [hb p i hi,(hc.tendsto p).eventually (hb _ i hj)] with q hq he
    simp only [Function.comp_apply,hp.shift] at he hq
    unfold f
    linarith
  simpa only [f,zero_add] using h.apply_eq_of_preconnectedSpace x 0

/-- Period homomorphism.
Record the increment of the primitive under each lattice translation. -/
def Param.period (hp : Param π) (hb : F.Lifted (Subtype.val ∘ π) B) : L →+ ℝ where
  toFun z := B (lattice z)-B 0
  map_zero' := by simp
  map_add' m n := by
    rw [map_add]
    linarith [hp.difference hb (lattice m) n]

/-- Constant corrected time.
Apply local clock transport and connectedness. -/
theorem Param.cost_constant (hp : Param π) (hb : F.Lifted (Subtype.val ∘ π) B)
    {n : ℤ} {H : E → E} (hc : Continuous H)
    (hH : ∀ x, π (H x) = G.moveInt n (π x)) :
    IsLocallyConstant (fun x => G.time (π x).val n + B x - B (H x)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  obtain ⟨i,hi⟩ := F.covers (π x).val
  obtain ⟨j,hj⟩ := F.covers (π (H x)).val
  have he (z : E) : (π (H z)).val = A.act (G.time (π z).val n) (π z).val :=
    congrArg Subtype.val (hH z)
  have hd : A.act (G.time (π x).val n) (π x).val ∈ F.U j := by rwa [← he]
  have ht := F.transport (G.time_continuous_fixed n).continuousAt hi hd
  have hv := continuous_subtype_val.comp hp.continuous
  filter_upwards [(hv.tendsto x).eventually ht,hb x i hi,
    (hc.tendsto x).eventually (hb _ j hj)] with y hy hi' hj'
  simp only [Function.comp_apply,← he] at hy hi' hj'
  linarith

/-- Invariance of periods.
Compare corrected times at points differing by a lattice element. -/
theorem Param.invariant (hp : Param π) (hb : F.Lifted (Subtype.val ∘ π) B)
    {n : ℤ} {H : E → E} (hc : Continuous H)
    (hH : ∀ x, π (H x) = G.moveInt n (π x)) {z w : L}
    (hw : H (lattice z) = H 0 + lattice w) :
    hp.period hb w = hp.period hb z := by
  have h := (hp.cost_constant hb hc hH).apply_eq_of_preconnectedSpace (lattice z) 0
  have he : π (lattice z) = π 0 := by simpa using hp.shift 0 z
  rw [he,hw] at h
  change B (lattice w)-B 0 = B (lattice z)-B 0
  linarith [hp.difference hb (H 0) w]

/-- Vanishing of an invariant homomorphism.
Solve the two independent linear equations on the generators. -/
theorem zero_period (p : L →+ ℝ) (a b c d : ℤ)
    (h₁ : p (a,c) = p (1,0)) (h₂ : p (b,d) = p (0,1))
    (hd : (a-1)*(d-1)-b*c ≠ 0) : ∀ z, p z = 0 := by
  let u := p (1,0)
  let v := p (0,1)
  have he (m n : ℤ) : p (m,n) = m*u+n*v := by
    have hh : ((m,n) : L) = m • ((1,0) : L) + n • ((0,1) : L) := by
      ext <;> simp
    rw [hh,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]
  change p (a,c) = u at h₁
  change p (b,d) = v at h₂
  rw [he] at h₁ h₂
  let r := ((a:ℝ)-1)*(d-1)-b*c
  have hr : r ≠ 0 := by unfold r; exact_mod_cast hd
  have hu : r*u = 0 := by
    unfold r
    linear_combination ((d:ℝ)-1)*h₁ - (c:ℝ)*h₂
  have hv : r*v = 0 := by
    unfold r
    linear_combination ((a:ℝ)-1)*h₂ - (b:ℝ)*h₁
  rintro ⟨m,n⟩
  rw [he,(mul_eq_zero.mp hu).resolve_left hr,(mul_eq_zero.mp hv).resolve_left hr]
  ring

/-- Model of a section component.
Include a lifted return whose period action has no fixed direction. -/
structure Model (π : E → G.level 0) extends Param π where
  opened : IsOpenMap π
  n : ℤ
  positive : 0 < n
  H : E → E
  regular : Continuous H
  intertwines : ∀ x, π (H x) = G.moveInt n (π x)
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  equivariant : ∀ x (m k : ℤ),
    H (x+lattice (m,k)) = H x + lattice (a*m+b*k,c*m+d*k)
  determinant : (a-1)*(d-1)-b*c ≠ 0

/-- Periodicity of the primitive.
Apply vanishing of the invariant period homomorphism. -/
theorem Model.periodic (P : Model π) (hb : F.Lifted (Subtype.val ∘ π) B)
    (x : E) (z : L) : B (x+lattice z) = B x := by
  have h₁ : P.H (lattice (1,0)) = P.H 0 + lattice (P.a,P.c) := by
    simpa using P.equivariant 0 1 0
  have h₂ : P.H (lattice (0,1)) = P.H 0 + lattice (P.b,P.d) := by
    simpa using P.equivariant 0 0 1
  have h := zero_period (P.toParam.period hb) P.a P.b P.c P.d
    (P.toParam.invariant hb P.regular P.intertwines h₁)
    (P.toParam.invariant hb P.regular P.intertwines h₂) P.determinant z
  exact sub_eq_zero.mp ((P.toParam.difference hb x z).trans h)

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Torus
