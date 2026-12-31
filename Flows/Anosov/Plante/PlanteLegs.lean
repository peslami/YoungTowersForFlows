module

public import Flows.Anosov.Plante.PlanteMix

/-! # Joining passages near asymptotic pairs -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante
open Flows.Anosov.Circulation.Plante
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {K c ρ δ ε t s : ℝ} {p q : M} {U V : Set M}

variable {h T r a b : ℝ} {x y z : M}

/-- Passage with tolerances.
Prescribe a lower bound on time and separate tolerances in space and time. -/
def Leg (A : Flow M) (h T : ℝ) (p q : M) (s δ : ℝ) : Prop :=
  ∃ t, T ≤ t ∧ |t-s| ≤ δ ∧ Hit A (ball p h) (ball q h) t

/-- Enlargement of the tolerances.
Enlarge the endpoint balls and decrease the minimum time. -/
theorem Leg.weaken (hl : Leg A h T p q s δ) (hh : h ≤ ε) (ht : t ≤ T) :
    Leg A ε t p q s δ := by
  obtain ⟨u,hu,hu',x,hx,hx'⟩ := hl
  exact ⟨u,ht.trans hu,hu',x,ball_subset_ball hh hx,ball_subset_ball hh hx'⟩

/-- Shift of the initial point.
Use the flow identity to compensate for a change of starting time. -/
theorem Leg.shift_start (hl : Leg A h (T+|r|) (A.act r p) q s δ)
    (hh : h ≤ ε) (hs : ∀ x ∈ ball (A.act r p) h, A.act (-r) x ∈ ball p ε) :
    Leg A ε T p q (s+r) δ := by
  obtain ⟨u,hu,hu',x,hx,hx'⟩ := hl
  refine ⟨u+r,by linarith [neg_le_abs r],by simpa using hu',
    A.act (-r) x,hs x hx,?_⟩
  rw [A.add,add_neg_cancel_right]
  exact ball_subset_ball hh hx'

/-- Incoming passages.
Join an earlier segment to both trajectories of a backward asymptotic pair. -/
theorem incoming (ht : A.Transitive) (hj : LocalProduct A)
    (hxy : Tendsto (fun t => dist (A.act (-t) x) (A.act (-t) y)) atTop (𝓝 0))
    (hδ : 0 < δ) (hh : 0 < h) (T : ℝ) (p : M) :
    ∃ r, Leg A h T p x r δ ∧ Leg A h T p y r δ := by
  obtain ⟨K,c,ρ,_,hc,hρ,hjoin⟩ := hj _ hδ
  obtain ⟨s,hs,hs',hk,hxy'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop (T+δ)).and (((decay K hc).eventually
      (gt_mem_nhds (half_pos hh))).and (hxy.eventually (gt_mem_nhds (half_pos hρ)))))).exists
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    ((decay K hc).eventually (gt_mem_nhds (half_pos hh))))
  obtain ⟨r,hr,u,hu,hw⟩ := late ht (isOpen_ball (x := p) (ε := _))
    ⟨p,mem_ball_self (half_pos hh)⟩ (isOpen_ball (x := A.act (-s) x) (ε := _))
    ⟨_,mem_ball_self (half_pos hρ)⟩ R
  rw [mem_ball] at hu hw
  obtain ⟨hr',hk'⟩ := hR _ hr
  have hl (v : M) (hv : dist (A.act r u) (A.act (-s) v) < ρ) :
      Leg A h T p v (r+s) δ := by
    obtain ⟨z,w,hw,h₁,h₂⟩ := hjoin u _ r s hr' hs hv
    rw [A.add,add_neg_cancel,A.zero] at h₂
    refine ⟨w,by linarith [(abs_le.mp hw).1],hw,z,?_,?_⟩
    · rw [mem_ball]
      linarith [dist_triangle z u p]
    rw [mem_ball]
    linarith
  exact ⟨r+s,hl x (by linarith),hl y (by
    linarith [dist_triangle (A.act r u) (A.act (-s) x) (A.act (-s) y)])⟩

/-- Outgoing passages.
Choose a common approximate duration from a forward asymptotic pair. -/
theorem outgoing (ht : A.Transitive) (hj : LocalProduct A)
    (hxy : Tendsto (fun t => dist (A.act t x) (A.act t y)) atTop (𝓝 0))
    (hδ : 0 < δ) (hh : 0 < h) (T : ℝ) (p : M) :
    ∃ r, Leg A h T x p r δ ∧ Leg A h T y p r δ := by
  obtain ⟨K,c,ρ,_,hc,hρ,hjoin⟩ := hj _ hδ
  obtain ⟨s,hs,hs',hk,hxy'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((eventually_ge_atTop (T+δ)).and (((decay K hc).eventually
      (gt_mem_nhds (half_pos hh))).and (hxy.eventually (gt_mem_nhds (half_pos hρ)))))).exists
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    ((decay K hc).eventually (gt_mem_nhds (half_pos hh))))
  obtain ⟨r,hr,u,hu,hw⟩ := late ht (isOpen_ball (x := A.act s x) (ε := ρ/2))
    ⟨_,mem_ball_self (half_pos hρ)⟩ (isOpen_ball (x := p) (ε := h/2))
    ⟨p,mem_ball_self (half_pos hh)⟩ R
  rw [mem_ball] at hu hw
  obtain ⟨hr',hk'⟩ := hR _ hr
  have hl (v : M) (hv : dist (A.act s v) u < ρ) : Leg A h T v p (s+r) δ := by
    obtain ⟨z,w,hw',h₁,h₂⟩ := hjoin v _ s r hs hr' hv
    refine ⟨w,by linarith [(abs_le.mp hw').1],hw',z,?_,?_⟩
    · rw [mem_ball]
      linarith
    rw [mem_ball]
    linarith [dist_triangle (A.act w z) (A.act r u) p]
  rw [dist_comm] at hu
  exact ⟨s+r,hl x (by linarith),hl y (by
    linarith [dist_triangle_left (A.act s y) u (A.act s x)])⟩

/-- Outgoing passages with a time shift.
Use the displaced initial point on the final side of a circuit. -/
theorem outgoing_shift (ht : A.Transitive) (hj : LocalProduct A)
    (hxy : Tendsto (fun t => dist (A.act t x) (A.act t (A.act r y))) atTop (𝓝 0))
    (hδ : 0 < δ) (hh : 0 < h) (T : ℝ) (p : M) :
    ∃ s, Leg A h T x p s δ ∧ Leg A h T y p (s+r) δ := by
  have he : A.act r y ∈ A.act (-r) ⁻¹' ball y h := by
    rw [mem_preimage,A.add,neg_add_cancel,A.zero]
    exact mem_ball_self hh
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp
    (isOpen_ball.preimage (A.spatial (-r)).continuous) _ he
  obtain ⟨s,hx,hy⟩ := outgoing ht hj hxy hδ (lt_min hε hh) (T+|r|) p
  exact ⟨s,hx.weaken (min_le_right _ _) (by linarith [abs_nonneg r]),
    hy.shift_start (min_le_right _ _) (fun _ hx => hsub (ball_subset_ball (min_le_left _ _) hx))⟩

/-- Concatenation of two passages.
Add the time errors and control the endpoint displacement. -/
theorem Leg.append (hl : Leg A h T p q s a) (hr : Leg A h T q z t b)
    (hj : Joins A δ K c ρ) (hT : 0 ≤ T) (hd : δ ≤ T) (hrho : 2*h ≤ ρ)
    (hk : ∀ u, T ≤ u → K*exp (-c*u) ≤ ε) :
    Leg A (h+ε) T p z (s+t) (a+b+δ) := by
  obtain ⟨u,hu,hu',x,hx,hx'⟩ := hl
  obtain ⟨v,hv,hv',y,hy,hy'⟩ := hr
  rw [mem_ball] at hx hx' hy hy'
  obtain ⟨w,r,hw,h₁,h₂⟩ := hj x y u v (hT.trans hu) (hT.trans hv)
    (by linarith [dist_triangle_right (A.act u x) y q])
  rw [abs_le] at hu' hv' hw
  refine ⟨r,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩,w,?_,?_⟩
  · rw [mem_ball]
    linarith [hk _ hu,dist_triangle w x p]
  rw [mem_ball]
  linarith [hk _ hv,dist_triangle (A.act r w) (A.act v y) z]

end Flows.Anosov.Flow.Plante
