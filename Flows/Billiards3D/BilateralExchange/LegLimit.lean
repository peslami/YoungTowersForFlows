import Flows.Billiards3D.ExchangeDensity.Realize

/-! # Passage of protected finite flights to a bilateral trajectory

At each fixed index the signed incidence and squared clearance bounds hold
eventually with a positive constant independent of depth.
-/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {w u : Orbit T} {α k : ℝ}
  {a : ℕ → Positions} {x : Positions} {N : ℕ → ℕ}

theorem velocity_tendsto (ha : Tendsto a atTop (𝓝 x)) {i : ℤ} (hi : 0 < length x i) :
    Tendsto (fun j => velocity (a j) i) atTop (𝓝 (velocity x i)) := by
  have h := tendsto_pi_nhds.mp ha
  have ht := (h (i+1)).sub (h i)
  exact (ht.norm.inv₀ hi.ne').smul ht

/-- The tests at a fixed elapsed time are read at the clipped time on each
approximating flight. This includes the final endpoint. -/
private theorem safe_limit {i : ℤ} {m : ℝ} (ha : Tendsto a atTop (𝓝 x))
    (hi : 0 < length x i)
    (hn : ∀ l, Tendsto (fun j => T.nrm (a j l)) atTop (𝓝 (T.nrm (x l))))
    (hs : ∀ᶠ j in atTop, SafeLeg w (a j) i m) : SafeLeg w x i m := by
  have hv := velocity_tendsto ha hi
  refine ⟨hi,?_,?_,?_⟩
  · exact ge_of_tendsto (((hv.inner (𝕜 := ℝ) (hn i)).pow 2).const_mul _)
      (hs.mono fun _ h => h.start)
  · exact ge_of_tendsto (((hv.inner (𝕜 := ℝ) (hn (i+1))).pow 2).const_mul _)
      (hs.mono fun _ h => h.finish)
  intro b hb hb' t ht
  have hl := ((continuous_length i).tendsto x).comp ha
  have hc : Tendsto (fun j => min t (length (a j) i)) atTop (𝓝 t) :=
    by simpa only [min_eq_left ht.2,Function.comp_apply] using (tendsto_const_nhds (x := t)).min hl
  have hy := (tendsto_pi_nhds.mp ha i).add (hc.smul hv)
  apply ge_of_tendsto (((hy.sub (tendsto_const_nhds (x := T.ctr b.1 b.2))).norm.pow 2).sub
    (tendsto_const_nhds (x := (T.radius b.1)^2)))
  filter_upwards [hs] with j hj
  exact hj.third b hb hb' _ ⟨le_min ht.1 hj.pos.le,min_le_right _ _⟩

theorem physical_limit (d : Control T) (hk : 0 < k)
    (hn : Tendsto N atTop atTop) (ha : Tendsto a atTop (𝓝 x))
    (hj : ∀ j, Joined (some (N j)) w u (a j))
    (hp : ∀ j, Physical (N j) w u (a j) α k) :
    Joined none w u x ∧ Crossed none w u (states T none x) := by
  have h0 : Interior none 0 := by simp [Interior]
  have hc := (hj 0).common
  have he (i : ℤ) : ∀ᶠ j in atTop, Interior (some (N j)) i := by
    filter_upwards [hn.eventually (eventually_ge_atTop (i.natAbs+1))] with j hj'
    intro m hm
    cases hm
    omega
  have hx : Joined none w u x := by
    refine ⟨h0,hc,(compact_sites T _).isClosed.mem_of_tendsto ha
      (Eventually.of_forall fun j => (hj j).near),?_,by simp⟩
    intro i _
    exact (closed_corner T _ i).mem_of_tendsto ha
      ((he i).mono fun j hi => (hj j).corner i hi)
  refine ⟨hx,?_⟩
  have hv (i : ℤ) := velocity_tendsto ha (hx.positive i)
  have hq := tendsto_pi_nhds.mp ha
  have hb (i : ℤ) := (he i).mono fun j hi => (hp j).turns.bounce i hi
  have hs (i : ℤ) : ‖x i - T.ctr (splice w u i).1 (splice w u i).2‖ =
      T.radius (splice w u i).1 :=
    tendsto_nhds_unique ((hq i).sub tendsto_const_nhds).norm
      (tendsto_const_nhds.congr' ((hb i).mono fun _ h => h.sphere.symm))
  have hr (i : ℤ) : Tendsto (fun j => T.nrm (a j i)) atTop (𝓝 (T.nrm (x i))) := by
    rw [Table.nrm_eq (hs i)]
    refine (tendsto_const_nhds.smul ((hq i).sub tendsto_const_nhds)).congr' ?_
    filter_upwards [hb i] with j h
    rw [Table.nrm_eq h.sphere]
  have bounce (i : ℤ) : Bounce T (splice w u) x i (sourceCos w u i / 2) := by
    have ht := (hv (i-1)).inner (𝕜 := ℝ) (hr i)
    refine ⟨hs i,ge_of_tendsto ((hv i).inner (hr i)) ((hb i).mono fun _ h => h.out),
      le_of_tendsto ht ((hb i).mono fun _ h => h.incoming),?_⟩
    apply tendsto_nhds_unique (hv i)
    exact ((hv (i-1)).sub ((ht.const_mul 2).smul (hr i))).congr'
      ((hb i).mono fun _ h => h.reflect.symm)
  refine ⟨segment h0 ?_ (fun i _ => ⟨_,bounce i⟩),h0,hc,by simp⟩
  intro i _
  have hout := (half_pos (sourceCos_pos w u i)).trans_le (bounce i).out
  have hin := (bounce (i+1)).incoming.trans_lt
    (neg_neg_of_pos (half_pos (sourceCos_pos w u _)))
  rw [Table.nrm_eq (hs i),real_inner_smul_right] at hout
  rw [add_sub_cancel_right,Table.nrm_eq (hs (i+1)),real_inner_smul_right] at hin
  refine ⟨hx.positive i,hs i,pos_of_mul_pos_right hout (inv_pos.mpr (T.radius_pos _)).le,
    hs (i+1),?_,?_⟩
  · exact lt_of_not_ge (fun h => hin.not_ge (mul_nonneg (inv_pos.mpr (T.radius_pos _)).le h))
  have hm : 0 < k*scale α i / (4*exp α) :=
    div_pos (mul_pos hk (scale_pos _ _)) (by positivity)
  rcases lt_or_ge i 0 with ht|ht
  · refine SafeLeg.far (w := w) d hm (safe_limit ha (hx.positive i) hr ?_) _
      (splice_left _ _ ht.le) (splice_left _ _ (by omega))
    exact (he i).mono fun j hi => (hp j).past i ⟨(hi _ rfl).1.le,ht⟩
  refine SafeLeg.far (w := u) d hm (safe_limit ha (hx.positive i) hr ?_) _
    (splice_right hc ht) (splice_right hc (by omega))
  exact (he i).mono fun j hi => (hp j).future i ⟨ht,(hi _ rfl).2⟩

end Flows.Billiards3D.Section.Polygon
end
