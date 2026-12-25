import R506.PhysicalFrames
open scoped InnerProductSpace
open Set MeasureTheory
noncomputable section
namespace PTZ.R506
variable {k d : ℕ}
local notation "V" => Phase d
local notation "C" => Coordinates (k+1)

private theorem ntri (x y z:V) : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

def midGrid (L : C ≃ₗᵢ[ℝ] V) (R:ℝ) (a:GIndex k R) : V :=
  L (sphereChart R (grid 4 (fun _ => 0) a))
theorem mid_norm (L : C ≃ₗᵢ[ℝ] V) {R:ℝ} (hR:1≤R) (a:GIndex k R) :
    ‖midGrid L R a‖ = R := by
  rw [midGrid,L.norm_map,chart_on_sphere _ (grid_global_norm (by linarith) a)]
theorem mid_sep (L : C ≃ₗᵢ[ℝ] V) {R:ℝ} {a b:GIndex k R} (h:a≠b) :
    4 ≤ ‖midGrid L R a-midGrid L R b‖ := by
  rw [midGrid,midGrid,← L.map_sub,L.norm_map]; exact grid_on_sphere_sep (by norm_num) _ h _

theorem close_cap_fringe {R:ℝ} (hR:1≤R) {u m z:V} (hu:‖u‖=1) (hm:‖m‖=R)
    (hp:‖R • u - m‖ ≤ 1/100) (n:ℤ)
    (hθ:⟪(2:ℝ) • J m,R • u⟫_ℝ = (n:ℝ)+1/2) (hz:z ∈ cap R (hscale R) u) :
    (wigner (packet 0 0) (packet ((2:ℝ) • posProj m) ((2:ℝ) • freqProj m))
       (posProj z) (freqProj z)).re ≤ -(peak d * Real.exp (-2*Real.pi)/2) := by
  have hR' : 0<R := by linarith
  have hn := thin_cap_radius hR' hu hz
  have hsmall : 1/(50*R) ≤ 1/50 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply center_fringe_physical m z n
  · have ht := ntri z (R • u) m; linarith
  · rw [← hθ,← inner_sub_right]
    calc
      _ ≤ ‖(2:ℝ) • J m‖*‖z-R • u‖ := abs_real_inner_le_norm _ _
      _ ≤ _ := by
        rw [norm_smul,J_norm,hm]; norm_num
        have ht := mul_le_mul_of_nonneg_left hn.le (by positivity : 0≤2*R)
        have hq : (2*R)*(1/(50*R))=1/25 := by field_simp; ring
        linarith

theorem physical_cap_rate (L : C ≃ₗᵢ[ℝ] V) {R:ℝ} (hR:1≤R) (u:V) (hu:‖u‖=1) :
    capConstant k/R^(k+3) ≤ (volume (cap R (hscale R) u)).toReal := by
  let v := L.symm u
  have hv : ‖v‖=1 := (L.symm.norm_map u).trans hu
  have he : L ⁻¹' (cap R (hscale R) u) = cap R (hscale R) v := by
    ext x
    simp only [cap,mem_preimage,mem_inter_iff, Metric.mem_closedBall,dist_zero_right,
      LinearIsometryEquiv.norm_map,mem_setOf_eq]
    rw [← L.inner_map_map v x]; simp [v]
  rw [← L.measurePreserving.measure_preimage (cap_measurable _ _ _).nullMeasurableSet,he]
  exact cap_full_rate k hR _ hv

/-- Actual two-layer sphere grids and caps. Distinct (packet,fringe) pairs
are pairwise disjoint, and every point of every cap has the asserted negative
physical Wigner response. Each of the two independent index sets has cardinality
of order R^(2d-1), as quantified by gridN_count. -/
theorem two_layer_fringe_caps (L : C ≃ₗᵢ[ℝ] V) (j:Fin k) {R:ℝ} (hR:1≤R) :
    ∃ (m:GIndex k R → V) (u:GIndex k R → GIndex k R → V),
      (∀ i, ‖m i‖=R) ∧ (∀ i a, ‖u i a‖=1) ∧
      (∀ p q : GIndex k R × GIndex k R, p≠q →
        Disjoint (cap R (hscale R) (u p.1 p.2)) (cap R (hscale R) (u q.1 q.2))) ∧
      (∀ i a, capConstant k/R^(k+3) ≤ (volume (cap R (hscale R) (u i a))).toReal) ∧
      (∀ i a z, z ∈ cap R (hscale R) (u i a) →
        (wigner (packet 0 0) (packet ((2:ℝ) • posProj (m i)) ((2:ℝ) • freqProj (m i)))
         (posProj z) (freqProj z)).re ≤ -(peak d * Real.exp (-2*Real.pi)/2)) := by
  classical
  have hR' : 0<R := by linarith
  let m := midGrid L R
  have hm (i:GIndex k R) : ‖m i‖=R := mid_norm L hR i
  choose A hP hT using (fun i : GIndex k R => physical_frame L j hR' (hm i))
  let y (i a:GIndex k R) := localPoint (A i) j R a
  let u (i a:GIndex k R) := R⁻¹ • y i a
  have hy (i a:GIndex k R) : ‖y i a‖=R := localPoint_norm _ _ hR _
  have hu (i a:GIndex k R) : ‖u i a‖=1 := by
    simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hR',hy,hR'.ne']
  have hr (i a:GIndex k R) : R • u i a = y i a := by simp [u,smul_smul,hR'.ne']
  have hn (i a:GIndex k R) : ‖y i a-m i‖ ≤ 1/100 := localPoint_near _ _ hR (hP _) _
  refine ⟨m,u,hm,hu,?_,fun i a=> physical_cap_rate L hR _ (hu i a),?_⟩
  · rintro ⟨i,a⟩ ⟨i',a'⟩ hne
    apply Set.disjoint_left.mpr
    intro z h1 h2
    have hz := thin_cap_radius hR' (hu i a) h1
    have hz' := thin_cap_radius hR' (hu i' a') h2
    rw [hr] at hz hz'
    have hy1 := ntri (y i a) z (y i' a')
    rw [norm_sub_rev (y i a) z] at hy1
    by_cases hii : i=i'
    · subst i'
      have haa : a ≠ a' := by rintro rfl; exact hne rfl
      have hsep := localPoint_sep (A i) j hR' haa
      change 1/(2*R) ≤ ‖y i a-y i a'‖ at hsep
      have hfr : 1/(50*R)+1/(50*R) ≤ 1/(2*R) := by
        have : 0 ≤ R⁻¹ := inv_nonneg.mpr hR'.le
        rw [show 1/(50*R)+1/(50*R) = (1/25)*R⁻¹ by field_simp; ring,
            show 1/(2*R)=(1/2)*R⁻¹ by field_simp]
        linarith
      linarith
    · have hsep := mid_sep L hii
      change 4 ≤ ‖m i-m i'‖ at hsep
      have hsmall : 1/(50*R) ≤ 1/50 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have h3 := ntri (m i) (y i a) (m i')
      have h4 := ntri (y i a) (y i' a') (m i')
      rw [norm_sub_rev (m i) (y i a)] at h3
      linarith [hn i a,hn i' a']
  · intro i a z hz
    apply close_cap_fringe hR (hu i a) (hm i) (by rw [hr]; exact hn i a) ((a j:ℕ):ℤ) _ hz
    rw [hr]; exact_mod_cast localPoint_phase (A i) j hR' (hT i) a
end PTZ.R506
