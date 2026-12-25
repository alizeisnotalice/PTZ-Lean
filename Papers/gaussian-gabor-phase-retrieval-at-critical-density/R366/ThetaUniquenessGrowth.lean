import R366.ThetaLatticeUniqueness
namespace R366
open Set Filter Complex Metric
open scoped Classical Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000

lemma sigmaGauge_pos {τ z:ℂ}(hz:latticeSigma τ z≠0):0<sigmaGauge τ z:=
  mul_pos (norm_pos_iff.mpr hz) (Real.exp_pos _)

lemma sigma_zero_at_origin {τ:ℂ}(hτ:0<τ.im):latticeSigma τ 0=0:=
  (latticeSigma_zero_iff hτ).mpr ⟨0,0,by simp⟩

lemma sigma_isolated_origin {τ:ℂ}(hτ:0<τ.im):
    ∃ r>0,∀z:ℂ,z∈ball 0 r→z≠0→latticeSigma τ z≠0:=by
  have hz:=sigma_zero_at_origin hτ
  obtain ⟨g,hg,hEq⟩:=analytic_factor_linear ((latticeSigma_entire hτ).analyticAt 0) hz
  have hg0:g 0≠0:=by rw[←analytic_factor_deriv hg hEq];exact latticeSigma_simple hτ hz
  have H:∀ᶠ z in 𝓝 (0:ℂ), z≠0→latticeSigma τ z≠0:=by
    filter_upwards [hEq,hg.continuousAt.eventually_ne hg0] with z h1 h2 h3
    rw [h1,sub_zero]
    exact mul_ne_zero h3 h2
  exact Metric.eventually_nhds_iff.mp H

/-- A positive periodic lower gauge on a compact fundamental cell away
from the root, and on the boundary of a small disk surrounding the root. -/
theorem sigma_compact_lower {τ:ℂ}(hτ:0<τ.im):
    ∃ r>0,∃ c>0,
      (∀p∈latticeCell τ,r≤‖p‖→c≤sigmaGauge τ p) ∧
      (∀p∈sphere (0:ℂ) r,c≤sigmaGauge τ p) := by
  obtain ⟨R,hR,hIso⟩:=sigma_isolated_origin hτ
  let r:=R/2
  have hr:0<r:=by dsimp[r];positivity
  let K: Set ℂ:=(latticeCell τ \ ball 0 r) ∪ sphere 0 r
  have hK:IsCompact K:=((latticeCell_compact τ).diff isOpen_ball).union (isCompact_sphere 0 r)
  have hKne:K.Nonempty:=by
    refine ⟨(r:ℂ),Or.inr ?_⟩
    rw [mem_sphere,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hr.le]
  obtain ⟨z,hz,hmin⟩:=hK.exists_isMinOn hKne (sigmaGauge_continuous hτ).continuousOn
  have hpos:∀z∈K,0<sigmaGauge τ z:=by
    intro z hz
    apply sigmaGauge_pos
    rcases hz with ⟨hz,hznot⟩|hz
    · intro h0
      have he:=latticeCell_zero_unique hτ hz h0
      exact hznot (he ▸ mem_ball_self hr)
    · have hd:‖z‖=r:=by simpa [mem_sphere,dist_zero_right] using hz
      apply hIso z
      · rw [mem_ball,dist_zero_right,hd]
        dsimp[r];linarith
      · exact norm_ne_zero_iff.mp (by rw [hd];exact hr.ne')
  refine ⟨r,hr,sigmaGauge τ z,hpos z hz,?_,?_⟩
  · intro p hp hn
    apply hmin
    exact Or.inl ⟨hp,by simpa [mem_ball,dist_zero_right,not_lt] using hn⟩
  · intro p hp
    exact hmin (Or.inr hp)

lemma sigmaRatio_bound_of_gauge {τ:ℂ}{F:ℂ→ℂ}{A C c:ℝ}
    (hc:0<c)(hF:∀z,‖F z‖≤C*Real.exp (A*‖z‖^2))
    {z:ℂ}(hz:c≤sigmaGauge τ z):
    ‖sigmaRatio τ F z‖≤(C/c)*Real.exp ((A-latticeWeight τ)*‖z‖^2):=by
  have hs:latticeSigma τ z≠0:=by
    intro ht
    rw [sigmaGauge,ht,norm_zero,zero_mul] at hz
    linarith
  rw [sigmaRatio,if_neg hs,norm_div]
  have hb: c*Real.exp (latticeWeight τ*‖z‖^2)≤‖latticeSigma τ z‖:=by
    rw [sigmaGauge] at hz
    have he:=mul_le_mul_of_nonneg_right hz (Real.exp_pos (latticeWeight τ*‖z‖^2)).le
    rw [mul_assoc,←Real.exp_add,show -latticeWeight τ*‖z‖^2+latticeWeight τ*‖z‖^2=0 by ring,Real.exp_zero,mul_one] at he
    exact he
  have hC0:0≤C:=by
    have H:=hF 0
    simpa using (norm_nonneg (F 0)).trans H
  calc
    _≤(C*Real.exp (A*‖z‖^2))/‖latticeSigma τ z‖:=div_le_div_of_nonneg_right (hF z) (norm_nonneg _)
    _≤(C*Real.exp (A*‖z‖^2))/(c*Real.exp (latticeWeight τ*‖z‖^2)):=
      div_le_div_of_nonneg_left (mul_nonneg hC0 (Real.exp_pos _).le) (mul_pos hc (Real.exp_pos _)) hb
    _=_:=by
      rw [mul_div_mul_comm,←Real.exp_sub]
      congr 2;ring

/-- Exact uniqueness by theta growth, with no assumed Jensen or density theorem. -/
theorem lattice_growth_uniqueness {τ:ℂ}(hτ:0<τ.im){F:ℂ→ℂ}(hEntire:Differentiable ℂ F)
    {A C:ℝ}(hC:0≤C)(hA:A<latticeWeight τ)(hF:∀z,‖F z‖≤C*Real.exp (A*‖z‖^2))
    (hZero:∀m n:ℤ,F ((m:ℂ)+(n:ℂ)*τ)=0):∀z,F z=0:=by
  let R:=sigmaRatio τ F
  have hR:Differentiable ℂ R:=sigmaRatio_entire hτ hEntire hZero
  obtain ⟨r,hr,c,hc,hCell,hSphere⟩:=sigma_compact_lower hτ
  have hB:∀z, c≤sigmaGauge τ z→‖R z‖≤C/c:=by
    intro z hz
    have H:=sigmaRatio_bound_of_gauge hc hF hz
    exact H.trans (by
      have he:Real.exp ((A-latticeWeight τ)*‖z‖^2)≤1:=Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hA.le) (sq_nonneg _))
      exact mul_le_of_le_one_right (div_nonneg hC hc.le) he)
  have hRB:∀z,‖R z‖≤C/c:=by
    intro z
    obtain ⟨p,hp,m,n,rfl⟩:=latticeCell_reduce hτ z
    by_cases hP:r≤‖p‖
    · apply hB
      rw [sigmaGauge_period hτ]
      exact hCell p hp hP
    · let v:ℂ:=(m:ℂ)+(n:ℂ)*τ
      have hz:p+(m:ℂ)+(n:ℂ)*τ∈closure (ball v r):=by
        apply subset_closure
        rw [mem_ball,dist_eq_norm]
        have he:p+(m:ℂ)+(n:ℂ)*τ-v=p:=by dsimp[v];ring
        rw [he];exact lt_of_not_ge hP
      apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hR.diffContOnCl ?_ hz
      intro q hq
      have hQ:q-v∈sphere (0:ℂ) r:=by
        rw [frontier_ball v hr.ne'] at hq
        simpa [mem_sphere,dist_eq_norm] using hq
      apply hB
      have he:q=q-v+(m:ℂ)+(n:ℂ)*τ:=by dsimp[v];ring
      rw [he,sigmaGauge_period hτ]
      exact hSphere _ hQ
  obtain ⟨b,hb⟩:=hR.exists_const_forall_eq_of_bounded (isBounded_iff_forall_norm_le.mpr ⟨C/c,by rintro _ ⟨z,rfl⟩;exact hRB z⟩)
  have hb0:b=0:=by
    let p:ℂ:=(r:ℂ)
    have hp:p∈sphere (0:ℂ) r:=by simp [p,mem_sphere,dist_zero_right,Real.norm_of_nonneg hr.le]
    have hG:∀ n:ℕ,c≤sigmaGauge τ (p+(n:ℂ)):=by
      intro n
      have H:=sigmaGauge_period hτ p (n:ℤ) 0
      push_cast at H
      simp only [zero_mul,add_zero] at H
      rw [H]
      exact hSphere p hp
    have hL:∀n:ℕ,‖b‖≤(C/c)*Real.exp ((A-latticeWeight τ)*(r+(n:ℝ))^2):=by
      intro n
      have H:=sigmaRatio_bound_of_gauge hc hF (hG n)
      change ‖R (p+(n:ℂ))‖≤_ at H
      rw [hb] at H
      have he:‖p+(n:ℂ)‖=r+(n:ℝ):=by
        dsimp[p];rw [←Complex.ofReal_natCast,←Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      rwa [he] at H
    have ht:Tendsto (fun n:ℕ=>(r+(n:ℝ))^2) atTop atTop:=
      (tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).comp (tendsto_atTop_add_const_left atTop r (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have ht':Tendsto (fun n:ℕ=>(A-latticeWeight τ)*(r+(n:ℝ))^2) atTop atBot:=
      ht.const_mul_atTop_of_neg (sub_neg.mpr hA)
    have hlim:Tendsto (fun n:ℕ=>(C/c)*Real.exp ((A-latticeWeight τ)*(r+(n:ℝ))^2)) atTop (𝓝 0):=by
      simpa using (Real.tendsto_exp_atBot.comp ht').const_mul (C/c)
    exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hL)) (norm_nonneg _))
  intro z
  by_cases hz:latticeSigma τ z=0
  · obtain ⟨m,n,rfl⟩:=(latticeSigma_zero_iff hτ).mp hz
    exact hZero m n
  · have H:=hb z
    rw [hb0] at H
    change sigmaRatio τ F z=0 at H
    rw [sigmaRatio,if_neg hz] at H
    exact (div_eq_zero_iff.mp H).resolve_right hz

end
end R366
