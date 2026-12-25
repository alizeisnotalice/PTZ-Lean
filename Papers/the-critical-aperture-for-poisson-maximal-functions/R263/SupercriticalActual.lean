import R263.AnnulusEnergyLower
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem supercritical_rectangle {p α:ℝ} (hp:1<p) (hα:0<α) (hgap:p-1<α^2):
    ∃ r₀ w ξ L:ℝ, 1<r₀-w ∧ 0<w ∧ w≤1/2 ∧ 0<ξ ∧ 0<L ∧
      ∀ r∈Icc (r₀-w) (r₀+w),∀ρ∈Icc (1-w) (1+w),∀u∈Icc (shellUStar r-w) (shellUStar r+w),
        u∈Ioo (-1:ℝ) 1 ∧ ξ≤phaseG p r α ρ u ∧ L≤shellPrefactor 0 r α ρ u := by
  obtain ⟨r₀,hr₀,hphase⟩:=exists_pos_centralPhase_above_threshold hp hgap
  let z₀:ℝ×ℝ×ℝ:=(r₀,1,0)
  let R:ℝ×ℝ×ℝ→ℝ:=Prod.fst
  let ρ:ℝ×ℝ×ℝ→ℝ:=fun z=>z.2.1
  let U:ℝ×ℝ×ℝ→ℝ:=fun z=>shellUStar z.1+z.2.2
  let S:ℝ×ℝ×ℝ→ℝ:=fun z=>shellS z.1 α
  let t:ℝ×ℝ×ℝ→ℝ:=fun z=>shellT z.1 α
  let b:ℝ×ℝ×ℝ→ℝ:=fun z=>shellB z.1 α
  let D:ℝ×ℝ×ℝ→ℝ:=fun z=>shellD (t z) (b z) (ρ z) (U z)
  let Q:ℝ×ℝ×ℝ→ℝ:=fun z=>1-(U z)^2
  let G:ℝ×ℝ×ℝ→ℝ:=fun z=>phaseG p (R z) α (ρ z) (U z)
  let P:ℝ×ℝ×ℝ→ℝ:=fun z=>shellPrefactor 0 (R z) α (ρ z) (U z)
  have hR0:0<R z₀:=by dsimp[R,z₀];linarith
  have hρ0:0<ρ z₀:=by norm_num [ρ,z₀]
  have hU0:U z₀∈Ioo (-1:ℝ) 1:=by simpa [U,z₀] using shellUStar_mem_Ioo hr₀
  have hQ0:0<Q z₀:=by unfold Q;nlinarith [mul_pos (show 0<1-U z₀ by linarith [hU0.2]) (show 0<1+U z₀ by linarith [hU0.1])]
  have hD0:0<D z₀:=by
    have hu2:(shellUStar r₀)^2<1:=by simpa [Q,U,z₀] using (sub_pos.mp hQ0)
    simpa [D,t,b,ρ,U,z₀] using (shellD_positive (ρ:=1) hr₀ hα hu2)
  have hR:ContinuousAt R z₀:=continuous_fst.continuousAt
  have hρ:ContinuousAt ρ z₀:=(continuous_fst.comp continuous_snd).continuousAt
  have hU:ContinuousAt U z₀:=by
    unfold U shellUStar
    exact (continuousAt_const.div hR hR0.ne').add ((continuous_snd.comp continuous_snd).continuousAt)
  have hS:ContinuousAt S z₀:=by
    unfold S shellS
    exact ((hR.pow _).add continuousAt_const).div_const _
  have ht:ContinuousAt t z₀:=by
    unfold t shellT
    exact (continuousAt_const.mul (hS.sub continuousAt_const)).div hR hR0.ne'
  have hb:ContinuousAt b z₀:=by unfold b shellB;exact hS.div hR hR0.ne'
  have hD:ContinuousAt D z₀:=by
    unfold D shellD
    exact (((ht.pow _).add (hb.pow _)).add (hρ.pow _)).sub
      (((continuousAt_const.mul hb).mul hρ).mul hU)
  have hQ:ContinuousAt Q z₀:=continuousAt_const.sub (hU.pow _)
  have hG:ContinuousAt G z₀:=by
    unfold G phaseG
    exact (((hR.log hR0.ne').div_const _).add (continuousAt_const.mul (hρ.log hρ0.ne'))).add
      (continuousAt_const.mul ((hQ.div hD hD0.ne').log (div_pos hQ0 hD0).ne'))
  have hP:ContinuousAt P z₀:=by
    unfold P shellPrefactor
    have hden:0<Real.pi*ρ z₀*Q z₀^(3/2:ℝ)*√(D z₀):=
      mul_pos (mul_pos (mul_pos Real.pi_pos hρ0) (Real.rpow_pos_of_pos hQ0 _)) (sqrt_pos.mpr hD0)
    exact (continuousAt_const.mul ht).div
      (((continuousAt_const.mul hρ).mul (hQ.rpow_const (Or.inl hQ0.ne'))).mul hD.sqrt)
      hden.ne'
  have hG0:0<G z₀:=by simpa [G,R,ρ,U,z₀,phaseG_at_center hr₀] using hphase
  have hP0:0<P z₀:=by
    have hu2:(shellUStar r₀)^2<1:=by simpa [Q,U,z₀] using (sub_pos.mp hQ0)
    simpa [P,R,ρ,U,z₀] using (shellPrefactor_pos 0 hr₀ hα (by norm_num:0<(1:ℝ)) hu2)
  let ξ:=G z₀/2
  let L:=P z₀/2
  have hξ:0<ξ:=by dsimp[ξ];positivity
  have hL:0<L:=by dsimp[L];positivity
  have e1:∀ᶠ z in 𝓝 z₀,1<R z := continuousAt_const.eventually_lt hR hr₀
  have e2:∀ᶠ z in 𝓝 z₀,U z∈Ioo (-1:ℝ) 1 := hU (Ioo_mem_nhds hU0.1 hU0.2)
  have e3:∀ᶠ z in 𝓝 z₀,ξ<G z := continuousAt_const.eventually_lt hG (by dsimp[ξ];linarith)
  have e4:∀ᶠ z in 𝓝 z₀,L<P z := continuousAt_const.eventually_lt hP (by dsimp[L];linarith)
  obtain ⟨a,ha,hLocal⟩:=Metric.eventually_nhds_iff.mp (e1.and (e2.and (e3.and e4)))
  let w:=min (a/2) (min ((r₀-1)/2) (1/4))
  have hw:0<w:=lt_min (by positivity) (lt_min (by linarith) (by norm_num))
  have hwa:w<a:=(min_le_left _ _).trans_lt (by linarith)
  have hwR:w≤(r₀-1)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hw4:w≤1/4:=(min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r₀,w,ξ,L,by linarith,hw,by linarith,hξ,hL,?_⟩
  intro r hr ρ' hρ' u hu
  let z:ℝ×ℝ×ℝ:=(r,ρ',u-shellUStar r)
  have hdist:dist z z₀<a := by
    rw [Prod.dist_eq,Prod.dist_eq]
    change max (dist r r₀) (max (dist ρ' 1) (dist (u-shellUStar r) 0))<a
    simp only [max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨(abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩).trans_lt hwa,
      (abs_le.mpr ⟨by linarith [hρ'.1],by linarith [hρ'.2]⟩).trans_lt hwa,
      (abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩).trans_lt hwa⟩
  obtain ⟨_,hU',hG',hP'⟩:=hLocal hdist
  have huEq:U z=u:=by dsimp[U,z];ring
  rw [huEq] at hU'
  change ξ<phaseG p r α ρ' (U z) at hG'
  change L<shellPrefactor 0 r α ρ' (U z) at hP'
  rw [huEq] at hG' hP'
  exact ⟨hU',hG'.le,hP'.le⟩

theorem supercritical_actual {p α:ℝ} (hp:1<p) (hα:0≤α) (hgap:p-1<α^2):
    ∃ c:ℝ,0<c ∧ ∃ d₀:ℕ,∀ d≥d₀,ENNReal.ofReal (exp (c*(d:ℝ)))≤poissonNorm d p α := by
  have hp0:0<p:=by linarith
  have hα0:0<α:=by nlinarith
  obtain ⟨r₀,w,ξ,L,hrlo,hw,hw2,hξ,hL,hRect⟩:=supercritical_rectangle hp hα0 hgap
  let lo:=r₀-w
  let hi:=r₀+w
  have hlo:0<lo:=by dsimp[lo];linarith
  have hlh:lo<hi:=by dsimp[lo,hi];linarith
  have hhi:0<hi:=hlo.trans hlh
  let B:=4*w^2*L*((hi-lo)/(4*w*hi))^(1/p)
  have hB:0<B:=by
    dsimp[B]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hlh) (by positivity)) _)
  have hLarge:∀ᶠ d:ℕ in atTop,1/B≤exp (ξ/2*(d:ℝ)) := by
    have ht:Tendsto (fun d:ℕ=>exp (ξ/2*(d:ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by positivity:0<ξ/2) tendsto_natCast_atTop_atTop)
    exact ht.eventually (eventually_ge_atTop _)
  obtain ⟨d₁,hd₁⟩:=eventually_atTop.mp hLarge
  refine ⟨ξ/2,by positivity,max d₁ 2,?_⟩
  intro d hd
  have hd2:2≤d:=(le_max_right _ _).trans hd
  have hbig:=hd₁ d ((le_max_left _ _).trans hd)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hd2
  rw [Nat.add_comm 2 n] at *
  let K:=4*w^2*L*exp (((n:ℝ)+2)*ξ)
  have hK:0<K:=by dsimp[K];positivity
  have hloc:∀x:Space (n+2),radius x∈Icc lo hi→
      ENNReal.ofReal (K*radius x^(-((n+2:ℕ):ℝ)/p))≤coneMax α (annulusInput (n+2) p w) x := by
    intro x hx
    let r:=radius x
    have hr:1<r:=hrlo.trans_le hx.1
    have hU:Icc (shellUStar r-w) (shellUStar r+w)⊆Ioo (-1:ℝ) 1 := by
      intro u hu
      exact (hRect r hx 1 ⟨by linarith,by linarith⟩ u hu).1
    have hamp:∀ρ∈Icc (1-w) (1+w),∀u∈Icc (shellUStar r-w) (shellUStar r+w),
      L*exp (((n:ℝ)+2)*ξ)≤shellAmplitude n p r α ρ u := by
      intro ρ hρ u hu
      obtain ⟨huA,hG,hP⟩:=hRect r hx ρ hρ u hu
      have hρ0:0<ρ:=by linarith [hρ.1]
      have hu2:u^2<1:=by nlinarith [mul_pos (show 0<1-u by linarith [huA.2]) (show 0<1+u by linarith [huA.1])]
      rw [shellAmplitude_identity n hp hr hα0 hρ0 hu2]
      have hP':L≤shellPrefactor n r α ρ u:=by
        apply hP.trans
        unfold shellPrefactor
        apply div_le_div_of_nonneg_right _ (by
          have hU:0<1-u^2:=by linarith
          have ht:=shellD_positive (ρ:=ρ) hr hα0 hu2
          positivity)
        apply mul_le_mul_of_nonneg_right _ (shellT_pos hr hα0).le
        norm_num
      exact mul_le_mul hP' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hG (by positivity))) (exp_nonneg _) (shellPrefactor_pos n hr hα0 hρ0 hu2).le
    have H:=annulus_cone_local_lower n hp0 hr hα0 (by linarith) hw le_rfl (by positivity : 0≤L*exp (((n:ℝ)+2)*ξ)) hU hamp x rfl
    simpa [K,mul_assoc,mul_comm,mul_left_comm] using H
  have hNorm:=radial_annulus_norm_lower (by omega:0<n+2) hp0 hw hw2 hlo hlh hK hloc
  apply le_trans _ hNorm
  apply ENNReal.ofReal_le_ofReal
  push_cast at hbig ⊢
  have h1:1≤B*exp (ξ/2*((n:ℝ)+2)) := by
    have H:=mul_le_mul_of_nonneg_left hbig hB.le
    simpa [ne_of_gt hB] using H
  calc
    exp (ξ/2*((n:ℝ)+2)) ≤ exp (ξ/2*((n:ℝ)+2))*(B*exp (ξ/2*((n:ℝ)+2))) :=
      le_mul_of_one_le_right (exp_nonneg _) h1
    _ = B*exp (((n:ℝ)+2)*ξ) := by
      rw [show exp (ξ/2*((n:ℝ)+2))*(B*exp (ξ/2*((n:ℝ)+2)))=B*(exp (ξ/2*((n:ℝ)+2))*exp (ξ/2*((n:ℝ)+2))) by ring,
        ← exp_add];congr 2;ring
    _ = _ := by unfold B K;ring
end
end R263
