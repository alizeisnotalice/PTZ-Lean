import R366.EntireNormalFamily
namespace R366
open Set Filter Metric Complex
open scoped Classical Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 750000

def weightedValue (A:ℝ)(F:ℂ→ℂ)(z:ℂ):ℝ:=‖F z‖*Real.exp (-A*‖z‖^2)
def weightedSup (A:ℝ)(F:ℂ→ℂ):ℝ:=sSup (range (weightedValue A F))
def finiteGrowth (A:ℝ)(F:ℂ→ℂ):Prop:=BddAbove (range (weightedValue A F))

lemma weightedValue_nonneg (A:ℝ)(F:ℂ→ℂ)(z:ℂ):0≤weightedValue A F z:=mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
lemma weightedValue_le_sup {A:ℝ}{F:ℂ→ℂ}(h:finiteGrowth A F)(z:ℂ):
    weightedValue A F z≤weightedSup A F:=le_csSup h ⟨z,rfl⟩
lemma weightedValue_to_growth {A B:ℝ}{F:ℂ→ℂ}{z:ℂ}(h:weightedValue A F z≤B):
    ‖F z‖≤B*Real.exp (A*‖z‖^2):=by
  have H:=mul_le_mul_of_nonneg_right h (Real.exp_pos (A*‖z‖^2)).le
  rw [weightedValue,mul_assoc,←Real.exp_add,show -A*‖z‖^2+A*‖z‖^2=0 by ring,Real.exp_zero,mul_one] at H
  exact H

def shiftedNormalized (A:ℝ)(F:ℂ→ℂ)(ell:ℂ)(M:ℝ)(z:ℂ):ℂ:=
    Complex.exp (-(A:ℂ)*(2*z*conj ell+(‖ell‖^2:ℝ))) * F (z+ell) / (M:ℂ)

lemma shiftedNormalized_entire {A:ℝ}{F:ℂ→ℂ}(hF:Differentiable ℂ F)(ell:ℂ)(M:ℝ):
    Differentiable ℂ (shiftedNormalized A F ell M):=by
  unfold shiftedNormalized
  exact ((by fun_prop : Differentiable ℂ (fun z:ℂ=>cexp (-(A:ℂ)*(2*z*conj ell+(‖ell‖^2:ℝ))))).mul (hF.comp (by fun_prop))).div_const _

lemma weightedValue_shift (A:ℝ)(F:ℂ→ℂ)(ell:ℂ){M:ℝ}(hM:0<M)(z:ℂ):
    weightedValue A (shiftedNormalized A F ell M) z=weightedValue A F (z+ell)/M:=by
  unfold weightedValue shiftedNormalized
  rw [norm_div,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_of_nonneg hM.le]
  have he: (-(A:ℂ)*(2*z*conj ell+(‖ell‖^2:ℝ))).re+(-A*‖z‖^2)= -A*‖z+ell‖^2:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,ofReal_neg,ofReal_mul,ofReal_add,ofReal_pow,ofReal_re,ofReal_im,mul_re,mul_im,neg_re,neg_im,add_re,add_im,conj_re,conj_im]
    norm_num
    ring
  calc
    _=‖F (z+ell)‖*(Real.exp ((-(A:ℂ)*(2*z*conj ell+(‖ell‖^2:ℝ))).re)*Real.exp (-A*‖z‖^2))/M:=by ring
    _=_:=by rw [←Real.exp_add,he]

/-- The actual full weighted supremum sampling inequality on any planar
lattice whose density exceeds its Gaussian growth parameter. -/
theorem weighted_lattice_sampling {τ:ℂ}(hτ:0<τ.im){A:ℝ}(hA:0≤A)(hAB:A<latticeWeight τ):
    ∃ K>0,∀F:ℂ→ℂ,Differentiable ℂ F→finiteGrowth A F→
      ∀ T≥0,(∀m n:ℤ,weightedValue A F ((m:ℂ)+(n:ℂ)*τ)≤T)→
      ∀z,weightedValue A F z≤K*T:=by
  by_contra! h
  have H:∀j:ℕ,∃(F:ℂ→ℂ)(T:ℝ)(z:ℂ),Differentiable ℂ F ∧ finiteGrowth A F ∧ 0≤T ∧
      (∀m n:ℤ,weightedValue A F ((m:ℂ)+(n:ℂ)*τ)≤T) ∧ ((j:ℝ)+1)*T<weightedValue A F z:=by
    intro j
    obtain ⟨F,hF,hB,T,hT,hSam,z,hz⟩:=h ((j:ℝ)+1) (by positivity)
    exact ⟨F,T,z,hF,hB,hT,hSam,hz⟩
  choose F T z hF hB hT hSam hz using H
  let M (j:ℕ):ℝ:=weightedSup A (F j)
  have hM:∀j,0<M j:=fun j=>lt_of_le_of_lt (mul_nonneg (by positivity) (hT j)) ((hz j).trans_le (weightedValue_le_sup (hB j) (z j)))
  have hTM:∀j,T j/M j<1/((j:ℝ)+1):=by
    intro j
    apply (div_lt_div_iff₀ (hM j) (by positivity)).mpr
    have H:((j:ℝ)+1)*T j<M j:=(hz j).trans_le (weightedValue_le_sup (hB j) (z j))
    linarith
  have hNear:∀j,∃u:ℂ,M j/2<weightedValue A (F j) u:=by
    intro j
    have H:M j/2<M j:=by linarith [hM j]
    obtain ⟨v,⟨u,rfl⟩,hu⟩:=(lt_csSup_iff (hB j) (Set.range_nonempty _)).mp H
    exact ⟨u,hu⟩
  choose u hu using hNear
  choose p hp m n he using (fun j=>latticeCell_reduce hτ (u j))
  let ell(j:ℕ):ℂ:=(m j:ℂ)+(n j:ℂ)*τ
  let G(j:ℕ):ℂ→ℂ:=shiftedNormalized A (F j) (ell j) (M j)
  have hG:∀j,Differentiable ℂ (G j):=fun j=>shiftedNormalized_entire (hF j) _ _
  have hGbound:∀j w,‖G j w‖≤Real.exp (A*‖w‖^2):=by
    intro j w
    -- directly normalize by the true supremum
    have H:weightedValue A (G j) w≤1:=by
      simp only [G,weightedValue_shift A (F j) (ell j) (hM j)]
      exact (div_le_one (hM j)).mpr (weightedValue_le_sup (hB j) _)
    simpa using weightedValue_to_growth H
  have hGsample:∀ (j:ℕ)(a b:ℤ),weightedValue A (G j) ((a:ℂ)+(b:ℂ)*τ)<1/((j:ℝ)+1):=by
    intro j a b
    simp only [G,weightedValue_shift A (F j) (ell j) (hM j)]
    have he':(a:ℂ)+(b:ℂ)*τ+ell j=((a+m j:ℤ):ℂ)+((b+n j:ℤ):ℂ)*τ:=by dsimp[ell];push_cast;ring
    rw [he']
    exact (div_le_div_of_nonneg_right (hSam j (a+m j) (b+n j)) (hM j).le).trans_lt (hTM j)
  have hLarge:∀j,1/2<weightedValue A (G j) (p j):=by
    intro j
    simp only [G,weightedValue_shift A (F j) (ell j) (hM j)]
    have he':p j+ell j=u j:=by dsimp[ell];rw [he j];ring
    rw [he']
    exact (lt_div_iff₀ (hM j)).mpr (by linarith [hu j])
  obtain ⟨Q,U,hU,hLoc,hQ,hQBound⟩:=entire_normal_family hA G hG hGbound
  have hQzero:∀a b:ℤ,Q ((a:ℂ)+(b:ℂ)*τ)=0:=by
    intro a b
    let w:ℂ:=(a:ℂ)+(b:ℂ)*τ
    have hPt:Tendsto (fun j=>G j w) U (𝓝 (Q w)):=hLoc.tendsto_at (Set.mem_univ w)
    have hW:Tendsto (fun j=>weightedValue A (G j) w) U (𝓝 (weightedValue A Q w)):=
      hPt.norm.mul_const _
    have h0:Tendsto (fun j:ℕ=>1/((j:ℝ)+1)) U (𝓝 0):=
      (tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hU
    have hzero:Tendsto (fun j=>weightedValue A (G j) w) U (𝓝 0):=
      squeeze_zero (fun j=>weightedValue_nonneg _ _ _) (fun j=>(hGsample j a b).le) h0
    have hEq:=tendsto_nhds_unique hW hzero
    exact norm_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_right (Real.exp_ne_zero _))
  have hQZ:=lattice_growth_uniqueness hτ hQ (C:=1) (by norm_num) hAB (by simpa using hQBound) hQzero
  have hUniform:TendstoUniformlyOn G Q U (latticeCell τ):=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).mp hLoc _ (subset_univ _) (latticeCell_compact τ)
  have hSmall:∀ᶠ j in U,∀x∈latticeCell τ,‖G j x‖<1/2:=by
    have H:=Metric.tendstoUniformlyOn_iff.mp hUniform (1/2) (by norm_num)
    filter_upwards [H] with j hj x hx
    simpa [dist_eq_norm,hQZ x] using hj x hx
  have hc:∀ᶠ j in (U:Filter ℕ),False:=by
    filter_upwards [hSmall] with j hj
    have h1:=hj (p j) (hp j)
    have h2:weightedValue A (G j) (p j)≤‖G j (p j)‖:=by
      unfold weightedValue
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (sq_nonneg _)))
    linarith [hLarge j]
  exact (Eventually.exists hc).elim (fun _ h=>h)

end
end R366
