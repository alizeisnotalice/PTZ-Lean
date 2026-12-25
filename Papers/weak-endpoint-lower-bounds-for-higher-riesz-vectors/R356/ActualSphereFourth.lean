import R356.ActualScalarUpper
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def sphereFourth {d:ℕ} (i:Fin d):ℝ:=∫ u:UnitSphere d,(u.1 i)^4 ∂sphereProb d
def sphereMixedFourth {d:ℕ} (i j:Fin d):ℝ:=∫ u:UnitSphere d,(u.1 i)^2*(u.1 j)^2 ∂sphereProb d

lemma sphereFourth_eq {d:ℕ} (i j:Fin d):sphereFourth i=sphereFourth j:=by
  have H:=(sphereProb_invariant (swapCoordinate i j)).integral_comp
    (sphereIsometry (swapCoordinate i j)).measurableEmbedding (fun u:UnitSphere d=>(u.1 i)^4)
  change (∫ u:UnitSphere d,((swapCoordinate i j) u.1 i)^4 ∂sphereProb d)=sphereFourth i at H
  have he (x:Space d):swapCoordinate i j x i=x j:=by rw [swapCoordinate_apply,Equiv.swap_apply_left]
  simp_rw [he] at H
  exact H.symm

lemma sphere_odd_moment_zero {d:ℕ} {i j:Fin d} (hij:i≠j) (a b:ℕ) (ha:Odd a):
    (∫ u:UnitSphere d,(u.1 i)^a*(u.1 j)^b ∂sphereProb d)=0:=by
  have H:=(sphereProb_invariant (reflectCoordinate i)).integral_comp
    (sphereIsometry (reflectCoordinate i)).measurableEmbedding
    (fun u:UnitSphere d=>(u.1 i)^a*(u.1 j)^b)
  change (∫ u:UnitSphere d,((reflectCoordinate i) u.1 i)^a*((reflectCoordinate i) u.1 j)^b ∂sphereProb d)=_ at H
  have hi (x:Space d):reflectCoordinate i x i= -x i:=by simp [reflectCoordinate_apply]
  have hj (x:Space d):reflectCoordinate i x j=x j:=by simp [reflectCoordinate_apply,Ne.symm hij]
  simp only [hi,hj,ha.neg_pow,neg_mul,integral_neg] at H
  linarith

lemma sphereFourth_rotation {d:ℕ} (hd:0<d) {i j:Fin d} (hij:i≠j):
    sphereFourth i=3*sphereMixedFourth i j:=by
  let v:Space d:= (Real.sqrt 2)⁻¹ • (sphereAxis i+sphereAxis j)
  have hvnorm:‖v‖=1:=by
    have hOrth:⟪sphereAxis i,sphereAxis j⟫_ℝ=0:=by rw [sphereAxis_inner,sphereAxis_apply,if_neg (Ne.symm hij)]
    have hN:‖sphereAxis i+sphereAxis j‖=Real.sqrt 2:=by
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [norm_add_sq_real,sphereAxis_norm,sphereAxis_norm,hOrth,Real.sq_sqrt (by norm_num:0≤(2:ℝ))]
      ring
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))),hN,inv_mul_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  let u:UnitSphere d:=⟨v,mem_sphere_zero_iff_norm.mpr hvnorm⟩
  obtain ⟨U,hU⟩:=sphere_axis_to_point i u
  have H:=(sphereProb_invariant U.symm).integral_comp
    (sphereIsometry U.symm).measurableEmbedding (fun z:UnitSphere d=>(z.1 i)^4)
  change (∫ z:UnitSphere d,((U.symm z.1) i)^4 ∂sphereProb d)=sphereFourth i at H
  have hCoord (x:Space d):(U.symm x) i=(Real.sqrt 2)⁻¹*(x i+x j):=by
    rw [←sphereAxis_inner (U.symm x) i,←U.inner_map_map,U.apply_symm_apply,show U (sphereAxis i)=v from hU]
    unfold v
    rw [real_inner_smul_right,inner_add_right,sphereAxis_inner,sphereAxis_inner]
  simp_rw [hCoord,mul_pow] at H
  rw [integral_const_mul,inv_pow,show (Real.sqrt 2)^4=(4:ℝ) by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (by norm_num:0≤(2:ℝ))];norm_num] at H
  let f:=fun z:UnitSphere d=>z.1 i
  let g:=fun z:UnitSphere d=>z.1 j
  have hfc:Continuous f:=sphere_coord_cont i
  have hgc:Continuous g:=sphere_coord_cont j
  let A:=fun z=>f z^4
  let B:=fun z=>4*(f z^3*g z)
  let C:=fun z=>6*(f z^2*g z^2)
  let D:=fun z=>4*(g z^3*f z)
  let E:=fun z=>g z^4
  have hA:Integrable A (sphereProb d):=probability_sphere_integrable hd (hfc.pow 4)
  have hB:Integrable B (sphereProb d):=probability_sphere_integrable hd (continuous_const.mul ((hfc.pow 3).mul hgc))
  have hC:Integrable C (sphereProb d):=probability_sphere_integrable hd (continuous_const.mul ((hfc.pow 2).mul (hgc.pow 2)))
  have hD:Integrable D (sphereProb d):=probability_sphere_integrable hd (continuous_const.mul ((hgc.pow 3).mul hfc))
  have hE:Integrable E (sphereProb d):=probability_sphere_integrable hd (hgc.pow 4)
  have he:(fun z:UnitSphere d=>(z.1 i+z.1 j)^4)=fun z=>(A+B+C+D) z+E z:=by
    funext z;dsimp [A,B,C,D,E,f,g];ring
  rw [he,integral_add (((hA.add hB).add hC).add hD) hE] at H
  change (4:ℝ)⁻¹*((∫ z,(A+B+C) z+D z ∂sphereProb d)+∫ z,E z ∂sphereProb d)=sphereFourth i at H
  rw [integral_add ((hA.add hB).add hC) hD] at H
  change (4:ℝ)⁻¹*(((∫ z,(A+B) z+C z ∂sphereProb d)+∫ z,D z ∂sphereProb d)+∫ z,E z ∂sphereProb d)=sphereFourth i at H
  rw [integral_add (hA.add hB) hC] at H
  change (4:ℝ)⁻¹*((((∫ z,A z+B z ∂sphereProb d)+∫ z,C z ∂sphereProb d)+∫ z,D z ∂sphereProb d)+∫ z,E z ∂sphereProb d)=sphereFourth i at H
  rw [integral_add hA hB] at H
  unfold A B C D E f g at H
  have hO1:(∫ u:UnitSphere d,u.1 i^3*u.1 j ∂sphereProb d)=0:=by simpa only [pow_one] using sphere_odd_moment_zero hij 3 1 (by decide)
  have hO2:(∫ u:UnitSphere d,u.1 j^3*u.1 i ∂sphereProb d)=0:=by simpa only [pow_one] using sphere_odd_moment_zero (Ne.symm hij) 3 1 (by decide)
  rw [integral_const_mul,integral_const_mul,integral_const_mul,hO1,hO2] at H
  change (4:ℝ)⁻¹*(((sphereFourth i+4*0)+6*sphereMixedFourth i j+4*0)+sphereFourth j)=sphereFourth i at H
  rw [←sphereFourth_eq i j] at H
  linarith

theorem sphereFourth_exact {d:ℕ} (hd:0<d) (i:Fin d):
    sphereFourth i=3/((d:ℝ)*((d:ℝ)+2)):=by
  have hI (j:Fin d):Integrable (fun u:UnitSphere d=>(u.1 i)^2*(u.1 j)^2) (sphereProb d):=
    probability_sphere_integrable hd (((sphere_coord_cont i).pow 2).mul ((sphere_coord_cont j).pow 2))
  have hS:∑ j:Fin d,sphereMixedFourth i j=(d:ℝ)⁻¹:=by
    unfold sphereMixedFourth
    rw [←integral_finset_sum _ (fun j _=>hI j)]
    have he (u:UnitSphere d):∑ j:Fin d,(u.1 i)^2*(u.1 j)^2=(u.1 i)^2:=by
      rw [←mul_sum,sphere_coord_sq_sum,mul_one]
    simp_rw [he,pow_two]
    simpa using sphere_coord_pair_moment hd i i
  have hM (j:Fin d):sphereMixedFourth i j=if j=i then sphereFourth i else sphereFourth i/3:=by
    by_cases h:j=i
    · subst j;rw [if_pos rfl];unfold sphereMixedFourth sphereFourth;congr 1;funext u;ring
    · rw [if_neg h];linarith [sphereFourth_rotation hd (Ne.symm h)]
  simp_rw [hM] at hS
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hS
  have hRest:∑ j∈Finset.univ.erase i,(if j=i then sphereFourth i else sphereFourth i/3) =
      ((d-1:ℕ):ℝ)*(sphereFourth i/3):=by
    rw [Finset.sum_congr rfl (fun j hj=>if_neg (Finset.ne_of_mem_erase hj)),sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  rw [hRest,if_pos rfl,Nat.cast_sub (by omega:d≥1),Nat.cast_one] at hS
  have hdR:0<(d:ℝ):=by positivity
  have hEq:(d:ℝ)*((d:ℝ)+2)*sphereFourth i=3:=by
    have H:=congrArg (fun x:ℝ=>3*(d:ℝ)*x) hS
    field_simp [hdR.ne'] at H
    nlinarith
  apply (eq_div_iff (by positivity: (d:ℝ)*((d:ℝ)+2)≠0)).mpr
  nlinarith

theorem sphereFourth_sum {d:ℕ} (hd:0<d):
    (∫ u:UnitSphere d,∑ i:Fin d,(u.1 i)^4 ∂sphereProb d)=3/((d:ℝ)+2):=by
  rw [integral_finset_sum _ (fun i _=>probability_sphere_integrable hd ((sphere_coord_cont i).pow 4))]
  change ∑ i:Fin d,sphereFourth i=_
  simp_rw [sphereFourth_exact hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp [show (d:ℝ)≠0 by positivity]
  ring

end
end R356.Actual
