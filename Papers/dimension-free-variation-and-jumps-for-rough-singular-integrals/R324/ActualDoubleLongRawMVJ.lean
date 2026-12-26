import R324.ActualBoundarySumLp
import R324.ActualHeatJumpUnnormalizedLp
import R324.ActualHeatVariationLp
import R324.ActualWeightedFiniteVariationL2
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3600000
variable {N:ℕ}
lemma finiteMaxSq_rpow_eq (a:Time N→ℂ){p:ℝ}(hp:0<p):
    (finiteMaxSq a)^(p/2)=finiteMaxPower a p:=by
  unfold finiteMaxSq finiteMaxPower
  have hne:(Finset.univ:Finset (Time N)).Nonempty:=Finset.univ_nonempty
  have hP:∀i,(ENNReal.ofReal (‖a i‖^2))^(p/2)=ENNReal.ofReal (‖a i‖^p):=by
    intro i
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),←Real.rpow_natCast,
      ←Real.rpow_mul (norm_nonneg _),show (2:ℕ)*(p/2)=p by push_cast;ring]
  apply le_antisymm
  · obtain ⟨i,hi,he⟩:=Finset.exists_mem_eq_sup' hne (fun i=>ENNReal.ofReal (‖a i‖^2))
    rw [←Finset.sup'_eq_sup hne,he,hP]
    exact Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^p)) hi
  · apply Finset.sup_le
    intro i hi
    rw [←hP]
    exact ENNReal.rpow_le_rpow (Finset.le_sup (f:=fun i=>ENNReal.ofReal (‖a i‖^2)) hi) (by positivity)

def doubleLongRawMaxC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  2^p*(ENNReal.ofReal ((2:ℝ)^p)*2*heatMaxLpC p*(doubleTotalNormC K p)^p+(doubleBoundaryNormC K p)^p)
def doubleLongRawVarC (K:Circle→ℂ)(p q:ℝ):ℝ≥0∞:=
  4^(p/2)*2^(p/2)*(2*((2:ℝ≥0∞)^p*(2:ℝ≥0∞)^(p/q))*heatVarLpC p q*(doubleTotalNormC K p)^p+
    4^(p/2)*(doubleBoundaryNormC K p)^p)
def doubleLongRawJumpC (K:Circle→ℂ)(p:ℝ):ℝ≥0∞:=
  4^(p/2)*2^(p/2)*(heatJumpUnnormalizedC p*(doubleTotalNormC K p)^p+
    4^(p/2)*(doubleBoundaryNormC K p)^p)

theorem actual_doubleLong_raw_MVJ {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)(h:ℤ){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(finiteMaxSq (fun i=>doubleLocalizedTail K S h (l i) f x))^(p/2))≤
      doubleLongRawMaxC K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)) ∧
    (∫⁻x,(finiteVariationPower (fun i=>doubleLocalizedTail K S h (l i) f x) q)^(p/q))≤
      doubleLongRawVarC K p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)) ∧
    (∫⁻x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞))^(p/2))≤
      doubleLongRawJumpC K p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  let t:=fun i:Time N=>heatScale (l i-h)
  have ht:Monotone t:=fun i j hij=>heatScale_mono (sub_le_sub_right (hl.monotone hij) _)
  let g:=doubleLocalizedTotal K S h f
  let a:=fun x i=>heatConvolution (t i) g x
  let b:=fun x i=>doubleLocalizedBoundary K S h (l i) f x
  let G:=fun x=>∑i:Time N,ENNReal.ofReal (‖b x i‖^2)
  let J:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  let T:ℝ≥0∞:=(doubleTotalNormC K p)^p
  let B:ℝ≥0∞:=(doubleBoundaryNormC K p)^p
  have hg:=doubleLocalizedTotal_boundedData hmK hK S h hf
  have hmg:=hg.1
  have hmA:∀i,Measurable (fun x=>a x i):=fun i=>(hg.heat _).1
  have hmB:∀i,Measurable (fun x=>b x i):=fun i=>(doubleLocalizedBoundary_boundedData hmK hK S h (l i) hf).1
  have hmG:Measurable G:=Finset.measurable_sum _ (fun i _=>((hmB i).norm.pow_const (2:ℕ)).ennreal_ofReal)
  have he:∀x i,a x i+b x i=doubleLocalizedTail K S h (l i) f x:=by
    intro x i;unfold a b g t doubleLocalizedBoundary;ring
  have hTot:(∫⁻x,ENNReal.ofReal (‖g x‖^p))≤T*J:=actual_doubleTotal_uniform_Lp hmK hK S h hf hp
  have hBnd:(∫⁻x,(G x)^(p/2))≤B*J:=by
    have hh:=actual_doubleLocalizedBoundary_Lp hmK hK S l hl h hf hp
    unfold vectorLpNorm vectorSq at hh
    have hP:=ENNReal.rpow_le_rpow hh (by linarith:0≤p)
    rw [←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one] at hP
    exact hP
  have hp2:0<p/2:=by linarith
  have hM: (∫⁻x,(finiteMaxSq (a x))^(p/2))≤ENNReal.ofReal ((2:ℝ)^p)*2*heatMaxLpC p*T*J:=by
    simp_rw [finiteMaxSq_rpow_eq _ (by linarith:0<p)]
    exact (actual_complex_heat_monotone_max_Lp t ht hmg hg.2.1 hg.2.2.choose_spec.2 hp).trans
      ((mul_le_mul_left' hTot _).trans_eq (by ring))
  refine ⟨?_,?_,?_⟩
  · have hPt:∀x,(finiteMaxSq (fun i=>doubleLocalizedTail K S h (l i) f x))^(p/2)≤
        2^p*((finiteMaxSq (a x))^(p/2)+(G x)^(p/2)):=by
      intro x
      simp_rw [←he]
      have hh:finiteMaxSq (fun i=>a x i+b x i)≤2*(finiteMaxSq (a x)+G x):=
        (finiteMaxSq_add (a x) (b x)).trans (mul_le_mul_left' (add_le_add_left (finiteMaxSq_le_square_sum (b x)) _) _)
      have hP:=ENNReal.rpow_le_rpow hh hp2.le
      rw [ENNReal.mul_rpow_of_nonneg (2:ℝ≥0∞) _ hp2.le] at hP
      refine hP.trans ?_
      exact (mul_le_mul_left' (ennreal_rpow_add_coarse _ _ hp2.le) _).trans_eq (by rw [←mul_assoc,←ENNReal.rpow_add_of_nonneg _ _ hp2.le hp2.le,show p/2+p/2=p by ring])
    have hmMax:Measurable (fun x=>(finiteMaxSq (a x))^(p/2)):=(finiteMaxSq_measurable _ hmA).pow_const _
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (hmMax.add (hmG.pow_const _)),lintegral_add_left hmMax]
    exact (mul_le_mul_left' (add_le_add hM hBnd) _).trans_eq (by unfold doubleLongRawMaxC T J B;ring)
  · let V:=fun x=>(finiteVariationPower (a x) q)^(p/q)
    have hmV:Measurable V:=(finiteVariationPower_measurable _ hmA q).pow_const _
    have hV:(∫⁻x,V x)≤2*((2:ℝ≥0∞)^p*(2:ℝ≥0∞)^(p/q))*heatVarLpC p q*T*J:=
      (actual_complex_heat_monotone_variation_Lp t ht hmg hg.2.1 hg.2.2.choose_spec.2 hp hq).trans
        ((mul_le_mul_left' hTot _).trans_eq (by ring))
    have hPt:∀x,(finiteVariationPower (fun i=>doubleLocalizedTail K S h (l i) f x) q)^(p/q)≤
      4^(p/2)*2^(p/2)*(V x+4^(p/2)*(G x)^(p/2)):=by
      intro x
      have h1:=finiteVariationSquared_triangle_gate (fun i=>doubleLocalizedTail K S h (l i) f x) (a x) (b x) hq.le
        (fun i j=>by simp_rw [←he];rw [show a x j+b x j-(a x i+b x i)=(a x j-a x i)+(b x j-b x i) by ring];exact norm_add_le _ _)
      have h2:=h1.trans (mul_le_mul_left' (add_le_add_left (finiteVariationSquared_le_square_sum (b x) hq.le) _) _)
      have h3:=ENNReal.rpow_le_rpow h2 hp2.le
      rw [←ENNReal.rpow_mul,show 2/q*(p/2)=p/q by field_simp [ne_of_gt (by linarith:0<q)] <;> ring,
        ENNReal.mul_rpow_of_nonneg _ _ hp2.le] at h3
      refine h3.trans ?_
      have h4:=ennreal_rpow_add_coarse ((finiteVariationPower (a x) q)^(2/q)) (4*G x) hp2.le
      rw [←ENNReal.rpow_mul,show 2/q*(p/2)=p/q by field_simp [ne_of_gt (by linarith:0<q)] <;> ring,
        ENNReal.mul_rpow_of_nonneg _ _ hp2.le] at h4
      exact (mul_le_mul_left' h4 _).trans_eq (by unfold V;ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (hmV.add (measurable_const.mul (hmG.pow_const _))),lintegral_add_left hmV,
      lintegral_const_mul _ (hmG.pow_const _)]
    exact (mul_le_mul_left' (add_le_add hV (mul_le_mul_left' hBnd _)) _).trans_eq (by unfold doubleLongRawVarC T J B;ring)
  · let U:=fun x=>(ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (a x) (lam/2):ℝ≥0∞))^(p/2)
    have hmU:Measurable U:=(measurable_const.mul (jumpCount_ennreal_measurable _ hmA _)).pow_const _
    have hU:(∫⁻x,U x)≤heatJumpUnnormalizedC p*T*J:=
      (actual_complex_heat_jump_unnormalized_Lp t ht hg hp (by positivity:0<lam/2)).trans ((mul_le_mul_left' hTot _).trans_eq (by ring))
    have hPt:∀x,(ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞))^(p/2)≤
      4^(p/2)*2^(p/2)*(U x+4^(p/2)*(G x)^(p/2)):=by
      intro x
      have hJ1:=finiteJumpCount_add (a x) (b x) (lam/2) (lam/2)
      rw [show lam/2+lam/2=lam by ring] at hJ1
      simp_rw [he] at hJ1
      have hL:ENNReal.ofReal (lam^2)=4*ENNReal.ofReal ((lam/2)^2):=by
        rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num)];congr 1;ring
      have hJ2:=mul_le_mul_left' (show (finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞)≤
         (finiteJumpCount (a x) (lam/2):ℝ≥0∞)+(finiteJumpCount (b x) (lam/2):ℝ≥0∞) by exact_mod_cast hJ1) (ENNReal.ofReal (lam^2))
      have hJ3:ENNReal.ofReal (lam^2)*(finiteJumpCount (fun i=>doubleLocalizedTail K S h (l i) f x) lam:ℝ≥0∞)≤
          4*(ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (a x) (lam/2):ℝ≥0∞)+
             ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (b x) (lam/2):ℝ≥0∞)):=hJ2.trans_eq (by rw [hL];ring)
      have hP:=ENNReal.rpow_le_rpow hJ3 hp2.le
      rw [ENNReal.mul_rpow_of_nonneg (4:ℝ≥0∞) _ hp2.le] at hP
      refine hP.trans ?_
      have hErr:=finiteJumpCount_square_error (b x) (lam:=lam/2) (by positivity)
      rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_ofNat,
          ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)] at hErr
      have hCut:=ennreal_rpow_add_coarse (ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (a x) (lam/2):ℝ≥0∞))
         (ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (b x) (lam/2):ℝ≥0∞)) hp2.le
      have hE:=ENNReal.rpow_le_rpow hErr hp2.le
      rw [ENNReal.mul_rpow_of_nonneg (4:ℝ≥0∞) _ hp2.le] at hE
      refine (mul_le_mul_left' hCut (4^(p/2):ℝ≥0∞)).trans ?_
      change (4:ℝ≥0∞)^(p/2)*(2^(p/2)*(U x+
        (ENNReal.ofReal ((lam/2)^2)*(finiteJumpCount (b x) (lam/2):ℝ≥0∞))^(p/2)))≤_
      exact (mul_le_mul_left' (mul_le_mul_left' (add_le_add_left hE (U x)) (2^(p/2):ℝ≥0∞))
        (4^(p/2):ℝ≥0∞)).trans_eq (by unfold G;ring)
    refine (lintegral_mono hPt).trans ?_
    rw [lintegral_const_mul _ (hmU.add (measurable_const.mul (hmG.pow_const _))),lintegral_add_left hmU,
      lintegral_const_mul _ (hmG.pow_const _)]
    exact (mul_le_mul_left' (add_le_add hU (mul_le_mul_left' hBnd _)) _).trans_eq (by unfold doubleLongRawJumpC T B J;ring)
end
end R324
