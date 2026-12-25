import R248.ActualBMO
import R248.ActualRieszDivergence

/-! Exact local quadratic oscillation duality with supported, mean-zero
Lebesgue L² vector atoms. No abstract operator-norm bridge is assumed. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 3000000

theorem regionVolume_pos {d:ℕ} (S:Set (Space d)) (hp:0 < volume S) (hf:volume S<∞):
    0 < regionVolume S:=ENNReal.toReal_pos hp.ne' hf.ne

theorem finite_local_osc_one_le_two {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d))
    (hpos:0 < volume S) (hfin:volume S<∞) (g:ι → L2Space d):
    localOscillation .one S g ≤ localOscillation .two S g:=by
  let μ:Measure (Space d):=volume.restrict S
  letI:IsFiniteMeasure μ:=⟨by simp [μ,hfin]⟩
  let v:=regionVolume S
  have hv:0 < v:=regionVolume_pos S hpos hfin
  let h:Space d → ℝ:=fun x=>Real.sqrt (oscillationSq S g x)
  let E:=oscillationSq S g
  have hH:Integrable h μ:=oscillationRoot_integrable S hfin g
  have hE:Integrable E μ:=oscillationSq_integrable S hfin g
  have hs:∀ x,h x^2=E x:=fun x=>Real.sq_sqrt (oscillationSq_nonneg S g x)
  let a:=v⁻¹*∫ x,h x ∂μ
  have ha:0 ≤ a:=mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun _=>Real.sqrt_nonneg _)
  have hI:Integrable (fun x=>h x^2) μ:=hE.congr (Eventually.of_forall fun x=>(hs x).symm)
  have hn:0 ≤ ∫ x,(h x-a)^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
  have he:(fun x=>(h x-a)^2)=(fun x=>(h x^2-2*a*h x)+a^2):=by ext x;ring
  have hSub:Integrable (fun x=>h x^2-2*a*h x) μ:=hI.sub (hH.const_mul (2*a))
  rw [he,integral_add hSub (integrable_const (a^2)),integral_sub hI (hH.const_mul (2*a)),
    integral_const_mul,integral_const] at hn
  simp only [Measure.real,μ,Measure.restrict_apply_univ] at hn
  change 0 ≤ (∫ x,h x^2 ∂μ)-2*a*(∫ x,h x ∂μ)+v*a^2 at hn
  have haeq:a*v=∫ x,h x ∂μ:=by dsimp [a];field_simp
  have hsq:a^2 ≤ v⁻¹*(∫ x,E x ∂μ):=by
    -- This is the actual mean-square inequality on the probability-normalized set.
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ hv).mpr
    rw [show (∫ x,h x^2 ∂μ)=∫ x,E x ∂μ from integral_congr_ae (Eventually.of_forall hs)] at hn
    rw [←haeq] at hn
    nlinarith
  change a ≤ Real.sqrt (v⁻¹*∫ x,E x ∂μ)
  exact (Real.le_sqrt ha (mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun x=>oscillationSq_nonneg S g x))).mpr hsq

def centeredIndicatorMem {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hfin:volume S<∞) (g:L2Space d):
    MemLp (S.indicator (centeredCoord S g)) 2 volume :=
  (memLp_indicator_iff_restrict hS).mpr (centeredCoord_memLp_restrict S hfin g)

def centeredL2 {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hfin:volume S<∞) (g:L2Space d):L2Space d:=
  (centeredIndicatorMem S hS hfin g).toLp (S.indicator (centeredCoord S g))

theorem centeredL2_ae {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hfin:volume S<∞) (g:L2Space d):
    centeredL2 S hS hfin g=ᵐ[volume] S.indicator (centeredCoord S g):=
  (centeredIndicatorMem S hS hfin g).coeFn_toLp

theorem centeredL2_energy {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hfin:volume S<∞) (g:L2Space d):
    ‖centeredL2 S hS hfin g‖^2=∫ x in S,‖centeredCoord S g x‖^2:=by
  rw [l2_norm_sq_integral,←integral_indicator hS]
  apply integral_congr_ae
  filter_upwards [centeredL2_ae S hS hfin g] with x hx
  rw [hx]
  by_cases h:x∈S <;> simp [h]

theorem centeredL2_integral_zero {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S) (hpos:0 < volume S)
    (hfin:volume S<∞) (g:L2Space d):
    ∫ x in S,centeredL2 S hS hfin g x=0:=by
  rw [←centeredCoord_mean_zero S hS hpos hfin g]
  apply integral_congr_ae
  have h:=ae_restrict_of_ae (s:=S) (centeredL2_ae S hS hfin g)
  filter_upwards [h,ae_restrict_mem hS] with x hx hmem
  rw [hx,Set.indicator_of_mem hmem]

theorem centeredL2_inner_self_of_original {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S)
    (hpos:0 < volume S) (hfin:volume S<∞) (g:L2Space d):
    inner ℂ (centeredL2 S hS hfin g) g= (∫ x in S,‖centeredCoord S g x‖^2:ℝ):=by
  rw [L2.inner_def]
  let μ:Measure (Space d):=volume.restrict S
  let a:=localMean S g
  let u:=centeredCoord S g
  have hA:Integrable (fun x=>star (u x)) μ:=
    (centeredCoord_integrable_restrict S hfin g).norm.mono' (continuous_star.comp_aestronglyMeasurable (centeredCoord_integrable_restrict S hfin g).aestronglyMeasurable) (Eventually.of_forall fun x=>by simp [u])
  have hU:Integrable (fun x=>‖u x‖^2) μ:=(centeredCoord_memLp_restrict S hfin g).integrable_norm_pow (by norm_num:2≠0)
  have hQ:Integrable (fun x=>(‖u x‖^2:ℝ):Space d → ℂ) μ:=hU.ofReal
  have he:(∫ x,inner ℂ (centeredL2 S hS hfin g x) (g x))=
      ∫ x in S,((‖u x‖^2:ℝ):ℂ)+a*star (u x):=by
    rw [←integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [centeredL2_ae S hS hfin g] with x hx
    rw [RCLike.inner_apply,hx]
    by_cases hm:x∈S
    · simp only [Set.indicator_of_mem hm]
      change g x*star (u x)=((‖u x‖^2:ℝ):ℂ)+a*star (u x)
      rw [show g x=u x+a from by dsimp [u,centeredCoord,a];ring,add_mul]
      congr 1
      change u x*(starRingEnd ℂ) (u x)=_
      rw [Complex.mul_conj',←Complex.ofReal_pow]
    · simp [hm]
  rw [he,integral_add hQ (hA.const_mul _),integral_const_mul]
  have hzero:∫ x in S,star (u x)=0:=by
    change (∫ x in S,(starRingEnd ℂ) (u x))=0
    rw [integral_conj,show (∫ x in S,u x)=0 from centeredCoord_mean_zero S hS hpos hfin g,map_zero]
  rw [hzero,mul_zero,add_zero]
  norm_cast
  rw [integral_complex_ofReal]

def IsBMOAtom {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d)) (A:ι → L2Space d):Prop:=
  (∀ i,∀ᵐ x ∂volume,x∉S → A i x=0) ∧ 
  (∀ i,∫ x in S,A i x=0) ∧ 
  ∑ i,‖A i‖^2 ≤ (regionVolume S)⁻¹

theorem actual_oscillation_atom {d:ℕ} {ι:Type*} [Fintype ι] (S:Set (Space d))
    (hS:MeasurableSet S) (hpos:0 < volume S) (hfin:volume S<∞) (g:ι → L2Space d):
    ∃ A:ι → L2Space d,IsBMOAtom S A ∧ 
      ∑ i,inner ℂ (A i) (g i)=(localOscillation .two S g:ℂ):=by
  classical
  let v:=regionVolume S
  have hv:0 < v:=regionVolume_pos S hpos hfin
  let M:=localOscillation .two S g
  have hM:0 ≤ M:=localOscillation_nonneg .two S g
  by_cases hm:M=0
  · refine ⟨fun _=>0,⟨?_,?_,?_⟩,?_⟩
    · intro i
      filter_upwards [Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d))] with x hx _
      exact hx
    · intro i
      have h:=ae_restrict_of_ae (s:=S) (Lp.coeFn_zero ℂ (2:ℝ≥0∞) (volume:Measure (Space d)))
      rw [integral_congr_ae h];simp
    · simp [inv_nonneg.mpr hv.le,v]
    · simp [show localOscillation .two S g=0 from hm]
  · let b:ℝ:=(v*M)⁻¹
    have hb:0 < b:=inv_pos.mpr (mul_pos hv (lt_of_le_of_ne hM (Ne.symm hm)))
    let A:ι → L2Space d:=fun i=>(b:ℂ) • centeredL2 S hS hfin (g i)
    have hMs:M^2=v⁻¹*∫ x in S,oscillationSq S g x:=Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun _=>oscillationSq_nonneg S g _))
    have hsum:(∑ i,‖centeredL2 S hS hfin (g i)‖^2)=v*M^2:=by
      simp_rw [centeredL2_energy]
      rw [←integral_finset_sum _ (fun i _=>(centeredCoord_memLp_restrict S hfin (g i)).integrable_norm_pow (by norm_num:2≠0))]
      change (∫ x in S,oscillationSq S g x)=v*M^2
      rw [hMs,←mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]
    have hA:∀ i,A i=ᵐ[volume] fun x=>(b:ℂ)*S.indicator (centeredCoord S (g i)) x:=by
      intro i
      filter_upwards [Lp.coeFn_smul (b:ℂ) (centeredL2 S hS hfin (g i)),centeredL2_ae S hS hfin (g i)] with x h1 h2
      change ((b:ℂ) • centeredL2 S hS hfin (g i)) x=_
      rw [h1,Pi.smul_apply,h2,smul_eq_mul]
    refine ⟨A,⟨?_,?_,?_⟩,?_⟩
    · intro i
      filter_upwards [hA i] with x hx hxnot
      rw [hx,Set.indicator_of_not_mem hxnot,mul_zero]
    · intro i
      have H:=ae_restrict_of_ae (s:=S) (hA i)
      rw [integral_congr_ae H,integral_const_mul]
      have hi:(∫ x in S,S.indicator (centeredCoord S (g i)) x)=0:=by
        rw [←centeredCoord_mean_zero S hS hpos hfin (g i)]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hS] with x hx
        exact Set.indicator_of_mem hx _
      rw [hi,mul_zero]
    · simp only [A,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,mul_pow,←Finset.mul_sum,hsum]
      change b^2*(v*M^2) ≤ v⁻¹
      have he:b^2*(v*M^2)=v⁻¹:=by dsimp [b];field_simp [hv.ne',hm];ring
      exact he.le
    · simp only [A,inner_smul_left,Complex.conj_ofReal,centeredL2_inner_self_of_original S hS hpos hfin,←Finset.mul_sum]
      have he:(∑ i,(∫ x in S,‖centeredCoord S (g i) x‖^2:ℝ):ℂ)=((v*M^2:ℝ):ℂ):=by
        rw [←Complex.ofReal_sum]
        congr 1
        rw [←integral_finset_sum _ (fun i _=>(centeredCoord_memLp_restrict S hfin (g i)).integrable_norm_pow (by norm_num:2≠0))]
        change (∫ x in S,oscillationSq S g x)=_
        rw [hMs,←mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]
      rw [he,←Complex.ofReal_mul]
      congr 1
      change b*(v*M^2)=M
      dsimp [b]
      field_simp [hv.ne',hm]
      ring

end
end R248.Actual
