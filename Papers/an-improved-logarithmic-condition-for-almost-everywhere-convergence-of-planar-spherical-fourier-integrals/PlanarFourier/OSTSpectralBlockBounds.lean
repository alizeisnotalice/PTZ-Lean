import PlanarFourier.OSTDyadicAtoms
import R256.ActualCriticalStrong2
import R256.ActualAtomStrong2
import R256.ActualEndpointGrowth
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.Calculus
import PlanarFourier.OSTRealSchwartzPairing
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/- Canonical consolidated source component: PlanarFourier.OSTDyadicVariation -/




namespace PlanarFourier.OST
open MeasureTheory Set Filter R256 R256.Actual
open scoped Classical ENNReal
open Filter
open Function
noncomputable section
set_option maxHeartbeats 5000000

def atomVariationConstant (r:ℝ):ℝ:=endpointGrowthC*growthA (min r 3)
lemma atomVariationConstant_pos {r:ℝ}(hr:2<r):0<atomVariationConstant r:=
  mul_pos endpointGrowthC_pos (growthA_pos (lt_min hr (by norm_num)))
lemma finite_variation_le_lux {H:Type*}[NormedAddCommGroup H](r:ℝ)(hr:2<r)(m:ℕ→H)(N:ℕ):
    variationRUpTo r m N≤ENNReal.ofReal (atomVariationConstant r*finiteLuxReal m N):=by
  let s:=min r (3:ℝ)
  have hs:2<s:=lt_min hr (by norm_num)
  have hc:0<atomVariationConstant r:=atomVariationConstant_pos hr
  have H:variationRUpTo r m N≤ENNReal.ofReal (atomVariationConstant r)*discreteIntervalLux orliczPsi m 0 N:=by
    unfold variationRUpTo
    refine iSup_le (fun n=>iSup_le (fun π=>?_))
    by_cases hπ:StrictMono π∧∀i,π i≤N
    · rw [if_pos hπ]
      have h₁:=rPartition_antitone m π (by linarith:0<s) (min_le_left _ _)
      have h₂:=partition_endpoint_controls_growth s hs (min_le_right _ _) m π
      rw [psiAlpha_one_eq] at h₂
      have h₃:luxPartition orliczPsi m π≤discreteIntervalLux orliczPsi m 0 N:=by
        unfold discreteIntervalLux
        apply le_iSup_of_le n
        apply le_iSup_of_le π
        rw [if_pos ⟨hπ.1,fun i=>⟨Nat.zero_le _,hπ.2 i⟩⟩]
      exact h₁.trans (h₂.trans (mul_le_mul_left' h₃ _))
    · simp [hπ]
  refine H.trans_eq ?_
  rw [ENNReal.ofReal_mul hc.le,finiteLuxReal,ENNReal.ofReal_toReal (finiteLux_ne_top m N)]

def dyadicVariationSq (r:ℝ)(k:ℤ)(N:ℕ)(f:ℝ→ℂ)(x:ℝ):ℝ≥0∞:=
  (variationRUpTo r (fun n=>dyadicMean (k-n) f x) N)^2
lemma dyadicVariationSq_measurable (r:ℝ)(k:ℤ)(N:ℕ)(f:ℝ→ℂ):
    Measurable (dyadicVariationSq r k N f):=by
  unfold dyadicVariationSq
  have H:=measurable_variationRUpTo r (fun n=>dyadicMean (k-(n:ℤ)) f)
    (fun n=>dyadicMean_measurable _ f) N
  exact H.pow_const 2

/-- A partition whose indices are bounded by N only uses actual
    trajectory values through time N. -/
lemma variationRUpTo_congr_bound {H:Type*}[NormedAddCommGroup H]
    (r:ℝ)(m m':ℕ→H)(N:ℕ)(h:∀n≤N,m n=m' n):
    variationRUpTo r m N=variationRUpTo r m' N:=by
  unfold variationRUpTo
  apply iSup_congr
  intro n
  apply iSup_congr
  intro π
  by_cases hπ:StrictMono π∧∀i,π i≤N
  · rw [if_pos hπ,if_pos hπ]
    unfold rPartition increment
    have he:(fun i:Fin n=>‖m (π i.succ)-m (π i.castSucc)‖^r)=
        fun i:Fin n=>‖m' (π i.succ)-m' (π i.castSucc)‖^r:=by
      funext i
      rw [h _ (hπ.2 _),h _ (hπ.2 _)]
    rw [he]
  · simp [hπ]

lemma dyadicVariation_root_bound (r:ℝ)(hr:2<r)(I:Dyadic)(N:ℕ)(f:ℝ→ℂ)(hf:MemLp f 2 volume):
    (∫⁻x in I.cell,dyadicVariationSq r I.scale N f x)≤
      ENNReal.ofReal ((atomVariationConstant r)^2*binaryCriticalD)*
        (∫⁻x in I.cell,ENNReal.ofReal (‖f x‖^2)):=by
  let μ:=volume.restrict I.cell
  let p:=fun x:ℝ=>I.path x N
  haveI:IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (by rw [Dyadic.volume_cell];exact ENNReal.ofReal_ne_top)
  have hp:∀x,(p x).length=N:=fun x=>I.path_length x N
  have hA:∀w,MeasurableSet (actualAtom p w):=I.atom_measurable N
  have hfm:MemLp f 2 μ:=hf.restrict I.cell
  let m:ℕ→ℝ→ℂ:=fun n x=>actualAtomMean μ p f ((p x).take (min n N))
  have hm:∀n,Measurable (m n):=fun n=>
    actualAtom_prefix_measurable p (min n N) (fun x=>by rw [hp];exact min_le_right _ _) hA _
  have hm2:∀n≤N,MemLp (m n) 2 μ:=fun n _=>
    actualAtomMean_memLp μ p (min n N) (fun x=>by rw [hp];exact min_le_right _ _) hA f
  let M:ℝ→ℝ:=fun x=>finiteLuxReal (fun n=>m n x) N
  have hM:MemLp M 2 μ:=finiteLuxReal_memLp μ m N hm hm2
  have hM2:Integrable (fun x=>M x^2) μ:=(memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hM
  have hC:0≤atomVariationConstant r:=(atomVariationConstant_pos hr).le
  have hAE:∀ᵐ x∂μ,∀n≤N,m n x=dyadicMean (I.scale-n) f x:=by
    filter_upwards [ae_restrict_mem I.cell_measurable] with x hx n hn
    unfold m p μ
    rw [min_eq_left hn]
    exact dyadicMean_atom I f hx hn
  have H:∀ᵐ x∂μ,dyadicVariationSq r I.scale N f x≤
      ENNReal.ofReal ((atomVariationConstant r)^2*M x^2):=by
    filter_upwards [hAE] with x hx
    have he:variationRUpTo r (fun n=>dyadicMean (I.scale-n) f x) N=
        variationRUpTo r (fun n=>m n x) N:=
      variationRUpTo_congr_bound r _ _ N (fun n hn=>(hx n hn).symm)
    unfold dyadicVariationSq
    rw [he]
    refine (pow_le_pow_left' (finite_variation_le_lux r hr _ N) 2).trans_eq ?_
    rw [←ENNReal.ofReal_pow (mul_nonneg hC (finiteLuxReal_nonneg _ _)),mul_pow]
  have HL:=actual_atom_strong2 μ p N hp hA false f hfm
  have HL':(∫x,M x^2 ∂μ)≤binaryCriticalD*∫x,‖f x‖^2 ∂μ:=by
    refine (le_of_eq ?_).trans HL
    apply integral_congr_ae
    filter_upwards with x
    have E:discreteIntervalLux orliczPsi (fun n=>m n x) 0 N=
        discreteIntervalLux orliczPsi (fun n=>actualAtomMean μ p f ((p x).take n)) 0 N:=
      discreteIntervalLux_congr_on orliczPsi _ _ (a:=0) (b:=N)
        (fun k hk=>by simp [m,min_eq_left hk.2])
    change (finiteLuxReal (fun n=>m n x) N)^2=
      (finiteLuxReal (fun n=>actualAtomMean μ p f ((p x).take n)) N)^2
    simp only [finiteLuxReal,E]
  have hf2:Integrable (fun x=>‖f x‖^2) μ:=
    (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  calc
    _≤∫⁻x,ENNReal.ofReal ((atomVariationConstant r)^2*M x^2) ∂μ:=lintegral_mono_ae H
    _=ENNReal.ofReal ((atomVariationConstant r)^2*(∫x,M x^2 ∂μ)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal (hM2.const_mul _) (Eventually.of_forall (fun _=>by positivity)),integral_const_mul]
    _≤_:=by
      rw [←ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall (fun _=>sq_nonneg _)),
        ←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) binaryCriticalD_nonneg)]
      apply ENNReal.ofReal_le_ofReal
      exact (mul_le_mul_of_nonneg_left HL' (sq_nonneg _)).trans_eq (by ring)

lemma dyadic_cells_cover (k:ℤ):(⋃i:ℤ,(Dyadic.mk k i).cell)=Set.univ:=by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨ (Dyadic.cellAt k x).index,Dyadic.mem_cellAt k x⟩
lemma dyadic_cells_disjoint (k:ℤ):Pairwise (Disjoint on fun i:ℤ=>(Dyadic.mk k i).cell):=
  fun i j hij=>Dyadic.same_scale_disjoint rfl (fun h=>hij (congrArg Dyadic.index h))

/-- True all-real-line finite dyadic variation bound obtained from R256's
actual finite measured-atom theorem, not an abstract filtration kernel. -/
theorem actual_dyadic_variation (r:ℝ)(hr:2<r)(k:ℤ)(N:ℕ)(f:ℝ→ℂ)(hf:MemLp f 2 volume):
    (∫⁻x:ℝ,dyadicVariationSq r k N f x)≤
      ENNReal.ofReal ((atomVariationConstant r)^2*binaryCriticalD)*
        (∫⁻x:ℝ,ENNReal.ofReal (‖f x‖^2)):=by
  let I:ℤ→Set ℝ:=fun i=>(Dyadic.mk k i).cell
  have hm:∀i,MeasurableSet (I i):=fun i=>(Dyadic.mk k i).cell_measurable
  have hD:Pairwise (Disjoint on I):=dyadic_cells_disjoint k
  rw [←Measure.restrict_univ (μ:=(volume:Measure ℝ)),←dyadic_cells_cover k,
    lintegral_iUnion hm hD]
  apply (ENNReal.tsum_le_tsum (fun i=>dyadicVariation_root_bound r hr (Dyadic.mk k i) N f hf)).trans_eq
  rw [ENNReal.tsum_mul_left,←lintegral_iUnion hm hD,dyadic_cells_cover k,Measure.restrict_univ]

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTSpectralBlockBounds -/






/- Canonical consolidated source component: PlanarFourier.OSTDyadicPoincare -/



namespace PlanarFourier.OST
open Set MeasureTheory Filter
open scoped Classical ENNReal Interval RealInnerProductSpace
open Filter
open Function
noncomputable section
set_option maxHeartbeats 2300000

lemma dyadicCell_measureReal (I:Dyadic):(volume:Measure ℝ).real I.cell=I.len:=by
  rw [measureReal_def,Dyadic.volume_cell,ENNReal.toReal_ofReal I.len_pos.le]

/-- Actual FTC along a subinterval of a true dyadic cell. -/
lemma cell_difference_le_integral {H:Type*}[NormedAddCommGroup H][NormedSpace ℝ H][CompleteSpace H]
    (I:Dyadic){g v:ℝ→H}(hg:∀x,HasDerivAt g (v x) x)(hv:Continuous v)
    {x y:ℝ}(hx:x∈Icc I.lo I.hi)(hy:y∈Icc I.lo I.hi):
    ‖g x-g y‖≤∫z in I.cell,‖v z‖:=by
  wlog hxy:y≤x generalizing x y
  · rw [norm_sub_rev]
    exact this hy hx (le_of_not_ge hxy)
  rw [←intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _=>hg z) (hv.intervalIntegrable y x)]
  refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
  rw [intervalIntegral.integral_of_le hxy,←integral_Icc_eq_integral_Ioc]
  change (∫z in Icc y x,‖v z‖)≤∫z in Ico I.lo I.hi,‖v z‖
  rw [←integral_Icc_eq_integral_Ico]
  exact setIntegral_mono_set hv.norm.integrableOn_Icc (Eventually.of_forall (fun _=>norm_nonneg _))
      (Eventually.of_forall (fun _ hz=>⟨hy.1.trans hz.1,hz.2.trans hx.2⟩))

lemma cell_integral_norm_CS {H:Type*}[NormedAddCommGroup H](I:Dyadic){g:ℝ→H}(hg:Continuous g):
    (∫z in I.cell,‖g z‖)^2≤I.len*(∫z in I.cell,‖g z‖^2):=by
  let μ:=volume.restrict I.cell
  haveI:IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr (by rw [Dyadic.volume_cell];exact ENNReal.ofReal_ne_top)
  have hI:Integrable (fun z=>‖g z‖^2) μ:=
    (hg.norm.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hL2:MemLp (fun z=>‖g z‖) 2 μ:=by
    apply (memLp_two_iff_integrable_sq_norm hg.norm.measurable.aestronglyMeasurable).mpr
    simpa using hI
  have H:=integral_mul_norm_le_Lp_mul_Lq (μ:=μ)
    (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (show MemLp (fun z:ℝ=>‖g z‖) (ENNReal.ofReal 2) μ from by simpa using hL2)
    (show MemLp (fun _:ℝ=>(1:ℝ)) (ENNReal.ofReal 2) μ from memLp_const 1)
  simp only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),abs_one,mul_one,Real.rpow_natCast,
    Nat.cast_ofNat,Real.one_rpow,integral_const,smul_eq_mul,mul_one,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter] at H
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at H
  have hvol:μ.real univ=I.len:=by unfold μ;rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter,Dyadic.volume_cell,ENNReal.toReal_ofReal I.len_pos.le]
  rw [hvol] at H
  have h0:0≤∫z in I.cell,‖g z‖:=integral_nonneg (fun _=>norm_nonneg _)
  have H2:=pow_le_pow_left₀ h0 H 2
  have hNN:0≤∫ (a:ℝ),‖g a‖^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  simp only [Real.rpow_two] at H2
  rw [mul_pow,Real.sq_sqrt hNN,Real.sq_sqrt I.len_pos.le] at H2
  linarith

lemma dyadicMean_sub_pointwise (I:Dyadic){g v:ℝ→ℂ}(hg:∀x,HasDerivAt g (v x) x)(hv:Continuous v)
    {x:ℝ}(hx:x∈I.cell):
    ‖g x-dyadicMean I.scale g x‖≤∫z in I.cell,‖v z‖:=by
  have hgi:IntegrableOn g I.cell:=(continuous_iff_continuousAt.mpr (fun x=>(hg x).continuousAt)).integrableOn_Icc.mono_set Ico_subset_Icc_self
  haveI:IsFiniteMeasure (volume.restrict I.cell):=isFiniteMeasure_restrict.mpr (by rw [I.volume_cell];exact ENNReal.ofReal_ne_top)
  have hvol:=dyadicCell_measureReal I
  rw [dyadicMean_cell I g hx]
  have he:g x-I.len⁻¹ • (∫z in I.cell,g z)=
      I.len⁻¹ • ∫z in I.cell,g x-g z:=by
    rw [integral_sub (integrable_const _) hgi,setIntegral_const,hvol,smul_sub,smul_smul,inv_mul_cancel₀ I.len_ne_zero,one_smul]
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr I.len_pos.le)]
  let M:=∫z in I.cell,‖v z‖
  have hbound:∀z∈I.cell,‖g x-g z‖≤M:=fun z hz=>
    cell_difference_le_integral I hg hv (Ico_subset_Icc_self hx) (Ico_subset_Icc_self hz)
  have H: ‖∫z in I.cell,g x-g z‖≤I.len*M:=by
    apply (norm_integral_le_integral_norm _).trans
    have hG:Integrable (fun z=>‖g x-g z‖) (volume.restrict I.cell):=(Integrable.sub (integrable_const _) hgi).norm
    rw [←hvol,←smul_eq_mul,←setIntegral_const]
    exact integral_mono_ae hG (integrable_const _) ((ae_restrict_iff' I.cell_measurable).mpr
      (Eventually.of_forall hbound))
  exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr I.len_pos.le)).trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ I.len_ne_zero,one_mul])

/-- Low-frequency comparison on a single cell, with genuine spatial
Poincare estimate. -/
lemma dyadicMean_low_cell (I:Dyadic){g v:ℝ→ℂ}(hg:∀x,HasDerivAt g (v x) x)(hv:Continuous v):
    (∫⁻x in I.cell,ENNReal.ofReal ‖g x-dyadicMean I.scale g x‖^2)≤
      ENNReal.ofReal (I.len^2)*(∫⁻z in I.cell,ENNReal.ofReal (‖v z‖^2)):=by
  have hM:0≤∫z in I.cell,‖v z‖:=integral_nonneg (fun _=>norm_nonneg _)
  have hI:IntegrableOn (fun z=>‖v z‖^2) I.cell:=(hv.norm.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hP:∀x∈I.cell,‖g x-dyadicMean I.scale g x‖^2≤I.len*(∫z in I.cell,‖v z‖^2):=fun x hx=>
    (pow_le_pow_left₀ (norm_nonneg _) (dyadicMean_sub_pointwise I hg hv hx) 2).trans (cell_integral_norm_CS I hv)
  calc
    _≤∫⁻x in I.cell,ENNReal.ofReal (I.len*(∫z in I.cell,‖v z‖^2)):=by
      apply lintegral_mono_ae
      exact (ae_restrict_iff' I.cell_measurable).mpr (Eventually.of_forall (fun x hx=>by
        rw [←ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hP x hx)))
    _=_:=by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,I.volume_cell,
        ←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _=>sq_nonneg _)),
        ←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (mul_nonneg I.len_pos.le (integral_nonneg (fun _=>sq_nonneg _)))]
      congr 1;ring

lemma dyadicMean_low_global (k:ℤ){g v:ℝ→ℂ}(hg:∀x,HasDerivAt g (v x) x)(hv:Continuous v):
    (∫⁻x:ℝ,ENNReal.ofReal ‖g x-dyadicMean k g x‖^2)≤
      ENNReal.ofReal (((2:ℝ)^k)^2)*(∫⁻z:ℝ,ENNReal.ofReal (‖v z‖^2)):=by
  have hU:(⋃i:ℤ,(Dyadic.mk k i).cell)=univ:=by
    ext x; simp only [mem_iUnion,mem_univ,iff_true];exact ⟨ (Dyadic.cellAt k x).index,Dyadic.mem_cellAt k x⟩
  have hm:∀i:ℤ,MeasurableSet (Dyadic.mk k i).cell:=fun i=>(Dyadic.mk k i).cell_measurable
  have hD:Pairwise (Disjoint on fun i:ℤ=>(Dyadic.mk k i).cell):=
    fun i j hij=>Dyadic.same_scale_disjoint rfl (fun h=>hij (congrArg Dyadic.index h))
  rw [←Measure.restrict_univ (μ:=(volume:Measure ℝ)),←hU,lintegral_iUnion hm hD]
  apply (ENNReal.tsum_le_tsum (fun i=>dyadicMean_low_cell (Dyadic.mk k i) hg hv)).trans_eq
  simp only [Dyadic.len]
  rw [ENNReal.tsum_mul_left,←lintegral_iUnion hm hD,hU,Measure.restrict_univ]

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTDyadicEndpoint -/

namespace PlanarFourier.OST
open Set MeasureTheory Filter
open scoped Classical ENNReal Interval RealInnerProductSpace
open Filter
open Function
noncomputable section
set_option maxHeartbeats 2400000

lemma cell_endpoint_sq {G g:ℝ→ℂ}(I:Dyadic)(hG:∀x,HasDerivAt G (g x) x)(hg:Continuous g)
    {a:ℝ}(ha:a∈Icc I.lo I.hi):
    I.len*‖G a‖^2≤ (∫x in I.cell,‖G x‖^2)+2*I.len*(∫x in I.cell,‖G x‖*‖g x‖):=by
  have hGc:Continuous G:=continuous_iff_continuousAt.mpr (fun x=>(hG x).continuousAt)
  have hV:Continuous (fun x:ℝ=>2*inner ℝ (G x) (g x)):=continuous_const.mul (hGc.inner hg)
  let D:=∫x in I.cell,‖G x‖*‖g x‖
  have hD:IntegrableOn (fun x=>‖G x‖*‖g x‖) I.cell:=
    (hGc.norm.mul hg.norm).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hVint:IntegrableOn (fun x=>‖2*inner ℝ (G x) (g x)‖) I.cell:=
    hV.norm.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hVle:(∫x in I.cell,‖2*inner ℝ (G x) (g x)‖)≤2*D:=by
    rw [←integral_const_mul]
    apply integral_mono hVint (hD.const_mul _)
    intro x
    change ‖2*inner ℝ (G x) (g x)‖≤2*(‖G x‖*‖g x‖)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num:0≤ (2:ℝ))]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
  have H:∀x∈I.cell,‖G a‖^2≤‖G x‖^2+2*D:=by
    intro x hx
    have H1:‖‖G a‖^2-‖G x‖^2‖≤2*D:=
      (cell_difference_le_integral I (fun y=>(hG y).norm_sq) hV ha (Ico_subset_Icc_self hx)).trans hVle
    rw [Real.norm_eq_abs,abs_le] at H1
    linarith [H1.2]
  haveI:IsFiniteMeasure (volume.restrict I.cell):=isFiniteMeasure_restrict.mpr (by rw [I.volume_cell];exact ENNReal.ofReal_ne_top)
  have hI:IntegrableOn (fun x=>‖G x‖^2) I.cell:=(hGc.norm.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have h:=integral_mono_ae (integrable_const (‖G a‖^2) (μ:=volume.restrict I.cell))
    (hI.add (integrable_const (2*D))) ((ae_restrict_iff' I.cell_measurable).mpr (Eventually.of_forall H))
  change (∫x in I.cell,‖G a‖^2)≤∫x in I.cell,‖G x‖^2+2*D at h
  rw [setIntegral_const,integral_add hI (integrable_const _),setIntegral_const,dyadicCell_measureReal,smul_eq_mul,smul_eq_mul] at h
  linarith

lemma dyadicMean_eq_antideriv_cell {G g:ℝ→ℂ}(I:Dyadic)(hG:∀x,HasDerivAt G (g x) x)(hg:Continuous g)
    {x:ℝ}(hx:x∈I.cell):
    dyadicMean I.scale g x=I.len⁻¹ • (G I.hi-G I.lo):=by
  rw [dyadicMean_cell I g hx]
  congr 1
  unfold Dyadic.cell
  rw [←integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le I.lo_lt_hi.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _=>hG y) (hg.intervalIntegrable _ _)

lemma dyadicMean_high_cell {G g:ℝ→ℂ}(I:Dyadic)(hG:∀x,HasDerivAt G (g x) x)(hg:Continuous g):
    (∫⁻x in I.cell,ENNReal.ofReal (‖dyadicMean I.scale g x‖^2))≤
      ENNReal.ofReal (4/I.len^2)*(∫⁻x in I.cell,ENNReal.ofReal (‖G x‖^2))+
      ENNReal.ofReal (8/I.len)*(∫⁻x in I.cell,ENNReal.ofReal (‖G x‖*‖g x‖)):=by
  have hGc:Continuous G:=continuous_iff_continuousAt.mpr (fun x=>(hG x).continuousAt)
  have hLen:=I.len_pos
  let E:=∫x in I.cell,‖G x‖^2
  let D:=∫x in I.cell,‖G x‖*‖g x‖
  have hE:0≤E:=integral_nonneg (fun _=>sq_nonneg _)
  have hD:0≤D:=integral_nonneg (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hEint:IntegrableOn (fun x=>‖G x‖^2) I.cell:=(hGc.norm.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hDint:IntegrableOn (fun x=>‖G x‖*‖g x‖) I.cell:=
    (hGc.norm.mul hg.norm).integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hleft:=cell_endpoint_sq I hG hg (show I.lo∈Icc I.lo I.hi from ⟨le_rfl,I.lo_lt_hi.le⟩)
  have hright:=cell_endpoint_sq I hG hg (show I.hi∈Icc I.lo I.hi from ⟨I.lo_lt_hi.le,le_rfl⟩)
  change I.len*‖G I.lo‖^2≤E+2*I.len*D at hleft
  change I.len*‖G I.hi‖^2≤E+2*I.len*D at hright
  have hd:‖G I.hi-G I.lo‖^2≤2*(‖G I.lo‖^2+‖G I.hi‖^2):=by
    have H:=pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (G I.hi) (G I.lo)) 2
    nlinarith [sq_nonneg (‖G I.hi‖-‖G I.lo‖)]
  have H:I.len*‖G I.hi-G I.lo‖^2≤4*E+8*I.len*D:=by
    nlinarith [mul_le_mul_of_nonneg_left hd I.len_pos.le]
  have HH:∀x∈I.cell,‖dyadicMean I.scale g x‖^2≤4/I.len^3*E+8/I.len^2*D:=by
    intro x hx
    rw [dyadicMean_eq_antideriv_cell I hG hg hx,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr I.len_pos.le),mul_pow]
    have hs:0<I.len^3:=pow_pos I.len_pos _
    apply (mul_le_mul_right hs).mp
    convert H using 1 <;> field_simp [I.len_ne_zero] <;> ring
  let M:=4/I.len^3*E+8/I.len^2*D
  have hM:0≤M:=by unfold M;positivity
  have hL:(∫⁻x in I.cell,ENNReal.ofReal (‖dyadicMean I.scale g x‖^2))≤ENNReal.ofReal M*ENNReal.ofReal I.len:=by
    calc
      _≤∫⁻x in I.cell,ENNReal.ofReal M:=lintegral_mono_ae
        ((ae_restrict_iff' I.cell_measurable).mpr (Eventually.of_forall (fun x hx=>ENNReal.ofReal_le_ofReal (HH x hx))))
      _=_:=by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,I.volume_cell]
  refine hL.trans_eq ?_
  rw [←ofReal_integral_eq_lintegral_ofReal hEint (Eventually.of_forall (fun _=>sq_nonneg _)),
    ←ofReal_integral_eq_lintegral_ofReal hDint (Eventually.of_forall (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))),
    ←ENNReal.ofReal_mul hM,←ENNReal.ofReal_mul (by positivity:0≤4/I.len^2),
    ←ENNReal.ofReal_mul (by positivity:0≤8/I.len),
    ←ENNReal.ofReal_add (by positivity:0≤4/I.len^2*E) (by positivity:0≤8/I.len*D)]
  congr 1
  unfold M
  field_simp [I.len_ne_zero]
  ring

lemma dyadicMean_high_global {G g:ℝ→ℂ}(k:ℤ)(hG:∀x,HasDerivAt G (g x) x)(hg:Continuous g):
    (∫⁻x:ℝ,ENNReal.ofReal (‖dyadicMean k g x‖^2))≤
      ENNReal.ofReal (4/((2:ℝ)^k)^2)*(∫⁻x:ℝ,ENNReal.ofReal (‖G x‖^2))+
      ENNReal.ofReal (8/(2:ℝ)^k)*(∫⁻x:ℝ,ENNReal.ofReal (‖G x‖*‖g x‖)):=by
  have hU:(⋃i:ℤ,(Dyadic.mk k i).cell)=univ:=by
    ext x;simp only [mem_iUnion,mem_univ,iff_true];exact ⟨ (Dyadic.cellAt k x).index,Dyadic.mem_cellAt k x⟩
  have hm:∀i:ℤ,MeasurableSet (Dyadic.mk k i).cell:=fun i=>(Dyadic.mk k i).cell_measurable
  have hD:Pairwise (Disjoint on fun i:ℤ=>(Dyadic.mk k i).cell):=
    fun i j hij=>Dyadic.same_scale_disjoint rfl (fun h=>hij (congrArg Dyadic.index h))
  rw [←Measure.restrict_univ (μ:=(volume:Measure ℝ)),←hU,lintegral_iUnion hm hD]
  apply (ENNReal.tsum_le_tsum (fun i=>dyadicMean_high_cell (Dyadic.mk k i) hG hg)).trans_eq
  simp only [Dyadic.len]
  rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,
    ←lintegral_iUnion hm hD,←lintegral_iUnion hm hD,hU,Measure.restrict_univ]

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTSpectralDerivatives -/


namespace PlanarFourier.OST
open MeasureTheory Set Filter Complex
open scoped Classical ENNReal SchwartzMap FourierTransform Topology
noncomputable section
set_option maxHeartbeats 1800000

def realInverseSchwartz (s:𝓢(ℝ,ℂ)):𝓢(ℝ,ℂ):=
  (SchwartzMap.fourierTransformCLE ℂ).symm s

lemma realInverseSchwartz_coe (s:𝓢(ℝ,ℂ)):(⇑ (realInverseSchwartz s):ℝ→ℂ)=𝓕⁻ (⇑s):=by
  rw [realInverseSchwartz,SchwartzMap.fourierTransformCLE_symm_apply]

lemma realSchwartz_energy_inner (s:𝓢(ℝ,ℂ)):
    (‖s.toLp 2 volume‖^2)=(∫x,‖s x‖^2):=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [SchwartzMap.coeFn_toLp s 2 volume] with x H
  rw [H,inner_self_eq_norm_sq_to_K]
  change ((↑‖s x‖:ℂ)^2).re=‖s x‖^2
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

lemma realSchwartz_inverse_energy (s:𝓢(ℝ,ℂ)):
    (∫x,‖realInverseSchwartz s x‖^2)=∫ξ,‖s ξ‖^2:=by
  rw [←realSchwartz_energy_inner,←realSchwartz_energy_inner,
     norm_sq_eq_re_inner (𝕜:=ℂ),norm_sq_eq_re_inner (𝕜:=ℂ)]
  exact congrArg Complex.re (real_inverse_inner s s)

def spectralDerivative (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s)):𝓢(ℝ,ℂ):=
  schwartzCompactReal (fun ξ=>(2*Real.pi*Complex.I*(ξ:ℂ))*s ξ)
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff)).mul s.smooth')
    hc.mul_left
lemma spectralDerivative_apply (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s))(ξ:ℝ):
    spectralDerivative s hc ξ=(2*Real.pi*Complex.I*(ξ:ℂ))*s ξ:=rfl

lemma inverse_hasDerivAt (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s))(x:ℝ):
    HasDerivAt (realInverseSchwartz s) (realInverseSchwartz (spectralDerivative s hc) x) x:=by
  have hξ:Integrable (fun ξ:ℝ=>ξ•s ξ):=
    (show Continuous (fun ξ:ℝ=>ξ•s ξ) by fun_prop).integrable_of_hasCompactSupport hc.smul_left
  have H:=(Real.hasDerivAt_fourierIntegral s.integrable hξ (-x)).scomp x (hasDerivAt_neg x)
  have hfun:(⇑(realInverseSchwartz s):ℝ→ℂ)=fun y=>𝓕 (⇑s) (-y):=by
    funext y
    rw [realInverseSchwartz_coe,Real.fourierIntegralInv_eq_fourierIntegral_neg]
  have he:(fun ξ:ℝ=>(-2*(Real.pi:ℂ)*Complex.I*(ξ:ℂ)) • s ξ)=
      fun ξ:ℝ=>-spectralDerivative s hc ξ:=by
    funext ξ
    rw [spectralDerivative_apply,smul_eq_mul]
    ring
  rw [he] at H
  have hneg:𝓕 (fun ξ=>-spectralDerivative s hc ξ) (-x)=
      -𝓕 (⇑(spectralDerivative s hc)) (-x):=by
    rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
    simp_rw [smul_neg]
    rw [integral_neg]
  rw [hneg] at H
  rw [hfun,realInverseSchwartz_coe,Real.fourierIntegralInv_eq_fourierIntegral_neg]
  simpa [Function.comp_def] using H

lemma spectralDerivative_energy (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s))
    {A:ℝ}(hA:0≤A)(hs:∀ξ, A< |ξ|→s ξ=0):
    (∫x,‖realInverseSchwartz (spectralDerivative s hc) x‖^2)≤
      (2*Real.pi*A)^2*(∫x,‖realInverseSchwartz s x‖^2):=by
  rw [realSchwartz_inverse_energy,realSchwartz_inverse_energy,←integral_const_mul]
  apply integral_mono
  · exact (memLp_two_iff_integrable_sq_norm (spectralDerivative s hc).continuous.aestronglyMeasurable).mp
      ((spectralDerivative s hc).memLp 2 volume)
  · exact ((memLp_two_iff_integrable_sq_norm s.continuous.aestronglyMeasurable).mp (s.memLp 2 volume)).const_mul _
  intro ξ
  change ‖spectralDerivative s hc ξ‖^2≤(2*Real.pi*A)^2*‖s ξ‖^2
  rw [spectralDerivative_apply]
  by_cases h:A< |ξ|
  · simp [hs ξ h]
  · have hD:‖(2*Real.pi*Complex.I*(ξ:ℂ))‖=2*Real.pi*|ξ|:=by
      simp [norm_mul,Complex.norm_real,abs_of_pos Real.pi_pos]
    rw [norm_mul,hD]
    have hAξ:|ξ|≤A:=le_of_not_gt h
    have hb:2*Real.pi*|ξ|≤2*Real.pi*A:=mul_le_mul_of_nonneg_left hAξ (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb 2) (sq_nonneg _)

def spectralPrimitiveRaw (s:𝓢(ℝ,ℂ))(ξ:ℝ):ℂ :=
  s ξ/(2*Real.pi*Complex.I*(ξ:ℂ))

lemma spectralPrimitive_smooth (s:𝓢(ℝ,ℂ)){a:ℝ}(ha:0<a)(hs:∀ξ,|ξ|<a→s ξ=0):
    ContDiff ℝ (↑ (⊤:ℕ∞)) (spectralPrimitiveRaw s):=by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:x=0
  · subst x
    have he:spectralPrimitiveRaw s=ᶠ[𝓝 (0:ℝ)] fun _=>0:=by
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) ha] with y hy
      unfold spectralPrimitiveRaw
      rw [hs y (by simpa [Metric.mem_ball,Real.dist_eq] using hy),zero_div]
    have h0:ContDiffAt ℝ (↑(⊤:ℕ∞)) (fun _ :ℝ=>(0:ℂ)) 0:=contDiffAt_const
    exact h0.congr_of_eventuallyEq he
  · unfold spectralPrimitiveRaw
    have hden:ContDiff ℝ (↑(⊤:ℕ∞)) (fun y:ℝ=>(2*(Real.pi:ℂ)*Complex.I)*(y:ℂ)):=
      (show ContDiff ℝ (↑(⊤:ℕ∞)) (fun _:ℝ=>2*(Real.pi:ℂ)*Complex.I) from contDiff_const).mul
        Complex.ofRealCLM.contDiff
    have hne:(2*(Real.pi:ℂ)*Complex.I)*(x:ℂ)≠0:=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hx)
    have hi:ContDiffAt ℝ (↑(⊤:ℕ∞))
        (fun y:ℝ=>((2*(Real.pi:ℂ)*Complex.I)*(y:ℂ))⁻¹) x :=
      hden.contDiffAt.inv hne
    have hnum:ContDiffAt ℝ (↑(⊤:ℕ∞)) (⇑s) x:=s.smooth'.contDiffAt
    simpa only [div_eq_mul_inv] using hnum.mul hi

lemma spectralPrimitiveRaw_compact (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s)):
    HasCompactSupport (spectralPrimitiveRaw s):=by
  have he:spectralPrimitiveRaw s=(⇑s)*(fun ξ:ℝ=>(2*Real.pi*Complex.I*(ξ:ℂ))⁻¹):=by
    funext ξ
    simp only [spectralPrimitiveRaw,Pi.mul_apply,div_eq_mul_inv]
  rw [he]
  exact hc.mul_right

def spectralPrimitive (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s)){a:ℝ}(ha:0<a)
    (hs:∀ξ,|ξ|<a→s ξ=0):𝓢(ℝ,ℂ):=
  schwartzCompactReal (spectralPrimitiveRaw s) (spectralPrimitive_smooth s ha hs)
    (spectralPrimitiveRaw_compact s hc)
lemma spectralPrimitive_compact (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s)){a:ℝ}(ha:0<a)
    (hs:∀ξ,|ξ|<a→s ξ=0):HasCompactSupport (⇑ (spectralPrimitive s hc ha hs)):=
  spectralPrimitiveRaw_compact s hc
lemma spectralPrimitive_derivative (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s)){a:ℝ}(ha:0<a)
    (hs:∀ξ,|ξ|<a→s ξ=0):
    spectralDerivative (spectralPrimitive s hc ha hs) (spectralPrimitive_compact s hc ha hs)=s:=by
  ext ξ
  rw [spectralDerivative_apply]
  change 2*Real.pi*Complex.I*(ξ:ℂ)*spectralPrimitiveRaw s ξ=s ξ
  by_cases h:ξ=0
  · subst ξ
    rw [hs 0 (by simpa using ha)]
    simp [spectralPrimitiveRaw]
  · unfold spectralPrimitiveRaw
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne',Complex.I_ne_zero,Complex.ofReal_ne_zero.mpr h]
lemma inverse_primitive_hasDerivAt (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s)){a:ℝ}(ha:0<a)
    (hs:∀ξ,|ξ|<a→s ξ=0)(x:ℝ):
    HasDerivAt (realInverseSchwartz (spectralPrimitive s hc ha hs)) (realInverseSchwartz s x) x:=by
  simpa [spectralPrimitive_derivative s hc ha hs] using
    inverse_hasDerivAt (spectralPrimitive s hc ha hs) (spectralPrimitive_compact s hc ha hs) x

lemma spectralPrimitive_energy (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s)){a:ℝ}(ha:0<a)
    (hs:∀ξ,|ξ|<a→s ξ=0):
    (∫x,‖realInverseSchwartz (spectralPrimitive s hc ha hs) x‖^2)≤
      (2*Real.pi*a)⁻¹^2*(∫x,‖realInverseSchwartz s x‖^2):=by
  rw [realSchwartz_inverse_energy,realSchwartz_inverse_energy,←integral_const_mul]
  apply integral_mono
  · exact (memLp_two_iff_integrable_sq_norm (spectralPrimitive s hc ha hs).continuous.aestronglyMeasurable).mp
      ((spectralPrimitive s hc ha hs).memLp 2 volume)
  · exact ((memLp_two_iff_integrable_sq_norm s.continuous.aestronglyMeasurable).mp (s.memLp 2 volume)).const_mul _
  intro ξ
  change ‖spectralPrimitiveRaw s ξ‖^2≤_
  by_cases h:|ξ|<a
  · simp [spectralPrimitiveRaw,hs ξ h]
  · have hξ:0< |ξ|:=ha.trans_le (le_of_not_gt h)
    have hD:‖(2*Real.pi*Complex.I*(ξ:ℂ))‖=2*Real.pi*|ξ|:=by
      simp [norm_mul,Complex.norm_real,abs_of_pos Real.pi_pos]
    unfold spectralPrimitiveRaw
    rw [norm_div,hD,div_eq_mul_inv,mul_pow]
    have hb:(2*Real.pi*|ξ|)⁻¹≤(2*Real.pi*a)⁻¹:=
      inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity))
    have H:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (by positivity)) hb 2) (sq_nonneg ‖s ξ‖)
    simpa [mul_comm] using H

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTSpectralBlockBounds -/


namespace PlanarFourier.OST
open Set MeasureTheory Filter Complex
open scoped Classical ENNReal SchwartzMap FourierTransform
open Filter
noncomputable section
set_option maxHeartbeats 2400000

def lineEnergy (f:ℝ→ℂ):ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^2)
def realEnergy (f:ℝ→ℂ):ℝ:=∫x,‖f x‖^2
lemma schwartz_energy_nonneg (g:𝓢(ℝ,ℂ)):0≤realEnergy g:=integral_nonneg (fun _=>sq_nonneg _)
lemma schwartz_energy_int (g:𝓢(ℝ,ℂ)):Integrable (fun x=>‖g x‖^2) volume:=
  (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).mp (g.memLp 2 volume)
lemma lineEnergy_schwartz (g:𝓢(ℝ,ℂ)):lineEnergy g=ENNReal.ofReal (realEnergy g):=by
  unfold lineEnergy realEnergy
  rw [←ofReal_integral_eq_lintegral_ofReal (schwartz_energy_int g) (Eventually.of_forall (fun _=>sq_nonneg _))]

lemma realCS_schwartz (g h:𝓢(ℝ,ℂ)):
    (∫x,‖g x‖*‖h x‖)≤Real.sqrt (realEnergy g)*Real.sqrt (realEnergy h):=by
  have H:=integral_mul_norm_le_Lp_mul_Lq (μ:=(volume:Measure ℝ))
    (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (show MemLp g (ENNReal.ofReal 2) volume from by simpa using g.memLp 2 volume)
    (show MemLp h (ENNReal.ofReal 2) volume from by simpa using h.memLp 2 volume)
  simpa [realEnergy,Real.sqrt_eq_rpow,Real.rpow_natCast] using H

def blockScale (b:ℤ):ℝ:=(2:ℝ)^b
lemma blockScale_pos (b:ℤ):0<blockScale b:=by unfold blockScale;positivity
lemma blockScale_mul (k b:ℤ):blockScale k*blockScale b=blockScale (k+b):=by
  unfold blockScale;rw [←zpow_add₀ (by norm_num:(2:ℝ)≠0)]

/-- Actual low-frequency error (no smoothing-model assumption). -/
lemma actual_block_low (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s))(k b:ℤ)
    (hs:∀ξ,8*blockScale b< |ξ|→s ξ=0):
    lineEnergy (fun x=>realInverseSchwartz s x-dyadicMean k (realInverseSchwartz s) x)≤
      ENNReal.ofReal ((16*Real.pi)^2*(blockScale (k+b))^2)*
        lineEnergy (realInverseSchwartz s):=by
  have H:=dyadicMean_low_global k (inverse_hasDerivAt s hc) (realInverseSchwartz (spectralDerivative s hc)).continuous
  have hb:=blockScale_pos b
  have E:=spectralDerivative_energy s hc (by positivity:blockScale b*8≥0)
    (show ∀ξ,blockScale b*8< |ξ|→s ξ=0 from by intro ξ h;exact hs ξ (by linarith))
  unfold lineEnergy at *
  rw [←ofReal_integral_eq_lintegral_ofReal (schwartz_energy_int (realInverseSchwartz (spectralDerivative s hc))) (Eventually.of_forall (fun _=>sq_nonneg _))] at H
  rw [←ofReal_integral_eq_lintegral_ofReal (schwartz_energy_int (realInverseSchwartz s)) (Eventually.of_forall (fun _=>sq_nonneg _))]
  have hLHS : (∫⁻x:ℝ,ENNReal.ofReal ‖realInverseSchwartz s x-dyadicMean k (realInverseSchwartz s) x‖^2)=
      ∫⁻x:ℝ,ENNReal.ofReal (‖realInverseSchwartz s x-dyadicMean k (realInverseSchwartz s) x‖^2):=by
    apply lintegral_congr
    intro x
    rw [←ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hLHS] at H
  apply H.trans
  refine (mul_le_mul_left' (ENNReal.ofReal_le_ofReal E) _).trans_eq ?_
  rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [←blockScale_mul k b]
  unfold blockScale
  ring

/-- True high-frequency mean estimate from a genuine compactly supported
spectral primitive, boundary sampling and Plancherel. -/
lemma actual_block_high (s:𝓢(ℝ,ℂ))(hc:HasCompactSupport (⇑s))(k b:ℤ)
    (hk:0≤k+b)(hs:∀ξ,|ξ|<blockScale b/4→s ξ=0):
    lineEnergy (dyadicMean k (realInverseSchwartz s))≤
      ENNReal.ofReal (80*(blockScale (k+b))⁻¹)*lineEnergy (realInverseSchwartz s):=by
  let W:=blockScale b
  let L:=blockScale k
  have hW:0<W:=blockScale_pos b
  have hL:0<L:=blockScale_pos k
  have hA:0<W/4:=by positivity
  let G:=realInverseSchwartz (spectralPrimitive s hc hA hs)
  let g:=realInverseSchwartz s
  let E:=realEnergy g
  let B:=realEnergy G
  have hE:0≤E:=schwartz_energy_nonneg g
  have hB:0≤B:=schwartz_energy_nonneg G
  have HP:B≤ (2*Real.pi*(W/4))⁻¹^2*E:=spectralPrimitive_energy s hc hA hs
  have hπ:2<Real.pi:=by linarith [Real.pi_gt_three]
  have hP: B≤4/W^2*E:=by
    refine HP.trans ?_
    apply mul_le_mul_of_nonneg_right _ hE
    have H:(2*Real.pi*(W/4))⁻¹≤2/W:=by
      apply (inv_le_iff_one_le_mul₀ (by positivity:0<2*Real.pi*(W/4))).mpr
      rw [show (2/W)*(2*Real.pi*(W/4))=Real.pi from by field_simp [hW.ne'];ring]
      linarith
    have H₂:=pow_le_pow_left₀ (inv_nonneg.mpr (by positivity:0≤2*Real.pi*(W/4))) H 2
    exact H₂.trans_eq (by ring)
  have hG:Real.sqrt B≤2/W*Real.sqrt E:=by
    calc
      _≤Real.sqrt (4/W^2*E):=Real.sqrt_le_sqrt hP
      _=Real.sqrt ((2/W)^2)*Real.sqrt E:=by rw [Real.sqrt_mul (by positivity),div_pow];norm_num
      _=_:=by rw [Real.sqrt_sq (by positivity)]
  have hprod:(∫x,‖G x‖*‖g x‖)≤2/W*E:=by
    refine (realCS_schwartz G g).trans ?_
    calc
      _≤ (2/W*Real.sqrt E)*Real.sqrt E:=mul_le_mul_of_nonneg_right hG (Real.sqrt_nonneg _)
      _=_:=by rw [mul_assoc,Real.mul_self_sqrt hE]
  have hprodint:Integrable (fun x=>‖G x‖*‖g x‖) volume:=
    (G.memLp 2 volume).norm.integrable_mul (g.memLp 2 volume).norm
  have H:=dyadicMean_high_global k (inverse_primitive_hasDerivAt s hc hA hs) g.continuous
  have hLW:L*W≥1:=by
    rw [show L*W=blockScale (k+b) from blockScale_mul k b]
    unfold blockScale
    exact one_le_zpow₀ (by norm_num) hk
  unfold lineEnergy
  change (∫⁻x,ENNReal.ofReal (‖dyadicMean k g x‖^2))≤_
  change (∫⁻x,ENNReal.ofReal (‖dyadicMean k g x‖^2))≤
    ENNReal.ofReal (4/L^2)*(∫⁻x,ENNReal.ofReal (‖G x‖^2))+
    ENNReal.ofReal (8/L)*(∫⁻x,ENNReal.ofReal (‖G x‖*‖g x‖)) at H
  rw [←ofReal_integral_eq_lintegral_ofReal (schwartz_energy_int G) (Eventually.of_forall (fun _=>sq_nonneg _)),
    ←ofReal_integral_eq_lintegral_ofReal hprodint (Eventually.of_forall (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))),
    ←ENNReal.ofReal_mul (by positivity:0≤4/L^2),←ENNReal.ofReal_mul (by positivity:0≤8/L)] at H
  change (∫⁻x,ENNReal.ofReal (‖dyadicMean k g x‖^2))≤
    ENNReal.ofReal (4/L^2*B)+ENNReal.ofReal (8/L*(∫x,‖G x‖*‖g x‖)) at H
  have hI0:0≤∫x,‖G x‖*‖g x‖:=integral_nonneg (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [←ENNReal.ofReal_add (by positivity:0≤4/L^2*B) (by positivity:0≤8/L*(∫x,‖G x‖*‖g x‖))] at H
  rw [←ofReal_integral_eq_lintegral_ofReal (schwartz_energy_int g) (Eventually.of_forall (fun _=>sq_nonneg _)),
    ←ENNReal.ofReal_mul (mul_nonneg (by norm_num:0≤(80:ℝ)) (inv_nonneg.mpr (blockScale_pos (k+b)).le))]
  refine H.trans (ENNReal.ofReal_le_ofReal ?_)
  change 4/L^2*B+8/L*(∫x,‖G x‖*‖g x‖)≤80*(blockScale (k+b))⁻¹*E
  rw [←blockScale_mul k b]
  have H1:4/L^2*B+8/L*(∫x,‖G x‖*‖g x‖)≤ (16/(L*W)^2+16/(L*W))*E:=by
    have H1:=add_le_add (mul_le_mul_of_nonneg_left hP (by positivity:0≤4/L^2))
      (mul_le_mul_of_nonneg_left hprod (by positivity:0≤8/L))
    refine H1.trans_eq ?_
    field_simp [hL.ne',hW.ne']
    ring
  refine H1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hE
  change 16/(L*W)^2+16/(L*W)≤80*(L*W)⁻¹
  have hp:0<L*W:=mul_pos hL hW
  have hsq:L*W≤(L*W)^2:=by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hLW)]
  have hInv:16/(L*W)^2≤16/(L*W):=div_le_div_of_nonneg_left (by norm_num) hp hsq
  calc
    _≤16/(L*W)+16/(L*W):=add_le_add_right hInv _
    _≤80*(L*W)⁻¹:=by
      simp only [div_eq_mul_inv]
      linarith [inv_nonneg.mpr hp.le]

end
end PlanarFourier.OST

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.OST.atomVariationConstant_pos
#print axioms PlanarFourier.OST.finite_variation_le_lux
#print axioms PlanarFourier.OST.dyadicVariationSq_measurable
#print axioms PlanarFourier.OST.dyadicVariation_root_bound
#print axioms PlanarFourier.OST.dyadic_cells_cover
#print axioms PlanarFourier.OST.dyadic_cells_disjoint
#print axioms PlanarFourier.OST.actual_dyadic_variation
#print axioms PlanarFourier.OST.cell_difference_le_integral
#print axioms PlanarFourier.OST.cell_integral_norm_CS
#print axioms PlanarFourier.OST.dyadicMean_sub_pointwise
#print axioms PlanarFourier.OST.dyadicMean_low_cell
#print axioms PlanarFourier.OST.dyadicMean_low_global
#print axioms PlanarFourier.OST.cell_endpoint_sq
#print axioms PlanarFourier.OST.dyadicMean_eq_antideriv_cell
#print axioms PlanarFourier.OST.dyadicMean_high_cell
#print axioms PlanarFourier.OST.dyadicMean_high_global
#print axioms PlanarFourier.OST.realSchwartz_energy_inner
#print axioms PlanarFourier.OST.realSchwartz_inverse_energy
#print axioms PlanarFourier.OST.inverse_hasDerivAt
#print axioms PlanarFourier.OST.spectralDerivative_energy
#print axioms PlanarFourier.OST.spectralPrimitive_smooth
#print axioms PlanarFourier.OST.spectralPrimitive_derivative
#print axioms PlanarFourier.OST.inverse_primitive_hasDerivAt
#print axioms PlanarFourier.OST.spectralPrimitive_energy
#print axioms PlanarFourier.OST.actual_block_low
#print axioms PlanarFourier.OST.actual_block_high
