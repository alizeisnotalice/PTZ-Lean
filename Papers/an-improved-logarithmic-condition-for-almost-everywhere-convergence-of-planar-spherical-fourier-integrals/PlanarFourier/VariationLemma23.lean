import PlanarFourier.VariationAngularDifferences
import Mathlib.Analysis.PSeries
import PlanarFourier.Grid
import R210.ActualFourierDerivative
import Mathlib.Analysis.Calculus.MeanValue

set_option maxHeartbeats 2000000

/- Exact recovered source body: PlanarFourier.VariationWeightedLattice -/
namespace PlanarFourier
open Set Finset MeasureTheory Real Metric
open scoped Classical ENNReal BigOperators
noncomputable section

def gridCenter (j:ℕ)(q:ℤ×ℤ):E:=
  planeChart.symm (((q.1:ℝ)+1/2)*gridSide j,((q.2:ℝ)+1/2)*gridSide j)
def gridWeight (j:ℕ)(q:ℤ×ℤ)(x:E):ℝ:=(1+‖x-gridCenter j q‖/gridSide j)^4

lemma gridCenter_zero (j:ℕ)(q:ℤ×ℤ):gridCenter j q 0=((q.1:ℝ)+1/2)*gridSide j:=rfl
lemma gridCenter_one (j:ℕ)(q:ℤ×ℤ):gridCenter j q 1=((q.2:ℝ)+1/2)*gridSide j:=rfl
lemma gridCenter_coord_bound (j:ℕ)(q:ℤ×ℤ){x:E}(hx:x∈gridSquare j q)(i:Fin 2):
    |x i-gridCenter j q i|≤gridSide j/2:=by
  unfold gridSquare squareInterval at hx
  rw [Set.mem_preimage,planeChart_apply,Set.mem_prod] at hx
  fin_cases i
  · change |x 0-gridCenter j q 0|≤gridSide j/2
    rw [gridCenter_zero,abs_le]
    constructor<;>linarith [hx.1.1,hx.1.2]
  · change |x 1-gridCenter j q 1|≤gridSide j/2
    rw [gridCenter_one,abs_le]
    constructor<;>linarith [hx.2.1,hx.2.2]

lemma gridWeight_pos (j:ℕ)(q:ℤ×ℤ)(x:E):0<gridWeight j q x:=by
  unfold gridWeight
  exact pow_pos (by linarith [div_nonneg (norm_nonneg (x-gridCenter j q)) (gridSide_pos j).le]) 4
@[fun_prop] lemma gridWeight_measurable (j:ℕ)(q:ℤ×ℤ):Measurable (gridWeight j q):=by unfold gridWeight;fun_prop

lemma plane_norm_le_abs_sum (x:E):‖x‖≤|x 0|+|x 1|:=by
  have h:=plane_norm_pair (planeChart x)
  rw [MeasurableEquiv.symm_apply_apply,planeChart_apply] at h
  have hh:‖x‖^2≤(|x 0|+|x 1|)^2:=by nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),sq_abs (x 0),sq_abs (x 1)]
  nlinarith [norm_nonneg x,abs_nonneg (x 0),abs_nonneg (x 1)]

lemma gridWeight_polynomial_bound (j:ℕ)(q:ℤ×ℤ)(x:E):
    gridWeight j q x≤81*(1+(|x 0-gridCenter j q 0|/gridSide j)^4+
      (|x 1-gridCenter j q 1|/gridSide j)^4):=by
  let a:=|x 0-gridCenter j q 0|/gridSide j
  let b:=|x 1-gridCenter j q 1|/gridSide j
  let M:=max 1 (max a b)
  have ha:0≤a:=div_nonneg (abs_nonneg _) (gridSide_pos j).le
  have hb:0≤b:=div_nonneg (abs_nonneg _) (gridSide_pos j).le
  have hM:0≤M:=zero_le_one.trans (le_max_left _ _)
  have hbase:1+‖x-gridCenter j q‖/gridSide j≤3*M:=by
    have h:=plane_norm_le_abs_sum (x-gridCenter j q)
    have hh:= (div_le_div_iff_of_pos_right (gridSide_pos j)).2 h
    rw [add_div] at hh
    change ‖x-gridCenter j q‖/gridSide j≤a+b at hh
    have h1:1≤M:=le_max_left _ _
    have h2:a≤M:=(le_max_left _ _).trans (le_max_right _ _)
    have h3:b≤M:=(le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hpow:M^4≤1+a^4+b^4:=by
    unfold M
    rcases le_total (max a b) 1 with h|h
    · rw [max_eq_left h];nlinarith [pow_nonneg ha 4,pow_nonneg hb 4]
    · rw [max_eq_right h]
      rcases le_total a b with hab|hab
      · rw [max_eq_right hab];nlinarith [pow_nonneg ha 4]
      · rw [max_eq_left hab];nlinarith [pow_nonneg hb 4]
  unfold gridWeight
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one (div_nonneg (norm_nonneg _) (gridSide_pos j).le)) hbase 4).trans ?_
  rw [mul_pow]
  norm_num
  exact hpow

def latticeRowConst:ℝ≥0∞:=∑' n:ℕ,ENNReal.ofReal ((1+(n:ℝ))⁻¹^2)

lemma latticeRowConst_finite:latticeRowConst≠∞:=by
  unfold latticeRowConst
  have hs:Summable (fun n:ℕ=>((1+(n:ℝ))⁻¹)^2):=by
    have h:Summable (fun n:ℕ=>(n:ℝ)^(-2:ℝ)):=(Real.summable_nat_rpow).2 (by norm_num)
    have hh:= (summable_nat_add_iff 1).2 h
    convert hh using 1
    funext n
    push_cast
    rw [inv_pow,←Real.rpow_natCast,←Real.rpow_neg (by positivity)]
    ring
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>sq_nonneg _) hs]
  exact ENNReal.ofReal_ne_top

lemma shifted_real_lattice_row (u:ℝ)(A:Finset ℤ):
    ∑ k∈A,ENNReal.ofReal ((1+|u-((k:ℝ)+1/2)|)⁻¹^2)≤8*latticeRowConst:=by
  classical
  let p:=u-1/2
  let j:ℤ:=⌊p⌋
  have hfloor:|p-(j:ℝ)|≤1:=by
    unfold j
    rw [abs_le]
    exact ⟨by linarith [Int.floor_le p],by linarith [Int.lt_floor_add_one p]⟩
  have hterm(k:ℤ):((1+|u-((k:ℝ)+1/2)|)⁻¹)^2≤
      4*((1+|(j:ℝ)-k|)⁻¹)^2:=by
    have hdist:|(j:ℝ)-k|≤|p-j|+|p-k|:=by
      have h:=abs_add ((j:ℝ)-p) (p-(k:ℝ))
      rw [show (j:ℝ)-p+(p-(k:ℝ))=(j:ℝ)-k by ring,abs_sub_comm (j:ℝ) p] at h
      exact h
    have hbase:1+|(j:ℝ)-k|≤2*(1+|p-k|):=by linarith [abs_nonneg (p-(k:ℝ))]
    have hEq:u-((k:ℝ)+1/2)=p-k:=by unfold p;ring
    rw [hEq]
    have hp:0<1+|p-k|:=by positivity
    have hjp:0<1+|(j:ℝ)-k|:=by positivity
    have hn:(1+|p-k|)⁻¹≤2*(1+|(j:ℝ)-k|)⁻¹:=by
      simpa only [one_div,div_eq_mul_inv,one_mul] using
        (div_le_div_iff₀ hp hjp).2 (show 1*(1+|(j:ℝ)-k|)≤2*(1+|p-k|) by simpa only [one_mul] using hbase)
    exact (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hn 2).trans_eq (by rw [mul_pow];norm_num)
  let U:=A.filter (fun k=>k≤j)
  let V:=A.filter (fun k=>j<k)
  let f(k:ℤ):ℕ:=(j-k).toNat
  let g(k:ℤ):ℕ:=(k-j).toNat
  have hf: Set.InjOn f (U:Set ℤ):=by intro k hk l hl he;have h1: k≤j:=(Finset.mem_filter.mp hk).2;have h2:l≤j:=(Finset.mem_filter.mp hl).2;unfold f at he;omega
  have hg:Set.InjOn g (V:Set ℤ):=by intro k hk l hl he;have h1:j<k:=(Finset.mem_filter.mp hk).2;have h2:j<l:=(Finset.mem_filter.mp hl).2;unfold g at he;omega
  have hU:∑ k∈U,ENNReal.ofReal ((1+|(j:ℝ)-k|)⁻¹^2)≤latticeRowConst:=by
    calc
      _=∑ k∈U,ENNReal.ofReal ((1+(f k:ℝ))⁻¹^2):=by
        apply sum_congr rfl
        intro k hk
        have hh:j-k≥0:=sub_nonneg.mpr (Finset.mem_filter.mp hk).2
        have he:(f k:ℝ)=(j:ℝ)-k:=by exact_mod_cast Int.toNat_of_nonneg hh
        rw [he,abs_of_nonneg (by exact_mod_cast hh)]
      _≤_:=by
        calc
          _=∑ n∈U.image f,ENNReal.ofReal ((1+(n:ℝ))⁻¹^2):=(Finset.sum_image hf).symm
          _≤_:=ENNReal.sum_le_tsum _
  have hV:∑ k∈V,ENNReal.ofReal ((1+|(j:ℝ)-k|)⁻¹^2)≤latticeRowConst:=by
    calc
      _=∑ k∈V,ENNReal.ofReal ((1+(g k:ℝ))⁻¹^2):=by
        apply sum_congr rfl
        intro k hk
        have hh:k-j≥0:=sub_nonneg.mpr (Finset.mem_filter.mp hk).2.le
        have he:(g k:ℝ)=(k:ℝ)-j:=by exact_mod_cast Int.toNat_of_nonneg hh
        rw [he,abs_sub_comm,abs_of_nonneg (by exact_mod_cast hh)]
      _≤_:=by
        calc
          _=∑ n∈V.image g,ENNReal.ofReal ((1+(n:ℝ))⁻¹^2):=(Finset.sum_image hg).symm
          _≤_:=ENNReal.sum_le_tsum _
  have hCover:U∪V=A:=by
    ext k
    simp only [U,V,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨hk,_⟩|⟨hk,_⟩) <;> exact hk
    · intro hk
      by_cases hh:k≤j
      · exact Or.inl ⟨hk,hh⟩
      · exact Or.inr ⟨hk,lt_of_not_ge hh⟩
  have hD:Disjoint U V:=by apply Finset.disjoint_left.mpr;intro k hk hl;exact (not_lt_of_ge (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2)
  calc
    _≤∑ k∈A,4*ENNReal.ofReal ((1+|(j:ℝ)-k|)⁻¹^2):=by
      apply sum_le_sum
      intro k hk
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (hterm k)
    _≤_:=by
      rw [←mul_sum,←hCover,sum_union hD]
      exact (mul_le_mul_left' (add_le_add hU hV) 4).trans_eq (by ring)

lemma gridWeight_inverse_product (j:ℕ)(q:ℤ×ℤ)(x:E):
    (gridWeight j q x)⁻¹≤
      ((1+|x 0/gridSide j-((q.1:ℝ)+1/2)|)⁻¹)^2*
      ((1+|x 1/gridSide j-((q.2:ℝ)+1/2)|)⁻¹)^2:=by
  let L:=gridSide j
  let a:=|x 0/L-((q.1:ℝ)+1/2)|
  let b:=|x 1/L-((q.2:ℝ)+1/2)|
  let d:=‖x-gridCenter j q‖/L
  have hL:=gridSide_pos j
  have ha:a≤d:=by
    unfold a d
    rw [show x 0/L-((q.1:ℝ)+1/2)=(x 0-gridCenter j q 0)/L by rw [gridCenter_zero];field_simp [(gridSide_pos j).ne'] <;> ring,
       abs_div,abs_of_pos hL]
    exact div_le_div_of_nonneg_right (plane_coord_le_norm (x-gridCenter j q) 0) hL.le
  have hb:b≤d:=by
    unfold b d
    rw [show x 1/L-((q.2:ℝ)+1/2)=(x 1-gridCenter j q 1)/L by rw [gridCenter_one];field_simp [(gridSide_pos j).ne'] <;> ring,
       abs_div,abs_of_pos hL]
    exact div_le_div_of_nonneg_right (plane_coord_le_norm (x-gridCenter j q) 1) hL.le
  have hD:0≤d:=by unfold d;positivity
  have hs:(1+a)*(1+b)≤(1+d)^2:=by nlinarith [mul_le_mul (show 1+a≤1+d by linarith) (show 1+b≤1+d by linarith) (by positivity:0≤1+b) (by positivity:0≤1+d)]
  have ht:((1+a)*(1+b))^2≤((1+d)^2)^2:=pow_le_pow_left₀ (by positivity) hs 2
  unfold gridWeight
  change ((1+d)^4)⁻¹≤((1+a)⁻¹)^2*((1+b)⁻¹)^2
  have h:=inv_anti₀ (by positivity:0<((1+a)*(1+b))^2) ht
  convert h using 1 <;> field_simp <;> ring

/-- Actual reciprocal spatial weights satisfy the dimension-two
uniform lattice budget, including arbitrary real x and all scales. -/
theorem gridWeight_uniform_inverse_sum:
    ∃ C:ℝ≥0∞,C≠∞∧∀ j:ℕ,∀x:E,
      ∑' q:ℤ×ℤ,ENNReal.ofReal ((gridWeight j q x)⁻¹)≤C:=by
  refine ⟨(8*latticeRowConst)^2,by exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (by norm_num) latticeRowConst_finite),fun j x=>?_⟩
  let u:=x 0/gridSide j
  let v:=x 1/gridSide j
  let f(k:ℤ):ℝ≥0∞:=ENNReal.ofReal ((1+|u-((k:ℝ)+1/2)|)⁻¹^2)
  let g(k:ℤ):ℝ≥0∞:=ENNReal.ofReal ((1+|v-((k:ℝ)+1/2)|)⁻¹^2)
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let A:=S.image Prod.fst
  let B:=S.image Prod.snd
  have hsub:S⊆A×ˢB:=fun q hq=>Finset.mem_product.mpr ⟨mem_image_of_mem _ hq,mem_image_of_mem _ hq⟩
  calc
    _≤∑ q∈S,f q.1*g q.2:=sum_le_sum (fun q hq=>by
      unfold f g
      rw [←ENNReal.ofReal_mul (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (gridWeight_inverse_product j q x))
    _≤∑ q∈A×ˢ B,f q.1*g q.2:=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>zero_le _)
    _≤_:=by
      rw [Finset.sum_product]
      have hh: (∑ k∈A,f k)≤8*latticeRowConst:=shifted_real_lattice_row u A
      have hg:(∑ k∈B,g k)≤8*latticeRowConst:=shifted_real_lattice_row v B
      simp_rw [←Finset.mul_sum]
      rw [←Finset.sum_mul,pow_two]
      exact mul_le_mul' hh hg

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationFourierShift -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace Topology
noncomputable section

def shiftL2 (v:E)(f:ActualL2):ActualL2:=
  Lp.compMeasurePreserving (fun x:E=>x+v) (measurePreserving_add_right volume v) f

lemma shiftL2_ae (v:E)(f:ActualL2):shiftL2 v f=ᵐ[volume](fun x=>f (x+v)):=
  Lp.coeFn_compMeasurePreserving _ _
lemma shiftL2_continuous (v:E):Continuous (shiftL2 v):=
  (Lp.isometry_compMeasurePreserving (measurePreserving_add_right volume v)).continuous

def phaseSymbol (v:E):Symbol:=
  ⟨fun x=>cis2pi (-inner ℝ v x),
   (show Continuous (fun x:E=>cis2pi (-inner ℝ v x)) by unfold cis2pi;fun_prop).measurable,
   ⟨1,fun x=>by rw [cis2pi_norm]⟩⟩

def phaseMultiply (v:E)(f:ActualL2):ActualL2:=frequency (phaseSymbol v) f

lemma phaseMultiply_ae (v:E)(f:ActualL2):
    phaseMultiply v f=ᵐ[volume](fun x=>cis2pi (-inner ℝ v x)*f x):=frequency_ae _ _

lemma frequency_add_explicit (m:Symbol)(f g:ActualL2):
    frequency m (f+g)=frequency m f+frequency m g:=by
  apply Lp.ext
  filter_upwards [frequency_ae m (f+g),Lp.coeFn_add f g,frequency_ae m f,frequency_ae m g,
    Lp.coeFn_add (frequency m f) (frequency m g)] with x h1 h2 h3 h4 h5
  rw [h1,h2,h5]
  change m x*(f x+g x)=frequency m f x+frequency m g x
  rw [h3,h4,mul_add]
lemma frequency_smul_explicit (m:Symbol)(c:ℂ)(f:ActualL2):
    frequency m (c•f)=c•frequency m f:=by
  apply Lp.ext
  filter_upwards [frequency_ae m (c•f),Lp.coeFn_smul c f,frequency_ae m f,
    Lp.coeFn_smul c (frequency m f)] with x h1 h2 h3 h4
  rw [h1,h2,h4]
  change m x*(c*f x)=c*frequency m f x
  rw [h3]
  ring

def frequencyLinear (m:Symbol):ActualL2→ₗ[ℂ]ActualL2:=
  {toFun:=frequency m
   map_add':=frequency_add_explicit m
   map_smul':=frequency_smul_explicit m}

lemma frequency_norm_le_explicit (m:Symbol)(A:ℝ)(hm:∀x,‖m x‖≤A)(f:ActualL2):
    ‖frequency m f‖≤A*‖f‖:=by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [frequency_ae m f] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (hm x) (norm_nonneg _)

def phaseMultiplierCLM (v:E):ActualL2→L[ℂ]ActualL2:=
  (frequencyLinear (phaseSymbol v)).mkContinuous 1 (fun f=>by
    change ‖frequency (phaseSymbol v) f‖≤1*‖f‖
    apply frequency_norm_le_explicit
    intro x
    change ‖cis2pi (-inner ℝ v x)‖≤1
    rw [cis2pi_norm])

lemma phaseMultiply_continuous (v:E):Continuous (phaseMultiply v):=(phaseMultiplierCLM v).continuous

/-- Pointwise inverse Fourier translation, using actual Lebesgue
invariance and the true Fourier character. -/
lemma inverse_frequency_shift (h:E→ℂ)(v x:E):
    𝓕⁻ (fun ξ=>h (ξ+v)) x=cis2pi (-inner ℝ v x)*𝓕⁻ h x:=by
  simp only [Real.fourierIntegralInv_eq',smul_eq_mul]
  change (∫ ξ,cis2pi (inner ℝ ξ x)*h (ξ+v))=cis2pi (-inner ℝ v x)*(∫ ξ,cis2pi (inner ℝ ξ x)*h ξ)
  rw [←integral_const_mul]
  rw [←integral_add_right_eq_self (fun ξ:E=>cis2pi (-inner ℝ v x)*(cis2pi (inner ℝ ξ x)*h ξ)) v]
  congr 1
  funext ξ
  rw [inner_add_left,←mul_assoc,←cis2pi_add]
  congr 2
  ring

/-- Actual covariance of the completed L² Fourier isometry under
frequency shift. It is first checked on integrable Schwartz
inputs using inverse compatibility, then extended by genuine
Schwartz density and continuous equality. -/
theorem actual_inverse_shift (v:E)(f:ActualL2):
    FT.symm (shiftL2 v f)=phaseMultiply v (FT.symm f):=by
  have hc:IsClosed {f:ActualL2 | FT.symm (shiftL2 v f)=phaseMultiply v (FT.symm f)}:=
    isClosed_eq (FT.symm.continuous.comp (shiftL2_continuous v)) ((phaseMultiply_continuous v).comp FT.symm.continuous)
  refine (R493.schwartzRange_dense 2).induction_on f hc ?_
  intro q
  obtain ⟨s,hs⟩:=q.property
  change FT.symm (shiftL2 v q)=phaseMultiply v (FT.symm q)
  -- The Schwartz embedding is the actual toLp of the function.
  have hq:(q:ActualL2)=s.toLp 2 volume:=hs.symm
  rw [hq]
  let w:E→ℂ:=fun ξ=>s (ξ+v)
  have hw:Integrable w:=s.integrable.comp_add_right v
  have hw2:MemLp w 2 volume:=(s.memLp 2 volume).comp_measurePreserving (measurePreserving_add_right volume v)
  have hshift:shiftL2 v (s.toLp 2 volume)=hw2.toLp w:=by
    apply Lp.ext
    filter_upwards [shiftL2_ae v (s.toLp 2 volume),hw2.coeFn_toLp,
       (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp (s.coeFn_toLp 2 volume)] with x h1 h2 h3
    rw [h1,h2]
    exact h3
  rw [hshift]
  apply Lp.ext
  filter_upwards [(R493.fupInverse_ae hw hw2).symm,(R493.fupInverse_ae s.integrable (s.memLp 2 volume)).symm,
    phaseMultiply_ae v (FT.symm (s.toLp 2 volume))] with x h1 h2 h3
  change (FT.symm (s.toLp 2 volume)) x=𝓕⁻ (⇑s) x at h2
  rw [h1,h3,h2]
  exact inverse_frequency_shift s v x

/-- Actual pointwise phase Lipschitz constant at every real argument,
proved by the ordinary one-dimensional mean-value theorem. -/
lemma cis2pi_sub_one_le (u:ℝ):‖cis2pi u-1‖≤2*Real.pi*|u|:=by
  have hDer(s:ℝ):HasDerivAt cis2pi (cis2pi s*((2*Real.pi:ℝ):ℂ)*Complex.I) s:=by
    have hr:HasDerivAt (fun x:ℝ=>2*Real.pi*x) (2*Real.pi) s:=by simpa only [id_eq,mul_one] using (hasDerivAt_id s).const_mul (2*Real.pi)
    have hc:=Complex.ofRealCLM.hasDerivAt.scomp s hr
    have h:=(hc.mul_const Complex.I).cexp
    change HasDerivAt (fun x:ℝ=>cis2pi x) _ s
    simpa [cis2pi,mul_assoc,Function.comp_def,Complex.ofRealCLM_apply,Complex.real_smul] using h
  have hh(s:ℝ):‖deriv cis2pi s‖≤2*Real.pi:=by
    rw [(hDer s).deriv,norm_mul,norm_mul,Complex.norm_I,mul_one,cis2pi_norm,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have h:=Convex.norm_image_sub_le_of_norm_deriv_le (fun s _=>(hDer s).differentiableAt)
    (fun s _=>hh s) convex_univ (mem_univ (0:ℝ)) (mem_univ u)
  simpa [cis2pi,Real.norm_eq_abs] using h

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationAngularBandEnergy -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Real Complex
open scoped Classical ENNReal BigOperators RealInnerProductSpace
noncomputable section

def angularSymbol (j:ℕ)(k:Fin (sectorCount j)):Symbol:=
  ⟨fun ξ=>(angularProjectionSymbol (gridSide j) (centerAngle j k) ξ:ℂ),
    Complex.continuous_ofReal.measurable.comp
      ((angularProjectionSymbol_contDiff _ _).continuous.measurable),
    ⟨1,fun ξ=>by rw [Complex.norm_real,Real.norm_eq_abs];unfold angularProjectionSymbol;rw [abs_of_nonneg (angularBase_norm_bound _ _).1];exact (angularBase_norm_bound _ _).2⟩⟩

lemma angularSymbol_norm (j:ℕ)(k:Fin (sectorCount j))(ξ:E):‖angularSymbol j k ξ‖≤1:=by
  change ‖(angularProjectionSymbol (gridSide j) (centerAngle j k) ξ:ℂ)‖≤1
  rw [Complex.norm_real,Real.norm_eq_abs]
  unfold angularProjectionSymbol
  rw [abs_of_nonneg (angularBase_norm_bound _ _).1]
  exact (angularBase_norm_bound _ _).2

lemma angularSymbol_compact (j:ℕ)(k:Fin (sectorCount j)):CompactFrequency (angularSymbol j k):=by
  refine ⟨3,fun ξ hξ=>?_⟩
  have hnorm:3<‖ξ‖:=by simpa [Metric.mem_closedBall,dist_zero_right] using hξ
  change (angularProjectionSymbol (gridSide j) (centerAngle j k) ξ:ℂ)=0
  apply Complex.ofReal_eq_zero.mpr
  by_contra h
  have hn:=angularBase_nonzero_radius h
  rw [(sectorFrame (centerAngle j k)).norm_map] at hn
  exact (not_le_of_gt hnorm) hn.le

def angularActive (j:ℕ)(x:E):Finset (Fin (sectorCount j)):=
  Finset.univ.filter (fun k=>angularProjectionSymbol (gridSide j) (centerAngle j k) x≠0)

lemma sum_sq_active_bound {ι:Type*}[Fintype ι][DecidableEq ι](U:Finset ι)(f:ι→ℝ)(C:ℝ)
    (hC:0≤C)(hbound:∀i,|f i|≤C)(hzero:∀ i,i∉U→f i=0):
    ∑ i:ι,(f i)^2≤(U.card:ℝ)*C^2:=by
  have h:(∑ i:ι,(f i)^2)=∑ i∈U,(f i)^2:=by
    exact (Finset.sum_subset (by simp) (fun i _ hi=>by rw [hzero i hi];norm_num)).symm
  rw [h]
  calc
    _≤∑ i∈U,C^2:=sum_le_sum (fun i _=>by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound i) 2)
    _=_:=by simp [nsmul_eq_mul]

lemma actual_symbol_square_overlap (j:ℕ)(x:E):
    ∑ k:Fin (sectorCount j),(angularProjectionSymbol (gridSide j) (centerAngle j k) x)^2≤108:=by
  let U:=angularActive j x
  have h:=sum_sq_active_bound U (fun k=>angularProjectionSymbol (gridSide j) (centerAngle j k) x)
    1 zero_le_one (fun k=>by dsimp only;unfold angularProjectionSymbol;rw [abs_of_nonneg (angularBase_norm_bound _ _).1];exact (angularBase_norm_bound _ _).2)
    (fun k hn=>by
      dsimp only
      by_contra hz
      exact hn (mem_filter.mpr ⟨mem_univ _,hz⟩))
  refine h.trans ?_
  norm_num
  exact_mod_cast actual_angular_overlap j x

/-- Genuine angular symbol finite-difference square budgets. The
three supports arise from exactly the three sampled frequencies;
the overlap constants are independent of j, direction and step. -/
theorem actual_angular_difference_square:
    ∃ C:ℝ,0<C∧∀j:ℕ,∀x h:E,‖h‖≤1→
      (∑k:Fin (sectorCount j),
        (firstDiff (angularProjectionSymbol (gridSide j) (centerAngle j k)) x h)^2)
         ≤C*(gridSide j)^2*‖h‖^2∧
      (∑k:Fin (sectorCount j),
        (secondDiff (angularProjectionSymbol (gridSide j) (centerAngle j k)) x h)^2)
         ≤C*(gridSide j)^4*‖h‖^4:=by
  obtain ⟨K,hK,HK⟩:=actual_angular_projection_differences
  refine ⟨324*K^2,by positivity,fun j x h hh=>?_⟩
  let U:=angularActive j x∪angularActive j (x+h)
  let V:=U∪angularActive j (x+h+h)
  have hU:U.card≤216:=(Finset.card_union_le _ _).trans (by
    have h0:=actual_angular_overlap j x
    have h1:=actual_angular_overlap j (x+h)
    change (angularActive j x).card≤108 at h0
    change (angularActive j (x+h)).card≤108 at h1
    omega)
  have hV:V.card≤324:=(Finset.card_union_le _ _).trans (by
    have h0:=actual_angular_overlap j (x+h+h)
    change (angularActive j (x+h+h)).card≤108 at h0
    omega)
  let f(k:Fin (sectorCount j)):=angularProjectionSymbol (gridSide j) (centerAngle j k)
  have hz1(k:Fin (sectorCount j))(hk:k∉U):firstDiff (f k) x h=0:=by
    have h0:f k x=0:=by by_contra hh;exact hk (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    have h1:f k (x+h)=0:=by by_contra hh;exact hk (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    simp [firstDiff,h0,h1]
  have hz2(k:Fin (sectorCount j))(hk:k∉V):secondDiff (f k) x h=0:=by
    have hU:k∉U:=fun h=>hk (mem_union.mpr (Or.inl h))
    have h0:f k x=0:=by by_contra hh;exact hU (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    have h1:f k (x+h)=0:=by by_contra hh;exact hU (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    have h2:f k (x+h+h)=0:=by by_contra hh;exact hk (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    simp [secondDiff,h0,h1,h2]
  have h1:=sum_sq_active_bound U (fun k=>firstDiff (f k) x h) (K*gridSide j*‖h‖) (mul_nonneg (mul_nonneg hK.le (gridSide_pos j).le) (norm_nonneg _))
    (fun k=>(HK (gridSide j) (centerAngle j k) (gridSide_ge_one j) x h hh).1) hz1
  have h2:=sum_sq_active_bound V (fun k=>secondDiff (f k) x h) (K*(gridSide j)^2*‖h‖^2) (mul_nonneg (mul_nonneg hK.le (sq_nonneg _)) (sq_nonneg _))
    (fun k=>(HK (gridSide j) (centerAngle j k) (gridSide_ge_one j) x h hh).2) hz2
  have hUc:(U.card:ℝ)≤324:=by exact_mod_cast (show U.card≤324 by omega)
  have hVc:(V.card:ℝ)≤324:=by exact_mod_cast hV
  exact ⟨h1.trans ((mul_le_mul_of_nonneg_right hUc (sq_nonneg (K*gridSide j*‖h‖))).trans_eq (by ring)),
    h2.trans ((mul_le_mul_of_nonneg_right hVc (sq_nonneg (K*(gridSide j)^2*‖h‖^2))).trans_eq (by ring))⟩

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationFiniteLp -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Filter
open scoped Classical ENNReal BigOperators Topology
noncomputable section

/-- Finite L² sum as a representative identity, not pointwise equality. -/
lemma actualL2_coe_sum {ι:Type*}(s:Finset ι)(f:ι→ActualL2):
    (fun x:E=>(∑ i∈s,f i) x)=ᵐ[volume]fun x=>∑ i∈s,f i x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (Lp.coeFn_zero (μ:=(volume:Measure E)) (p:=2) (E:=ℂ))
  | @insert i s hi ih=>
    simp only [sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j∈s,f j),ih] with x h hx
    exact h.trans (congrArg (fun z:ℂ=>f i x+z) hx)

lemma variation_lintegral_of_bounded_limit {X:Type*}[MeasurableSpace X]{μ:Measure X}
    (F:ℕ→X→ℝ≥0∞)(G:X→ℝ≥0∞)(B:ℝ≥0∞)
    (hm:∀ n,Measurable (F n))(ht:∀ᵐ x∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (G x)))
    (hB:∀n,(∫⁻x,F n x∂μ)≤B):
    (∫⁻x,G x∂μ)≤B:=by
  calc
    _=∫⁻ x,liminf (fun n=>F n x) atTop∂μ:=by
      apply lintegral_congr_ae
      filter_upwards [ht] with x hx
      exact hx.liminf_eq.symm
    _≤liminf (fun n=>(∫⁻ x,F n x∂μ)) atTop:=lintegral_liminf_le hm
    _≤B:=by
      have h:=liminf_le_liminf (f:=atTop) (Eventually.of_forall hB)
      simpa using h


end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationTwistedDifferences -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Real Complex Filter
open scoped Classical ENNReal BigOperators RealInnerProductSpace Topology
noncomputable section

def centeredPhase (v c x:E):ℂ:=cis2pi (-inner ℝ v (x-c))
def twistedShift (v c:E)(f:ActualL2):ActualL2:=(cis2pi (inner ℝ v c))•shiftL2 v f
def twistDiff1 (v c:E)(f:ActualL2):ActualL2:=twistedShift v c f-f
def twistDiff2 (v c:E)(f:ActualL2):ActualL2:=twistedShift ((2:ℝ)•v) c f-(2:ℂ)•twistedShift v c f+f

lemma twistedShift_ae (v c:E)(f:ActualL2):
    twistedShift v c f=ᵐ[volume](fun ξ=>cis2pi (inner ℝ v c)*f (ξ+v)):=by
  unfold twistedShift
  filter_upwards [Lp.coeFn_smul (cis2pi (inner ℝ v c)) (shiftL2 v f),shiftL2_ae v f] with x h1 h2
  rw [h1]
  change cis2pi (inner ℝ v c)*shiftL2 v f x=_
  rw [h2]
lemma twistDiff1_ae (v c:E)(f:ActualL2):
    twistDiff1 v c f=ᵐ[volume](fun ξ=>cis2pi (inner ℝ v c)*f (ξ+v)-f ξ):=by
  unfold twistDiff1
  filter_upwards [Lp.coeFn_sub (twistedShift v c f) f,twistedShift_ae v c f] with x h1 h2
  rw [h1]
  change twistedShift v c f x-f x=_
  rw [h2]
lemma twistDiff2_ae (v c:E)(f:ActualL2):
    twistDiff2 v c f=ᵐ[volume](fun ξ=>(cis2pi (inner ℝ v c))^2*f (ξ+v+v)-
      2*cis2pi (inner ℝ v c)*f (ξ+v)+f ξ):=by
  unfold twistDiff2
  filter_upwards [Lp.coeFn_add (twistedShift ((2:ℝ)•v) c f-(2:ℂ)•twistedShift v c f) f,
    Lp.coeFn_sub (twistedShift ((2:ℝ)•v) c f) ((2:ℂ)•twistedShift v c f),
    Lp.coeFn_smul (2:ℂ) (twistedShift v c f),twistedShift_ae ((2:ℝ)•v) c f,twistedShift_ae v c f] with x h1 h2 h3 h4 h5
  rw [h1]
  change (twistedShift ((2:ℝ)•v) c f-(2:ℂ)•twistedShift v c f) x+f x=_
  rw [h2]
  change twistedShift ((2:ℝ)•v) c f x-((2:ℂ)•twistedShift v c f) x+f x=_
  rw [h3]
  change twistedShift ((2:ℝ)•v) c f x-2*twistedShift v c f x+f x=_
  rw [h4,h5,real_inner_smul_left,show (2:ℝ)*inner ℝ v c=inner ℝ v c+inner ℝ v c from by ring,
    cis2pi_add,show (2:ℝ)•v=v+v from two_smul ℝ v]
  simp [add_assoc,pow_two,mul_assoc]

lemma inverse_twistedShift_ae (v c:E)(f:ActualL2):
    FT.symm (twistedShift v c f)=ᵐ[volume](fun x=>centeredPhase v c x*(FT.symm f) x):=by
  unfold twistedShift
  rw [map_smul,actual_inverse_shift]
  filter_upwards [Lp.coeFn_smul (cis2pi (inner ℝ v c)) (phaseMultiply v (FT.symm f)),
    phaseMultiply_ae v (FT.symm f)] with x h1 h2
  rw [h1]
  change cis2pi (inner ℝ v c)*phaseMultiply v (FT.symm f) x=_
  rw [h2,←mul_assoc,←cis2pi_add,centeredPhase,inner_sub_right]
  congr 2
  ring

lemma inverse_twistDiff1_ae (v c:E)(f:ActualL2):
    FT.symm (twistDiff1 v c f)=ᵐ[volume](fun x=>(centeredPhase v c x-1)*(FT.symm f) x):=by
  unfold twistDiff1
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (FT.symm (twistedShift v c f)) (FT.symm f),inverse_twistedShift_ae v c f] with x h1 h2
  rw [h1]
  change FT.symm (twistedShift v c f) x-FT.symm f x=_
  rw [h2]
  ring
lemma inverse_twistDiff2_ae (v c:E)(f:ActualL2):
    FT.symm (twistDiff2 v c f)=ᵐ[volume](fun x=>(centeredPhase v c x-1)^2*(FT.symm f) x):=by
  unfold twistDiff2
  rw [map_add,map_sub,map_smul]
  filter_upwards [Lp.coeFn_add (FT.symm (twistedShift ((2:ℝ)•v) c f)-(2:ℂ)•FT.symm (twistedShift v c f)) (FT.symm f),
    Lp.coeFn_sub (FT.symm (twistedShift ((2:ℝ)•v) c f)) ((2:ℂ)•FT.symm (twistedShift v c f)),
    Lp.coeFn_smul (2:ℂ) (FT.symm (twistedShift v c f)),inverse_twistedShift_ae ((2:ℝ)•v) c f,inverse_twistedShift_ae v c f] with x h1 h2 h3 h4 h5
  rw [h1]
  change (FT.symm (twistedShift ((2:ℝ)•v) c f)-(2:ℂ)•FT.symm (twistedShift v c f)) x+FT.symm f x=_
  rw [h2]
  change FT.symm (twistedShift ((2:ℝ)•v) c f) x-((2:ℂ)•FT.symm (twistedShift v c f)) x+FT.symm f x=_
  rw [h3]
  change FT.symm (twistedShift ((2:ℝ)•v) c f) x-2*FT.symm (twistedShift v c f) x+FT.symm f x=_
  rw [h4,h5]
  have hphase:centeredPhase ((2:ℝ)•v) c x=(centeredPhase v c x)^2:=by
    unfold centeredPhase
    rw [real_inner_smul_left,show -((2:ℝ)*inner ℝ v (x-c))=-inner ℝ v (x-c)+(-inner ℝ v (x-c)) by ring,cis2pi_add,pow_two]
  rw [hphase]
  ring

lemma axis_centeredPhase_bound (j:ℕ)(q:ℤ×ℤ){x:E}(hx:x∈gridSquare j q)(i:Fin 2)(t:ℝ):
    ‖centeredPhase (t•axis i) (gridCenter j q) x-1‖≤(2*Real.pi)*|t| *gridSide j:=by
  unfold centeredPhase
  rw [real_inner_smul_left,real_inner_comm (x-gridCenter j q) (axis i),axis_inner]
  change ‖cis2pi (-(t*((x i)-gridCenter j q i)))-1‖≤_
  refine (cis2pi_sub_one_le _).trans ?_
  rw [abs_neg,abs_mul]
  have hhalf:gridSide j/2≤gridSide j:=div_le_self (gridSide_pos j).le (by norm_num)
  have hbd:= (gridCenter_coord_bound j q hx i).trans hhalf
  calc
    _≤(2*Real.pi)*(|t| *gridSide j):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbd (abs_nonneg t)) (mul_nonneg (by norm_num:0≤(2:ℝ)) Real.pi_pos.le)
    _=_:=by ring

def gridSupported (j:ℕ)(q:ℤ×ℤ)(f:ActualL2):Prop:=∀ᵐ x∂(volume:Measure E),x∉gridSquare j q→f x=0

lemma twistDiff1_grid_energy (j:ℕ)(q:ℤ×ℤ)(f:ActualL2)(hf:gridSupported j q f)(i:Fin 2)(t:ℝ):
    ‖twistDiff1 (t•axis i) (gridCenter j q) (FT f)‖≤(2*Real.pi)*|t| *gridSide j*‖f‖:=by
  rw [←FT.symm.norm_map]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [inverse_twistDiff1_ae (t•axis i) (gridCenter j q) (FT f),hf] with x hx hfx
  rw [FT.symm_apply_apply] at hx
  rw [hx,norm_mul]
  by_cases hh:x∈gridSquare j q
  · exact mul_le_mul_of_nonneg_right (axis_centeredPhase_bound j q hh i t) (norm_nonneg _)
  · simp [hfx hh]

lemma twistDiff2_grid_energy (j:ℕ)(q:ℤ×ℤ)(f:ActualL2)(hf:gridSupported j q f)(i:Fin 2)(t:ℝ):
    ‖twistDiff2 (t•axis i) (gridCenter j q) (FT f)‖≤((2*Real.pi)*|t| *gridSide j)^2*‖f‖:=by
  rw [←FT.symm.norm_map]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [inverse_twistDiff2_ae (t•axis i) (gridCenter j q) (FT f),hf] with x hx hfx
  rw [FT.symm_apply_apply] at hx
  rw [hx,norm_mul,norm_pow]
  by_cases hh:x∈gridSquare j q
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (axis_centeredPhase_bound j q hh i t) 2) (norm_nonneg _)
  · simp [hfx hh]

/-- Exact finite-difference product rule with the *centered*
frequency shift. All factors are actual L² representatives:
the twisting phase is attached to H, never to the symbol. -/
lemma twistDiff2_frequency_product (j:ℕ)(k:Fin (sectorCount j))(v c:E)(f:ActualL2):
    twistDiff2 v c (frequency (angularSymbol j k) f)=ᵐ[volume] fun ξ=>
        (angularProjectionSymbol (gridSide j) (centerAngle j k) (ξ+v+v):ℂ)*twistDiff2 v c f ξ+
        (2:ℂ)*(firstDiff (angularProjectionSymbol (gridSide j) (centerAngle j k)) (ξ+v) v:ℂ)*twistDiff1 v c f ξ+
        (secondDiff (angularProjectionSymbol (gridSide j) (centerAngle j k)) ξ v:ℂ)*f ξ:=by
  let m:=angularSymbol j k
  have h0:=frequency_ae m f
  have h1:∀ᵐ ξ∂(volume:Measure E),frequency m f (ξ+v)=m (ξ+v)*f (ξ+v):=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp h0
  have h2:∀ᵐ ξ∂(volume:Measure E),frequency m f (ξ+v+v)=m (ξ+v+v)*f (ξ+v+v):=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp h1
  filter_upwards [twistDiff2_ae v c (frequency m f),twistDiff2_ae v c f,twistDiff1_ae v c f,h0,h1,h2] with ξ hA hB hC h0' h1' h2'
  rw [hA,hB,hC,h0',h1',h2']
  unfold firstDiff secondDiff
  simp only [m,angularSymbol,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationWeightedProjection -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Real Complex Filter
open scoped Classical ENNReal BigOperators FourierTransform RealInnerProductSpace Topology
noncomputable section

def angularProject (j:ℕ)(k:Fin (sectorCount j))(f:ActualL2):ActualL2:=T (angularSymbol j k) f

@[fun_prop] lemma angularProject_measurable (j:ℕ)(k:Fin (sectorCount j))(f:ActualL2):
    Measurable (angularProject j k f):=(Lp.stronglyMeasurable (angularProject j k f)).measurable

lemma angular_three_term_norm_square (a b c:ℂ):
    ‖a+b+c‖^2≤3*(‖a‖^2+‖b‖^2+‖c‖^2):=by
  have h:‖a+b+c‖≤‖a‖+‖b‖+‖c‖:=(norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
  have h2:=pow_le_pow_left₀ (norm_nonneg _) h 2
  exact h2.trans (by nlinarith [sq_nonneg (‖a‖-‖b‖),sq_nonneg (‖a‖-‖c‖),sq_nonneg (‖b‖-‖c‖)])

lemma axis_norm_one (i:Fin 2):‖axis i‖=1:=by unfold axis;rw [EuclideanSpace.norm_single];norm_num

/-- Actual second difference energy.  Both symbol difference
budgets and test-function difference budgets were established
above; the product rule is the exact twisted Fourier rule. -/
theorem actual_angular_twisted_energy :
    ∃ C:ℝ,0<C∧∀j:ℕ,∀q:ℤ×ℤ,∀f:ActualL2,gridSupported j q f→∀i:Fin 2,∀t:ℝ,|t|≤1→
      ∑ k:Fin (sectorCount j),
        ‖twistDiff2 (t•axis i) (gridCenter j q) (frequency (angularSymbol j k) (FT f))‖^2
        ≤C*(gridSide j)^4*|t|^4*‖f‖^2:=by
  obtain ⟨D,hD,HD⟩:=actual_angular_difference_square
  let C:=3*(108*(2*Real.pi)^4+4*D*(2*Real.pi)^2+D)
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,fun j q f hf i t ht=>?_⟩
  let L:=gridSide j
  let v:=t•axis i
  let c:=gridCenter j q
  let F:=FT f
  let F1:=twistDiff1 v c F
  let F2:=twistDiff2 v c F
  let Q(k:Fin (sectorCount j)):=twistDiff2 v c (frequency (angularSymbol j k) F)
  have hv:‖v‖=|t|:=by unfold v;rw [norm_smul,Real.norm_eq_abs,axis_norm_one,mul_one]
  have hv1:‖v‖≤1:=by rw [hv];exact ht
  have hPoint:∀ᵐ ξ∂(volume:Measure E),
      ∑ k:Fin (sectorCount j),‖Q k ξ‖^2≤
      3*(108*‖F2 ξ‖^2+4*D*L^2*|t|^2*‖F1 ξ‖^2+D*L^4*|t|^4*‖F ξ‖^2):=by
    have hProd:∀ᵐ ξ∂(volume:Measure E),∀ k:Fin (sectorCount j),
        Q k ξ=(angularProjectionSymbol L (centerAngle j k) (ξ+v+v):ℂ)*F2 ξ+
        (2:ℂ)*(firstDiff (angularProjectionSymbol L (centerAngle j k)) (ξ+v) v:ℂ)*F1 ξ+
        (secondDiff (angularProjectionSymbol L (centerAngle j k)) ξ v:ℂ)*F ξ:=
      ae_all_iff.mpr (fun k=>twistDiff2_frequency_product j k v c F)
    filter_upwards [hProd] with ξ hξ
    have h0:=actual_symbol_square_overlap j (ξ+v+v)
    have h1:∑k:Fin (sectorCount j),(firstDiff (angularProjectionSymbol L (centerAngle j k)) (ξ+v) v)^2≤
        D*L^2*|t|^2:=by simpa [L,hv] using (HD j (ξ+v) v hv1).1
    have h2:∑k:Fin (sectorCount j),(secondDiff (angularProjectionSymbol L (centerAngle j k)) ξ v)^2≤
        D*L^4*|t|^4:=by simpa [L,hv] using (HD j ξ v hv1).2
    calc
      _≤∑ k:Fin (sectorCount j),3*((angularProjectionSymbol L (centerAngle j k) (ξ+v+v))^2*‖F2 ξ‖^2+
          4*(firstDiff (angularProjectionSymbol L (centerAngle j k)) (ξ+v) v)^2*‖F1 ξ‖^2+
          (secondDiff (angularProjectionSymbol L (centerAngle j k)) ξ v)^2*‖F ξ‖^2):=by
        apply sum_le_sum
        intro k hk
        rw [hξ k]
        have h:=angular_three_term_norm_square
          ((angularProjectionSymbol L (centerAngle j k) (ξ+v+v):ℂ)*F2 ξ)
          ((2:ℂ)*(firstDiff (angularProjectionSymbol L (centerAngle j k)) (ξ+v) v:ℂ)*F1 ξ)
          ((secondDiff (angularProjectionSymbol L (centerAngle j k)) ξ v:ℂ)*F ξ)
        norm_num [norm_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,mul_assoc] at h ⊢
        nlinarith only [h]
      _≤_:=by
        simp only [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
        have h14:4*(∑ k:Fin (sectorCount j),(firstDiff (angularProjectionSymbol L (centerAngle j k)) (ξ+v) v)^2)≤
            4*D*L^2*|t|^2:=
          (mul_le_mul_of_nonneg_left h1 (by norm_num:0≤(4:ℝ))).trans_eq (by ring)
        exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h0 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right h14 (sq_nonneg _)))
          (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))) (by norm_num:0≤(3:ℝ))
  have hInt:∑ k:Fin (sectorCount j),‖Q k‖^2≤
      3*(108*‖F2‖^2+4*D*L^2*|t|^2*‖F1‖^2+D*L^4*|t|^4*‖F‖^2):=by
    simp_rw [l2_energy]
    rw [←integral_finset_sum _ (fun k _=>l2_energy_integrable (Q k))]
    have hR:Integrable (fun ξ:E=>3*(108*‖F2 ξ‖^2+4*D*L^2*|t|^2*‖F1 ξ‖^2+D*L^4*|t|^4*‖F ξ‖^2)):=
      (((l2_energy_integrable F2).const_mul 108).add ((l2_energy_integrable F1).const_mul (4*D*L^2*|t|^2))).add
        ((l2_energy_integrable F).const_mul (D*L^4*|t|^4)) |>.const_mul 3
    refine (integral_mono_ae (integrable_finset_sum _ (fun k _=>l2_energy_integrable (Q k))) hR hPoint).trans_eq ?_
    rw [integral_const_mul,integral_add,integral_add,integral_const_mul,integral_const_mul,integral_const_mul]
    all_goals try exact (l2_energy_integrable _).const_mul _
    exact ((l2_energy_integrable F2).const_mul 108).add ((l2_energy_integrable F1).const_mul (4*D*L^2*|t|^2))
  have hF1:=pow_le_pow_left₀ (norm_nonneg _) (twistDiff1_grid_energy j q f hf i t) 2
  have hF2:=pow_le_pow_left₀ (norm_nonneg _) (twistDiff2_grid_energy j q f hf i t) 2
  have hNorm:‖F‖=‖f‖:=FT.norm_map _
  refine hInt.trans ?_
  rw [hNorm]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
     (mul_le_mul_of_nonneg_left hF2 (by norm_num))
     (mul_le_mul_of_nonneg_left hF1 (by positivity))) (le_refl _)) (by norm_num:0≤(3:ℝ))).trans_eq ?_
  unfold C L
  ring

lemma cis_centered_hasDeriv (d:ℝ):
    HasDerivAt (fun t:ℝ=>cis2pi (-t*d)) (((-(2*Real.pi*d):ℝ):ℂ)*Complex.I) 0:=by
  have h1:HasDerivAt (fun t:ℝ=>-(2*Real.pi*d)*t) (-(2*Real.pi*d)) 0:=by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (-(2*Real.pi*d))
  have h2:=Complex.ofRealCLM.hasDerivAt.scomp (0:ℝ) h1
  have h3:=((h2.mul_const Complex.I).cexp)
  convert h3 using 1
  · funext t;unfold cis2pi;simp only [Function.comp_apply,Complex.ofRealCLM_apply];congr 2;ring
  · simp

lemma tStep_pos (n:ℕ):0<1/((n:ℝ)+1):=by positivity

lemma centered_phase_quotient_limit (i:Fin 2)(c x:E):
    Tendsto (fun n:ℕ=>((1/((n:ℝ)+1)):ℝ)⁻¹•
      (centeredPhase ((1/((n:ℝ)+1):ℝ)•axis i) c x-1)) atTop
      (𝓝 (((( -(2*Real.pi*(x i-c i))):ℝ):ℂ)*Complex.I)):=by
  let d:=x i-c i
  let τ(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have ht:Tendsto τ atTop (𝓝[≠] (0:ℝ)):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,Eventually.of_forall (fun n=>show τ n∈{0}ᶜ from (tStep_pos n).ne')⟩
    simpa [τ,one_div] using tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop))
  have hDer:=cis_centered_hasDeriv d
  have h:=hDer.tendsto_slope_zero.comp ht
  convert h using 1
  funext n
  unfold centeredPhase d τ
  rw [real_inner_smul_left,real_inner_comm (x-c) (axis i),axis_inner]
  simp [cis2pi,smul_eq_mul,Function.comp_apply] <;> ring

/-- The original fourth moment weight is obtained by Fatou of
actual second differences, not an assumption of differentiability
of arbitrary physical L² data. -/
theorem actual_angular_fourth_moment :
    ∃ C:ℝ,0<C∧∀j:ℕ,∀q:ℤ×ℤ,∀f:ActualL2,gridSupported j q f→∀i:Fin 2,
      (∫⁻ x,∑k:Fin (sectorCount j),
        ENNReal.ofReal ((|x i-gridCenter j q i|/gridSide j)^4*‖angularProject j k f x‖^2))
         ≤ENNReal.ofReal C*energy volume f:=by
  obtain ⟨C,hC,H⟩:=actual_angular_twisted_energy
  refine ⟨C,hC,fun j q f hf i=>?_⟩
  let L:=gridSide j
  let c:=gridCenter j q
  let τ(n:ℕ):ℝ:=1/((n:ℝ)+1)
  let F(n:ℕ)(x:E):ℝ≥0∞:=∑k:Fin (sectorCount j),
      ENNReal.ofReal ((‖(τ n)⁻¹•(centeredPhase ((τ n)•axis i) c x-1)‖/L)^4*‖angularProject j k f x‖^2)
  let G(x:E):ℝ≥0∞:=∑k:Fin (sectorCount j),
      ENNReal.ofReal (((2*Real.pi)*|x i-c i|/L)^4*‖angularProject j k f x‖^2)
  have hPoint(x:E):Tendsto (fun n=>F n x) atTop (𝓝 (G x)):=by
    apply tendsto_finset_sum
    intro k hk
    have h:=centered_phase_quotient_limit i c x
    have hn:‖((-(2*Real.pi*(x i-c i)):ℝ):ℂ)*Complex.I‖=(2*Real.pi)*|x i-c i|:=by
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_pos (by positivity)]
    rw [←hn]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((h.norm.div_const L).pow 4).mul tendsto_const_nhds)
  have hMeas(n:ℕ):Measurable (F n):=by unfold F;apply Finset.measurable_sum;intro k hk;unfold centeredPhase cis2pi;fun_prop
  have hInt(n:ℕ):(∫⁻ x,F n x)≤ENNReal.ofReal C*energy volume f:=by
    have ht:0<τ n:=tStep_pos n
    have ht1:|τ n|≤1:=by rw [abs_of_pos ht];unfold τ;exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hn:=H j q f hf i (τ n) ht1
    have hterm(k:Fin (sectorCount j)):
        (∫⁻ x,ENNReal.ofReal ((‖(τ n)⁻¹•(centeredPhase ((τ n)•axis i) c x-1)‖/L)^4*
          ‖angularProject j k f x‖^2))=
          ENNReal.ofReal (‖twistDiff2 ((τ n)•axis i) c (frequency (angularSymbol j k) (FT f))‖^2/
            (L^4*(τ n)^4)):=by
      let Q:=twistDiff2 ((τ n)•axis i) c (frequency (angularSymbol j k) (FT f))
      have hAE:=inverse_twistDiff2_ae ((τ n)•axis i) c (frequency (angularSymbol j k) (FT f))
      change ∀ᵐ x∂volume,FT.symm Q x=(centeredPhase ((τ n)•axis i) c x-1)^2*angularProject j k f x at hAE
      have he:∀ᵐ x∂volume, ENNReal.ofReal ((‖(τ n)⁻¹•(centeredPhase ((τ n)•axis i) c x-1)‖/L)^4*‖angularProject j k f x‖^2)=
          ENNReal.ofReal ((L^4*(τ n)^4)⁻¹)*ENNReal.ofReal (‖FT.symm Q x‖^2):=by
        filter_upwards [hAE] with x hx
        rw [hx,norm_mul,norm_pow,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),
          ←ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
        congr 1
        field_simp [(gridSide_pos j).ne',ht.ne']
        ring
      have hm:Measurable (fun x:E=>ENNReal.ofReal (‖FT.symm Q x‖^2)):=
        ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable (FT.symm Q)).measurable.norm.pow_const 2)
      rw [lintegral_congr_ae he,lintegral_const_mul _ hm]
      change ENNReal.ofReal ((L^4*(τ n)^4)⁻¹)*energy volume (FT.symm Q)=_
      rw [energy_l2,FT.symm.norm_map,←ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity))]
      congr 1
      ring
    unfold F
    rw [lintegral_finset_sum]
    · simp_rw [hterm]
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
      rw [energy_l2,←ENNReal.ofReal_mul hC.le]
      apply ENNReal.ofReal_le_ofReal
      rw [←sum_div]
      have hden:0<L^4*(τ n)^4:=mul_pos (pow_pos (gridSide_pos j) _) (pow_pos ht _)
      apply (div_le_iff₀ hden).2
      rw [abs_of_pos ht] at hn
      exact hn.trans_eq (by unfold L;ring)
    · intro k hk
      unfold centeredPhase cis2pi
      exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hLim:=variation_lintegral_of_bounded_limit F G _ hMeas (Eventually.of_forall hPoint) hInt
  refine (lintegral_mono (fun x=>?_)).trans hLim
  apply sum_le_sum
  intro k hk
  apply ENNReal.ofReal_le_ofReal
  have h:|x i-c i|/L≤(2*Real.pi)*|x i-c i|/L:=by
    apply (div_le_div_iff_of_pos_right (gridSide_pos j)).2
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (gridSide_pos j).le) h 4) (sq_nonneg _)

/-- Literal weighted angular projection square estimate of Lemma
2.3 (first half), using exact symbols and actual L² h supported
on the exact half-open square. -/
theorem actual_angular_weighted_L2:
    ∃ C:ℝ,0<C∧∀j:ℕ,∀q:ℤ×ℤ,∀f:ActualL2,gridSupported j q f→
      ∑k:Fin (sectorCount j),∫⁻x,ENNReal.ofReal (gridWeight j q x*‖angularProject j k f x‖^2)
        ≤ENNReal.ofReal C*energy volume f:=by
  obtain ⟨K,hK,HK⟩:=actual_angular_fourth_moment
  refine ⟨81*(108+2*K),by positivity,fun j q f hf=>?_⟩
  have h0:∑k:Fin (sectorCount j),energy volume (angularProject j k f)≤ENNReal.ofReal 108*energy volume f:=by
    have hpoint(x:E):∑k:Fin (sectorCount j),‖angularSymbol j k x‖^2≤108:=by
      simpa only [angularSymbol,Complex.norm_real,Real.norm_eq_abs,sq_abs] using actual_symbol_square_overlap j x
    have h:=frequency_energy_bound (angularSymbol j) hpoint f
    simp_rw [energy_l2,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
    rw [←ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h
  have h1:=HK j q f hf 0
  have h2:=HK j q f hf 1
  have hMeas(k:Fin (sectorCount j)):Measurable (fun x:E=>ENNReal.ofReal (gridWeight j q x*‖angularProject j k f x‖^2)):=
    ENNReal.measurable_ofReal.comp ((gridWeight_measurable j q).mul ((Lp.stronglyMeasurable (angularProject j k f)).measurable.norm.pow_const 2))
  rw [←lintegral_finset_sum _ (fun k _=>hMeas k)]
  calc
    _≤∫⁻x,(81:ℝ≥0∞)*( (∑k:Fin (sectorCount j),ENNReal.ofReal (‖angularProject j k f x‖^2))+
         (∑k:Fin (sectorCount j),ENNReal.ofReal ((|x 0-gridCenter j q 0|/gridSide j)^4*‖angularProject j k f x‖^2))+
         (∑k:Fin (sectorCount j),ENNReal.ofReal ((|x 1-gridCenter j q 1|/gridSide j)^4*‖angularProject j k f x‖^2))):=by
      apply lintegral_mono
      intro x
      dsimp only
      rw [←sum_add_distrib,←sum_add_distrib,Finset.mul_sum]
      apply sum_le_sum
      intro k hk
      have h81:(81:ℝ≥0∞)=ENNReal.ofReal (81:ℝ):=by norm_num
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
        h81,←ENNReal.ofReal_mul (by norm_num:0≤(81:ℝ))]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (gridWeight_polynomial_bound j q x) (sq_nonneg _))
        |>.trans_eq (by ring))
    _≤_:=by
      rw [lintegral_const_mul _ (by fun_prop),lintegral_add_left (by fun_prop),lintegral_add_left (by fun_prop),
        lintegral_finset_sum _ (fun k _=>by exact ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable (angularProject j k f)).measurable.norm.pow_const 2))]
      refine (mul_le_mul_left' (add_le_add (add_le_add h0 h1) h2) _).trans_eq ?_
      rw [←add_mul,←add_mul,←ENNReal.ofReal_add (by norm_num) hK.le,←ENNReal.ofReal_add (by positivity) hK.le,
        ←mul_assoc,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
      congr 1;ring

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationLemma23 -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Real
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Literal two simultaneous weighted angular estimates (5), original
Lemma 2.3. One constant works for every ordinary physical square,
every scale, every supported true L² function and every physical point.
The two bounds are each derived from the actual fixed smooth symbols. -/
theorem manuscript_lemma23 :
    ∃ C:ℝ,0<C∧
      (∀j:ℕ,∀q:ℤ×ℤ,∀f:ActualL2,gridSupported j q f→
        ∑ k:Fin (sectorCount j),∫⁻ x,ENNReal.ofReal (gridWeight j q x*‖angularProject j k f x‖^2)
          ≤ENNReal.ofReal C*energy volume f) ∧
      (∀j:ℕ,∀x:E,∑' q:ℤ×ℤ,ENNReal.ofReal ((gridWeight j q x)⁻¹)≤ENNReal.ofReal C):=by
  obtain ⟨A,hA,HA⟩:=actual_angular_weighted_L2
  obtain ⟨B,hB,HB⟩:=gridWeight_uniform_inverse_sum
  let C:=A+B.toReal+1
  have hBn:0≤B.toReal:=ENNReal.toReal_nonneg
  have hC:0<C:=by unfold C;linarith
  have hAC:A≤C:=by unfold C;linarith
  have hBC:B.toReal≤C:=by unfold C;linarith
  refine ⟨C,hC,fun j q f hf=>?_,fun j x=>?_⟩
  · exact (HA j q f hf).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hAC) _)
  · refine (HB j x).trans ?_
    rw [←ENNReal.ofReal_toReal hB]
    exact ENNReal.ofReal_le_ofReal hBC

end
end PlanarFourier

