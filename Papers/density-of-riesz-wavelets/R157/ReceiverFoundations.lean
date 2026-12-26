import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import R157.CenteredResidues
import R157.DilationMeasure
import R157.SharpShearFull
namespace R157
open Set Filter Real Finset MeasureTheory UnitAddTorus
open scoped ENNReal Topology BigOperators ComplexConjugate FourierTransform
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}
abbrev Torus (d:ℕ):=UnitAddTorus (Fin d)
def torusReduction (x:X d):Torus d:=fun i=>(x i:UnitAddCircle)
lemma torusReduction_measurable :Measurable (@torusReduction d):=
  Measurable.of_eval (fun i=>AddCircle.measurable_mk'.comp (coord_measurable i))
lemma torusReduction_lattice (x:X d)(k:ZVec d):torusReduction (x+latticeVec k)=torusReduction x:=by
  funext i
  change ((x i+(k i:ℝ):ℝ):UnitAddCircle)=(x i:UnitAddCircle)
  rw [AddCircle.coe_add,show ((k i:ℝ):UnitAddCircle)=0 from (AddCircle.coe_eq_zero_iff 1).2 ⟨k i,by simp⟩,add_zero]
lemma torusReduction_residue (x:X d):torusReduction (residue x)=torusReduction x:=by
  rw [residue,sub_eq_add_neg,←latticeVec_neg,torusReduction_lattice]

def latticeChar (k:ZVec d)(x:X d):ℂ:=mFourier (-k) (torusReduction x)
lemma latticeChar_measurable (k:ZVec d):Measurable (latticeChar k):=(mFourier (-k)).continuous.measurable.comp torusReduction_measurable
lemma latticeChar_periodic (k l:ZVec d)(x:X d):latticeChar k (x+latticeVec l)=latticeChar k x:=by unfold latticeChar; rw [torusReduction_lattice]
lemma latticeChar_residue (k:ZVec d)(x:X d):latticeChar k (residue x)=latticeChar k x:=by unfold latticeChar; rw [torusReduction_residue]
lemma latticeChar_norm (k:ZVec d)(x:X d):‖latticeChar k x‖=1:=by
  simp only [latticeChar,mFourier,ContinuousMap.coe_mk,norm_prod,fourier_apply,Circle.norm_coe,Finset.prod_const_one]
lemma latticeChar_exp (k:ZVec d)(x:X d):
    latticeChar k x=Complex.exp (- (2*Real.pi*Complex.I)*(∑i:Fin d,(k i:ℂ)*(x i:ℂ))) :=by
  simp only [latticeChar,mFourier,ContinuousMap.coe_mk,torusReduction,Pi.neg_apply,fourier_coe_apply,
    Int.cast_neg,Complex.ofReal_one,div_one]
  rw [←Complex.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

abbrev FreqL2 (d:ℕ):=MeasureTheory.Lp ℂ 2 (volume:Measure (X d))
def actualFourier (d:ℕ):FreqL2 d ≃ₗᵢ[ℂ]FreqL2 d:=MeasureTheory.Lp.fourierTransformₗᵢ (X d) ℂ
lemma actualFourier_norm (f:FreqL2 d):‖actualFourier d f‖=‖f‖:=(actualFourier d).norm_map _

end
end R157
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 900000
variable {α β:Type*}[MeasurableSpace α][MeasurableSpace β]
variable {μ:Measure α}{ν:Measure β}

/-- A measurable embedding which pushes one measure onto the other
induces a genuine onto L² isometry, even if its range omits a null set. -/
theorem measureEmbedding_L2_surjective {f:α→β}(hf:MeasurableEmbedding f)(hμ:MeasurePreserving f μ ν):
    Function.Surjective (Lp.compMeasurePreservingₗᵢ ℂ (E:=ℂ) (p:=2) f hμ):=by
  intro g
  let g0:=(Lp.aestronglyMeasurable g).mk g
  have hg0:Measurable g0:=(Lp.aestronglyMeasurable g).measurable_mk
  obtain ⟨h,hh,he⟩:=hf.exists_measurable_extend hg0 (fun _=>inferInstance)
  have hMem:MemLp h 2 ν:=by
    rw [←hμ.map_eq,hf.memLp_map_measure_iff,he]
    exact (Lp.memLp g).ae_eq (Lp.aestronglyMeasurable g).ae_eq_mk
  refine ⟨hMem.toLp h,?_⟩
  apply Lp.ext
  change Lp.compMeasurePreserving f hμ (hMem.toLp h)=ᵐ[μ] g
  rw [Lp.toLp_compMeasurePreserving]
  exact ((hMem.comp_measurePreserving hμ).coeFn_toLp.trans (EventuallyEq.of_eq he)).trans
    ((Lp.aestronglyMeasurable g).ae_eq_mk.symm)

def measureEmbedding_L2_equiv {f:α→β}(hf:MeasurableEmbedding f)(hμ:MeasurePreserving f μ ν):
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ:=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ f hμ) (measureEmbedding_L2_surjective hf hμ)

lemma measureEmbedding_L2_equiv_apply {f:α→β}(hf:MeasurableEmbedding f)(hμ:MeasurePreserving f μ ν)(g:Lp ℂ 2 ν):
    measureEmbedding_L2_equiv hf hμ g=ᵐ[μ] fun x=>g (f x):=
  Lp.coeFn_compMeasurePreserving g hμ
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {d:ℕ}
lemma adapted_forward_growth (D:DilationData d)(x:X (d+1))(n:ℕ):
    D.star x≤D.c^n*D.star ((D.B^n) x):=by
  have h:=D.star_pow_contract n ((D.B^n) x)
  rw [←aut_mul_apply,inv_pow,inv_mul_cancel] at h
  exact h
lemma adapted_forward_growth_gap (D:DilationData d)(x:X (d+1)){m n:ℕ}(hm:m≤n):
    D.star ((D.B^m) x)≤D.c^(n-m)*D.star ((D.B^n) x):=by
  have h:=adapted_forward_growth D ((D.B^m) x) (n-m)
  rw [←aut_mul_apply,←pow_add,show n-m+m=n by omega] at h
  exact h
lemma active_scales_diameter (D:DilationData d)(w:X (d+1)){a b:ℝ}
    (ha:0<a)(hab:a≤b){m n:ℕ}(hm:m≤n)
    (h1:a≤D.star ((D.B^m) w))(h2:D.star ((D.B^n) w)≤b):
    ((n-m:ℕ):ℝ)≤Real.log (b/a)/Real.log (1/D.c):=by
  have hb:0<b:=ha.trans_le hab
  have hLog:0<Real.log (1/D.c):=Real.log_pos ((lt_div_iff₀ D.c_pos).2 (by simpa using D.c_lt_one))
  have hG:=adapted_forward_growth_gap D w hm
  have hA:a≤D.c^(n-m)*b:=h1.trans (hG.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg D.c_pos.le _)))
  have hE:(1/D.c)^(n-m)≤b/a:=by
    apply (le_div_iff₀ ha).2
    rw [div_pow,one_pow]
    have hPos:0<D.c^(n-m):=pow_pos D.c_pos _
    rw [one_div,←div_eq_inv_mul]
    exact (div_le_iff₀ hPos).2 (by simpa [mul_comm] using hA)
  have H : Real.log ((1/D.c)^(n-m))≤Real.log (b/a):=Real.strictMonoOn_log.monotoneOn (pow_pos (one_div_pos.mpr D.c_pos) _) (div_pos hb ha) hE
  rw [Real.log_pow] at H
  exact (le_div_iff₀ hLog).2 H

/-- Exact active-scale cardinality, without a bounded number of
candidate levels assumed in advance. -/
theorem active_scale_count (D:DilationData d)(w:X (d+1)){a b:ℝ}
    (ha:0<a)(hab:a≤b)(S:Finset ℕ)
    (hS:∀n∈S,a≤D.star ((D.B^n) w)∧D.star ((D.B^n) w)≤b):
    S.card≤1+Int.toNat ⌊Real.log (b/a)/Real.log (1/D.c)⌋:=by
  by_cases h:S.Nonempty
  · let m:=S.min' h
    let n:=S.max' h
    have hm:m∈S:=Finset.min'_mem _ _
    have hn:n∈S:=Finset.max'_mem _ _
    have hmn:m≤n:=Finset.min'_le _ _ hn
    have hSpan:=active_scales_diameter D w ha hab hmn (hS m hm).1 (hS n hn).2
    have hFloor:(n-m:ℕ)≤Int.toNat ⌊Real.log (b/a)/Real.log (1/D.c)⌋:=by
      have H:((n-m:ℕ):ℤ)≤⌊Real.log (b/a)/Real.log (1/D.c)⌋:=Int.le_floor.mpr (by exact_mod_cast hSpan)
      exact_mod_cast (Int.toNat_le_toNat H)
    have hSub:S⊆Finset.Icc m n:=by
      intro k hk
      simp only [Finset.mem_Icc]
      exact ⟨Finset.min'_le _ _ hk,Finset.le_max' _ _ hk⟩
    have hCard:=Finset.card_le_card hSub
    rw [Nat.card_Icc] at hCard
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
end
end R157
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {α:Type*}[MeasurableSpace α]
variable (μ:Measure α)(a:α→ℝ)
def squaredDensity (a:α→ℝ):α→ℝ≥0∞:=fun x=>ENNReal.ofReal ((a x)^2)
def weightMeasure (μ:Measure α)(a:α→ℝ):Measure α:=μ.withDensity (squaredDensity a)
lemma squaredDensity_measurable (ha:Measurable a):Measurable (squaredDensity a):=
  (ha.pow_const 2).ennreal_ofReal
lemma weightMeasure_to_base (ha:Measurable a)(hp:∀x,0<a x):μ≪weightMeasure μ a:=
  withDensity_absolutelyContinuous' (squaredDensity_measurable a ha).aemeasurable
    (Eventually.of_forall (fun x=>(ENNReal.ofReal_pos.mpr (sq_pos_of_pos (hp x))).ne'))
lemma L2_seminorm_eq_square_integral {f:α→ℂ}{ν:Measure α}(hf:AEStronglyMeasurable f ν):
    eLpNorm f 2 ν^2=∫⁻ x,ENNReal.ofReal (‖f x‖^2) ∂ν:=by
  have H:=eLpNorm_norm_rpow (p:=1) f hf (q:=2) (by norm_num)
  simp only [one_mul,ENNReal.ofReal_ofNat,Real.rpow_natCast] at H
  rw [←ENNReal.rpow_natCast]
  change eLpNorm f 2 ν^(2:ℝ)=_
  rw [←H,eLpNorm_one_eq_lintegral_eNorm]
  apply lintegral_congr
  intro x
  rw [←ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.rpow_two]
  exact (hf.norm.aemeasurable.pow_const (2:ℝ)).aestronglyMeasurable

lemma weighted_L2_seminorm (ha:Measurable a)(hp:∀x,0<a x)
    {f:α→ℂ}(hf:AEStronglyMeasurable f (weightMeasure μ a)):
    eLpNorm (fun x=>(a x:ℂ)*f x) 2 μ=eLpNorm f 2 (weightMeasure μ a):=by
  have hf0:=hf.mono_ac (weightMeasure_to_base μ a ha hp)
  have hMul:AEStronglyMeasurable (fun x=>(a x:ℂ)*f x) μ:=
    (Complex.continuous_ofReal.measurable.comp ha).aestronglyMeasurable.mul hf0
  apply ENNReal.rpow_left_injective (x:=2) (by norm_num)
  simp only [ENNReal.rpow_two]
  rw [L2_seminorm_eq_square_integral hMul,L2_seminorm_eq_square_integral hf,weightMeasure,
    lintegral_withDensity_eq_lintegral_mul₀ (squaredDensity_measurable a ha).aemeasurable (hf0.norm.aemeasurable.pow_const 2).ennreal_ofReal]
  apply lintegral_congr
  intro x
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp x),mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  rfl

lemma weighted_L2_mem (ha:Measurable a)(hp:∀x,0<a x)(f:Lp ℂ 2 (weightMeasure μ a)):
    MemLp (fun x=>(a x:ℂ)*f x) 2 μ:=by
  rw [memLp_iff]
  rw [weighted_L2_seminorm μ a ha hp (Lp.aestronglyMeasurable f)]
  exact Lp.eLpNorm_lt_top f
def weightedL2Map (ha:Measurable a)(hp:∀x,0<a x):
    Lp ℂ 2 (weightMeasure μ a)→ₗᵢ[ℂ]Lp ℂ 2 μ where
  toFun f:=(weighted_L2_mem μ a ha hp f).toLp _
  map_add' := by
    intro f g;apply Lp.ext
    filter_upwards [(weighted_L2_mem μ a ha hp (f+g)).coeFn_toLp,
      Lp.coeFn_add ((weighted_L2_mem μ a ha hp f).toLp _) ((weighted_L2_mem μ a ha hp g).toLp _),
      (weighted_L2_mem μ a ha hp f).coeFn_toLp,(weighted_L2_mem μ a ha hp g).coeFn_toLp,
      (weightMeasure_to_base μ a ha hp).ae_le (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
    rw [h1,h2,h5]
    change (a x:ℂ)*(f x+g x)=((weighted_L2_mem μ a ha hp f).toLp _) x+((weighted_L2_mem μ a ha hp g).toLp _) x
    rw [h3,h4,mul_add]
  map_smul' := by
    intro c f;apply Lp.ext
    filter_upwards [(weighted_L2_mem μ a ha hp (c•f)).coeFn_toLp,
      Lp.coeFn_smul c ((weighted_L2_mem μ a ha hp f).toLp _),
      (weighted_L2_mem μ a ha hp f).coeFn_toLp,(weightMeasure_to_base μ a ha hp).ae_le (Lp.coeFn_smul c f)]
      with x h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h2,h4]
    change (a x:ℂ)*(c*f x)=c*((weighted_L2_mem μ a ha hp f).toLp _) x
    rw [h3];ring
  norm_map' := by
    intro f
    change ‖(weighted_L2_mem μ a ha hp f).toLp _‖=‖f‖
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (weighted_L2_mem μ a ha hp f).coeFn_toLp,weighted_L2_seminorm μ a ha hp (Lp.aestronglyMeasurable f)]

lemma weightedL2Map_surjective (ha:Measurable a)(hp:∀x,0<a x):
    Function.Surjective (weightedL2Map μ a ha hp):=by
  intro g
  let f:α→ℂ:=fun x=>((a x:ℂ)⁻¹)*g x
  have hF:AEStronglyMeasurable f (weightMeasure μ a):=
    ((Complex.continuous_ofReal.measurable.comp ha).inv.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable g)).mono_ac (withDensity_absolutelyContinuous _ _)
  have hId:(fun x=>(a x:ℂ)*f x)=g:=by
    funext x;unfold f;rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast (hp x).ne'),one_mul]
  have hMem:MemLp f 2 (weightMeasure μ a):=by
    rw [memLp_iff]
    rw [←weighted_L2_seminorm μ a ha hp hF,hId]
    exact Lp.eLpNorm_lt_top g
  refine ⟨hMem.toLp f,?_⟩
  apply Lp.ext
  filter_upwards [(weighted_L2_mem μ a ha hp (hMem.toLp f)).coeFn_toLp,
    (weightMeasure_to_base μ a ha hp).ae_le hMem.coeFn_toLp] with x h1 h2
  change ((weighted_L2_mem μ a ha hp (hMem.toLp f)).toLp _) x=g x
  rw [h1,h2]
  exact congrFun hId x
def weightedL2Equiv (ha:Measurable a)(hp:∀x,0<a x):
    Lp ℂ 2 (weightMeasure μ a)≃ₗᵢ[ℂ]Lp ℂ 2 μ:=
  LinearIsometryEquiv.ofSurjective (weightedL2Map μ a ha hp) (weightedL2Map_surjective μ a ha hp)
end
end R157
#print axioms R157.shear_scalar_upper
#print axioms R157.shear_scalar_attained
#print axioms R157.nilpotent_shear_norm_upper
#print axioms R157.nilpotent_shear_bound_unit_direction
#print axioms R157.nilpotent_shear_norm
#print axioms R157.shear_inverse_left
#print axioms R157.shear_inverse_right
#print axioms R157.inverseShear_norm
#print axioms R157.exact_shear_Riesz_bounds