import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import R157.AdaptedNorm
import R157.DilationMeasure
import R157.GoodFrequency
import R157.PiecewiseTranslation
import R157.ShellGeometry
import R157.TileRevelation
namespace R157
open Set Filter Real MeasureTheory Matrix
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}
abbrev CX (d:ℕ):=EuclideanSpace ℂ (Fin d)
def realMatrix (B:Aut d):Matrix (Fin d) (Fin d) ℝ:=
  (Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℝ)).symm B.toContinuousLinearMap
def complexify (B:Aut d):CX d→L[ℂ]CX d:=
  Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℂ) ((realMatrix B).map Complex.ofRealHom)
lemma complexify_one:complexify (1:Aut d)=1:=by
  unfold complexify realMatrix
  rw [ContinuousLinearEquiv.toContinuousLinearMap_one,map_one]
  change Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℂ) (Complex.ofRealHom.mapMatrix (1:Matrix (Fin d) (Fin d) ℝ))=1
  simp
lemma complexify_mul (B C:Aut d):complexify (B*C)=complexify B*complexify C:=by
  unfold complexify realMatrix
  rw [ContinuousLinearEquiv.toContinuousLinearMap_mul,map_mul]
  change Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℂ) (Complex.ofRealHom.mapMatrix (_ * _))=Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℂ) _*Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℂ) _
  simp
lemma complexify_pow (B:Aut d)(n:ℕ):complexify (B^n)=(complexify B)^n:=by
  induction n with
  |zero=>simp [complexify_one]
  |succ n ih=>rw [pow_succ,complexify_mul,ih,pow_succ]
lemma complexify_inv_mul (B:Aut d):complexify B⁻¹*complexify B=1:=by rw [←complexify_mul,inv_mul_cancel,complexify_one]
lemma complexify_mul_inv (B:Aut d):complexify B*complexify B⁻¹=1:=by rw [←complexify_mul,mul_inv_cancel,complexify_one]

def realEmbed (x:X d):CX d:=WithLp.toLp 2 (fun i=>(x i:ℂ))
lemma realEmbed_norm (x:X d):‖realEmbed x‖=‖x‖:=by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  simp [realEmbed,Complex.norm_real]
lemma complexify_real (B:Aut d)(x:X d):complexify B (realEmbed x)=realEmbed (B x):=by
  unfold complexify realEmbed
  rw [Matrix.toEuclideanCLM_toLp]
  have h:=Matrix.ofLp_toEuclideanCLM (realMatrix B) x
  rw [show Matrix.toEuclideanCLM (n:=Fin d) (𝕜:=ℝ) (realMatrix B)=B.toContinuousLinearMap by unfold realMatrix;simp] at h
  ext i
  change ((realMatrix B).map Complex.ofRealHom *ᵥ (fun j=>(x j:ℂ))) i=(B x i:ℂ)
  rw [show (B x i:ℂ)=Complex.ofReal ((realMatrix B *ᵥ WithLp.ofLp x) i) by rw [←h];rfl]
  exact (RingHom.map_mulVec Complex.ofRealHom _ _ i).symm

/-- Expansivity is the usual spectrum condition on the complexification. -/
def Expansive (B:Aut d):Prop:=∀ lam ∈ spectrum ℂ (complexify B),1 < ‖lam‖
lemma inv_spectrum_nonzero (B:Aut d){lam:ℂ}(hlam:lam∈spectrum ℂ (complexify B⁻¹)):lam≠0:=by
  intro hz
  subst lam
  have hU:IsUnit (complexify B⁻¹):=⟨⟨complexify B⁻¹,complexify B,complexify_inv_mul B,complexify_mul_inv B⟩,rfl⟩
  exact hlam (by change IsUnit (algebraMap ℂ (CX d→L[ℂ]CX d) 0-complexify B⁻¹);rw [map_zero,zero_sub];exact hU.neg)
lemma spectrum_inv_receiver (B:Aut d){lam:ℂ}(hlam:lam∈spectrum ℂ (complexify B⁻¹)):
    lam⁻¹∈spectrum ℂ (complexify B):=by
  have hn:=inv_spectrum_nonzero B hlam
  intro h
  have hU:IsUnit (complexify B⁻¹):=⟨⟨complexify B⁻¹,complexify B,complexify_inv_mul B,complexify_mul_inv B⟩,rfl⟩
  let R:=CX d→L[ℂ]CX d
  have hS:IsUnit (algebraMap ℂ R (-lam)):= (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hn)).map _
  have hE:algebraMap ℂ R lam-complexify B⁻¹=
      algebraMap ℂ R (-lam)*(algebraMap ℂ R lam⁻¹-complexify B)*complexify B⁻¹:=by
    rw [mul_sub,sub_mul,←map_mul,neg_mul, mul_inv_cancel₀ hn,map_neg,map_one,mul_assoc _ (complexify B) (complexify B⁻¹),complexify_mul_inv, mul_one, map_neg]
    simp only [sub_eq_add_neg,neg_neg]
    norm_num [neg_one_mul,add_comm]
    exact (neg_one_mul (complexify B⁻¹)).symm
  apply hlam
  change IsUnit (algebraMap ℂ R lam-complexify B⁻¹)
  change IsUnit (algebraMap ℂ R lam⁻¹-complexify B) at h
  rw [hE]
  exact (hS.mul h).mul hU

lemma complexify_inverse_radius (B:Aut (d+1))(hB:Expansive B):
    spectralRadius ℂ (complexify B⁻¹)<1:=by
  apply spectrum.spectralRadius_lt_of_forall_lt
  intro lam hlam
  have h:=hB _ (spectrum_inv_receiver B hlam)
  rw [norm_inv] at h
  have h0:0 < ‖lam‖:=norm_pos_iff.mpr (inv_spectrum_nonzero B hlam)
  have h1:‖lam‖ < 1:=(one_lt_inv₀ h0).mp h
  exact_mod_cast h1

/-- The required contracting finite power follows from Gelfand's
formula for the actual complexified finite-dimensional automorphism. -/
theorem expansive_contracting_power (B:Aut (d+1))(hB:Expansive B):
    ∃N:ℕ,0<N∧∀x:X (d+1),‖((B⁻¹)^N) x‖≤‖x‖/2:=by
  let T:=complexify B⁻¹
  have hRad:spectralRadius ℂ T<1:=complexify_inverse_radius B hB
  have hRt:spectralRadius ℂ T≠⊤:=ne_top_of_lt hRad
  let r:ℝ:=(spectralRadius ℂ T).toReal/2+1/2
  have hr0:0<r:=by unfold r;positivity
  have hRad1:(spectralRadius ℂ T).toReal<1:=by
    have h: (spectralRadius ℂ T).toReal < (1:ℝ≥0∞).toReal :=(ENNReal.toReal_lt_toReal hRt (by norm_num)).2 hRad
    simpa using h
  have hr1:r<1:=by unfold r;linarith
  have hRadR:spectralRadius ℂ T<ENNReal.ofReal r:=by
    rw [←ENNReal.ofReal_toReal hRt]
    apply (ENNReal.ofReal_lt_ofReal_iff hr0).2
    unfold r
    linarith
  have hG:=spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have hEv:∀ᶠn:ℕ in atTop,ENNReal.ofReal (‖T^n‖^(1/(n:ℝ)))<ENNReal.ofReal r:=
    hG.eventually (Iio_mem_nhds hRadR)
  obtain ⟨N,hN⟩:=eventually_atTop.1 hEv
  obtain ⟨M,hM⟩:=exists_pow_lt_of_lt_one (by norm_num:0<(1/2:ℝ)) hr1
  let k:=max 1 (max N M)
  have hk:0<k:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hRoot: ‖T^k‖^(1/(k:ℝ))<r:=by
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).1 (hN k ((le_max_left N M).trans (le_max_right 1 _)))
  have hP:‖T^k‖ < r^k:=by
    have hh:=Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hRoot hkR
    rw [←Real.rpow_mul (norm_nonneg _),show (1/(k:ℝ))*(k:ℝ)=1 by field_simp [hkR.ne'],Real.rpow_one,Real.rpow_natCast] at hh
    exact hh
  have hHalf:‖T^k‖≤1/2:=hP.le.trans
    ((pow_le_pow_of_le_one hr0.le hr1.le ((le_max_right N M).trans (le_max_right 1 _))).trans hM.le)
  refine ⟨k,hk,fun x=>?_⟩
  have hEq:=complexify_real (B⁻¹^k) x
  rw [complexify_pow] at hEq
  change (T^k) (realEmbed x)=realEmbed ((B⁻¹^k) x) at hEq
  calc
    _=‖realEmbed ((B⁻¹^k) x)‖:=(realEmbed_norm _).symm
    _=‖(T^k) (realEmbed x)‖:=congrArg norm hEq.symm
    _≤‖T^k‖*‖realEmbed x‖:=(T^k).le_opNorm _
    _≤‖x‖/2:=by rw [realEmbed_norm];nlinarith [mul_le_mul_of_nonneg_right hHalf (norm_nonneg x)]
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}
def goodCube (B:Aut (d+1)):Set (X (d+1)):=goodFreq B∩openCube (d+1)
def goodShell (D:DilationData d):Set (X (d+1)):=goodFreq D.B∩shell D
lemma goodCube_measurable (B:Aut (d+1)):MeasurableSet (goodCube B):=
  (goodFreq_measurable B).inter (openCube_measurable _)
lemma goodShell_measurable (D:DilationData d):MeasurableSet (goodShell D):=
  (goodFreq_measurable D.B).inter (shell_measurable D)
lemma goodCube_neg (B:Aut (d+1)){x:X (d+1)}(hx:x∈goodCube B):-x∈goodCube B:=by
  refine ⟨goodFreq_neg B hx.1,fun i=>?_⟩
  change -1/2< -x i ∧ -x i<1/2
  constructor <;> linarith [(hx.2 i).1,(hx.2 i).2]
lemma goodShell_neg (D:DilationData d){x:X (d+1)}(hx:x∈goodShell D):-x∈goodShell D:=
  ⟨goodFreq_neg D.B hx.1,(shell_neg D x).2 hx.2⟩

/-- Far symmetric representative; on the positive first-coordinate
half of the centered cube use +n, on the negative half use -n. -/
def farRep (k:ZVec (d+1))(x:X (d+1)):X (d+1):=
  if 0<x 0 then x+latticeVec k else x+latticeVec (-k)
lemma farRep_measurable (k:ZVec (d+1)):Measurable (farRep k):=
  Measurable.ite (measurableSet_lt measurable_const (coord_measurable 0))
    (measurable_id.add_const _) (measurable_id.add_const _)
lemma farRep_residue (k:ZVec (d+1)){x:X (d+1)}(hx:x∈openCube (d+1)):
    residue (farRep k x)=x:=by
  unfold farRep
  split_ifs <;> rw [residue_period,residue_eq_of_bounds (fun i=>⟨(hx i).1.le,(hx i).2⟩)]
lemma farRep_injOn (k:ZVec (d+1)):Set.InjOn (farRep k) (openCube (d+1)):=by
  intro x hx y hy hxy
  rw [←farRep_residue k hx,hxy,farRep_residue k hy]
lemma farRep_neg (k:ZVec (d+1)){x:X (d+1)}(h0:x 0≠0):farRep k (-x)= -farRep k x:=by
  unfold farRep
  change (if 0< -(x 0) then -x+latticeVec k else -x+latticeVec (-k))=_
  rcases lt_or_gt_of_ne h0 with h|h
  · rw [if_pos (neg_pos.mpr h),if_neg (not_lt_of_ge h.le),latticeVec_neg,neg_add,neg_neg]
  · rw [if_neg (by linarith),if_pos h,latticeVec_neg,neg_add]
lemma farRep_good (B:Aut (d+1))(k:ZVec (d+1)){x:X (d+1)}(hx:x∈goodFreq B):farRep k x∈goodFreq B:=by
  unfold farRep
  split_ifs
  · exact goodFreq_lattice B hx k
  · exact goodFreq_lattice B hx (-k)
lemma farRep_image_measure (k:ZVec (d+1)){s:Set (X (d+1))}(hs:MeasurableSet s)(hQ:s⊆openCube (d+1)):
    MeasurableSet (farRep k '' s)∧volume (farRep k '' s)=volume s:=by
  let a:X (d+1)→Bool:=fun x=>if 0<x 0 then true else false
  let v:Bool→X (d+1):=fun b=>if b then latticeVec k else latticeVec (-k)
  have hA:Measurable a:=Measurable.ite (measurableSet_lt measurable_const (coord_measurable 0)) measurable_const measurable_const
  have he:(fun x=>x+v (a x))=farRep k:=by funext x;by_cases h:0<x 0 <;> simp [farRep,a,v,h]
  rw [←he]
  exact piecewise_translation_image v a hA s hs (he.symm ▸ (farRep_injOn k).mono hQ)

lemma far_cube_placement (D:DilationData d)(p:ℕ)(z:X (d+1))
    (hz:Metric.ball z (d+2:ℝ)⊆(D.B^p) '' shell D):
    ∃k:ZVec (d+1),∀q∈goodCube D.B,farRep k q∈(D.B^p) '' goodShell D:=by
  let k:=residueIndex z
  refine ⟨k,?_⟩
  have hQ:∀x∈openCube (d+1),‖x‖≤Real.sqrt (d+1:ℕ)/2:=
    fun x hx=>cube_norm_le x (fun i=>⟨(hx i).1.le,(hx i).2⟩)
  have hZ:‖residue z‖≤Real.sqrt (d+1:ℕ)/2:=cube_norm_le _ (residue_mem_cube z)
  have hS:Real.sqrt (d+1:ℕ)<(d+2:ℝ):=by
    rw [Real.sqrt_lt (show (0:ℝ)≤((d+1:ℕ):ℝ) by positivity) (show (0:ℝ)≤(d:ℝ)+2 by positivity)]
    push_cast
    nlinarith
  have hNear:∀x∈openCube (d+1),x+latticeVec k∈Metric.ball z (d+2:ℝ):=by
    intro x hx
    rw [Metric.mem_ball,dist_eq_norm]
    have hEq:x+latticeVec k-z=x-residue z:=by unfold k residue;abel
    rw [hEq]
    exact (norm_sub_le _ _).trans_lt (by linarith [hQ x hx,hZ,hS])
  have hRep:∀q∈goodCube D.B,farRep k q∈(D.B^p) '' shell D:=by
    intro q hq
    by_cases h:0<q 0
    · exact hz (by rw [farRep,if_pos h];exact hNear q hq.2)
    · have h0:q 0≠0:=by intro H;exact goodFreq_no_half D.B hq.1 0 0 (by simp [H])
      have hNeg:0<(-q) 0:=by change 0< -q 0;exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) h0)
      have H:farRep k (-q)∈(D.B^p) '' shell D:=hz (by rw [farRep,if_pos hNeg];exact hNear (-q) (goodCube_neg D.B hq).2)
      rw [farRep_neg k h0] at H
      obtain ⟨x,hx,hxe⟩:=H
      exact ⟨-x,(shell_neg D x).2 hx,by rw [map_neg,hxe,neg_neg]⟩
  intro q hq
  obtain ⟨x,hx,hRepEq⟩:=hRep q hq
  have hqGood:=farRep_good D.B k hq.1
  have hX:x∈goodFreq D.B:=by
    have H:=goodFreq_zpow D.B hqGood (-(p:ℤ))
    rw [←hRepEq,←aut_mul_apply,zpow_neg,zpow_natCast,inv_mul_cancel] at H
    exact H
  exact ⟨x,⟨hX,hx⟩,hRepEq⟩

end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}
lemma openCube_volume (d:ℕ):volume (openCube d)=1:=by
  have h:= (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi (fun i:Fin d=>measurableSet_Ioo (a:=(-1/2:ℝ)) (b:=1/2))).nullMeasurableSet
  have he:openCube d=WithLp.ofLp ⁻¹' Set.pi Set.univ (fun i:Fin d=>Ioo (-1/2:ℝ) (1/2)):=by
    ext x;simp [openCube,Set.mem_pi]
  rw [he,h,Real.volume_pi_Ioo]
  norm_num
lemma goodCube_volume (B:Aut d):volume (goodFreq B∩openCube d)=1:=by
  rw [Set.inter_comm,measure_inter_conull (goodFreq_conull B),openCube_volume]

def latticeBox (d n:ℕ):Finset (ZVec d):=Fintype.piFinset (fun i:Fin d=>Finset.Icc (-(n:ℤ)) (n:ℤ))

lemma residue_index_bounded {R:ℝ}{n:ℕ}(hR:R+1≤n){x:X d}(hx:‖x‖≤R):
    residueIndex x∈latticeBox d n:=by
  rw [latticeBox,Fintype.mem_piFinset]
  intro i
  simp only [Finset.mem_Icc]
  have hCoord:‖x i‖≤‖x‖:=PiLp.norm_apply_le (p:=2) x i
  rw [Real.norm_eq_abs] at hCoord
  have h1:|x i|≤R:=hCoord.trans hx
  have h2:=residue_bounds x i
  have h3:residue x i=x i-(residueIndex x i:ℝ):=rfl
  rw [h3] at h2
  have hLo:-(n:ℝ)≤(residueIndex x i:ℝ):=by linarith [(abs_le.mp h1).1,h2.2]
  have hHi:(residueIndex x i:ℝ)≤n:=by linarith [(abs_le.mp h1).2,h2.1]
  exact ⟨by exact_mod_cast hLo,by exact_mod_cast hHi⟩

lemma periodic_cut_measure {K E:Set (X d)}{R:ℝ}{n:ℕ}
    (hK:∀x∈K,‖x‖≤R)(hn:R+1≤n)(hE:MeasurableSet E):
    volume (K∩residue ⁻¹' E)≤(latticeBox d n).card*volume E:=by
  have hSub:K∩residue ⁻¹' E⊆⋃k∈latticeBox d n, (fun x:X d=>x+latticeVec k) '' E:=by
    intro x hx
    have hidx:=residue_index_bounded hn (hK x hx.1)
    refine Set.mem_iUnion.mpr ⟨residueIndex x,Set.mem_iUnion.mpr ⟨hidx,residue x,hx.2,?_⟩⟩
    unfold residue
    abel
  refine (measure_mono hSub).trans ?_
  have hSum:=measure_biUnion_finset_le (μ:=volume) (latticeBox d n) (fun k=>(fun x:X d=>x+latticeVec k) '' E)
  refine hSum.trans ?_
  simp only [translate_image_measure _ hE,Finset.sum_const, nsmul_eq_mul]
  rfl

end
end R157

