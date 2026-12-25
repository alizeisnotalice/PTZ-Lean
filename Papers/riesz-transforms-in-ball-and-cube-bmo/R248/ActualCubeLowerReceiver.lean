import R248.ActualCubeLowerLaw
import R248.ActualLacunaryReceiver
import R248.ActualFullNorm

/-! True cube averaging, with the angular response supplied as a proved
pointwise receiver. All geometric measures, sections and local centers
are actual. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def transverseHalfWidth {n:ℕ} (v:R245.HeatSpace n):ℝ:=Real.sqrt (transverseSquare v)/Real.sqrt 3

theorem transverseHalfWidth_bounds {n:ℕ} (hd:256≤n+1) {v:R245.HeatSpace n} (hv:v∈transverseGood n):
    1/3≤transverseHalfWidth v ∧ transverseHalfWidth v≤1:=by
  let d:ℝ:=((n+1:ℕ):ℝ)
  let s₀:=Real.sqrt (transverseSquare v)
  have hD:256≤d:=by unfold d;exact_mod_cast hd
  have hS:16≤Real.sqrt d:=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hI:4/Real.sqrt d≤1/4:=by apply (div_le_iff₀ (Real.sqrt_pos.2 (by linarith))).mpr;linarith
  have H:=transverseGood_sqrt_deviation hv
  change |s₀-1|<4/Real.sqrt d at H
  have hI':|s₀-1|≤1/4:=H.le.trans hI
  have hL:3/4≤s₀:=by linarith [(abs_le.mp hI').1]
  have hU:s₀≤5/4:=by linarith [(abs_le.mp hI').2]
  have h3:0<Real.sqrt 3:=by positivity
  have h3L:(5/4:ℝ)≤Real.sqrt 3:=(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h3U:Real.sqrt 3≤2:=Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  unfold transverseHalfWidth
  change 1/3≤s₀/Real.sqrt 3 ∧ s₀/Real.sqrt 3≤1
  exact ⟨(le_div_iff₀ h3).mpr (by linarith),(div_le_iff₀ h3).mpr (by linarith)⟩

theorem cube_actual_lacunary_receiver {n:ℕ} (hD:256≤n+1)
    (f:L2Space (n+1)) (hf:f∈boundedL2Inputs (n+1))
    {B:ℝ} (hfSupp:∀ᵐ x∂volume,B<‖x‖→f x=0)
    (K:ℕ) (a:R245.HeatSpace n→ℕ→ℝ) {c₀ C₀ E:ℝ}
    (hc₀:0<c₀) (hC₀:0<C₀) (hE:0≤E)
    (hCoeff:∀ v∈transverseGood n,∀ k∈range K,c₀≤a v k ∧ a v k≤C₀)
    (hroom:0≤(c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K-E)
    (hApprox:∀ᵐ v∂cubeProb n,v∈transverseGood n→∀ᵐ t∂intervalProb,
      |t|≤transverseHalfWidth v→
      ‖riesz (0:Fin (n+1)) f (cubePoint n (t,v))-
          (frozenLacunary K (a v) (Real.pi/transverseHalfWidth v*t):ℂ)‖≤E)
    (p:OscExponent):
    ENNReal.ofReal ((5/16:ℝ)*((c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K-E))≤
       fullRieszNorm (d:=n+1) (by omega) .cube p 0:=by
  let d:=n+1
  let S:=geometricRegion .cube (0:Space d) 1
  let g:=riesz (0:Fin d) f
  let m:=localMean S g
  let F:=fun q:ℝ×R245.HeatSpace n=>g (cubePoint n q)
  let J:=fun q:ℝ×R245.HeatSpace n=>‖F q-m‖
  let D:ℝ:=(c₀^3/(Real.sqrt 6*C₀^2))*Real.sqrt K-E
  have hI:Integrable F (intervalProb.prod (cubeProb n)):=
    ((cubePoint_preserving n).integrable_comp_emb (cubePoint n).measurableEmbedding).mpr (euclideanCubeProb_integrable g)
  have hJ:Integrable J (intervalProb.prod (cubeProb n)):=(hI.sub (integrable_const _)).norm
  let H:=fun v:R245.HeatSpace n=>∫ t,J (t,v) ∂intervalProb
  have hHI:Integrable H (cubeProb n):=hJ.integral_prod_right
  have hSec:∀ᵐ v∂cubeProb n,Integrable (fun t:ℝ=>F (t,v)) intervalProb:=hI.prod_left_ae
  have hLower:∀ᵐ v∂cubeProb n,(transverseGood n).indicator (fun _=>D/3) v≤H v:=by
    filter_upwards [hSec,hApprox] with v hvI hvA
    by_cases hv:v∈transverseGood n
    · rw [indicator_of_mem hv]
      have hBounds:=transverseHalfWidth_bounds hD hv
      have H' := intervalProb_lacunary_lower (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/3) hBounds.1)
        hBounds.2 K (a v) hc₀ hC₀ hE (fun k hk=>(hCoeff v hv k hk).1) (fun k hk=>(hCoeff v hv k hk).2)
        (fun t=>F (t,v)) m hvI (hvA hv)
      have HH:=mul_le_mul_of_nonneg_right hBounds.1 hroom
      change (1/3:ℝ)*D≤transverseHalfWidth v*D at HH
      have Hdiv:D/3≤transverseHalfWidth v*D:=(show D/3=(1/3:ℝ)*D by ring).trans_le HH
      exact Hdiv.trans H'
    · rw [indicator_of_notMem hv]
      exact integral_nonneg fun t=>norm_nonneg _
  have HInt:Integrable ((transverseGood n).indicator (fun _=>D/3)) (cubeProb n):=
    (integrable_const _).indicator (transverseGood_measurable n)
  have hAvg:=integral_mono_ae HInt hHI hLower
  rw [integral_indicator (transverseGood_measurable n),integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul] at hAvg
  have hM:15/16≤(cubeProb n).real (transverseGood n):=transverseGood_probability n
  have Hlow:(5/16:ℝ)*D≤∫ v,H v ∂cubeProb n:=by
    have hh:=mul_le_mul_of_nonneg_right hM (show 0≤D/3 from div_nonneg hroom (by norm_num))
    change (cubeProb n).real (transverseGood n)*(D/3)≤_ at hAvg
    exact (show (5/16:ℝ)*D=(15/16:ℝ)*(D/3) by ring).trans_le (hh.trans hAvg)
  have Hglobal:localOscillation .one S (fun _:Fin 1=>g)=∫ v,H v ∂cubeProb n:=by
    rw [cube_scalar_osc_expectation]
    have hh:∫ x,‖g x-m‖ ∂euclideanCubeProb d=∫ q,J q ∂(intervalProb.prod (cubeProb n)):=
      ((cubePoint_preserving n).integral_comp (cubePoint n).measurableEmbedding _).symm
    rw [hh,integral_prod_symm _ hJ]
  rw [←Hglobal] at Hlow
  let r:{r:ℝ // 0<r}:=⟨1,zero_lt_one⟩
  have hOsc:localOscillation .one S (fun _:Fin 1=>g)≤localOscillation p S (fun _:Fin 1=>g):=by
    cases p
    · exact le_rfl
    · exact finite_local_osc_one_le_two S (region_volume_pos_finite .cube (0:Space d) 1 zero_lt_one).1
        (region_volume_pos_finite .cube (0:Space d) 1 zero_lt_one).2 _
  exact (ENNReal.ofReal_le_ofReal (Hlow.trans hOsc)).trans
    (supported_L2_actual_extension (d:=d) (by omega) .cube p (0:Fin d) 0 r f hf hfSupp)

end
end R248.Actual
