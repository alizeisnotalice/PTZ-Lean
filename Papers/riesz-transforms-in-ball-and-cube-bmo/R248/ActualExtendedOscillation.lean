import R248.ActualLocalExtensionLimit
import R248.ActualBMOAtoms

/-! Strong local L² continuity and exact equality of oscillations under
local representatives differing by constants. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate Topology
noncomputable section
set_option maxHeartbeats 2200000

variable {d:ℕ}
variable (S:Set (Space d)) (hS:MeasurableSet S)

def localLift (f:Lp ℂ 2 (volume.restrict S)):L2Space d:=
  ((memLp_indicator_iff_restrict hS).mpr (Lp.memLp f)).toLp (S.indicator f)

theorem localLift_ae (f:Lp ℂ 2 (volume.restrict S)):
    localLift S hS f=ᵐ[volume.restrict S] f:=by
  have H:=ae_restrict_of_ae (s:=S) (((memLp_indicator_iff_restrict hS).mpr (Lp.memLp f)).coeFn_toLp)
  filter_upwards [H,ae_restrict_mem hS] with x hx hxS
  exact hx.trans (indicator_of_mem hxS _)

def restrictedMean (f:Lp ℂ 2 (volume.restrict S)):ℂ:=
  (regionVolume S)⁻¹ • ∫ x in S,f x

theorem restrictedMean_continuous (hfin:volume S<∞):
    Continuous (restrictedMean S):=by
  let μ:Measure (Space d):=volume.restrict S
  letI:IsFiniteMeasure μ:=⟨by simpa [μ] using hfin⟩
  let u:Lp ℂ 2 μ:=Lp.const 2 μ 1
  have hEq:∀ f:Lp ℂ 2 μ,inner ℂ u f=∫ x,f x ∂μ:=by
    intro f
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p:=2) μ (1:ℂ)] with x hx
    rw [RCLike.inner_apply,show u x=1 from hx,map_one,mul_one]
  unfold restrictedMean
  have he:(fun f:Lp ℂ 2 μ=>∫ x,f x ∂μ)=fun f=>inner ℂ u f:=funext fun f=>(hEq f).symm
  change Continuous (fun f:Lp ℂ 2 μ=>(regionVolume S)⁻¹ • ∫ x,f x ∂μ)
  have hcont:Continuous (fun f:Lp ℂ 2 μ=>inner ℂ u f):=continuous_const.inner continuous_id
  rw [←he] at hcont
  exact continuous_const.smul hcont

def restrictedCentered (hfin:volume S<∞) (f:Lp ℂ 2 (volume.restrict S)):Lp ℂ 2 (volume.restrict S):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  exact f-Lp.const 2 (volume.restrict S) (restrictedMean S f)

theorem restrictedCentered_ae (hfin:volume S<∞) (f:Lp ℂ 2 (volume.restrict S)):
    restrictedCentered S hfin f=ᵐ[volume.restrict S] fun x=>f x-restrictedMean S f:=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  have h:=Lp.coeFn_sub f (Lp.const 2 (volume.restrict S) (restrictedMean S f))
  filter_upwards [h,Lp.coeFn_const (p:=2) (volume.restrict S) (restrictedMean S f)] with x hx hy
  change (f-Lp.const 2 (volume.restrict S) (restrictedMean S f)) x=_
  rw [hx,Pi.sub_apply]
  exact congrArg (fun y=>f x-y) hy

theorem restrictedCentered_continuous (hfin:volume S<∞):
    Continuous (restrictedCentered S hfin):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  change Continuous (fun f:Lp ℂ 2 (volume.restrict S)=>f-Lp.constL 2 (volume.restrict S) ℝ (restrictedMean S f))
  exact continuous_id.sub ((Lp.constL 2 (volume.restrict S) ℝ).continuous.comp (restrictedMean_continuous S hfin))

theorem generic_l2_norm_sq {μ:Measure (Space d)} (f:Lp ℂ 2 μ):‖f‖^2=∫ x,‖f x‖^2 ∂μ:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2;rw [inner_self_eq_norm_sq_to_K];change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem localOscillation_ae_add_constant {ι:Type*} [Fintype ι] (hpos:0<volume S) (hfin:volume S<∞)
    (p:OscExponent) (f g:ι→L2Space d) (c:ι→ℂ)
    (he:∀ i,f i=ᵐ[volume.restrict S] fun x=>g i x+c i):
    localOscillation p S f=localOscillation p S g:=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  have hv:regionVolume S≠0:=(regionVolume_pos S hpos hfin).ne'
  have hMean:∀ i,localMean S (f i)=localMean S (g i)+c i:=by
    intro i
    unfold localMean
    rw [integral_congr_ae (he i),integral_add (((Lp.memLp (g i)).restrict S).integrable (by norm_num))
        (integrable_const _),integral_const,Measure.real,Measure.restrict_apply_univ,smul_add]
    change (regionVolume S)⁻¹ • (∫ x in S,g i x)+(regionVolume S)⁻¹ • (regionVolume S • c i)=_
    rw [smul_smul,inv_mul_cancel₀ hv,one_smul]
  have hCoord:∀ i,centeredCoord S (f i)=ᵐ[volume.restrict S] centeredCoord S (g i):=by
    intro i
    filter_upwards [he i] with x hx
    unfold centeredCoord
    rw [hx,hMean]
    abel
  have hE:oscillationSq S f=ᵐ[volume.restrict S] oscillationSq S g:=by
    have H:=ae_all_iff.2 hCoord
    filter_upwards [H] with x hx
    unfold oscillationSq
    exact Finset.sum_congr rfl fun i _=>congrArg (fun z:ℂ=>‖z‖^2) (hx i)
  cases p with
  | one=>
    simp only [localOscillation]
    have H:(fun x=>Real.sqrt (oscillationSq S f x))=ᵐ[volume.restrict S] (fun x=>Real.sqrt (oscillationSq S g x)):=hE.mono (fun x hx=>congrArg Real.sqrt hx)
    rw [integral_congr_ae H]
  | two=>
    simp only [localOscillation]
    rw [integral_congr_ae hE]

theorem localLift_osc_two_formula {ι:Type*} [Fintype ι] (hfin:volume S<∞)
    (f:ι→Lp ℂ 2 (volume.restrict S)):
    localOscillation .two S (fun i=>localLift S hS (f i))=
      Real.sqrt ((regionVolume S)⁻¹*∑ i,‖restrictedCentered S hfin (f i)‖^2):=by
  have hM:∀ i,localMean S (localLift S hS (f i))=restrictedMean S (f i):=by
    intro i
    unfold localMean restrictedMean
    rw [integral_congr_ae (localLift_ae S hS (f i))]
  have hCoord:∀ i,centeredCoord S (localLift S hS (f i))=ᵐ[volume.restrict S] restrictedCentered S hfin (f i):=by
    intro i
    filter_upwards [localLift_ae S hS (f i),restrictedCentered_ae S hfin (f i)] with x hx hy
    unfold centeredCoord
    rw [hx,hM,hy]
  have hSum:(∫ x in S,oscillationSq S (fun i=>localLift S hS (f i)) x)=
      ∑ i,‖restrictedCentered S hfin (f i)‖^2:=by
    unfold oscillationSq
    rw [integral_finset_sum _ (fun i _=>(centeredCoord_memLp_restrict S hfin (localLift S hS (f i))).integrable_norm_pow (by norm_num:2≠0))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [generic_l2_norm_sq]
    have H:(fun x=>‖centeredCoord S (localLift S hS (f i)) x‖^2)=ᵐ[volume.restrict S]
        (fun x=>‖restrictedCentered S hfin (f i) x‖^2):=(hCoord i).mono (fun x hx=>congrArg (fun z:ℂ=>‖z‖^2) hx)
    exact integral_congr_ae H
  change Real.sqrt ((regionVolume S)⁻¹* (∫ x in S,oscillationSq S (fun i=>localLift S hS (f i)) x))=_
  rw [hSum]

theorem localLift_osc_two_continuous {ι:Type*} [Fintype ι] (hfin:volume S<∞):
    Continuous (fun f:ι→Lp ℂ 2 (volume.restrict S)=>localOscillation .two S (fun i=>localLift S hS (f i))):=by
  simp_rw [localLift_osc_two_formula S hS hfin]
  exact Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_finset_sum _ fun i _=>((restrictedCentered_continuous S hfin).comp (continuous_apply i)).norm.pow 2))

end
end R248.Actual
