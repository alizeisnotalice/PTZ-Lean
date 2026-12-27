import PlanarFourier.MainStopping
import PlanarFourier.UnitActual
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import PlanarFourier.ApproxIdentity
import Mathlib.Data.Nat.Log

/- Canonical consolidated source component: PlanarFourier.GlobalRescale -/



namespace PlanarFourier
open MeasureTheory Set Filter Function R210.Actual Complex Metric
open scoped ENNReal Classical FourierTransform RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma plane_dimension:Module.finrank ℝ E=2:=by simp [E,R210.Actual.Plane,R493.DVec]
lemma dilation_map {N:ℝ}(hN:0<N):
    Measure.map (fun x:E=>N•x) volume=ENNReal.ofReal ((N^2)⁻¹) • volume:=by
  rw [Measure.map_addHaar_smul volume hN.ne',plane_dimension,abs_of_nonneg (by positivity)]
lemma dilation_lintegral {N:ℝ}(hN:0<N){v:E→ℝ≥0∞}(hv:AEMeasurable v volume):
    (∫⁻x,v (N•x))=ENNReal.ofReal ((N^2)⁻¹)*(∫⁻x,v x):=by
  have hm:Measurable (fun x:E=>N•x):=measurable_const.smul measurable_id
  have ha:AEMeasurable v (Measure.map (fun x:E=>N•x) volume):=
    hv.mono_ac (Measure.quasiMeasurePreserving_smul volume hN.ne').absolutelyContinuous
  rw [←lintegral_map' ha hm.aemeasurable,dilation_map hN,lintegral_smul_measure,smul_eq_mul]
lemma dilation_mem2 {N:ℝ}(hN:0<N){v:E→ℂ}(hv:MemLp v 2 volume):
    MemLp (fun x:E=>v (N•x)) 2 volume:=by
  have H:MemLp v 2 (Measure.map (fun x:E=>N•x) volume):=by
    rw [dilation_map hN]
    exact hv.smul_measure ENNReal.ofReal_ne_top
  exact H.comp_of_map (measurable_const.smul measurable_id).aemeasurable
def shellFreq (f:ActualL2)(N:ℝ):ActualL2 :=frequency (bandSymbol N (2*N)) (FT f)
def shellRaw (f:ActualL2)(N:ℝ)(ξ:E):ℂ:=bandSymbol N (2*N) ξ*FT f ξ
lemma shellRaw_mem2 (f:ActualL2)(N:ℝ):MemLp (shellRaw f N) 2 volume:=frequency_mem _ _
lemma shellRaw_ae (f:ActualL2)(N:ℝ):shellFreq f N=ᵐ[volume]shellRaw f N:=frequency_ae _ _
def rescaleRaw (f:ActualL2)(N:ℝ)(ξ:E):ℂ:=(N^2:ℝ) • shellRaw f N (N•ξ)
lemma rescaleRaw_mem2 (f:ActualL2){N:ℝ}(hN:0<N):MemLp (rescaleRaw f N) 2 volume:=
  (dilation_mem2 hN (shellRaw_mem2 f N)).const_smul (N^2)
def rescaleFreq (f:ActualL2)(N:ℝ)(hN:0<N):ActualL2:=(rescaleRaw_mem2 f hN).toLp _
lemma rescaleFreq_ae (f:ActualL2){N:ℝ}(hN:0<N):rescaleFreq f N hN=ᵐ[volume]rescaleRaw f N:=
  (rescaleRaw_mem2 f hN).coeFn_toLp
lemma rescaleFreq_annular (f:ActualL2){N:ℝ}(hN:0<N):AnnularInput (rescaleFreq f N hN):=by
  filter_upwards [rescaleFreq_ae f hN] with ξ hx
  intro ho
  rw [hx,rescaleRaw,shellRaw,bandSymbol_at,norm_smul,Real.norm_eq_abs,abs_of_pos hN]
  have H:¬ (N<N*‖ξ‖∧N*‖ξ‖≤2*N):=by
    intro h
    apply ho
    have hleft : N * 1 < N * ‖ξ‖ := by simpa only [mul_one] using h.1
    exact ⟨lt_of_mul_lt_mul_left hleft hN.le, le_of_mul_le_mul_left (by simpa [mul_comm] using h.2) hN⟩
  simp [H]
lemma shellFreq_energy (f:ActualL2)(N:ℝ):
    energy volume (shellFreq f N)=∫⁻ξ in radialBand N (2*N),ENNReal.ofReal (‖FT f ξ‖^2):=by
  rw [energy_congr (shellRaw_ae f N)]
  unfold energy shellRaw
  have he:∀ξ:E,ENNReal.ofReal (‖bandSymbol N (2*N) ξ*FT f ξ‖^2)=
      (radialBand N (2*N)).indicator (fun z=>ENNReal.ofReal (‖FT f z‖^2)) ξ:=by
    intro ξ;rw [bandSymbol_at];by_cases h:ξ∈radialBand N (2*N)
    · simp [radialBand] at h; simp [h,show ξ∈radialBand N (2*N) from h]
    · have hh:¬ (N<‖ξ‖∧‖ξ‖≤2*N):=h
      simp [hh,h]
  simp_rw [he,lintegral_indicator (radialBand_measurable _ _)]
lemma rescale_energy (f:ActualL2){N:ℝ}(hN:0<N):
    energy volume (rescaleFreq f N hN)=ENNReal.ofReal (N^2)*energy volume (shellFreq f N):=by
  rw [energy_congr (rescaleFreq_ae f hN),energy_congr (shellRaw_ae f N)]
  unfold energy rescaleRaw
  simp_rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg N),mul_pow,
    ENNReal.ofReal_mul (sq_nonneg (N^2))]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [dilation_lintegral hN ((shellRaw_mem2 f N).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal,←mul_assoc,
    ←ENNReal.ofReal_mul (sq_nonneg (N^2))]
  congr 2
  field_simp [hN.ne'] <;> ring

/-- Actual annular scaling of the inverse partial integral, with no
change of Fourier normalization. -/
lemma rescale_partial (f:ActualL2){N:ℝ}(hN:0<N){u:ℝ}(hu:0≤u)(hu1:u≤1)(x:E):
    P (rescaleFreq f N hN) u (N•x)=S f (N*(1+u)) x-S f N x:=by
  rw [S_sub_eq_bandInv f (by nlinarith [mul_nonneg hN.le hu])]
  unfold P
  rw [bandInv_eq_inverse,bandInv_eq_inverse,Real.fourierIntegralInv_eq',Real.fourierIntegralInv_eq']
  let K:E→ℂ:=fun ξ=>Complex.exp (↑ (2*Real.pi*inner ℝ ξ x)*Complex.I)•
    (bandSymbol N (N*(1+u)) ξ*FT f ξ)
  have hEq:(fun ξ:E=>Complex.exp (↑ (2*Real.pi*inner ℝ ξ (N•x))*Complex.I)•
     (bandSymbol 1 (1+u) ξ*rescaleFreq f N hN ξ))=ᵐ[volume]
      fun ξ=>(N^2:ℝ) • K (N•ξ):=by
    filter_upwards [rescaleFreq_ae f hN] with ξ hx
    rw [hx,rescaleRaw,shellRaw]
    unfold K
    rw [real_inner_smul_left,real_inner_smul_right]
    have he:2*Real.pi*(N*inner ℝ ξ x)=2*Real.pi*(N*inner ℝ ξ x):=rfl
    rw [bandSymbol_at,bandSymbol_at,bandSymbol_at,norm_smul,Real.norm_eq_abs,abs_of_pos hN]
    by_cases h:1<‖ξ‖∧‖ξ‖≤1+u
    · have H₁:N<N*‖ξ‖∧N*‖ξ‖≤2*N:=⟨by nlinarith [mul_pos hN (sub_pos.mpr h.1)],
        by nlinarith [mul_nonneg hN.le (sub_nonneg.mpr h.2),mul_nonneg hN.le (sub_nonneg.mpr hu1)]⟩
      have H₂:N<N*‖ξ‖∧N*‖ξ‖≤N*(1+u):=⟨H₁.1,mul_le_mul_of_nonneg_left h.2 hN.le⟩
      simp [h,H₁,H₂,smul_eq_mul,Complex.real_smul] <;> ring
    · have H:¬ (N<N*‖ξ‖∧N*‖ξ‖≤N*(1+u)):=by
        intro hh;apply h
        have hh₁ : N * 1 < N * ‖ξ‖ := by simpa only [mul_one] using hh.1
        exact ⟨lt_of_mul_lt_mul_left hh₁ hN.le,le_of_mul_le_mul_left hh.2 hN⟩
      simp [h,H]
  rw [integral_congr_ae hEq,integral_smul,
    Measure.integral_comp_smul_of_nonneg (volume:Measure E) K N (hR:=hN.le),plane_dimension,
    smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hN.ne'),one_smul]

def dyadicBlockEnergy (f:ActualL2)(J:ℕ)(x:E):ℝ≥0∞:=
  (meshIndex J).sup (fun k=>ENNReal.ofReal (‖S f ((2:ℝ)^J+k) x-S f ((2:ℝ)^J) x‖^2))
lemma dyadicBlockEnergy_measurable (f:ActualL2)(J:ℕ):Measurable (dyadicBlockEnergy f J):=by
  unfold dyadicBlockEnergy
  induction meshIndex J using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simpa only [Finset.sup_insert] using (((S_continuous f _).sub (S_continuous f _)).measurable.norm.pow_const 2).ennreal_ofReal.sup ih
lemma mesh_bounds {J k : ℕ} (hk : k ∈ meshIndex J) : 0 ≤ mesh J k ∧ mesh J k ≤ 1 := by
  have h:k≤2^J:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  unfold mesh meshStep
  refine ⟨by positivity,?_⟩
  rw [←div_eq_mul_inv,div_le_one₀ (by positivity)]
  exact_mod_cast h
lemma dyadicBlock_rescale (f:ActualL2)(J:ℕ)(x:E):
    dyadicBlockEnergy f J x=globalMeshEnergy
      (rescaleFreq f ((2:ℝ)^J) (by positivity)) J (((2:ℝ)^J)•x):=by
  unfold dyadicBlockEnergy globalMeshEnergy
  apply Finset.sup_congr rfl
  intro k hk
  have h:=rescale_partial f (by positivity:0<(2:ℝ)^J) (mesh_bounds hk).1 (mesh_bounds hk).2 x
  have he:(2:ℝ)^J*(1+mesh J k)=(2:ℝ)^J+k:=by
    unfold mesh meshStep;field_simp [show (2:ℝ)^J≠0 by positivity] <;> ring
  rw [he] at h
  rw [h]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.GlobalConvergence -/



namespace PlanarFourier
open MeasureTheory Set Filter Function R210.Actual Metric
open scoped ENNReal Classical Topology BigOperators
open Filter
open Function
noncomputable section
set_option maxHeartbeats 3000000

def logEnergyWeight (α:ℝ)(ξ:E):ℝ≥0∞ :=
  ENNReal.ofReal ((1+max 0 (Real.log ‖ξ‖))^(1+α))
def globalLogWeightedEnergy (α:ℝ)(f:ActualL2):ℝ≥0∞ :=
  ∫⁻ξ,logEnergyWeight α ξ*ENNReal.ofReal (‖FT f ξ‖^2)
def GlobalLogCondition (α:ℝ)(f:ActualL2):Prop := globalLogWeightedEnergy α f≠∞

lemma globalMeshEnergy_measurable (g:ActualL2)(J:ℕ):
    Measurable (globalMeshEnergy g J):=by
  unfold globalMeshEnergy
  induction meshIndex J using Finset.induction_on with
  | empty=>simp
  | @insert k s hk ih=>
    simpa only [Finset.sup_insert] using ((P_continuous g _).measurable.norm.pow_const 2).ennreal_ofReal.sup ih

lemma dyadicBlock_energy_bound {ε C:ℝ}(hε:0<ε)(hC:0<C)
    (H:∀J:ℕ,1≤J→∀g:ActualL2,AnnularInput g→
      (∫⁻x,globalMeshEnergy g J x)≤ENNReal.ofReal (C^2*((1:ℝ)+J)^(1+2*ε))*energy volume g)
    (f:ActualL2){J:ℕ}(hJ:1≤J):
    (∫⁻x,dyadicBlockEnergy f J x)≤
      ENNReal.ofReal (C^2*((1:ℝ)+J)^(1+2*ε))*
        (∫⁻ξ in radialBand ((2:ℝ)^J) (2*(2:ℝ)^J),ENNReal.ofReal (‖FT f ξ‖^2)):=by
  let N:ℝ:=(2:ℝ)^J
  have hN:0<N:=by unfold N;positivity
  let g:=rescaleFreq f N hN
  have hg:AnnularInput g:=rescaleFreq_annular f hN
  simp_rw [dyadicBlock_rescale]
  change (∫⁻x,globalMeshEnergy g J (N•x))≤_
  rw [dilation_lintegral hN (globalMeshEnergy_measurable g J).aemeasurable]
  refine (mul_le_mul_left' (H J hJ g hg) _).trans ?_
  rw [show energy volume g=ENNReal.ofReal (N^2)*energy volume (shellFreq f N) from rescale_energy f hN]
  have he:ENNReal.ofReal ((N^2)⁻¹)*ENNReal.ofReal (N^2)=1:=by
    rw [←ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (pow_ne_zero _ hN.ne'),ENNReal.ofReal_one]
  rw [show ENNReal.ofReal ((N^2)⁻¹)*
      (ENNReal.ofReal (C^2*((1:ℝ)+J)^(1+2*ε))*(ENNReal.ofReal (N^2)*energy volume (shellFreq f N)))=
      (ENNReal.ofReal ((N^2)⁻¹)*ENNReal.ofReal (N^2))*
        (ENNReal.ofReal (C^2*((1:ℝ)+J)^(1+2*ε))*energy volume (shellFreq f N)) by ring,
    he,one_mul,shellFreq_energy]

lemma weight_lower_shell {α:ℝ}(hα:0<α){J:ℕ}{ξ:E}
    (hξ:ξ∈radialBand ((2:ℝ)^J) (2*(2:ℝ)^J)):
    ENNReal.ofReal ((1+(J:ℝ))^(1+α))≤
       ENNReal.ofReal ((Real.log 2)⁻¹^(1+α))*logEnergyWeight α ξ:=by
  have hp:0<Real.log 2:=Real.log_pos (by norm_num)
  have hp1:Real.log 2≤1:=by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hlog: (J:ℝ)*Real.log 2≤Real.log ‖ξ‖:=by
    rw [←Real.log_pow]
    exact Real.log_le_log (by positivity) hξ.1.le
  have hA:1+(J:ℝ)≤ (Real.log 2)⁻¹*(1+max 0 (Real.log ‖ξ‖)):=by
    rw [inv_mul_eq_div,le_div_iff₀ hp]
    linarith [le_max_right 0 (Real.log ‖ξ‖)]
  rw [logEnergyWeight,←ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr hp.le) _),
    ←Real.mul_rpow (inv_nonneg.mpr hp.le) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) hA (by positivity))
lemma radial_dyadic_disjoint :
    Pairwise (Disjoint on fun J:ℕ=>radialBand ((2:ℝ)^J) (2*(2:ℝ)^J)):=by
  intro i j hne
  refine Set.disjoint_left.mpr ?_
  intro ξ hx hy
  rcases lt_or_gt_of_ne hne with h|h
  · have hh:2*(2:ℝ)^i≤ (2:ℝ)^j:=by
      rw [mul_comm,←pow_succ];exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hx.2.trans hh) hy.1
  · have hh:2*(2:ℝ)^j≤ (2:ℝ)^i:=by
      rw [mul_comm,←pow_succ];exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact not_lt_of_ge (hy.2.trans hh) hx.1
lemma log_shell_sum {α:ℝ}(hα:0<α)(f:ActualL2):
    (∑'n:ℕ,ENNReal.ofReal ((1+(n+1:ℕ):ℝ)^(1+α))*
      (∫⁻ξ in radialBand ((2:ℝ)^(n+1)) (2*(2:ℝ)^(n+1)),ENNReal.ofReal (‖FT f ξ‖^2)))
      ≤ ENNReal.ofReal ((Real.log 2)⁻¹^(1+α))*globalLogWeightedEnergy α f:=by
  let B:ℕ→Set E:=fun n=>radialBand ((2:ℝ)^(n+1)) (2*(2:ℝ)^(n+1))
  let W:E→ℝ≥0∞:=fun ξ=>logEnergyWeight α ξ*ENNReal.ofReal (‖FT f ξ‖^2)
  let K:=ENNReal.ofReal ((Real.log 2)⁻¹^(1+α))
  let F:E→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖FT f ξ‖^2)
  have hF:AEMeasurable F volume:=((Lp.aestronglyMeasurable (FT f)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hW:AEMeasurable W volume:=by
    refine AEMeasurable.mul ?_ hF;unfold logEnergyWeight;fun_prop
  have hB:∀n,MeasurableSet (B n):=fun _=>radialBand_measurable _ _
  have hd:Pairwise (Disjoint on B):=fun i j h=>radial_dyadic_disjoint (by omega:i+1≠j+1)
  have H (n:ℕ):ENNReal.ofReal ((1+(n+1:ℕ):ℝ)^(1+α))*(∫⁻ξ in B n,F ξ)≤K*(∫⁻ξ in B n,W ξ):=by
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    rw [ae_restrict_iff' (hB n)]
    exact Eventually.of_forall fun ξ hx=>by
      unfold W
      rw [←mul_assoc]
      exact mul_le_mul_right' (weight_lower_shell hα hx) _
  refine (ENNReal.tsum_le_tsum H).trans ?_
  rw [ENNReal.tsum_mul_left,←lintegral_iUnion hB hd]
  change K * (∫⁻ ξ in ⋃ n, B n, W ξ) ≤ K * (∫⁻ ξ, W ξ)
  have hU : (∫⁻ ξ in ⋃ n, B n, W ξ) ≤ ∫⁻ ξ, W ξ := by
    simpa only [Measure.restrict_univ] using (lintegral_mono_set (μ:=volume) (f:=W) (Set.subset_univ (⋃ n, B n)))
  exact mul_le_mul_left' hU K

lemma dyadicBlock_summable (h11:ManuscriptThm11){α:ℝ}(hα:0<α)(f:ActualL2)
    (hf:GlobalLogCondition α f):
    (∑'n:ℕ,∫⁻x,dyadicBlockEnergy f (n+1) x)≠∞:=by
  obtain ⟨C,hC,H⟩:=h11 (α/2) (by positivity)
  have H' (n:ℕ):
      (∫⁻x,dyadicBlockEnergy f (n+1) x)≤
      ENNReal.ofReal (C^2)*
        (ENNReal.ofReal ((1+(n+1:ℕ):ℝ)^(1+α))*
          (∫⁻ξ in radialBand ((2:ℝ)^(n+1)) (2*(2:ℝ)^(n+1)),ENNReal.ofReal (‖FT f ξ‖^2))) := by
    have h:=dyadicBlock_energy_bound (by positivity:0<α/2) hC H f (J:=n+1) (by omega)
    rwa [show 1+2*(α/2)=1+α by ring,ENNReal.ofReal_mul (sq_nonneg _),mul_assoc] at h
  have hh : (∑' n : ℕ, ∫⁻ x, dyadicBlockEnergy f (n+1) x) ≤
      ENNReal.ofReal (C^2) * (ENNReal.ofReal ((Real.log 2)⁻¹^(1+α))*globalLogWeightedEnergy α f) := by
    refine (ENNReal.tsum_le_tsum H').trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_left' (log_shell_sum hα f) _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)) hh

lemma ae_summable_nonneg {X:Type*}[MeasurableSpace X]{μ:Measure X}
    (V:ℕ→X→ℝ≥0∞)(hV:∀n,Measurable (V n))(h:(∑'n,∫⁻x,V n x∂μ)≠∞):
    ∀ᵐ x∂μ,(∀n,V n x≠∞)∧Tendsto (fun n=>V n x) atTop (𝓝 0):=by
  have hI:(∫⁻x,∑'n,V n x∂μ)≠∞:=by rw [lintegral_tsum (fun n=>(hV n).aemeasurable)];exact h
  filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum (fun n=>(hV n).aemeasurable)) hI] with x hx
  exact ⟨fun n=>ne_top_of_le_ne_top hx.ne (ENNReal.le_tsum (f := fun i : ℕ => V i x) n),ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne⟩

lemma nat_log_two_tendsto:Tendsto (Nat.log 2) atTop atTop:=by
  apply Filter.tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop ((2:ℕ)^n)] with m hm
  exact Nat.le_log_of_pow_le (by norm_num) hm
lemma integer_in_dyadic_mesh {n:ℕ}(hn:1≤n):
    let J:=Nat.log 2 n
    let k:=n-2^J
    k∈meshIndex J∧((2:ℝ)^J+(k:ℝ))=(n:ℝ):=by
  dsimp only
  have hlow:=Nat.pow_log_le_self 2 (show n≠0 by omega)
  have hhigh:=Nat.lt_pow_succ_log_self (b:=2) (by norm_num) n
  rw [Nat.succ_eq_add_one,pow_succ] at hhigh
  refine ⟨Finset.mem_range.mpr (by omega),?_⟩
  exact_mod_cast (Nat.add_sub_of_le hlow : 2^Nat.log 2 n+(n-2^Nat.log 2 n)=n)

lemma integerConvergence (h11:ManuscriptThm11){α:ℝ}(hα:0<α)(f:ActualL2)(hf:GlobalLogCondition α f):
    ∀ᵐ x∂ (volume:Measure E),Tendsto (fun n:ℕ=>S f n x) atTop (𝓝 (f x)):=by
  filter_upwards [lemma51_dyadic_ae f,ae_summable_nonneg
    (fun n=>dyadicBlockEnergy f (n+1)) (fun n=>dyadicBlockEnergy_measurable f (n+1))
      (dyadicBlock_summable h11 hα f hf)] with x hdyad hblock
  let j:=Nat.log 2
  have hj:=nat_log_two_tendsto
  have hjm:Tendsto (fun n=>j n-1) atTop atTop:=by
    apply Filter.tendsto_atTop.2
    intro m
    filter_upwards [hj.eventually_ge_atTop (m+1)] with n hn
    change m + 1 ≤ j n at hn
    omega
  have hD:Tendsto (fun n:ℕ=>S f ((2:ℝ)^(j n)) x) atTop (𝓝 (f x)):=hdyad.comp hj
  have hB:Tendsto (fun n:ℕ=>(dyadicBlockEnergy f (j n-1+1) x).toReal) atTop (𝓝 0):=by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hblock.2.comp hjm)
  have hE:Tendsto (fun n:ℕ=>‖S f n x-S f ((2:ℝ)^(j n)) x‖^2) atTop (𝓝 0):=by
    refine squeeze_zero' (g := fun n : ℕ => (dyadicBlockEnergy f (j n-1+1) x).toReal) ?_ ?_ hB
    · exact Eventually.of_forall fun _=>sq_nonneg _
    · filter_upwards [eventually_ge_atTop (1:ℕ),hj.eventually_ge_atTop 1] with n hn hjn
      have hjn' : 1 ≤ j n := hjn
      have hj_eq : j n - 1 + 1 = j n := Nat.sub_add_cancel hjn'
      obtain ⟨hk,hke⟩:=integer_in_dyadic_mesh hn
      change n - 2^(j n) ∈ meshIndex (j n) at hk
      change (2:ℝ)^(j n)+(↑(n-2^(j n)):ℝ)=(n:ℝ) at hke
      have H:ENNReal.ofReal (‖S f n x-S f ((2:ℝ)^(j n)) x‖^2)≤dyadicBlockEnergy f (j n) x:=by
        unfold dyadicBlockEnergy
        rw [←hke]
        exact Finset.le_sup (f := fun k : ℕ => ENNReal.ofReal (‖S f ((2:ℝ)^(j n)+k) x-S f ((2:ℝ)^(j n)) x‖^2)) hk
      change _ ≤ (dyadicBlockEnergy f (j n-1+1) x).toReal
      rw [hj_eq]
      have hfin : dyadicBlockEnergy f (j n) x ≠ ∞ := by
        simpa only [hj_eq] using hblock.1 (j n-1)
      simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono hfin H
  have hN:Tendsto (fun n:ℕ=>‖S f n x-S f ((2:ℝ)^(j n)) x‖) atTop (𝓝 0):=by
    simpa [Real.sqrt_sq (norm_nonneg _),Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hE
  have hdiff:=tendsto_zero_iff_norm_tendsto_zero.mpr hN
  simpa only [sub_add_cancel,zero_add] using hdiff.add hD

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AllRealConvergence -/

namespace PlanarFourier
open MeasureTheory Set Filter Function R210.Actual Metric
open scoped ENNReal Classical Topology BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 3000000

lemma ae_unit_energy_local (f:ActualL2)(T:ℝ)(hT:0<T):
    ∀ᵐ x ∂ (volume.restrict (closedBall (0:E) T)),
      (∀n,actualUnitEnergy f n x≠∞) ∧
      Tendsto (fun n=>actualUnitEnergy f n x) atTop (𝓝 0):=by
  refine ae_summable_nonneg (actualUnitEnergy f) (actualUnitEnergy_measurable f) ?_
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (lemma52_unit_intervals f hT)
lemma ae_unit_energy_global (f:ActualL2):
    ∀ᵐ x ∂ (volume:Measure E),
      (∀n,actualUnitEnergy f n x≠∞) ∧
      Tendsto (fun n=>actualUnitEnergy f n x) atTop (𝓝 0):=by
  let H:E→Prop:=fun x=>(∀n,actualUnitEnergy f n x≠∞) ∧
      Tendsto (fun n=>actualUnitEnergy f n x) atTop (𝓝 0)
  have hT:∀N:ℕ,∀ᵐ x ∂ (volume:Measure E),x∈closedBall (0:E) ((N:ℝ)+1)→H x:=
    fun N=>(ae_restrict_iff' measurableSet_closedBall).mp (ae_unit_energy_local f _ (by positivity))
  filter_upwards [ae_all_iff.mpr hT] with x hx
  obtain ⟨N,hN⟩:=exists_nat_ge ‖x‖
  apply hx N
  rw [mem_closedBall,dist_zero_right]
  linarith
lemma floor_minus_one_tendsto:Tendsto (fun R:ℝ=>⌊R⌋₊-1) atTop atTop:=by
  apply Filter.tendsto_atTop.2
  intro k
  filter_upwards [tendsto_nat_floor_atTop.eventually_ge_atTop (k+1)] with R hR
  omega
lemma allReal_of_integer_point (f:ActualL2)(x:E)
    (hInt:Tendsto (fun n:ℕ=>S f n x) atTop (𝓝 (f x)))
    (hUnit:(∀n,actualUnitEnergy f n x≠∞)∧Tendsto (fun n=>actualUnitEnergy f n x) atTop (𝓝 0)):
    Tendsto (fun R:ℝ=>S f R x) atTop (𝓝 (f x)):=by
  have hI:Tendsto (fun R:ℝ=>S f (⌊R⌋₊:ℕ) x) atTop (𝓝 (f x)):=
    hInt.comp tendsto_nat_floor_atTop
  have hE:Tendsto (fun R:ℝ=>(actualUnitEnergy f (⌊R⌋₊-1) x).toReal) atTop (𝓝 0):=by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hUnit.2.comp floor_minus_one_tendsto)
  have hD:Tendsto (fun R:ℝ=>‖S f R x-S f (⌊R⌋₊:ℕ) x‖^2) atTop (𝓝 0):=by
    refine squeeze_zero' (g := fun R : ℝ => (actualUnitEnergy f (⌊R⌋₊-1) x).toReal) ?_ ?_ hE
    · exact Eventually.of_forall (fun _=>sq_nonneg _)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
      let n:=⌊R⌋₊
      have hn:1≤n:=Nat.le_floor (by simpa using hR)
      have h₀:(n:ℝ)≤R:=Nat.floor_le (by linarith)
      have h₁:R≤ (n:ℝ)+1:=(Nat.lt_floor_add_one R).le
      have hn':((n-1:ℕ):ℝ)+1=(n:ℝ):=by
        rw [Nat.cast_sub hn] <;> norm_num
      have hn'' : ((n-1:ℕ):ℝ)+2=(n:ℝ)+1 := by linarith
      have H:=actualUnitEnergy_all_radii f (n-1) x (r := R)
        (by simpa only [hn'] using h₀) (by simpa only [hn''] using h₁)
      rw [hn'] at H
      change ‖S f R x-S f (n:ℝ) x‖^2 ≤ (actualUnitEnergy f (n-1) x).toReal
      simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.toReal_mono (hUnit.1 (n-1)) H
  have hN:Tendsto (fun R:ℝ=>‖S f R x-S f (⌊R⌋₊:ℕ) x‖) atTop (𝓝 0):=by
    simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hD
  have hdiff:=tendsto_zero_iff_norm_tendsto_zero.mpr hN
  simpa only [sub_add_cancel,zero_add] using hdiff.add hI

theorem globalCor12_of_thm11 (h11:ManuscriptThm11){α:ℝ}(hα:0<α)(f:ActualL2)
    (hf:GlobalLogCondition α f):
    ∀ᵐ x∂ (volume:Measure E),Tendsto (fun R:ℝ=>S f R x) atTop (𝓝 (f x)):=by
  filter_upwards [integerConvergence h11 hα f hf,ae_unit_energy_global f] with x hInt hUnit
  exact allReal_of_integer_point f x hInt hUnit

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.plane_dimension
#print axioms PlanarFourier.dilation_map
#print axioms PlanarFourier.dilation_lintegral
#print axioms PlanarFourier.dilation_mem2
#print axioms PlanarFourier.shellRaw_mem2
#print axioms PlanarFourier.shellRaw_ae
#print axioms PlanarFourier.rescaleRaw_mem2
#print axioms PlanarFourier.rescaleFreq_ae
#print axioms PlanarFourier.rescaleFreq_annular
#print axioms PlanarFourier.shellFreq_energy
#print axioms PlanarFourier.rescale_energy
#print axioms PlanarFourier.rescale_partial
#print axioms PlanarFourier.dyadicBlockEnergy_measurable
#print axioms PlanarFourier.mesh_bounds
#print axioms PlanarFourier.dyadicBlock_rescale
#print axioms PlanarFourier.globalMeshEnergy_measurable
#print axioms PlanarFourier.dyadicBlock_energy_bound
#print axioms PlanarFourier.weight_lower_shell
#print axioms PlanarFourier.radial_dyadic_disjoint
#print axioms PlanarFourier.log_shell_sum
#print axioms PlanarFourier.dyadicBlock_summable
#print axioms PlanarFourier.ae_summable_nonneg
#print axioms PlanarFourier.nat_log_two_tendsto
#print axioms PlanarFourier.integer_in_dyadic_mesh
#print axioms PlanarFourier.integerConvergence
#print axioms PlanarFourier.ae_unit_energy_local
#print axioms PlanarFourier.ae_unit_energy_global
#print axioms PlanarFourier.floor_minus_one_tendsto
#print axioms PlanarFourier.allReal_of_integer_point
#print axioms PlanarFourier.globalCor12_of_thm11
