import R210.ActualPropL2
import R210.ActualEndpointLpSpace
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2900000
local instance : Fact (1≤ENNReal.ofReal (4:ℝ)):=⟨by norm_num⟩

lemma squareEnergy_congr_ae {ι:Type*} [Fintype ι] {g h:ι→Plane→ℂ}
    (H:∀ i,g i=ᵐ[volume] h i):squareEnergy g=squareEnergy h:=by
  have H':∀ᵐ x ∂(volume:Measure Plane),∀ i,g i x=h i x:=by rw [ae_all_iff];exact H
  unfold squareEnergy
  congr 1
  apply integral_congr_ae
  filter_upwards [H'] with x hx
  unfold squareProfile
  simp_rw [hx]

lemma squareEnergy_single {ι:Type*} [Fintype ι] (i:ι) (f:Plane→ℂ) (hf:MemLp f 4 volume):
    squareEnergy (fun j:ι=>if j=i then f else 0)=(eLpNorm f 4 volume).toReal^2:=by
  let g:=fun j:ι=>if j=i then f else 0
  have hg:∀ j,MemLp (g j) 4 volume:=by intro j;unfold g;split_ifs;exact hf;exact MemLp.zero
  have H:∀ x,‖vectorRoot g x‖=‖f x‖:=by
    intro x
    rw [vectorRoot_norm]
    have HS:squareProfile g x=‖f x‖^2:=by
      unfold squareProfile g
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj;simp [hj]
      · simp
    rw [HS,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hE:vectorNorm g=(eLpNorm f 4 volume).toReal:=congrArg ENNReal.toReal (eLpNorm_congr_norm_ae (Eventually.of_forall H))
  change squareEnergy g=_
  rw [←vectorNorm_sq hg,hE]

lemma T_zero_actual (m:Symbol):T m 0=0:=(TLinear m).map_zero

lemma common_vector_to_scalar {ι:Type} [Fintype ι] (m:ι→Spectrum) {R:ℝ} (hR:0≤R)
    (H:∀ X:ι→L2,(∀ j,MemLp (X j) 4 volume)→
      squareEnergy (fun j=>⇑(T (m j).symbol (X j)))≤R*squareEnergy (fun j=>⇑(X j))):
    ∀ i,EndpointBound (m i).symbol 4 (ENNReal.ofReal (Real.sqrt R)):=by
  intro i f hf
  norm_num at hf ⊢
  let X:=fun j:ι=>if j=i then f else 0
  have hX:∀ j,MemLp (X j) 4 volume:=by
    intro j;unfold X;split_ifs
    · exact hf
    · exact MemLp.zero.ae_eq (Lp.coeFn_zero _ _ _).symm
  have HH:=H X hX
  have HE:squareEnergy (fun j=>⇑(X j))=squareEnergy (fun j:ι=>if j=i then (⇑f:Plane→ℂ) else 0):=by
    apply squareEnergy_congr_ae
    intro j
    unfold X
    split_ifs
    · exact EventuallyEq.rfl
    · exact Lp.coeFn_zero _ _ _
  have HE':squareEnergy (fun j=>⇑(T (m j).symbol (X j)))=
      squareEnergy (fun j:ι=>if j=i then (⇑(T (m i).symbol f):Plane→ℂ) else 0):=by
    apply squareEnergy_congr_ae
    intro j
    unfold X
    split_ifs with hj
    · subst j;exact EventuallyEq.rfl
    · rw [T_zero_actual];exact Lp.coeFn_zero _ _ _
  rw [HE,HE',squareEnergy_single i f hf,squareEnergy_single i _ (spectrum_T_mem4 (m i) f)] at HH
  have hN:0≤(eLpNorm (T (m i).symbol f) 4 volume).toReal:=ENNReal.toReal_nonneg
  have Hscalar:(eLpNorm (T (m i).symbol f) 4 volume).toReal≤Real.sqrt R*(eLpNorm f 4 volume).toReal:=by
    by_contra! Hn
    have HP:=pow_lt_pow_left₀ Hn (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg) (by norm_num:2≠0)
    rw [mul_pow,Real.sq_sqrt hR] at HP
    exact (not_le.mpr HP) HH
  have H':=ENNReal.ofReal_le_ofReal Hscalar
  rw [ENNReal.ofReal_toReal (spectrum_T_mem4 (m i) f).eLpNorm_ne_top,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at H'
  exact H'

lemma dense_core_sequence (f:PLp (ENNReal.ofReal (4:ℝ))):
    ∃ g:ℕ→endpointCore (ENNReal.ofReal (4:ℝ)), Tendsto (fun n=>(g n).val) atTop (𝓝 f):=by
  have H:∀ n,∃ g:endpointCore (ENNReal.ofReal (4:ℝ)), dist f g.val<approximationRadius n:=fun n=>
    Metric.denseRange_iff.mp (endpointCore_dense _ ENNReal.ofReal_ne_top) f _ (approximationRadius_pos n)
  choose g hg using H
  refine ⟨g,?_⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_) approximationRadius_tendsto
  rw [←dist_eq_norm,dist_comm]
  exact (hg n).le

/-- Proposition 3.1 in full: the genuine L4 operators associated to every
actual smooth localized spectrum and every oblique centered half-space
extend to arbitrary L4 inputs and satisfy their uniform vector estimate. -/
theorem paper_R210_proposition_3_1_full (r C1:ℝ) (hC1:0≤C1):
    ∃ C : ℝ, 0 < C ∧ ∀ (lam mu : ℝ), 0 < lam → 0 < mu → ∀ (θ : ℕ → ℝ), Monotone θ →
      (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (c:Fin (M+1)→Plane) (A:Fin (M+1)→Spectrum),
      (∀ (j:Fin (M+1)) ξ,ξ-c j∉rectangle lam mu (θ j) r→A j ξ=0)→
      (∀ j z,‖(A j).inverse z‖≤C1*kernelP lam mu (θ j) z)→
      ∃ Op:Fin (M+1)→(PLp (ENNReal.ofReal (4:ℝ))→L[ℂ]PLp (ENNReal.ofReal (4:ℝ))),
        (∀ (j:Fin (M+1)) (f:L2) (hf:MemLp f (ENNReal.ofReal (4:ℝ)) volume),
          Op j (hf.toLp f)=ᵐ[volume] T (cutSymbolSpectrum (A j) (θ j) (c j)).symbol f) ∧
        ∀ X:Fin (M+1)→PLp (ENNReal.ofReal (4:ℝ)),
          squareEnergy (fun j=>⇑(Op j (X j)))≤C*(Real.log (2+(M:ℝ)))^2*squareEnergy (fun j=>⇑(X j)):=by
  obtain ⟨C,hC,HC⟩:=actual_halfspace_square_common_domain r C1 hC1
  refine ⟨C,hC,?_⟩
  intro lam mu hlam hmu θ hm hθ M c A hA hK
  let S:=fun j:Fin (M+1)=>cutSymbolSpectrum (A j) (θ j) (c j)
  let R:=C*(Real.log (2+(M:ℝ)))^2
  have hR:0≤R:=mul_nonneg hC.le (sq_nonneg _)
  have HH:=HC lam mu hlam hmu θ hm hθ M c A hA hK
  have HS:=common_vector_to_scalar S hR HH
  let Op:=fun j=>actualEndpointOperator (S j).symbol (Real.sqrt_nonneg R) (HS j)
  refine ⟨Op,fun j=>actualEndpointOperator_on_L2 (S j).symbol (Real.sqrt_nonneg R) (HS j),?_⟩
  intro X
  have HA:∀ i,∃ g:ℕ→endpointCore (ENNReal.ofReal (4:ℝ)), Tendsto (fun n=>(g n).val) atTop (𝓝 (X i)):=fun i=>dense_core_sequence (X i)
  choose G HG using HA
  let gN:=fun n i=>(G i n).val
  let yN:=fun n i=>Op i (gN n i)
  have HXe:∀ i,Tendsto (fun n=>eLpNorm (⇑(gN n i)-⇑(X i)) 4 volume) atTop (𝓝 0):=by
    intro i
    have HH:= (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n=>gN n i) (⇑(X i)) (Lp.memLp (X i))).mp
      (by simpa only [Lp.toLp_coeFn] using HG i)
    simpa using HH
  have HYe:∀ i,Tendsto (fun n=>eLpNorm (⇑(yN n i)-⇑(Op i (X i))) 4 volume) atTop (𝓝 0):=by
    intro i
    have HY:Tendsto (fun n=>yN n i) atTop (𝓝 (Op i (X i))):=(Op i).continuous.tendsto _ |>.comp (HG i)
    have HH:=(Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n=>yN n i) (⇑(Op i (X i))) (Lp.memLp _)).mp
      (by simpa only [Lp.toLp_coeFn] using HY)
    simpa using HH
  have H1:=squareEnergy_tendsto (fun n j=>⇑(gN n j)) (fun j=>⇑(X j)) (fun n j=>by simpa using Lp.memLp (gN n j))
    (fun j=>by simpa using Lp.memLp (X j)) HXe
  have H2:=squareEnergy_tendsto (fun n j=>⇑(yN n j)) (fun j=>⇑(Op j (X j))) (fun n j=>by simpa using Lp.memLp (yN n j))
    (fun j=>by simpa using Lp.memLp (Op j (X j))) HYe
  have Hn:∀ n,squareEnergy (fun j=>⇑(yN n j))≤R*squareEnergy (fun j=>⇑(gN n j)):=by
    intro n
    let Z:=fun j=>coreL2 _ (G j n)
    have HZ:∀ j,MemLp (Z j) 4 volume:=fun j=>by simpa using coreL2_mem_p _ (G j n)
    have H0:=HH Z HZ
    have Hinput:∀ i,⇑(gN n i)=ᵐ[volume] ⇑(Z i):=fun i=>(coreL2_ae _ (G i n)).symm
    have Houtput:∀ i,⇑(yN n i)=ᵐ[volume] ⇑(T (S i).symbol (Z i)):=by
      intro i
      change ⇑(Op i (G i n).val)=ᵐ[volume] _
      unfold Op
      rw [actualEndpointOperator_on_core]
      exact endpointCoreMap_ae _ _ _
    rw [squareEnergy_congr_ae Hinput,squareEnergy_congr_ae Houtput]
    exact H0
  exact le_of_tendsto_of_tendsto' H2 (tendsto_const_nhds.mul H1) Hn

end
end R210.Actual
