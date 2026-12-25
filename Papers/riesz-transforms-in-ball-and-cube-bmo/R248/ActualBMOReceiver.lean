import R248.ActualBMOAtoms

/-! Actual conversion of geometric Riesz divergence atom bounds to the
true normalized ball/cube truncated endpoint norm. The outstanding
geometric exterior estimate is an explicit input here; the receiver
itself is proven and imposes no hidden operator norm or duality premise. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000

theorem atom_coord_indicator_ae {d:ℕ} {ι:Type*} [Fintype ι] {S:Set (Space d)} {A:ι → L2Space d}
    (hA:IsBMOAtom S A) (i:ι):
    (A i:Space d → ℂ)=ᵐ[volume] S.indicator (A i):=by
  classical
  filter_upwards [hA.1 i] with x hx
  by_cases h:x∈S
  · simp [h]
  · rw [Set.indicator_of_notMem h]
    exact hx h

theorem atom_integrable {d:ℕ} {ι:Type*} [Fintype ι] {S:Set (Space d)} {A:ι → L2Space d}
    (hS:MeasurableSet S) (hfin:volume S<∞) (hA:IsBMOAtom S A) (i:ι):
    Integrable (A i:Space d → ℂ):=by
  letI:IsFiniteMeasure (volume.restrict S:Measure (Space d)):=⟨by simpa using hfin⟩
  have hi:Integrable (A i:Space d → ℂ) (volume.restrict S):=((Lp.memLp (A i)).restrict S).integrable (by norm_num)
  exact ((integrable_indicator_iff hS).mpr hi).congr (atom_coord_indicator_ae hA i).symm

theorem atom_integral_zero {d:ℕ} {ι:Type*} [Fintype ι] {S:Set (Space d)} {A:ι → L2Space d}
    (hS:MeasurableSet S) (hA:IsBMOAtom S A) (i:ι):
    ∫ x,A i x=0:=by
  rw [integral_congr_ae (atom_coord_indicator_ae hA i),integral_indicator hS]
  exact hA.2.1 i

theorem actual_bounded_pairing_le_l1 {d:ℕ} (f g:L2Space d) (hf:∀ᵐ x ∂volume,‖f x‖ ≤ 1)
    (hg:Integrable (g:Space d → ℂ)):
    ‖inner ℂ g f‖ ≤ ∫ x,‖g x‖:=by
  rw [L2.inner_def]
  apply norm_integral_le_of_norm_le hg.norm
  filter_upwards [hf] with x hx
  rw [RCLike.inner_apply,norm_mul]
  simp only [Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) hx

theorem atom_receiver_local_two {d:ℕ} (S:Set (Space d)) (hS:MeasurableSet S)
    (hpos:0 < volume S) (hfin:volume S<∞) (f:L2Space d)
    (hf:∀ᵐ x ∂volume,‖f x‖ ≤ 1) (L:ℝ)
    (hdiv:∀ A:Fin d → L2Space d,IsBMOAtom S A → 
      Integrable (rieszDivergence A:Space d → ℂ) ∧ ∫ x,‖rieszDivergence A x‖ ≤ L):
    localOscillation .two S (fun j:Fin d=>riesz j f) ≤ L:=by
  obtain ⟨A,hA,hE⟩:=actual_oscillation_atom S hS hpos hfin (fun j:Fin d=>riesz j f)
  obtain ⟨hI,hL⟩:=hdiv A hA
  have H:=actual_bounded_pairing_le_l1 f (rieszDivergence A) hf hI
  rw [riesz_divergence_pairing,hE,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (localOscillation_nonneg .two S _)] at H
  exact H.trans hL

theorem truncated_vector_of_actual_atoms {d:ℕ} (b:GeometricBasis) (p:OscExponent) (L:ℝ)
    (hdiv:∀ (c:Space d) (r:ℝ),0 < r → ∀ A:Fin d → L2Space d,
      IsBMOAtom (geometricRegion b c r) A → 
        Integrable (rieszDivergence A:Space d → ℂ) ∧ ∫ x,‖rieszDivergence A x‖ ≤ L):
    truncatedRieszVectorNorm d b p ≤ ENNReal.ofReal L:=by
  unfold truncatedRieszVectorNorm
  apply iSup_le;intro f
  apply iSup_le;intro c
  apply iSup_le;intro r
  let S:=geometricRegion b c r.val
  obtain ⟨hp,hfin⟩:=region_volume_pos_finite b c r.val r.property
  have h2:=atom_receiver_local_two S (geometricRegion_closed b c r.val).measurableSet
    hp hfin f.val f.property L (hdiv c r.val r.property)
  apply ENNReal.ofReal_le_ofReal
  cases p with
  | two=>exact h2
  | one=>exact (finite_local_osc_one_le_two S hp hfin _).trans h2

theorem finite_restricted_L2_L1 {d:ℕ} (T:Set (Space d)) (hpos:0 < volume T) (hfin:volume T<∞)
    (f:L2Space d):
    ∫ x in T,‖f x‖ ≤ Real.sqrt (regionVolume T)*‖f‖:=by
  let μ:Measure (Space d):=volume.restrict T
  letI:IsFiniteMeasure μ:=⟨by simp [μ,hfin]⟩
  let v:=regionVolume T
  have hv:0 < v:=regionVolume_pos T hpos hfin
  let h:Space d → ℝ:=fun x=>‖f x‖
  have hH:Integrable h μ:=(((Lp.memLp f).restrict T).norm.integrable (by norm_num))
  have hI:Integrable (fun x=>h x^2) μ:=(l2_norm_sq_integrable f).restrict
  let a:=v⁻¹*∫ x,h x ∂μ
  have ha:0 ≤ a:=mul_nonneg (inv_nonneg.mpr hv.le) (integral_nonneg fun _=>norm_nonneg _)
  have hn:0 ≤ ∫ x,(h x-a)^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
  have he:(fun x=>(h x-a)^2)=(fun x=>(h x^2-2*a*h x)+a^2):=by ext x;ring
  have hSub:Integrable (fun x=>h x^2-2*a*h x) μ:=hI.sub (hH.const_mul (2*a))
  rw [he,integral_add hSub (integrable_const (a^2)),integral_sub hI (hH.const_mul (2*a)),
    integral_const_mul,integral_const] at hn
  simp only [Measure.real,μ,Measure.restrict_apply_univ] at hn
  change 0 ≤ (∫ x,h x^2 ∂μ)-2*a*(∫ x,h x ∂μ)+v*a^2 at hn
  have haeq:a*v=∫ x,h x ∂μ:=by dsimp [a];field_simp
  have hsq:a^2*v ≤ ∫ x,h x^2 ∂μ:=by rw [←haeq] at hn;nlinarith
  have hglobal:(∫ x,h x^2 ∂μ) ≤ ‖f‖^2:=by
    rw [l2_norm_sq_integral]
    exact integral_mono_measure (Measure.restrict_le_self) (Eventually.of_forall fun x=>sq_nonneg _) (l2_norm_sq_integrable f)
  have hsq2:(a*v)^2 ≤ (Real.sqrt v*‖f‖)^2:=by
    simp only [mul_pow,Real.sq_sqrt hv.le]
    nlinarith [mul_le_mul_of_nonneg_right (hsq.trans hglobal) hv.le]
  rw [←haeq]
  exact le_of_sq_le_sq hsq2 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem atom_near_receiver {d:ℕ} {S T:Set (Space d)} {A:Fin d → L2Space d}
    (hSpos:0 < volume S) (hSfin:volume S<∞) (hTpos:0 < volume T) (hTfin:volume T<∞)
    (hA:IsBMOAtom S A):
    ∫ x in T,‖rieszDivergence A x‖ ≤ Real.sqrt (regionVolume T/regionVolume S):=by
  have hs:0 < regionVolume S:=regionVolume_pos S hSpos hSfin
  have ht:0 < regionVolume T:=regionVolume_pos T hTpos hTfin
  have hL:=finite_restricted_L2_L1 T hTpos hTfin (rieszDivergence A)
  have henergy:‖rieszDivergence A‖^2 ≤ (regionVolume S)⁻¹:=(riesz_divergence_energy_le A).trans hA.2.2
  have hnorm:‖rieszDivergence A‖ ≤ Real.sqrt (regionVolume S)⁻¹:=
    (Real.le_sqrt (norm_nonneg _) (inv_nonneg.mpr hs.le)).mpr henergy
  refine hL.trans ((mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [←Real.sqrt_mul ht.le,div_eq_mul_inv]

end
end R248.Actual
