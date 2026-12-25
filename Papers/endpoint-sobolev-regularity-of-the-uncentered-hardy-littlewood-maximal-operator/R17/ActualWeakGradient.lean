import R17.VectorMollification
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual distributional W11 gradient on locally integrable functions;
global integrability of the datum is always stated separately where
used. No pointwise differentiability field is assumed. -/
def WeakGradient (u:X d→ℝ) (F:X d→X d):Prop:=
  Integrable F volume ∧ ∀(φ:X d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
    ∀v:X d,-(∫x,u x*fderiv ℝ φ x v ∂volume)=∫x,φ x*@inner ℝ _ _ (F x) v ∂volume

lemma weakGradient_densityPolar {u:X d→ℝ} {F:X d→X d} (hW:WeakGradient u F)
    (hm:Measurable F):
    ∃ G:PolarGradient univ u,G.mass=vectorDensity volume F:=by
  exact ⟨densityPolar volume F hm hW.1 hW.2,rfl⟩

/-- The exact vector gradient of the smooth scalar mollification is
the actual mollified weak gradient. The smooth test in the defining
IBP identity is the literal shifted normalized bump. -/
theorem weakGradient_mollification {u:X d→ℝ} {F:X d→X d}
    (hu:LocallyIntegrable u volume) (hW:WeakGradient u F) (n:ℕ) (x:X d):
    gradient (mollification u n) x=vectorMollification F n x:=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkC:Continuous k:=φ.continuous_normed
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hk:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) k:=φ.contDiff_normed
  have hk1:ContDiff ℝ 1 k:=hk.of_le (by norm_num)
  have hD:=hkS.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu hk1 x
  have H(v:X d):fderiv ℝ (mollification u n) x v=∫y,k (x-y)*@inner ℝ _ _ (F y) v ∂volume:=by
    change fderiv ℝ (u ⋆[lsmul ℝ ℝ,volume] k) x v=_
    rw [hD.fderiv,convolution_precompR_apply (lsmul ℝ ℝ) hu (hkS.fderiv ℝ) (hk1.continuous_fderiv (by norm_num)) x v]
    let ψ:X d→ℝ:=fun y=>k (x-y)
    have hψ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) ψ:=hk.comp (by fun_prop)
    have hψs:HasCompactSupport ψ:=(isCompact_closedBall x φ.rOut).of_isClosed_subset
      isClosed_closure (shifted_bump_support φ x)
    have hd(y:X d):fderiv ℝ ψ y v= -(fderiv ℝ k (x-y) v):=by
      have H:=((hk1.differentiable (by norm_num) (x-y)).hasFDerivAt.comp y
        ((hasFDerivAt_const x y).sub (hasFDerivAt_id y)))
      change fderiv ℝ (k ∘ fun z=>x-z) y v=-(fderiv ℝ k (x-y) v)
      rw [H.fderiv]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.zero_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.neg_apply,zero_sub,map_neg]
    have HI:=hW.2 ψ hψ hψs v
    simp_rw [hd,mul_neg,integral_neg,neg_neg] at HI
    exact HI
  have hJ:Integrable (fun y=>k y • F (x-y)) volume:=
    hkS.convolutionExists_left (lsmul ℝ ℝ (E:=X d)) hkC hW.1.locallyIntegrable x
  have hV(v:X d):@inner ℝ _ _ (vectorMollification F n x) v=
      ∫y,k (x-y)*@inner ℝ _ _ (F y) v ∂volume:=by
    let L: X d→L[ℝ]ℝ:=innerSL ℝ v
    have HI:=L.integral_comp_comm hJ
    unfold vectorMollification
    rw [real_inner_comm]
    change L (∫y,k y • F (x-y) ∂volume)=_
    rw [←HI]
    have he:(fun y:X d=>L (k y • F (x-y)))=fun y=>k y*@inner ℝ _ _ (F (x-y)) v:=by
      funext y
      rw [map_smul,smul_eq_mul]
      change k y*@inner ℝ _ _ v (F (x-y))=_
      rw [real_inner_comm v]
    rw [he]
    have H:=integral_sub_left_eq_self (fun y:X d=>k (x-y)*@inner ℝ _ _ (F y) v) volume x
    simpa [sub_sub_cancel] using H
  have hGrad:∀v:X d,@inner ℝ _ _ (gradient (mollification u n) x-vectorMollification F n x) v=0:=by
    intro v
    rw [inner_sub_left]
    have hh:@inner ℝ _ _ (gradient (mollification u n) x) v=fderiv ℝ (mollification u n) x v:=by
      rw [←InnerProductSpace.toDual_apply,gradient,LinearIsometryEquiv.apply_symm_apply]
    rw [hh,H v,hV v,sub_self]
  have hn:=hGrad (gradient (mollification u n) x-vectorMollification F n x)
  rw [real_inner_self_eq_norm_sq] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (gradient (mollification u n) x-vectorMollification F n x)]))

lemma scalar_mollification_eq (u:X d→ℝ)(n:ℕ):mollification u n=vectorMollification u n:=by
  unfold mollification
  have hL:(lsmul ℝ ℝ (E:=ℝ)).flip=lsmul ℝ ℝ:=by ext a b;simp [lsmul_apply,mul_comm]
  rw [←convolution_flip,hL]
  rfl

theorem actual_W11_smooth_L1_approx {u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hW:WeakGradient u F):
    (∀n,ContDiff ℝ 1 (mollification u n)) ∧
    (∀n,Integrable (mollification u n) volume) ∧
    (∀n,Integrable (gradient (mollification u n)) volume) ∧
    Tendsto (fun n=>∫x,|mollification u n x-u x| ∂volume) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫x,‖gradient (mollification u n) x-F x‖ ∂volume) atTop (𝓝 0):=by
  have hGrad(n:ℕ):gradient (mollification u n)=vectorMollification F n:=funext
    (weakGradient_mollification hu.locallyIntegrable hW n)
  refine ⟨fun n=>(mollification_contDiff hu.locallyIntegrable n).of_le (by norm_num),
    fun n=>(scalar_mollification_eq u n) ▸ vectorMollification_integrable hu n,
    fun n=>(hGrad n) ▸ vectorMollification_integrable hW.1 n,?_,?_⟩
  · simpa only [scalar_mollification_eq,Real.norm_eq_abs] using vectorMollification_L1_tends hu
  · simpa only [hGrad] using vectorMollification_L1_tends hW.1

end
end R17
