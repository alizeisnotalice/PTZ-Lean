import R407.ActualTraceNormCore
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma actualTracePNorm_star (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD){p:ℝ}(hp:0<p):
    actualTracePNorm D hD p (star T)=actualTracePNorm D hD p T := by
  unfold actualTracePNorm
  rw [actualTraceMoment_star D hD T hT hp]

/-- True projection left action is contractive for all p≥1 in the
genuine Plancherel trace norm, by unitary averaging rather than any
unproved operator-monotonicity of arbitrary spectral powers. -/
theorem actualTraceProjection_left (P T:OrbitOp (Γ:=Γ) D)
    (hP:P∈TrueOrbitVNSet D hD)(hT:T∈TrueOrbitVNSet D hD)
    (hP2:P^2=P)(hPs:IsSelfAdjoint P){p:ℝ}(hp:1≤p)(hTf:actualTraceMoment D hD p T≠∞):
    actualTraceMoment D hD p (P*T)≠∞ ∧ actualTracePNorm D hD p (P*T)≤actualTracePNorm D hD p T := by
  let U:OrbitOp (Γ:=Γ) D:=(2:ℂ)•P-1
  have hUm:U∈TrueOrbitVNSet D hD:=by
    apply Set.mem_centralizer_iff.mpr
    intro B hB
    change B*((2:ℂ)•P-1)=((2:ℂ)•P-1)*B
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,Set.mem_centralizer_iff.mp hP B hB]
  have hUs:star U=U:=by unfold U;rw [star_sub,star_one,star_smul,hPs.star_eq];simp
  have hU:star U*U=1:=by
    rw [hUs]
    unfold U
    simp only [sub_mul,mul_sub,one_mul,mul_one,mul_smul_comm,smul_mul_assoc,smul_smul]
    rw [←pow_two,hP2]
    module
  have he:P*T=((1/2:ℂ))•(T+U*T):=by
    unfold U
    rw [sub_mul,one_mul,smul_mul_assoc]
    module
  have hUT:=actual_bicomm_mul _ hUm hT
  have hm:=actualTraceMoment_unitary_left D hD T U hU p
  have hn:actualTracePNorm D hD p (U*T)=actualTracePNorm D hD p T:=by
    unfold actualTracePNorm
    rw [hm]
  have hF:=actualTraceMoment_add_finite D hD T (U*T) hT hUT hp hTf (hm.symm ▸ hTf)
  have hp0:0<p:=zero_lt_one.trans_le hp
  constructor
  · rw [he,actualTraceMoment_smul D hD _ _ hp0]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF
  · rw [he,actualTracePNorm_smul D hD _ _ hp0]
    have ht:=actualTracePNorm_triangle D hD T (U*T) hT hUT hp hTf (hm.symm ▸ hTf)
    rw [hn] at ht
    have hhalf:‖(1/2:ℂ)‖=1/2:=by norm_num [norm_div]
    rw [hhalf]
    linarith

theorem actualTraceProjection_right (P T:OrbitOp (Γ:=Γ) D)
    (hP:P∈TrueOrbitVNSet D hD)(hT:T∈TrueOrbitVNSet D hD)
    (hP2:P^2=P)(hPs:IsSelfAdjoint P){p:ℝ}(hp:1≤p)(hTf:actualTraceMoment D hD p T≠∞):
    actualTraceMoment D hD p (T*P)≠∞ ∧ actualTracePNorm D hD p (T*P)≤actualTracePNorm D hD p T := by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hs:=tensorVN_star_mem_general D hD T hT
  have hh:=actualTraceProjection_left D hD P (star T) hP hs hP2 hPs hp
    (by rw [actualTraceMoment_star D hD T hT hp0];exact hTf)
  have he:=actualTraceMoment_star D hD (T*P) (actual_bicomm_mul _ hT hP) hp0
  have hn:=actualTracePNorm_star D hD (T*P) (actual_bicomm_mul _ hT hP) hp0
  rw [StarMul.star_mul,hPs.star_eq] at he hn
  rw [he,hn,actualTracePNorm_star D hD T hT hp0] at hh
  exact hh

end
end R407
