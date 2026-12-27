import Caloric.ActualJWInversionExitLaw

/-! Actual planar affine similarity covariance, preserving all
analytic PWB classes and therefore the true bounded Brownian exit
laws. Together with verified nonsingular inversion this will
transport finite chart coordinates and grid normalization.
Source-only. -/
noncomputable section
open scoped NNReal ENNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric Complex MeasureTheory InnerProductSpace
set_option maxHeartbeats 1600000

def jwAffineHomeo (a b:ℂ)(hb:b≠0):ℂ≃ₜℂ where
  toFun z:=a+b*z
  invFun w:=b⁻¹*(w-a)
  left_inv z:=by field_simp [hb] <;> ring
  right_inv z:=by field_simp [hb] <;> ring
  continuous_toFun:=continuous_const.add (continuous_const.mul continuous_id)
  continuous_invFun:=continuous_const.mul (continuous_id.sub continuous_const)

theorem jwAffine_apply (a b:ℂ)(hb:b≠0)(z:ℂ):
    jwAffineHomeo a b hb z=a+b*z:=rfl
theorem jwAffine_symm_apply (a b:ℂ)(hb:b≠0)(z:ℂ):
    (jwAffineHomeo a b hb).symm z=b⁻¹*(z-a):=rfl

theorem jwAffine_dist (a b:ℂ)(hb:b≠0)(x y:ℂ):
    dist (jwAffineHomeo a b hb x) (jwAffineHomeo a b hb y)=‖b‖*dist x y:=by
  rw [dist_eq_norm,dist_eq_norm,jwAffine_apply,jwAffine_apply]
  rw [show (a+b*x)-(a+b*y)=b*(x-y) by ring,norm_mul]

theorem jwAffine_symm_analytic (a b:ℂ)(hb:b≠0)(z:ℂ):
    AnalyticAt ℂ (jwAffineHomeo a b hb).symm z:=by
  change AnalyticAt ℂ (fun w:ℂ=>b⁻¹*(w-a)) z
  fun_prop

theorem jwAffine_symm_Homeo (a b:ℂ)(hb:b≠0):
    (jwAffineHomeo a b hb).symm=jwAffineHomeo (-(b⁻¹*a)) b⁻¹ (inv_ne_zero hb):=by
  ext z
  rw [jwAffine_symm_apply,jwAffine_apply]
  ring

theorem jwAffine_upper_class {D:Set ℂ}{f:ℂ→ℝ}{v:ℂ→EReal}
    (a b:ℂ)(hb:b≠0)(hV:complexUpperClass D f v):
    complexUpperClass ((jwAffineHomeo a b hb) ⁻¹' D)
      (f∘jwAffineHomeo a b hb) (v∘jwAffineHomeo a b hb):=by
  let T:=jwAffineHomeo a b hb
  have hMaps:MapsTo T (T ⁻¹' D) D:=fun _ h=>h
  refine ⟨hV.1.comp T.continuous.continuousOn hMaps,?_,?_,?_⟩
  · intro c r hr hSub h hh hH hB y hy
    let R:=‖b‖*r
    have hBn:0<‖b‖:=norm_pos_iff.mpr hb
    have hR:0<R:=mul_pos hBn hr
    have hMapBall:∀w:ℂ,T.symm w∈ball c r↔w∈ball (T c) R:=by
      intro w
      have he:=jwAffine_dist a b hb (T.symm w) c
      change dist (T (T.symm w)) (T c)=‖b‖*dist (T.symm w) c at he
      rw [T.apply_symm_apply] at he
      rw [mem_ball,mem_ball,he]
      exact (mul_lt_mul_iff_of_pos_left hBn).symm
    have hMapClosed:∀w:ℂ,T.symm w∈closedBall c r↔w∈closedBall (T c) R:=by
      intro w
      have he:=jwAffine_dist a b hb (T.symm w) c
      change dist (T (T.symm w)) (T c)=‖b‖*dist (T.symm w) c at he
      rw [T.apply_symm_apply] at he
      rw [mem_closedBall,mem_closedBall,he]
      exact (mul_le_mul_iff_of_pos_left hBn).symm
    have hMapSphere:∀w:ℂ,T.symm w∈sphere c r↔w∈sphere (T c) R:=by
      intro w
      rw [←closedBall_sdiff_ball,←closedBall_sdiff_ball,Set.mem_sdiff,Set.mem_sdiff,
        hMapClosed,hMapBall]
    have hSub':closedBall (T c) R⊆D:=by
      intro w hw
      have h0:=hSub ((hMapClosed w).mpr hw)
      change T (T.symm w)∈D at h0
      simpa using h0
    have hm:MapsTo T.symm (closedBall (T c) R) (closedBall c r):=
      fun w hw=>(hMapClosed w).mpr hw
    have hc':ContinuousOn (h∘T.symm) (closedBall (T c) R):=
      hh.comp T.symm.continuous.continuousOn hm
    have hH':HarmonicOnNhd (h∘T.symm) (ball (T c) R):=
      fun w hw=>jw_harmonicAt_comp_analytic (hH _ ((hMapBall w).mpr hw))
        (jwAffine_symm_analytic a b hb w)
    have hB':∀w∈sphere (T c) R,((h∘T.symm) w:EReal)≤v w:=by
      intro w hw
      have H:=hB _ ((hMapSphere w).mpr hw)
      change (h (T.symm w):EReal)≤v (T (T.symm w)) at H
      simpa only [Function.comp_apply,T.apply_symm_apply] using H
    have hy':T y∈ball (T c) R:=(hMapBall (T y)).mp (by simpa using hy)
    have H:=hV.2.1 (T c) R hR hSub' (h∘T.symm) hc' hH' hB' _ hy'
    simpa only [Function.comp_apply,T.symm_apply_apply] using H
  · obtain ⟨L,hL⟩:=hV.2.2.1
    exact ⟨L,fun y hy=>hL _ hy⟩
  · intro e he ε hε
    change e∈frontier (T ⁻¹' D) at he
    rw [←T.preimage_frontier] at he
    have hLim:Tendsto T (𝓝[T ⁻¹' D] e) (𝓝[D] (T e)):=
      T.continuous.continuousWithinAt.tendsto_nhdsWithin hMaps
    exact hLim.eventually (hV.2.2.2 _ he ε hε)

theorem jwAffine_upper_class_iff {D:Set ℂ}{f:ℂ→ℝ}{v:ℂ→EReal}
    (a b:ℂ)(hb:b≠0):
    complexUpperClass D f v↔
      complexUpperClass ((jwAffineHomeo a b hb) ⁻¹' D)
        (f∘jwAffineHomeo a b hb) (v∘jwAffineHomeo a b hb):=by
  refine ⟨jwAffine_upper_class a b hb,?_⟩
  intro hv
  have H:=jwAffine_upper_class (-(b⁻¹*a)) b⁻¹ (inv_ne_zero hb) hv
  rw [←jwAffine_symm_Homeo a b hb] at H
  let T:=jwAffineHomeo a b hb
  have hD:T.symm ⁻¹' (T ⁻¹' D)=D:=by ext z;simp
  have hF:(f∘T)∘T.symm=f:=by funext z;simp
  have hV:(v∘T)∘T.symm=v:=by funext z;simp
  change complexUpperClass (T.symm ⁻¹' (T ⁻¹' D)) ((f∘T)∘T.symm) ((v∘T)∘T.symm) at H
  rwa [hD,hF,hV] at H

theorem jwAffine_PerronUpper {D:Set ℂ}(a b:ℂ)(hb:b≠0)(f:ℂ→ℝ)(z:ℂ):
    complexPerronUpper D f (jwAffineHomeo a b hb z)=
      complexPerronUpper ((jwAffineHomeo a b hb) ⁻¹' D)
        (f∘jwAffineHomeo a b hb) z:=by
  let T:=jwAffineHomeo a b hb
  unfold complexPerronUpper
  congr 1
  ext q
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v∘T,(jwAffine_upper_class_iff a b hb).mp hv,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    let v:=w∘T.symm
    have he:v∘T=w:=by funext z;simp [v]
    exact ⟨v,(jwAffine_upper_class_iff a b hb).mpr (he.symm ▸ hw),by
      change w z=w (T.symm (T z))
      rw [T.symm_apply_apply]⟩

end Caloric.Actual
