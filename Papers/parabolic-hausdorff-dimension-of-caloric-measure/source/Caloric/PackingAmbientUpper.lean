import Caloric.ActualPackingDimension
import Caloric.ActualAmbientDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Genuine packing dimension upper bound n+2 from true volume of
disjoint balls of variable radii. Uses countable-cover stabilization,
not an upper box dimension surrogate. Source-only. -/
noncomputable section
open scoped NNReal ENNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Metric Set Filter MeasureTheory Real
set_option maxHeartbeats 1200000

theorem packVolume_weight {n:ℕ}(hn:0<n){s:ℝ≥0}
    (hs:((n+2:ℕ):ℝ)<(s:ℝ)){δ r:ℝ≥0}(hr:0<r)(hrδ:r≤δ)
    (x:SpaceTime n):
    ((↑(2*r):ℝ≥0∞)^(s:ℝ))≤
      ENNReal.ofReal ((2:ℝ)^(s:ℝ)/paraVolumeFactor n)*
      (↑δ:ℝ≥0∞)^((s:ℝ)-((n+2:ℕ):ℝ))*paraVolume n (ball x (r:ℝ)):=by
  have hrR:0<(r:ℝ):=hr
  have hδR:(r:ℝ)≤(δ:ℝ):=hrδ
  have hV:=paraVolumeFactor_pos n
  have hExp:0<(s:ℝ)-((n+2:ℕ):ℝ):=sub_pos.mpr hs
  rw [paraVolume_ball_simple hn x hrR]
  have hA : (↑(2*r):ℝ≥0∞)=ENNReal.ofReal (2*(r:ℝ)):=by
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_coe_nnreal]
    norm_num
  have hPow1:=ENNReal.ofReal_rpow_of_nonneg
    (x:=2*(r:ℝ)) (p:=(s:ℝ)) (by positivity) s.2
  have hPow2:=ENNReal.ofReal_rpow_of_nonneg
    (x:=(δ:ℝ)) (p:=(s:ℝ)-((n+2:ℕ):ℝ)) δ.2 hExp.le
  rw [hA,hPow1,←(ENNReal.ofReal_coe_nnreal (p:=δ)),hPow2]
  have hC:0≤(2:ℝ)^(s:ℝ)/paraVolumeFactor n:=div_nonneg (Real.rpow_nonneg (by norm_num) _) hV.le
  have hCd:0≤((2:ℝ)^(s:ℝ)/paraVolumeFactor n)*(δ:ℝ)^((s:ℝ)-((n+2:ℕ):ℝ)):=
    mul_nonneg hC (Real.rpow_nonneg δ.2 _)
  rw [←ENNReal.ofReal_mul hV.le,←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul hCd]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by norm_num) hrR.le]
  have hPow:(r:ℝ)^(s:ℝ)=(r:ℝ)^((s:ℝ)-((n+2:ℕ):ℝ))*(r:ℝ)^(n+2):=by
    rw [←Real.rpow_natCast,←Real.rpow_add hrR]
    congr 1
    ring
  rw [hPow]
  have hP:=Real.rpow_le_rpow hrR.le hδR hExp.le
  calc
    _≤(2:ℝ)^(s:ℝ)*((δ:ℝ)^((s:ℝ)-((n+2:ℕ):ℝ))*(r:ℝ)^(n+2)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (by positivity)) (by positivity)
    _=_:=by field_simp [hV.ne'] <;> ring

theorem packingAtScale_para_ball_bound {n:ℕ}(hn:0<n){s:ℝ≥0}
    (hs:((n+2:ℕ):ℝ)<(s:ℝ))(z:SpaceTime n){R:ℝ}(hR:0<R)
    {δ:ℝ≥0}(hδ:δ≤1):
    packingAtScale s δ (ball z R)≤
      (ENNReal.ofReal ((2:ℝ)^(s:ℝ)/paraVolumeFactor n)*paraVolume n (ball z (R+1)))*
        (↑δ:ℝ≥0∞)^((s:ℝ)-((n+2:ℕ):ℝ)):=by
  unfold packingAtScale
  apply iSup_le
  intro A
  apply iSup_le
  intro r
  apply iSup_le
  intro hp
  let C:=ENNReal.ofReal ((2:ℝ)^(s:ℝ)/paraVolumeFactor n)*
    (↑δ:ℝ≥0∞)^((s:ℝ)-((n+2:ℕ):ℝ))
  have hU:(⋃x∈A,ball x (r x:ℝ))⊆ball z (R+1):=by
    intro w hw
    obtain ⟨x,hx,hw⟩:=mem_iUnion₂.mp hw
    have hxD:dist x z<R:=hp.1 hx
    have hwD:dist w x<(r x:ℝ):=hw
    have hrD:(r x:ℝ)≤1:=by exact_mod_cast ((hp.2.1 x hx).2.trans hδ)
    change dist w z<R+1
    exact (dist_triangle w x z).trans_lt (by linarith)
  calc
    _≤∑x∈A,C*paraVolume n (ball x (r x:ℝ)):=
      Finset.sum_le_sum (fun x hx=>packVolume_weight hn hs (hp.2.1 x hx).1 (hp.2.1 x hx).2 x)
    _=C*paraVolume n (⋃x∈A,ball x (r x:ℝ)):=by
      rw [←Finset.mul_sum,measure_biUnion_finset hp.2.2 (fun _ _=>measurableSet_ball)]
    _≤C*paraVolume n (ball z (R+1)):=mul_le_mul_right (measure_mono hU) _
    _=_:=by unfold C;ac_rfl

theorem packingPremeasure_para_ball_zero {n:ℕ}(hn:0<n){s:ℝ≥0}
    (hs:((n+2:ℕ):ℝ)<(s:ℝ))(z:SpaceTime n){R:ℝ}(hR:0<R):
    packingPremeasure s (ball z R)=0:=by
  let δ(k:ℕ):ℝ≥0:=(1/2:ℝ≥0)^k
  have hδp(k:ℕ):0<δ k:=pow_pos (by norm_num) _
  have hδ1(k:ℕ):δ k≤1:=pow_le_one₀ (show 0≤(1/2:ℝ≥0) by norm_num) (by norm_num)
  have hδ:Tendsto (fun k=>(↑(δ k):ℝ≥0∞)) atTop (𝓝 0):=by
    have h:=ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (r:=(↑(1/2:ℝ≥0):ℝ≥0∞)) (by norm_num)
    simpa only [δ,ENNReal.coe_pow] using h
  let C:=ENNReal.ofReal ((2:ℝ)^(s:ℝ)/paraVolumeFactor n)*paraVolume n (ball z (R+1))
  have hC:C≠⊤:=by
    unfold C
    rw [paraVolume_ball_simple hn z (by linarith)]
    finiteness
  have hT:Tendsto (fun k=>C*(↑(δ k):ℝ≥0∞)^((s:ℝ)-((n+2:ℕ):ℝ))) atTop (𝓝 0):=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hC (sub_pos.mpr hs)).comp hδ
  apply le_antisymm _ zero_le
  apply ge_of_tendsto hT
  apply Eventually.of_forall
  intro k
  unfold packingPremeasure
  exact (iInf_le_of_le (δ k) (iInf_le _ (hδp k))).trans
    (packingAtScale_para_ball_bound hn hs z hR (hδ1 k))

theorem packingOuter_para_zero {n:ℕ}(hn:0<n){s:ℝ≥0}
    (hs:((n+2:ℕ):ℝ)<(s:ℝ))(E:Set (SpaceTime n)):
    packingOuter s E=0:=by
  let z:SpaceTime n:=(0,timeMake 0)
  let B(k:ℕ):Set (SpaceTime n):=ball z ((k:ℝ)+1)
  have hCover:E⊆⋃k,B k:=by
    intro w hw
    obtain ⟨k,hk⟩:=exists_nat_gt (dist w z)
    exact mem_iUnion.mpr ⟨k,by change dist w z<(k:ℝ)+1;linarith⟩
  apply le_antisymm _ zero_le
  unfold packingOuter
  refine (iInf_le_of_le B (iInf_le _ hCover)).trans_eq ?_
  have hZ(k:ℕ):packingPremeasure s (B k)=0:=
    packingPremeasure_para_ball_zero hn hs z (by positivity)
  simp [hZ]

theorem actual_para_ambient_packing_dim_le {n:ℕ}(hn:0<n)(E:Set (SpaceTime n)):
    packingDimension E≤((n+2:ℕ):ℝ≥0∞):=by
  apply le_of_not_gt
  intro h
  obtain ⟨s,hs,hs'⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hsR:((n+2:ℕ):ℝ)<(s:ℝ):=by exact_mod_cast hs
  have h0:=packingOuter_para_zero hn hsR E
  have hd:packingDimension E≤(s:ℝ≥0∞):=by
    unfold packingDimension
    exact iInf_le_of_le s (iInf_le _ h0)
  exact hs'.not_ge hd

end Caloric.Actual
