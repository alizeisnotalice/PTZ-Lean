import R339.CSWZUniformBranchGain
import R339.CSWZFurstIntervalGain
import R339.CSWZBranchHighDecomposition
import R339.CSWZBranchGainAggregate
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 6000000

/-- CSWZ II Lemma 3.5(i), on genuine uniform reference trees, in
the positive chart. The density and direction constants are
uniform powers of the fine resolution. The explicit KT premise
is the previous current exponent, not the claimed improvement. -/
theorem actual_uniform_high_gain {B k m:ℕ}(hB:0 < B)(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(ht:k < t)(htD:t ≤ ((k+m:ℕ):ℝ))
    (hKT:PositiveKTFurst B k m s η):
    ∃ε ρ:ℝ,0 < ε∧0 < ρ∧∃J:ℕ,∀j ≥ J,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
        (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
        (∀i ≤ j,(k:ℝ)*(i:ℝ)-ε*(j:ℝ) ≤ cubeBranchLog B U i)→
        (t-ε)*(j:ℝ) ≤ cubeBranchLog B U j→
      DenseFurstGain B k m j U s ((baseScale B j)^(-ε)) (((k:ℝ)-η+ρ)*(j:ℝ)):=by
  let D:ℝ≥0:=(k+m:ℕ)
  let θ:=1-(t-k)/(2*((D:ℝ)-k))
  have hkR:0 < (k:ℝ):=by exact_mod_cast hk
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hD:0 < (D:ℝ)-(k:ℝ):=by unfold D;push_cast;linarith only [hmR]
  have hθ:θ < 1:=by unfold θ;linarith only [div_pos (sub_pos.mpr ht) (show 0 < 2*((D:ℝ)-k) by positivity)]
  let G:=η*(1-θ)
  have hG:0 < G:=mul_pos hη (sub_pos.mpr hθ)
  let r:=G/16
  have hr:0 < r:=by unfold r;positivity
  obtain ⟨A,ξ,hA,hAr,hξ,hξr,Jlocal,hLocal⟩:=actual_uniform_local_branch_gains hB hk hm hs hs1 hr hKT
  obtain ⟨hθ0,hθ1,e0,τ,he0,hτ,JD,hDec⟩:=
    actual_high_branch_decomposition D hkR ht (by simpa [D] using htD) hξ
  obtain ⟨Jmax,hJmax⟩:=exists_nat_gt (2/τ+1)
  obtain ⟨JB,hBud⟩:=actual_branch_schedule_budget hB k m Jmax Jlocal hA hτ hr
  let ε:=min e0 (A*τ/2)
  have hε:0 < ε:=lt_min he0 (by positivity)
  refine ⟨ε,G/2,hε,by positivity,max JD JB,?_⟩
  intro j hj U hUg hU hHalf hLow hSize
  let f:=branchLine (clampBranch j (cubeBranchLog B U))
  have Hf:=actual_cube_branch_profile hB hUg hU hHalf
  have hf:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i:=Hf.2.2.2.1
  have hMon:Monotone f:=Hf.1
  have hL:LipschitzWith D f:=Hf.2.1
  have hf0:f 0=0:=Hf.2.2.1
  have hF:∀x∈Icc (0:ℝ) (j:ℝ),(k:ℝ)*x-e0*(j:ℝ) ≤ f x:=by
    simpa only [f,sub_eq_add_neg,neg_mul] using finite_branchLine_affine_lower j (cubeBranchLog B U) (k:ℝ) (-e0*(j:ℝ))
      (fun i hi=>by have H:=hLow i hi;have HE:=mul_le_mul_of_nonneg_right (show ε ≤ e0 from min_le_left _ _) (Nat.cast_nonneg (α:=ℝ) j);linarith only [H,HE])
  have hFj:(t-e0)*(j:ℝ) ≤ f j:=by
    rw [hf j le_rfl]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (show ε ≤ e0 from min_le_left _ _) t) (Nat.cast_nonneg _)).trans hSize
  obtain ⟨hj0,hDecJ⟩:=hDec j ((le_max_left _ _).trans hj)
  obtain ⟨L,S,hS,hRep,hDis,hW,hLen,hSL,hSuper,hNear⟩:=hDecJ f hL hf0 hF hFj
  have hJR:0 < (j:ℝ):=by exact_mod_cast hj0
  have hBounds:∀p∈L,0 ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ (j:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)≤(b:ℝ);exact_mod_cast hab.le,by change (b:ℝ)≤(j:ℝ);exact_mod_cast hb⟩
  have hCount:2*L.card+1 ≤ Jmax:=by
    have H:=branch_block_count hJR hτ L hBounds hDis hW
    have H0:2/τ=2*(1/τ):=by ring
    rw [H0] at hJmax
    have HR:2*(L.card:ℝ)+1≤(Jmax:ℝ):=by linarith only [H,hJmax]
    exact_mod_cast HR

  let C:=(baseScale B j)^(-(A*τ/2))
  let Cmax:=(baseScale B j)^(-(A*τ))
  have HB:=hBud j ((le_max_right _ _).trans hj)
  let e:=ξ+A+r
  let g:=fun p:ℝ×ℝ=>if p∈S then ((k:ℝ)-e-η)*(p.2-p.1) else ((k:ℝ)-e)*(p.2-p.1)
  have hLG:∀a b:ℕ,realBranchCell (a,b)∈L→∀q∈cubeParent B a U,
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s Cmax (g (realBranchCell (a,b))):=by
    intro a b hp q hq
    let p:=realBranchCell (a,b)
    have hRep':a < b ∧ b ≤ j:=by
      obtain ⟨a',b',ha',hb',hEq⟩:=hRep p hp
      have HA:(a:ℝ)=a':=congrArg Prod.fst hEq
      have HB:(b:ℝ)=b':=congrArg Prod.snd hEq
      have ea:a=a':=by exact_mod_cast HA
      have eb:b=b':=by exact_mod_cast HB
      simpa only [ea,eb] using And.intro ha' hb'
    have hWidth:((b-a:ℕ):ℝ)=(b:ℝ)-(a:ℝ):=Nat.cast_sub hRep'.1.le
    have hWide:τ*(j:ℝ) ≤ ((b-a:ℕ):ℝ):=by rw [hWidth];exact hW p hp
    obtain ⟨hJ,hCA⟩:=HB.2.2.2 (b-a) hWide
    have HR:=actual_zoom_local_branch_gains hB hRep'.1 hRep'.2 hUg hU f hf hLocal hJ (Real.rpow_pos_of_pos (baseScale_pos B j) _) hCA hq
    by_cases hs:p∈S
    · have HF:=hSuper p hs
      have HG:=HR.1 HF.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_pos hs]
      have H:((k:ℝ)-ξ)*((b:ℝ)-(a:ℝ)) ≤ f b-f a:=HF.1
      unfold e realBranchCell
      nlinarith only [H]
    · have H:=hNear p (Finset.mem_sdiff.mpr ⟨hp,hs⟩)
      let t0:=branchSlope f (a:ℝ) (b:ℝ)
      have ht0:t0∈Icc (0:ℝ) ((k+m:ℕ):ℝ):=branchSlope_mem_range hMon hL (show (a:ℝ)<(b:ℝ) by exact_mod_cast hRep'.1)
      have H1: (k:ℝ)-ξ ≤ min t0 (k:ℝ):=le_min H.1 (by linarith only [hξ])
      have HG:=HR.2 t0 ht0 H.2
      apply denseGain_mono_exponent hB _ HG
      change (if p∈S then _ else _) ≤ _
      rw [if_neg hs]
      have H2:(k:ℝ)-e ≤ min t0 (k:ℝ)-r:=by unfold e;linarith only [H1,hA]
      exact mul_le_mul_of_nonneg_right H2 (sub_nonneg.mpr (show (a:ℝ)≤(b:ℝ) by exact_mod_cast hRep'.1.le))
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have HG:=actual_denseGain_interval_family hB U hUg hU hBox s C Cmax HB.1 L g hRep hDis hCount HB.2.1 hLG
  have Hsum:=actual_high_gain_sum (e:=e) (η:=η) (θ:=θ) (ξ:=ξ) hJR.le hkR.le (by unfold e;positivity) hη.le
    L S hS g hBounds hDis hLen hSL
    (fun p hp=>by simp [g,hp])
    (fun p hp=>by simp [g,(Finset.mem_sdiff.mp hp).2])
  have hSlack:e+(k:ℝ)*ξ+r ≤ G/2:=by
    have H1:ξ+(k:ℝ)*ξ ≤ r:=by
      have H:=mul_nonneg hξ.le (show 0 ≤ ((k+m:ℕ):ℝ) by positivity)
      nlinarith only [hξr,H]
    unfold e r at *
    linarith only [H1,hAr,hG]
  have hE:((k:ℝ)-η+G/2)*(j:ℝ) ≤ (∑p∈L,g p)-(Jmax:ℝ)*(Real.log (furstProductLoss k m ((B*j+2)*(k+m+k*m)))/macroLog B):=by
    have H:=HB.2.2.1
    have H1:((k:ℝ)-η+G/2) ≤ (k:ℝ)-e-η*θ-(k:ℝ)*ξ-r:=by unfold G at hSlack ⊢;nlinarith only [hSlack]
    have H2:=mul_le_mul_of_nonneg_right H1 hJR.le
    calc
      _≤((k:ℝ)-e-η*θ-(k:ℝ)*ξ-r)*(j:ℝ):=H2
      _=((k:ℝ)-e-η*θ-(k:ℝ)*ξ)*(j:ℝ)-r*(j:ℝ):=by ring
      _≤(∑p∈L,g p)-r*(j:ℝ):=sub_le_sub_right Hsum _
      _≤_:=sub_le_sub_left H _
  have HH:=denseGain_mono_exponent hB hE HG
  exact denseGain_mono_constant (Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B j) (dyScale_le_one _) (by unfold ε;linarith only [min_le_right e0 (A*τ/2)])) HH
end
end R339.CSWZ
