import R339.CSWZUniformHighGainAllB
import R339.CSWZBranchProfileTailGeometry
import R339.CSWZSlabletUnionShadings
import R339.CSWZNonstickySmallAssembly
import R339.CSWZLargeAssembly
import R339.CSWZNonstickyLossPowers
import R339.CSWZSlabletCriticalScale
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 13000000

/-- Genuine nonsticky uniform projection gain, with all parameters
fixed independently of macro block size B. The sole induction
inputs are the previous actual positive critical and KT exponents.
The initial reference is an actual uniform grid point set. -/
theorem actual_uniform_nonsticky_gain {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η ξ:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(hξ:0 < ξ)
    (hCrit:PositiveCriticalFurst 1 k m s η)(hKT:PositiveKTFurst 1 k m s η):
    ∃μ ε ω:ℝ,0 < μ∧μ < η∧0 < ε∧0 < ω∧∀B:ℕ,0 < B→∃J0:ℕ,∀j≥J0,
      ∀U:Finset (Param (k+m)),GridPoints (baseScale B j) U→CubeUniform B j U→
      (∀p∈U,∀i,0 ≤ p i∧p i < 1)→
      (∀i ≤ j,(k:ℝ)*(i:ℝ)-ε*(j:ℝ) ≤ cubeBranchLog B U i)→
      cubeBranchLog B U j ≤ ((k:ℝ)+ω)*(j:ℝ)→
      (∃n ≤ j,(k:ℝ)*(n:ℝ)+ξ*(j:ℝ) ≤ cubeBranchLog B U n)→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈U,(S p).card=M)→(∀p∈U,∀g∈S p,StrictGridDirection (B*j) g)→
      (∀p∈U,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^(η-(k:ℝ)-μ)*(M:ℝ) ≤ (affineGridFamily (B*j) U S).card:=by
  let D:ℝ:=((k+m:ℕ):ℝ)
  have hk0:0 < (k:ℝ):=by exact_mod_cast hk
  have hD:0 < D:=by unfold D;positivity
  have hkD:(k:ℝ) < D:=by unfold D;exact_mod_cast Nat.lt_add_of_pos_right hm
  let α:=ξ/(2*D)
  have hα:0 < α:=div_pos hξ (by positivity)
  let tH:=min ((k:ℝ)+ξ) D
  have htH:(k:ℝ) < tH:=lt_min (by linarith only [hξ]) hkD
  have htHD:tH ≤ D:=min_le_right _ _
  have htHξ:tH ≤ (k:ℝ)+ξ:=min_le_left _ _
  obtain ⟨eH,rH,heH,hrH,Hhigh⟩:=actual_uniform_high_gain_allB hk hm hs hs1 hη htH htHD hKT
  let ρf:=min (rH*α/8) (η/8)
  have hρf:0 < ρf:=lt_min (by positivity) (by positivity)
  have hρfB:ρf ≤ rH*α/8:=min_le_left _ _
  obtain ⟨ef,hef,Jf,Hfine⟩:=actual_slablet_critical_local_count hCrit hρf
  let σ:=min (ef/8) ((k:ℝ)/4)
  have hσ:0 < σ:=lt_min (by positivity) (by positivity)
  have hσf:σ ≤ ef/8:=min_le_left _ _
  have hσk:σ ≤ (k:ℝ)/4:=min_le_right _ _
  let β:=σ*α/(k:ℝ)
  have hβ:0 < β:=div_pos (mul_pos hσ hα) hk0
  let ts:=(k:ℝ)-σ/2
  have hts:0 < ts:=by unfold ts;linarith only [hk0,hσk]
  have htsk:ts < (k:ℝ):=by unfold ts;linarith only [hσ]
  obtain ⟨es,rs,hes,hrs,hrsη,Js,Hsparse⟩:=actual_slablet_sparse_mid_gain hk hm hs hs1 hη hts htsk hKT
  let u:=min (rs*β/8) (η/8)
  have hu:0 < u:=lt_min (by positivity) (by positivity)
  have huB:u ≤ rs*β/8:=min_le_left _ _
  obtain ⟨ek,Jk,hek,Hkt⟩:=hKT u hu
  let ω:=min (ξ/4) (ek*α/8)
  have hω:0 < ω:=lt_min (by positivity) (by positivity)
  have hωξ:ω ≤ ξ/4:=min_le_left _ _
  have hωk:ω ≤ ek*α/8:=min_le_right _ _
  let μ:=min (rH*α/8) (min (rs*β/8) (η/8))
  have hμ:0 < μ:=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hμH:μ ≤ rH*α/8:=min_le_left _ _
  have hμS:μ ≤ rs*β/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hμη:μ ≤ η/8:=(min_le_right _ _).trans (min_le_right _ _)
  let A:Finset ℝ:={eH*α/8,ef*α/16,es*β/16,ek*α/32,σ*β/8,rH*α/64,rs*β/128,ω,η/128}
  have hA:∀a∈A,0 < a:=by
    intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with h|h|h|h|h|h|h|h|h <;> rw [h] <;> positivity
  obtain ⟨ε,hε,hEA⟩:=actual_finite_positive_budget A hA
  have heH':ε ≤ eH*α/8:=hEA _ (by simp [A])
  have hef':ε ≤ ef*α/16:=hEA _ (by simp [A])
  have hes':ε ≤ es*β/16:=hEA _ (by simp [A])
  have hek':ε ≤ ek*α/32:=hEA _ (by simp [A])
  have heσ:ε ≤ σ*β/8:=hEA _ (by simp [A])
  have herH:ε ≤ rH*α/64:=hEA _ (by simp [A])
  have hers:ε ≤ rs*β/128:=hEA _ (by simp [A])
  have heω:ε ≤ ω:=hEA _ (by simp [A])
  let a0:=min (ef*α/16) (es*β/16)
  have ha0:0 < a0:=lt_min (by positivity) (by positivity)
  have ha0f:a0 ≤ ef*α/16:=min_le_left _ _
  have ha0s:a0 ≤ es*β/16:=min_le_right _ _
  obtain ⟨J',hJ'⟩:=exists_nat_gt ((k:ℝ)/a0)
  let J:=J'+1
  have hJ:0 < J:=by unfold J;omega
  have hJbudget:(k:ℝ)/(J:ℝ) ≤ a0:=by
    apply (div_le_iff₀ (by exact_mod_cast hJ)).mpr
    have HJle:(J':ℝ) ≤ (J:ℝ):=by unfold J;push_cast;linarith
    have H:= (div_le_iff₀ ha0).mp (hJ'.le.trans HJle)
    simpa only [mul_comm] using H
  obtain ⟨Jp,Hprep⟩:=actual_nonsticky_prepare k m J hε
  obtain ⟨Jl,Hlarge⟩:=actual_large_refinement (k:=k) (m:=m) (J:=J) hε
  refine ⟨μ,ε,ω,hμ,by linarith only [hη,hμη],hε,hω,?_⟩
  intro B hB
  obtain ⟨Jh,Hh⟩:=Hhigh B hB
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let Kall:ℝ:=(2:ℝ)^7*((2*m+5:ℕ)^k:ℝ)*((2*m+5:ℕ)^(k+m):ℝ)*Kf^2
  let Kb:ℝ:=((2:ℝ)^B)^(k:ℝ)
  have hEvent:∀ᶠ j:ℕ in atTop,1 ≤ j∧Jp ≤ j∧Jl ≤ j∧
      (Jh:ℝ) ≤ α*(j:ℝ)∧(Jf:ℝ) ≤ α*(j:ℝ)∧(Js:ℝ) ≤ β*(j:ℝ)∧(Jk:ℝ) ≤ α*(j:ℝ)∧
      (k:ℝ) ≤ a0*(j:ℝ)∧Kf^2 ≤ (baseScale B j)^(-ε)∧Kall ≤ (baseScale B j)^(-ε)∧
      8 ≤ (baseScale B j)^(-ε)∧Kb ≤ (baseScale B j)^(-ε):=by
    filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop Jp,eventually_ge_atTop Jl,
      actual_depth_threshold hα (Jh:ℝ),actual_depth_threshold hα (Jf:ℝ),
      actual_depth_threshold hβ (Js:ℝ),actual_depth_threshold hα (Jk:ℝ),
      actual_depth_threshold ha0 (k:ℝ),
      baseScale_fixed_budget hB (show 0 ≤ Kf^2 by positivity) hε,
      baseScale_fixed_budget hB (show 0 ≤ Kall by unfold Kall Kf;positivity) hε,
      baseScale_fixed_budget hB (show 0 ≤ (8:ℝ) by norm_num) hε,
      baseScale_fixed_budget hB (show 0 ≤ Kb by unfold Kb;positivity) hε] with j hj hp hl hc hf hsp hkt hsmall hKf hKa h8 hKb
    exact ⟨hj,hp,hl,hc,hf,hsp,hkt,hsmall,hKf,hKa,h8,hKb⟩
  obtain ⟨J0,hJ0⟩:=eventually_atTop.mp hEvent
  refine ⟨J0,?_⟩
  intro j hj U hUg hU hHalf hLow hEnd hEx M hM S hS hDir hSp
  obtain ⟨n,hn,hEx⟩:=hEx
  obtain ⟨hj1,hjp,hjl,hJh,hJf,hJs,hJk,hKsmall,hKf,hKa,h8,hKb⟩:=hJ0 j hj
  let j0:=B*j
  let n0:=B*n
  let len:=j0-n0
  let δ:=baseScale B j
  let C:=δ^(-ε)
  have hδ:0 < δ:=baseScale_pos B j
  have hC:0 < C:=Real.rpow_pos_of_pos hδ _
  have hC1:1 ≤ C:=baseScale_negPower_one_le B j hε.le
  have hn0:n0 ≤ j0:=Nat.mul_le_mul_left B hn
  have hj0:j ≤ j0:=by unfold j0;simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega)
  have hJR:0 < (j:ℝ):=by exact_mod_cast (show 0 < j by omega)
  have hJR0:0 < (j0:ℝ):=by exact_mod_cast (show 0 < j0 by omega)
  let f:=branchLine (clampBranch j (cubeBranchLog B U))
  have Hf:=actual_cube_branch_profile hB hUg hU hHalf
  have hFa:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i:=Hf.2.2.2.1
  have hInterior:=nonsticky_scale_interior (D:=((k+m:ℕ):ℝ≥0)) Hf.2.1 Hf.1
    (by simpa only [NNReal.coe_natCast] using hD) hk0.le (by simpa only [NNReal.coe_natCast] using hkD.le)
    hξ (show ω ≤ ξ/2 by linarith only [hωξ,hξ]) (Nat.cast_nonneg j)
    (show (n:ℝ)∈Icc (0:ℝ) (j:ℝ) from ⟨by positivity,by exact_mod_cast hn⟩)
    Hf.2.2.1 (by change f (j:ℝ) ≤ _;rw [hFa j le_rfl];exact hEnd) (by change _ ≤ f (n:ℝ);rw [hFa n hn];exact hEx)
  have hnα:α*(j:ℝ) ≤ (n:ℝ):=by
    have H:α*(j:ℝ)=ξ*(j:ℝ)/(2*D):=by unfold α;ring
    rw [H]
    exact (show ξ*(j:ℝ)/(2*D) ≤ min (n:ℝ) ((j:ℝ)-n) from hInterior).trans (min_le_left _ _)
  have hlα:α*(j:ℝ) ≤ (j:ℝ)-(n:ℝ):=by
    have H:α*(j:ℝ)=ξ*(j:ℝ)/(2*D):=by unfold α;ring
    rw [H]
    exact (show ξ*(j:ℝ)/(2*D) ≤ min (n:ℝ) ((j:ℝ)-n) from hInterior).trans (min_le_right _ _)
  have hn0α:α*(j0:ℝ) ≤ (n0:ℝ):=by unfold j0 n0;push_cast;nlinarith only [mul_le_mul_of_nonneg_left hnα (Nat.cast_nonneg (α:=ℝ) B)]
  have hlenα:α*(j0:ℝ) ≤ (len:ℝ):=by unfold len;rw [Nat.cast_sub hn0];unfold j0 n0;push_cast;nlinarith only [mul_le_mul_of_nonneg_left hlα (Nat.cast_nonneg (α:=ℝ) B)]
  have hlen:0 < (len:ℝ):=(mul_pos hα hJR0).trans_le hlenα
  have hLenLe:len ≤ j0:=Nat.sub_le _ _
  have hJhn:Jh ≤ n:=by exact_mod_cast hJh.trans hnα
  have hJflen:Jf ≤ len:=by
    exact_mod_cast hJf.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hj0 : (j:ℝ) ≤ j0) hα.le).trans hlenα)
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have hParent:∀i ≤ n,cubeBranchLog B (cubeParent B n U) i=cubeBranchLog B U i:=by
    intro i hi
    unfold cubeBranchLog
    rw [cubeParent_nested hi]
  have hLowN:∀i ≤ n,(k:ℝ)*(i:ℝ)-eH*(n:ℝ) ≤ cubeBranchLog B (cubeParent B n U) i:=by
    intro i hi
    rw [hParent i hi]
    have H:=hLow i (hi.trans hn)
    have H0:=mul_le_mul_of_nonneg_right heH' (Nat.cast_nonneg (α:=ℝ) j)
    have H1:=mul_le_mul_of_nonneg_left hnα heH.le
    nlinarith only [H,H0,H1,mul_nonneg heH.le (Nat.cast_nonneg (α:=ℝ) n)]
  have hSizeN:(tH-eH)*(n:ℝ) ≤ cubeBranchLog B (cubeParent B n U) n:=by
    rw [hParent n le_rfl]
    have H1:=mul_le_mul_of_nonneg_right htHξ (Nat.cast_nonneg (α:=ℝ) n)
    have H2:=mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ j by exact_mod_cast hn) hξ.le
    nlinarith only [hEx,H1,H2,mul_nonneg heH.le (Nat.cast_nonneg (α:=ℝ) n)]
  have Hcoarse:=Hh n hJhn (cubeParent B n U) (cubeParent_grid B n U)
    ((cubeUniform_levels hUg hU).1 n hn) (cubeParent_half hHalf) hLowN hSizeN
  obtain ⟨E,hE,⟨R⟩⟩:=Hprep j0 (hjp.trans hj0) n0 hn0 U (cubeUniform_nonempty hU) hUg hBox M hM S hS hDir s C hC hSp
  obtain ⟨i,hi,Rdrop,hR0,hReq,hRall,hRcrit,hRsmall,hRlarge⟩:=sparse_actual_critical_scale len J hJ R.gx R.gxMono R.gx0 hk0 hσ.le
  have hκJ:(k:ℝ)*((len/J+1:ℕ):ℝ) ≤ a0*(len:ℝ)+k:=by
    have hDivNat:(len/J)*J ≤ len:=by rw [Nat.mul_comm];exact Nat.mul_div_le len J
    have hDiv:((len/J:ℕ):ℝ) ≤ (len:ℝ)/(J:ℝ):=(le_div_iff₀ (by exact_mod_cast hJ)).mpr (by exact_mod_cast hDivNat)
    calc
      _ ≤ (k:ℝ)*((len:ℝ)/(J:ℝ)+1):=mul_le_mul_of_nonneg_left (by push_cast;linarith only [hDiv]) hk0.le
      _=(k:ℝ)/(J:ℝ)*(len:ℝ)+k:=by ring
      _ ≤ _:=add_le_add_right (mul_le_mul_of_nonneg_right hJbudget (Nat.cast_nonneg _)) _
  have hKsmall0:(k:ℝ) ≤ a0*(j0:ℝ):=hKsmall.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hj0) ha0.le)
  have hKgapF:(k:ℝ)*((len/J+1:ℕ):ℝ) ≤ ef*(len:ℝ)/8:=by
    have H1:=mul_le_mul_of_nonneg_right ha0f (Nat.cast_nonneg (α:=ℝ) j0)
    have H2:=mul_le_mul_of_nonneg_left hlenα (show 0 ≤ ef/16 by positivity)
    have H3:=mul_le_mul_of_nonneg_left (show (len:ℝ) ≤ j0 by exact_mod_cast hLenLe) ha0.le
    nlinarith only [hκJ,hKsmall0,H1,H2,H3]
  by_cases hSmall:Rdrop ≤ σ*(len:ℝ)
  · have hFrConst:(2:ℝ)^(σ*(len:ℝ)+2*E+(k:ℝ)*((len/J+1:ℕ):ℝ)) ≤ dyScale len^(-ef):=by
      rw [dyScale_rpow_eq_two]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have H0:=mul_le_mul_of_nonneg_right hσf hlen.le
      have H1:=mul_le_mul_of_nonneg_right hef' (Nat.cast_nonneg (α:=ℝ) j0)
      have H2:=mul_le_mul_of_nonneg_left hlenα (show 0 ≤ ef/16 by positivity)
      nlinarith only [hE,H0,H1,H2,hKgapF]
    have hCbar:C ≤ (baseScale B n)^(-eH):=baseScale_rpow_depth_mono hB (by
      have H0:=mul_le_mul_of_nonneg_right heH' (Nat.cast_nonneg (α:=ℝ) j)
      have H1:=mul_le_mul_of_nonneg_left hnα heH.le
      nlinarith only [H0,H1,mul_nonneg heH.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j))])
    have hCbar2:C*C*(C*(C*C)) ≤ (baseScale B n)^(-eH):=by
      have HE:C*C*(C*(C*C))=δ^(-(5*ε)):=by
        calc
          _=C^5:=by ring
          _=_:=by change (dyScale j0^(-ε))^5=dyScale j0^(-(5*ε));simpa using dyScale_neg_pow_nat j0 5 ε
      rw [HE]
      exact baseScale_rpow_depth_mono hB (by
        have H0:=mul_le_mul_of_nonneg_right heH' (Nat.cast_nonneg (α:=ℝ) j)
        have H1:=mul_le_mul_of_nonneg_left hnα heH.le
        nlinarith only [H0,H1,mul_nonneg heH.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j))])
    have hSpfine:C*(C*C) ≤ dyScale len^(-ef):=by
      calc
        _=C^3:=by ring
        _=δ^(-(3*ε)):=by change (dyScale j0^(-ε))^3=dyScale j0^(-(3*ε));simpa using dyScale_neg_pow_nat j0 3 ε
        _ ≤ _:=dyScale_neg_depth_mono (by
          have H0:=mul_le_mul_of_nonneg_right hef' (Nat.cast_nonneg (α:=ℝ) j0)
          have H1:=mul_le_mul_of_nonneg_left hlenα hef.le
          nlinarith only [H0,H1,mul_nonneg hef.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j0))])
    have HG:=actual_nonsticky_small_assembly hB hn hJ hUg hU hBox hC hC1 hDir R Hcoarse hCbar hCbar2 hJflen Hfine (hRsmall hSmall) hFrConst hSpfine
    have hLoss:C^4*Kf^2 ≤ δ^(-(5*ε)):=(actual_nonsticky_loss_powers k m j0 hε hC.le le_rfl hKf hKa h8).1
    have HG':Real.exp (macroLog B*((k-η+rH)*(n:ℝ)))*dyScale len^(η+ρf-k)*(M:ℝ) ≤ δ^(-(5*ε))*(affineGridFamily j0 U S).card:=
      HG.trans (by unfold Kf at hLoss;exact mul_le_mul_of_nonneg_right hLoss (Nat.cast_nonneg _))
    exact actual_small_gain_absorb hB hn hnα hrH.le hρf.le (Nat.cast_nonneg _) (show 5*ε+ρf+μ ≤ rH*α by nlinarith only [herH,hρfB,hμH,mul_pos hrH hα]) HG'
  · let a:=sparseScale len J i
    have haInfo:=hRlarge (le_of_not_ge hSmall)
    have haLen:a ≤ len:=sparseScale_le hJ hi
    have haβ:β*(j0:ℝ) ≤ (a:ℝ):=by
      unfold β
      have H0:=mul_le_mul_of_nonneg_left hlenα hσ.le
      have H1:=div_le_div_of_nonneg_right H0 hk0.le
      exact (show σ*α/(k:ℝ)*(j0:ℝ) ≤ σ*(len:ℝ)/(k:ℝ) by
        calc
          _=(σ*(α*(j0:ℝ)))/(k:ℝ):=by ring
          _ ≤ _:=H1).trans haInfo.1
    have ha0pos:0 < a:=by exact_mod_cast (show 0 < (a:ℝ) from (mul_pos hβ hJR0).trans_le haβ)
    have hi0:0 < i:=by
      by_contra HH
      have H:i=0:=Nat.eq_zero_of_not_pos HH
      change 0 < sparseScale len J i at ha0pos
      rw [H,sparseScale_zero] at ha0pos
      exact (Nat.lt_irrefl 0) ha0pos
    have haj:a ≤ j0:=haLen.trans hLenLe
    have hRemain:n0 ≤ j0-a:=by unfold len at haLen;omega
    have hRemα:α*(j0:ℝ) ≤ ((j0-a:ℕ):ℝ):=hn0α.trans (by exact_mod_cast hRemain)
    have hJsa:Js ≤ a:=by exact_mod_cast hJs.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hj0 : (j:ℝ) ≤ j0) hβ.le).trans haβ)
    have hJkr:Jk ≤ j0-a:=by exact_mod_cast hJk.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hj0 : (j:ℝ) ≤ j0) hα.le).trans hRemα)
    obtain ⟨K,hK,hKC,⟨R'⟩⟩:=Hlarge j0 (hjl.trans hj0) n0 a hn0 haLen U (cubeUniform_nonempty hU) hUg hBox S hS hDir hM s C C E hC hC1 R
    let T:=R'.T
    have hLoss:=actual_nonsticky_loss_powers k m j0 hε hK.le hKC hKf hKa h8
    have hSparseSp:(2*K)^2*((C*C)*(2*K)*K) ≤ dyScale a^(-es):=hLoss.2.1.trans (dyScale_neg_depth_mono (by
      have H0:=mul_le_mul_of_nonneg_right hes' (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left haβ hes.le
      nlinarith only [H0,H1,mul_nonneg hes.le (mul_nonneg hβ.le (Nat.cast_nonneg (α:=ℝ) j0))]))
    have hKTSp:(2*K)^2*((2*K)*(K*(C*C))) ≤ dyScale (j0-a)^(-ek):=hLoss.2.2.1.trans (dyScale_neg_depth_mono (by
      have H0:=mul_le_mul_of_nonneg_right hek' (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left hRemα hek.le
      nlinarith only [H0,H1,mul_nonneg hek.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j0))]))
    have hKgapS:(k:ℝ)*((len/J+1:ℕ):ℝ) ≤ es*(a:ℝ)/8:=by
      have H0:=mul_le_mul_of_nonneg_right ha0s (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left haβ (show 0 ≤ es/16 by positivity)
      have H2:=mul_le_mul_of_nonneg_left (show (len:ℝ) ≤ j0 by exact_mod_cast hLenLe) ha0.le
      nlinarith only [hκJ,hKsmall0,H0,H1,H2]
    have hSparseConst:(2:ℝ)^(E+(k:ℝ)*((len/J+1:ℕ):ℝ)) ≤ dyScale a^(-es):=by
      rw [dyScale_rpow_eq_two]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have H0:=mul_le_mul_of_nonneg_right hes' (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left haβ (show 0 ≤ es/16 by positivity)
      nlinarith only [hE,hKgapS,H0,H1,mul_nonneg hes.le (Nat.cast_nonneg (α:=ℝ) a)]
    have hSparseCount:∀F∈T.image (coarseAffineForPair j0 n0),((actualSlabletPoints j0 n0 a T F).card:ℝ) ≤ dyScale a^(-ts):=by
      intro F hF
      have hF0:F∈R.I.image (coarseAffineForPair j0 n0):=Finset.image_subset_image R'.sub hF
      have hSub:actualSlabletPoints j0 n0 a T F⊆actualSlabletPoints j0 n0 a R.I F:=Finset.image_subset_image (fun z hz=>mem_fiberSet_actual.mpr ⟨R'.sub (mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2⟩)
      have HH:=sparseGridPoints_card_upper R.I len J i hi0 hi (coarseAffineForPair j0 n0) (slabletLocalPoint j0 n0) R.gx R.gx0 E (fun a b hab hb w hw=>R.gxDesc a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))) (mem_image_actual.mpr (mem_image_actual.mp hF0))
      have HG:((actualSlabletPoints j0 n0 a R.I F).card:ℝ) ≤ (2:ℝ)^(R.gx i+E):=HH
      rw [dyScale_rpow_eq_two]
      refine (show ((actualSlabletPoints j0 n0 a T F).card:ℝ) ≤ ((actualSlabletPoints j0 n0 a R.I F).card:ℝ) by exact_mod_cast Finset.card_le_card hSub).trans (HG.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
      have H0:=mul_le_mul_of_nonneg_right heσ (Nat.cast_nonneg (α:=ℝ) j0)
      have H1:=mul_le_mul_of_nonneg_left haβ (show 0 ≤ σ/8 by positivity)
      unfold ts
      nlinarith only [haInfo.2,hE,H0,H1,mul_nonneg hσ.le (Nat.cast_nonneg (α:=ℝ) a)]
    have hSparseKT:∀F∈T.image (coarseAffineForPair j0 n0),LiteralGridKatzTao (dyScale a) (k:ℝ) (dyScale a^(-es)) a (actualSlabletPoints j0 n0 a T F):=by
      intro F hF
      have hSub:actualSlabletPoints j0 n0 a T F⊆actualSlabletPoints j0 n0 a R.I F:=Finset.image_subset_image (fun z hz=>mem_fiberSet_actual.mpr ⟨R'.sub (mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2⟩)
      have HH:=sparseGridPoints_KT R.I len J i hJ hi0 hi (coarseAffineForPair j0 n0) (slabletLocalPoint j0 n0) R.gx E (fun a b hab hb w hw=>R.gxDesc a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))) hk0.le (fun b hb=>hRcrit b (hb.trans hi)) F
      exact actual_gridKT_subset_const (dyScale_pos a) (actualSlabletPoints_grid R.I F) hSub hSparseConst HH
    let Ckt:=δ^(-(ε+ω))*Kb
    have hTail:∀i ≤ j,cubeBranchLog B U j-cubeBranchLog B U i ≤ (k:ℝ)*((j:ℝ)-(i:ℝ))+(ε+ω)*(j:ℝ):=by
      intro i hi
      linarith only [hEnd,hLow i hi]
    have hPKT:=uniform_tail_literal_KT hB hUg hU Finset.Subset.rfl hk0.le hTail
    have hCkt:0 ≤ Ckt:=mul_nonneg (Real.rpow_nonneg hδ.le _) (by unfold Kb;positivity)
    have hCktbar:Ckt ≤ dyScale (j0-a)^(-ek):=by
      calc
        _ ≤ δ^(-(ε+ω))*δ^(-ε):=mul_le_mul_of_nonneg_left hKb (Real.rpow_nonneg hδ.le _)
        _=δ^(-(2*ε+ω)):=by rw [←Real.rpow_add hδ];congr 1;ring
        _ ≤ _:=dyScale_neg_depth_mono (by
          have H0:=mul_le_mul_of_nonneg_right hek' (Nat.cast_nonneg (α:=ℝ) j0)
          have H1:=mul_le_mul_of_nonneg_right hωk (Nat.cast_nonneg (α:=ℝ) j0)
          have H2:=mul_le_mul_of_nonneg_left hRemα hek.le
          nlinarith only [H0,H1,H2,mul_nonneg hek.le (mul_nonneg hα.le (Nat.cast_nonneg (α:=ℝ) j0))])
    have hKTAt:PositiveKTAt 1 k m (j0-a) s ek (η+u):=Hkt (j0-a) hJkr
    have HG:=actual_nonsticky_large_assembly hn0 haLen R.sub hUg hBox hDir hC hC hK R' hSparseSp hKTSp hCkt hCktbar hPKT hKTAt
      (fun F hF Mz hMz Cs Ks hCs hKs hCsK hCard hSpread=>Hsparse j0 n0 a hn0 haLen hJsa T
        (fun z hz=>hBox _ (actualIncidences_mem.mp (R.sub (R'.sub hz))).1)
        F hF Mz hMz Cs Ks hCs hKs hCsK hCard hSpread (hSparseCount F hF) (hSparseKT F hF))
    have HG':dyScale (j0-a)^(η+u)*dyScale a^(η-rs)*(U.card:ℝ)*(M:ℝ) ≤ δ^(-(13*ε))*(affineGridFamily j0 U S).card:=
      HG.trans (mul_le_mul_of_nonneg_right hLoss.2.2.2 (Nat.cast_nonneg _))
    have hCard:δ^(ε-(k:ℝ)) ≤ (U.card:ℝ):=by
      rw [cubeBranchLog_cardExp hB hUg (cubeUniform_nonempty hU),baseScale_macroExp]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hLow j le_rfl]) (macroLog_pos hB).le
    exact actual_large_gain_absorb haj haβ hrs.le hu.le (Nat.cast_nonneg _) hCard
      (show 13*ε+u+ε+μ ≤ rs*β by nlinarith only [hers,huB,hμS,mul_pos hrs hβ]) HG'
end
end R339.CSWZ
