import R339.CSWZFurstSubexponential
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma floor_block_lower (j H:ℕ)(hH:0<H):
    (j:ℝ)/(H:ℝ)-1 ≤ (j/H:ℕ):=by
  have H0:=Nat.div_add_mod j H
  have H1:=Nat.mod_lt j hH
  have H0':(H:ℝ)*(j/H:ℕ)+(j%H:ℕ)=j:=by exact_mod_cast H0
  have H1':(j%H:ℕ)<(H:ℝ):=by exact_mod_cast H1
  apply (sub_le_iff_le_add).2
  exact (div_le_iff₀ (by exact_mod_cast hH : 0<(H:ℝ))).mpr (by linarith only [H0',H1'])

/-- Complete finite regular sticky Furstenberg theorem in the
positive matrix chart, for point-dependent rank-one spread-out
shadings. Covers every sufficiently fine dyadic scale and the
full subcritical/supercritical target min(t,k); the proof is an
actual multiscale refinement and telescoping cardinality argument. -/
theorem actual_sticky_regular_furst {k m:ℕ}(hk:0 < k)(hm:0 < m)(t γ η:ℝ)(ht:0 ≤ t)(hγ:0 < γ)(hγ1:γ ≤ 1)(hη:0 < η):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀j≥J,∀P:Finset (Param (k+m)),
    RegularGridSupport j P t ((dyScale j)^(-ε))→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m))→
      (∀p∈P,directionGridSpread j (S p) γ ((dyScale j)^(-ε)))→
    (dyScale j)^(η-min t k)*(M:ℝ)≤(affineGridFamily j P S).card:=by
  let v:=min t (k:ℝ)
  have hv:0≤v:=le_min ht (Nat.cast_nonneg _)
  by_cases hηv:v≤η
  · refine ⟨1,by norm_num,0,?_⟩
    intro j hj P hReg M hM S hS hDir hSp
    obtain ⟨p,hp⟩:=hReg.1
    have H:M≤(affineGridFamily j P S).card:=by rw [←hS p hp];exact affineGridFamily_shading_lower hp
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (Real.rpow_le_one (dyScale_pos j).le (dyScale_le_one j) (by linarith))).trans (by exact_mod_cast H)
  let u:=v-η/4
  have hu:0<u:=by unfold u;linarith only [hη,lt_of_not_ge hηv]
  have hut:u<t:=by unfold u;linarith only [min_le_left t (k:ℝ),hη]
  have huk:u<k:=by unfold u;linarith only [min_le_right t (k:ℝ),hη]
  obtain ⟨b,hb,J0,hCommon⟩:=actual_regular_furst_common hk hm t γ u ht hγ hγ1 hu.le hut huk
  let κ:=u/b
  have hκ:0≤κ:=div_nonneg hu.le hb.le
  have hκu:u≤b*κ:=by unfold κ;rw [←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
  let D:ℝ:=(k*m:ℕ)
  have hD:0≤D:=by positivity
  obtain ⟨H,hH⟩:=exists_nat_gt (max 3 (4*(2*u+κ*D+1)/η))
  have hH3:3≤H:=by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hH): (3:ℝ)≤H)
  have hH0:0<H:=by omega
  let h:=H-2
  have hHe:h+2=H:=Nat.sub_add_cancel (by omega)
  let E:=u*(h:ℝ)-κ*D
  have hE:E/(H:ℝ)>v-η/2:=by
    have HH:4*(2*u+κ*D+1)/η < (H:ℝ):=(le_max_right _ _).trans_lt hH
    have H1:4*(2*u+κ*D+1)<(H:ℝ)*η:=(div_lt_iff₀ hη).mp HH
    have Hh:(h:ℝ)+2=H:=by exact_mod_cast hHe
    apply (lt_div_iff₀ (by exact_mod_cast hH0)).mpr
    have HE:E=u*(H:ℝ)-(2*u+κ*D):=by unfold E;rw [←Hh];ring
    have H2:2*u+κ*D<(H:ℝ)*(η/4):=by
      rw [show (H:ℝ)*(η/4)=((H:ℝ)*η)/4 by ring]
      exact (lt_div_iff₀ (by norm_num:0<(4:ℝ))).mpr (by linarith only [H1])
    rw [HE,show u=v-η/4 from rfl]
    rw [show (v-η/4)*(H:ℝ)-(2*(v-η/4)+κ*D)=(v-η/2)*(H:ℝ)+((H:ℝ)*(η/4)-(2*u+κ*D)) by unfold u;ring]
    linarith only [H2]
  have hE0:0<E:=by
    have H1:0<E/(H:ℝ):=by linarith only [hE,lt_of_not_ge hηv,hη]
    exact (div_pos_iff_of_pos_right (show 0<(H:ℝ) by exact_mod_cast hH0)).mp H1
  let ε:=b/(8*(H:ℝ)*(2^(h+1):ℕ))
  have hε:0<ε:=div_pos hb (by positivity)
  have hEp:2*ε*((2^(h+1):ℕ):ℝ)=b/(4*(H:ℝ)):=by unfold ε;field_simp;ring
  have hK:=regularStepLoss_subexp k m t
  have hL:=subexpBudget_pow (stickyPathLoss_subexp k m κ hκ) h
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp ((hK.2 ε hε).and (hL.2 (η/4) (by linarith)))
  obtain ⟨J2,hJ2⟩:=exists_nat_gt ((E+2*κ*D)/(η/4))
  let J:=max J1 (max J2 (H*(J0+2)))
  refine ⟨ε,hε,J,?_⟩
  intro j hj P hReg M hM S hS hDir hSp
  let l:=j/H
  have hjH:H*(J0+2)≤j:= (le_max_right _ _).trans ((le_max_right _ _).trans hj)
  have hl0:J0+2≤l:=by unfold l;exact (Nat.le_div_iff_mul_le hH0).mpr (by simpa [mul_comm] using hjH)
  have hl:0<l:=by omega
  have hlJ:J0≤l:=by omega
  have hlH:(h+2)*l≤j:=by rw [hHe];unfold l;exact Nat.mul_div_le _ _
  have hj1:J1≤j:=by unfold J at hj;omega
  have hj2:J2≤j:=by unfold J at hj;omega
  let N:=(j+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N t
  let C:=(dyScale j)^(-ε)
  have hC:1≤C:=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (neg_nonpos.mpr hε.le)
  have hFloor:=floor_block_lower j H hH0
  have hj2H:(2*(H:ℝ))≤j:=by
    exact_mod_cast (show 2*H≤j from (Nat.mul_le_mul_left H (show 2≤J0+2 by omega)).trans hjH |> fun h=>by simpa [Nat.mul_comm] using h)
  have hFloor2:(j:ℝ)/(2*(H:ℝ))≤l:=by
    have H0:(2*(H:ℝ))≠0:=by positivity
    have H1:1≤(j:ℝ)/(2*(H:ℝ)):=(le_div_iff₀ (by positivity)).mpr (by simpa using hj2H)
    have H2:(j:ℝ)/(H:ℝ)=2*((j:ℝ)/(2*(H:ℝ))):=by ring
    rw [H2] at hFloor
    exact le_trans (by linarith only [H1]) hFloor
  have hReserve:(K*C)^(2^(h+1))≤(dyScale l)^(-b):=by
    have hKC:K≤C:=(hJ1 j hj1).1
    have H1:K*C≤(dyScale j)^(-(2*ε)):=by
      exact (mul_le_mul_of_nonneg_right hKC (Real.rpow_nonneg (dyScale_pos j).le _)).trans_eq (by unfold C;rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring)
    calc
      _≤((dyScale j)^(-(2*ε)))^(2^(h+1)):=pow_le_pow_left₀ (mul_nonneg (hK.1 j) (Real.rpow_nonneg (dyScale_pos j).le _)) H1 _
      _=(dyScale j)^(-(b/(4*(H:ℝ)))):=by rw [←Real.rpow_mul_natCast (dyScale_pos j).le,neg_mul,hEp]
      _≤_:=by
        rw [dyScale_pow_exp,dyScale_pow_exp]
        apply Real.exp_le_exp.mpr
        have H1:b*((j:ℝ)/(2*(H:ℝ)))≤b*(l:ℝ):=mul_le_mul_of_nonneg_left hFloor2 hb.le
        have H2:b/(4*(H:ℝ))*(j:ℝ)≤b*((j:ℝ)/(2*(H:ℝ))):=by
          rw [show b/(4*(H:ℝ))*(j:ℝ)= b*((j:ℝ)/(2*(H:ℝ)))/2 by ring]
          have H3:0≤b*((j:ℝ)/(2*(H:ℝ))):=by positivity
          linarith only [H3]
        have HH:=mul_le_mul_of_nonneg_right (H2.trans H1) (Real.log_nonneg (by norm_num:1≤(2:ℝ)))
        convert HH using 1 <;> ring
  obtain ⟨p,hp,g,Hz,Mz,hHz,hMz,hCap,hMult,hSize,hPath⟩:=
    actual_sticky_path (k:=k) (m:=m) (Jbase:=j) hl t γ u b κ ht hu.le hb hκ hκu (hCommon l hlJ)
      h j hlH le_rfl C hC hReserve P hReg M hM S hS hDir hSp
  have hPathL:stickyPathLoss k m N κ^h≤(dyScale j)^(-(η/4)):=(hJ1 j hj1).2
  have hCapPos:0<(stickyDirectionCap k m l:ℝ):=by unfold stickyDirectionCap;positivity
  have hCapPow:((1:ℝ)/(stickyDirectionCap k m l:ℝ))^κ≤((Mz:ℝ)/(stickyDirectionCap k m l:ℝ))^κ:=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hMz)) hCapPos.le) hκ
  have hLower:(dyScale j)^(-(v-3*η/4))≤(dyScale l)^(-u*(h:ℝ))*((1:ℝ)/(stickyDirectionCap k m l:ℝ))^κ:=by
    have HJ:(E+2*κ*D)/(η/4)<(j:ℝ):=hJ2.trans_le (by exact_mod_cast hj2)
    have HJ':E+2*κ*D<(j:ℝ)*(η/4):=(div_lt_iff₀ (by positivity)).mp HJ
    have hF:=mul_le_mul_of_nonneg_left hFloor hE0.le
    have hV: (v-η/2)*(j:ℝ)≤E*((j:ℝ)/(H:ℝ)):=by
      have H:=mul_le_mul_of_nonneg_right hE.le (Nat.cast_nonneg (α:=ℝ) j)
      convert H using 1 <;> ring
    have hExponent:(v-3*η/4)*(j:ℝ)≤E*l-2*κ*D:=by nlinarith only [HJ',hF,hV]
    have hCapExp:(stickyDirectionCap k m l:ℝ)=Real.exp (((l:ℝ)+2)*D*Real.log 2):=by
      unfold stickyDirectionCap D
      push_cast
      rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num:0<(2:ℝ))]
      push_cast
      congr 1 <;> ring
    rw [dyScale_pow_exp,dyScale_pow_exp,hCapExp,one_div,←Real.exp_neg,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have HH:=mul_le_mul_of_nonneg_right hExponent (Real.log_nonneg (by norm_num:1≤(2:ℝ)))
    unfold E at HH
    convert HH using 1 <;> ring
  have hTot:=hLower.trans ((mul_le_mul_of_nonneg_left hCapPow (Real.rpow_nonneg (dyScale_pos l).le _)).trans hPath)
  have hM0:0<(M:ℝ):=by exact_mod_cast hM
  have hF0:0≤((affineGridFamily j P S).card:ℝ):=Nat.cast_nonneg _
  have H:=hTot.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hPathL hF0) hM0.le)
  have HH:=(le_div_iff₀ hM0).mp H
  -- Divide the positive exponential loss and combine the two powers.
  have hExp:(dyScale j)^(η-v)*(M:ℝ)*(dyScale j)^(-(η/4))=(dyScale j)^(-(v-3*η/4))*(M:ℝ):=by
    rw [show (dyScale j)^(η-v)*(M:ℝ)*(dyScale j)^(-(η/4))=((dyScale j)^(η-v)*(dyScale j)^(-(η/4)))*(M:ℝ) by ring,←Real.rpow_add (dyScale_pos j),show η-v+ -(η/4)= -(v-3*η/4) by ring]
  apply (mul_le_mul_right (Real.rpow_pos_of_pos (dyScale_pos j) _)).mp
  rw [hExp,mul_comm ((affineGridFamily j P S).card:ℝ)]
  exact HH 

end
end R339.CSWZ
