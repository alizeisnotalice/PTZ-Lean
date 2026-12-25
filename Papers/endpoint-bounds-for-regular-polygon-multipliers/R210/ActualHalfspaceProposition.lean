import R210.ActualHalfspaceFinish
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma sqrt_le_bound_of_integral {f:Plane→ℝ} {C:ℝ} (hc:0≤C) (h:(∫ x,f x^2)≤C^2):
    Real.sqrt (∫ x,f x^2)≤C:=by
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hc)

lemma cutoff_one_exists (r:ℝ):∃ β:Cutoff,∀ a,|a|≤2*r → β a=1:=by
  let R:=max (2*r) 1
  have hR:0<R:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ:ContDiffBump (0:ℝ):=⟨R,R+1,hR,by linarith⟩
  refine ⟨⟨φ,φ.contDiff,φ.hasCompactSupport⟩,?_⟩
  intro a ha
  apply φ.one_of_mem_closedBall
  change dist a 0≤R
  rw [Real.dist_eq,sub_zero]
  exact ha.trans (le_max_left _ _)

/-- Proposition 3.1 on actual spectral functions, with all geometric
assumptions exactly as in the manuscript. The L4(ℓ²) norms are squared in
the statement (squareEnergy is their square). Moduli of the kernel bound
and support radius are the only dependencies. -/
theorem actual_halfspace_square_spectral (r C1:ℝ) (hC1:0≤C1):
    ∃ C:ℝ,0 < C∧∀ (lam mu:ℝ),0 < lam→0 < mu→∀ (θ:ℕ→ℝ),Monotone θ→
    (∀ j,θ j∈Icc 0 (2*Real.pi))→∀ (M:ℕ) (X A:Fin (M+1)→Spectrum),
    (∀ j,(A j).on (rectangle lam mu (θ j) r))→
    (∀ j z,‖(A j).inverse z‖≤C1*kernelP lam mu (θ j) z)→
    squareEnergy (fun j=>(((X j).apply (A j).symbol).apply (halfspaceSymbol (θ j))).inverse)≤
      C*(Real.log (2+(M:ℝ)))^2*squareEnergy (fun j=>(X j).inverse):=by
  obtain ⟨β,hβ⟩:=cutoff_one_exists r
  obtain ⟨γ,hγ⟩:=cutoff_one_exists r
  obtain ⟨Crot,hCrot,hRot⟩:=actual_rotating_max β γ
  obtain ⟨Cconv,hCconv,hConv⟩:=actual_rotating_convolution_max β γ
  let J:=C1^2*∫ z,weight z
  let k:=J*Cconv
  have J0:0≤J:=mul_nonneg (sq_nonneg _) (integral_nonneg fun z=>(weight_positive z).le)
  have k0:0≤k:=mul_nonneg J0 hCconv.le
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  let C:=1+3*k/(Real.log 2)+4*k*Crot
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro lam mu hlam hmu θ hm hθ M X A hAon hA
  let Y:=fun j:Fin (M+1)=>(X j).apply (A j).symbol
  let Q:=fun j:Fin (M+1)=>(Y j).apply (hilbert (θ j))
  let e:=squareEnergy (fun j=>(X j).inverse)
  let y:=squareEnergy (fun j=>(Y j).inverse)
  let q:=squareEnergy (fun j=>(Q j).inverse)
  let L:=Real.log (2+(M:ℝ))
  have hL:Real.log 2≤L:=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) M])
  have L0:0≤L:=hlog.le.trans hL
  have he:0≤e:=Real.sqrt_nonneg _
  have hy:0≤y:=Real.sqrt_nonneg _
  have hq:0≤q:=Real.sqrt_nonneg _
  have hY:∀ j,(Y j).on (rectangle lam mu (θ j) r):=fun j=>Spectrum.apply_support _ _ (hAon j)
  have hYweights (H:Bool) (h:L2):
      (∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*testOutput β γ lam mu H (θ j) h x)≤k*L*e*‖h‖:=by
    have H0:=hConv lam mu hlam hmu H θ hm hθ M h
    have HE:=sqrt_le_bound_of_integral (by positivity:0≤Cconv*L*‖h‖) H0.2
    have G:=kernel_weighted_sum β γ hlam hmu H θ h M X A hC1 hA H0.1
    change _≤k*L*e*‖h‖
    refine G.trans ?_
    change J*e*Real.sqrt (∫ x,convMax β γ lam mu H θ h M x^2)≤k*L*e*‖h‖
    exact (mul_le_mul_of_nonneg_left HE (mul_nonneg J0 he)).trans_eq (by unfold k;ring)
  have hQweights (H:Bool) (h:L2):
      (∑ j:Fin (M+1),∫ x,‖(Q j).inverse x‖^2*testOutput β γ lam mu H (θ j) h x)≤Crot*L*q*‖h‖:=by
    have H0:=hRot lam mu 0 0 hlam hmu H θ hm hθ M h
    have H1:(∫ x,translatedMax β γ lam mu 0 0 H θ h M x^2)≤(Crot*L*‖h‖)^2:=by
      convert H0.2 using 1 <;> norm_num [L]
    have HE:=sqrt_le_bound_of_integral (by positivity:0≤Crot*L*‖h‖) H1
    have G:=unweighted_max_sum β γ hlam hmu H θ h M Q H0.1
    change _≤Crot*L*q*‖h‖
    refine G.trans ?_
    change q*Real.sqrt (∫ x,translatedMax β γ lam mu 0 0 H θ h M x^2)≤_
    exact (mul_le_mul_of_nonneg_left HE hq).trans_eq (by ring)
  have hYpair {h:Plane→ℝ} (hh:MemLp h 2 volume) (hh0:∀ x,0≤h x):
      (∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*h x)≤k*L*e*‖realTest hh‖:=by
    refine (sum_le_sum (fun j _=>?_)).trans (hYweights false (realTest hh))
    exact actual_paired_square (Y j) hlam hmu β γ (θ j) r hβ hγ (hY j) hh hh0
  have hyBound:y≤k*L*e:=by
    let h:=squareProfile (fun j=>(Y j).inverse)
    have hh:=squareProfile_mem2 (fun j=>(Y j).inverse_mem4)
    have H:=hYpair hh (squareProfile_nonneg _)
    rw [←integral_profile_test Y hh,realTest_norm hh] at H
    change (∫ x,h x*h x)≤k*L*e*y at H
    simp_rw [←pow_two] at H
    have H':y^2≤k*L*e*y:=by rwa [squareEnergy_sq] 
    by_cases hz:y=0
    · rw [hz];positivity
    · apply le_of_mul_le_mul_right (a:=y) _ (lt_of_le_of_ne hy (Ne.symm hz))
      simpa [pow_two] using H'
  let h:=squareProfile (fun j=>(Q j).inverse)
  have hh:MemLp h 2 volume:=squareProfile_mem2 (fun j=>(Q j).inverse_mem4)
  have hh0:∀ x,0≤h x:=squareProfile_nonneg _
  have hNorm:‖realTest hh‖=q:=realTest_norm hh
  let w:=fun j:Fin (M+1)=>testOutput β γ lam mu true (θ j) (realTest hh)
  let a:=∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*w j x
  let b:=∑ j:Fin (M+1),∫ x,‖(Q j).inverse x‖^2*w j x
  let m:=∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖*‖(Q j).inverse x‖*w j x
  have a0:0≤a:=sum_nonneg (fun _ _=>integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (norm_nonneg _)))
  have b0:0≤b:=sum_nonneg (fun _ _=>integral_nonneg (fun _=>mul_nonneg (sq_nonneg _) (norm_nonneg _)))
  have m0:0 ≤ m:=sum_nonneg (fun _ _=>integral_nonneg (fun _=>mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))
  have hA':a≤k*L*e*q:=by have H:=hYweights true (realTest hh);rw [hNorm] at H;exact H
  have hB':b≤Crot*L*q*q:=by have H:=hQweights true (realTest hh);rw [hNorm] at H;exact H
  have hM : m ≤ Real.sqrt a*Real.sqrt b:=weighted_mixed_sum (fun j=>(Y j).inverse) (fun j=>(Q j).inverse)
    (fun j=>(Y j).inverse_mem2) (fun j=>(Q j).inverse_mem2) w
      (fun j=>(testOutput_continuous β γ hlam hmu true (θ j) (realTest hh)).measurable)
      (fun j=>by
        obtain ⟨B,hB⟩:=testOutput_bounded β γ hlam hmu true (θ j) (realTest hh)
        exact ⟨B,fun x=>⟨norm_nonneg _,hB x⟩⟩)
  have hM' : m^2 ≤ k*Crot*L^2*e*q^3:=by
    have H:=pow_le_pow_left₀ m0 hM 2
    rw [mul_pow,Real.sq_sqrt a0,Real.sq_sqrt b0] at H
    exact (H.trans (mul_le_mul hA' hB' b0 (by positivity))).trans_eq (by ring)
  have hCot:∑ j:Fin (M+1),∫ x,‖(Q j).inverse x‖^2*h x≤
      (∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*h x)+2*m:=by
    unfold m
    rw [mul_sum,←sum_add_distrib]
    exact sum_le_sum (fun j _=>Spectrum.cotlar_paired (Y j) hlam hmu β γ (θ j) r hβ hγ (hY j) hh hh0)
  rw [←integral_profile_test Q hh] at hCot
  have H0:q^2≤(∑ j:Fin (M+1),∫ x,‖(Y j).inverse x‖^2*h x)+2*m:=by
    rw [squareEnergy_sq]
    simpa [h,pow_two] using hCot
  have HY:=hYpair hh hh0
  rw [hNorm] at HY
  have Hq:=scalar_square_bootstrap he hq m0 k0 L0 hCrot.le (H0.trans (add_le_add_right HY _)) hM'
  have Hqu:=squareEnergy_halfspace Y (fun j=>θ j)
  change _≤C*L^2*e
  refine Hqu.trans ?_
  change (y+q)/2≤C*L^2*e
  have Hlinear:k*L*e≤(k/(Real.log 2))*L^2*e:=by
    have H':k*Real.log 2*L*e≤k*L*L*e:=by gcongr
    convert (le_div_iff₀ hlog).mpr (show (k*L*e)*Real.log 2≤k*L^2*e by nlinarith) using 1
    ring
  let U:=k/(Real.log 2)*L^2*e
  let V:=k*Crot*L^2*e
  have U0:0≤U:=by unfold U;positivity
  have V0:0≤V:=by unfold V;positivity
  have hy':y≤U:=hyBound.trans Hlinear
  have hq':q≤2*U+4*V:=by
    calc
      _ ≤ (2*k*L+4*k*Crot*L^2)*e:=Hq
      _ = 2*(k*L*e)+4*V:=by unfold V;ring
      _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left Hlinear (by norm_num:0≤(2:ℝ))) le_rfl
  calc
    _ ≤ (U+(2*U+4*V))/2:=div_le_div_of_nonneg_right (add_le_add hy' hq') (by norm_num)
    _ ≤ L^2*e+3*U+4*V:=by linarith [mul_nonneg (sq_nonneg L) he]
    _ = _:=by unfold U V C;ring


end
end R210.Actual
