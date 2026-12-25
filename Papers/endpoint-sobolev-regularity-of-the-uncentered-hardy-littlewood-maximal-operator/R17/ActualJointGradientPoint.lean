import R17.JointSampleStability
import R17.PointwiseMaxCompactness
import R17.LargeSampleDecay
import R17.JointSmallSampleGate
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Pointwise stability of actual maximal weak gradients on the common
full-measure set, using actual L1 input errors and actual all-aperture
pointwise maximal errors, never a uniform optimizing-radius assumption. -/
theorem actual_joint_gradient_point {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hF:WeakGradient g F)(hN:∀x,0≤g x)
    (gs:ℕ→X d→ℝ)(Fs Hs:ℕ→X d→X d)
    (hgs:∀n,Integrable (gs n) volume)(hFs:∀n,Integrable (Fs n) volume)(hNs:∀n x,0≤gs n x)
    (hG:Tendsto (fun n=>∫y,|gs n y-g y|) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖) atTop (𝓝 0))
    {A α:ℝ}(hA:0≤A)(αs:ℕ→ℝ)(hαs:∀n,0≤αs n∧αs n≤A)(hαT:Tendsto αs atTop (𝓝 α))
    (x:X d)
    (hU:Tendsto (fun n=>actualMaxReal (αs n) (gs n) x) atTop (𝓝 (actualMaxReal α g x)))
    (hgT:Tendsto (fun n=>gs n x) atTop (𝓝 (g x)))
    (hLower:g x≤actualMaxReal α g x)
    (hContact:actualMaxReal α g x=g x→F x=0∧H x=0)
    (hMax:∀r:ℝ,0<r→∀z:X d,‖z‖≤1→ballAvg g (x+(α*r) • z) r=actualMaxReal α g x→
      H x=vectorBallAvg F (x+(α*r) • z) r)
    (hSelect:∀n,(actualMaxReal (αs n) (gs n) x=gs n x∧Hs n x=0)∨
      ∃r:ℝ,0<r∧∃z:X d,‖z‖≤1∧ballAvg (gs n) (x+(αs n*r) • z) r=actualMaxReal (αs n) (gs n) x
      ∧Hs n x=vectorBallAvg (Fs n) (x+(αs n*r) • z) r)
    (hStrongG:strongApproxValue g x (g x))
    (hStrongF:Tendsto (fun r:ℝ=>posBallAvg (fun y=>ENNReal.ofReal ‖F y-F x‖) x r) (𝓝[>] 0) (𝓝 0))
    (hFinG:∀n,posMax A (fun y=>ENNReal.ofReal |gs n y-g y|) x≠⊤)
    (hFinF:∀n,posMax A (fun y=>ENNReal.ofReal ‖Fs n y-F y‖) x≠⊤)
    (hErrG:Tendsto (fun n=>actualMaxReal A (fun y=>|gs n y-g y|) x) atTop (𝓝 0))
    (hErrF:Tendsto (fun n=>actualMaxReal A (fun y=>‖Fs n y-F y‖) x) atTop (𝓝 0)):
    Tendsto (fun n=>Hs n x) atTop (𝓝 (H x)):=by
  let U:=actualMaxReal α g x
  let Un:=fun n=>actualMaxReal (αs n) (gs n) x
  let s:=fun p:ℝ×X d=>ballAvg g (x+(α*p.1) • p.2) p.1
  let v:=fun p:ℝ×X d=>vectorBallAvg F (x+(α*p.1) • p.2) p.1
  let sn:=fun n (p:ℝ×X d)=>ballAvg (gs n) (x+(αs n*p.1) • p.2) p.1
  let vn:=fun n (p:ℝ×X d)=>vectorBallAvg (Fs n) (x+(αs n*p.1) • p.2) p.1
  have hSel(n:ℕ):(Un n=gs n x∧Hs n x=0)∨∃p:ℝ×X d,0<p.1∧‖p.2‖≤1∧Un n=sn n p∧Hs n x=vn n p:=by
    obtain h|⟨r,hr,z,hz,he,hv⟩:=hSelect n
    · exact Or.inl h
    · exact Or.inr ⟨(r,z),hr,hz,he.symm,hv⟩
  apply pointwise_max_compactness U (g x) (H x) Un (fun n=>gs n x) (fun n=>Hs n x) s v sn vn hU hgT
    (fun he=>(hContact he).2) hSel
  · intro p hp hz he
    exact (hMax p.1 hp p.2 hz he).symm
  · exact joint_sample_stability hg hF gs Fs hgs hFs hG hV αs hαT x
  · intro ε hε
    by_cases he:U=g x
    · obtain ⟨t,ht,hT⟩:=joint_small_vector_sample hF.1 Fs hFs x hA αs hαs hStrongF hFinF hErrF ε hε
      refine ⟨t,ht,?_⟩
      filter_upwards [hT] with n hn p hp hpt hz _
      have h:=hn p hp hpt hz
      simpa only [vn,(hContact he).1,(hContact he).2] using h
    · have hStrict:g x<U:=hLower.lt_of_ne (Ne.symm he)
      let δ:ℝ:=(U-g x)/3
      have hδ:0<δ:=by unfold δ;linarith
      obtain ⟨t,ht,hT⟩:=joint_small_scalar_sample hg gs hgs x hA αs hαs hStrongG hFinG hErrG δ hδ
      refine ⟨t,ht,?_⟩
      filter_upwards [hT,hU.eventually (Ioi_mem_nhds (show U-δ<U by linarith))] with n htN hUn p hp hpt hz hEq
      have hB:=htN p hp hpt hz
      change |sn n p-g x|<δ at hB
      rw [←hEq] at hB
      have hB':Un n-g x<δ:=(le_abs_self _).trans_lt hB
      change U-δ<Un n at hUn
      exfalso
      unfold δ at *
      linarith
  · intro ε hε
    have hM:∀ᶠ n in atTop,∫y,gs n y≤(∫y,g y)+1:=by
      have hT:Tendsto (fun n=>∫y,‖gs n y-g y‖) atTop (𝓝 0):=by simpa only [Real.norm_eq_abs] using hG
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hNs _ _),abs_of_nonneg (hN _)] using
        uniform_integral_norm_budget hg gs hgs hT
    by_cases he:U=0
    · have hg0:g x=0:=le_antisymm (he ▸ hLower) (hN x)
      have hH0:H x=0:=(hContact (he.trans hg0.symm)).2
      obtain ⟨R,hR,hT⟩:=large_vector_samples_small hFs (show 0≤(∫y,‖F y‖)+1 by positivity)
        (uniform_integral_norm_budget hF.1 Fs hFs hV) ε hε
      refine ⟨R,hR,?_⟩
      filter_upwards [hT] with n hn p hpR hz _
      simpa only [vn,hH0,sub_zero] using hn p.1 hpR (x+(αs n*p.1) • p.2)
    · have hUpos:0<U:=(show 0≤U from ENNReal.toReal_nonneg).lt_of_ne (Ne.symm he)
      obtain ⟨R,hR,hT⟩:=large_scalar_samples_small hgs hNs (show 0≤(∫y,g y)+1 by linarith [show 0 ≤ ∫y,g y ∂volume from integral_nonneg hN])
        hM (U/2) (half_pos hUpos)
      refine ⟨R,hR,?_⟩
      filter_upwards [hT,hU.eventually (Ioi_mem_nhds (show U/2<U by linarith))] with n hn hUn p hpR hz hEq
      have hB:=hn p.1 hpR (x+(αs n*p.1) • p.2)
      change sn n p<U/2 at hB
      rw [←hEq] at hB
      exact False.elim ((not_lt_of_ge hUn.le) hB)

end
end R17
