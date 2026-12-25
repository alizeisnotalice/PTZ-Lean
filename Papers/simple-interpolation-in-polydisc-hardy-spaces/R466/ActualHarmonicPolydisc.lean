import R466.ActualHarmonicDisk
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem DiskMeanValue.mono {R S:ℝ} {u:ℂ→ℝ} (h:DiskMeanValue R u) (hS:S≤R):
    DiskMeanValue S u:=fun z r hr hz=>h z r hr (hz.trans_le hS)

theorem actual_poisson_complex_harmonic (R:ℝ) (hR:0<R) (f:ℂ→ℂ) (hf:ContinuousOn f (closedBall 0 R))
    (hu:DiskMeanValue R (fun z=>(f z).re)) (hv:DiskMeanValue R (fun z=>(f z).im))
    (w:ℂ) (hw:‖w‖<R):
    (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ))=f w:=by
  have hF:Continuous (fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)):=hf.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  have hG:=continuous_torus_integrable (fun ξ:Torus1=>(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ))
    ((Complex.continuous_ofReal.comp (poissonKernel_continuous R hR w hw)).mul hF)
  apply Complex.ext
  · have H:=Complex.reCLM.integral_comp_comm hG
    change (∫ ξ:Torus1,((↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).re)=(∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).re at H
    rw [←H]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact (actual_poisson_real_harmonic R hR _ (Complex.continuous_re.comp_continuousOn hf) hu w hw).symm
  · have H:=Complex.imCLM.integral_comp_comm hG
    change (∫ ξ:Torus1,((↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).im)=(∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).im at H
    rw [←H]
    simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    exact (actual_poisson_real_harmonic R hR _ (Complex.continuous_im.comp_continuousOn hf) hv w hw).symm

/-- Separately harmonic means harmonic in each complex coordinate, using the
standard real/imaginary local mean-value definition of harmonicity. -/
def PolydiscHarmonic {d:ℕ} (f:(Fin d→ℂ)→ℂ):Prop:=
  ContinuousOn f (polydisc d 1) ∧ ∀ z∈polydisc d 1,∀ j,
    DiskMeanValue 1 (fun w=>(f (Function.update z j w)).re) ∧
    DiskMeanValue 1 (fun w=>(f (Function.update z j w)).im)

theorem harmonic_radial_continuous {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (R:HardyRadius):Continuous (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)):=
  hf.1.comp_continuous (radialPoint_continuous R.val) (radialPoint_mem R.val R.2.1.le R.2.2)

theorem harmonic_slice_tail {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (a:ℂ) (ha:‖a‖<1):PolydiscHarmonic (fun x:Fin n→ℂ=>f (Fin.cons a x)):=by
  refine ⟨hf.1.comp (continuous_cons_const a).continuousOn (fun x hx=>cons_mem_polydisc a ha x hx),?_⟩
  intro x hx j
  have H:=hf.2 (Fin.cons a x) (cons_mem_polydisc a ha x hx) j.succ
  simpa only [Fin.cons_update] using H

theorem harmonic_slice_head {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (x:Fin n→ℂ) (hx:x∈polydisc n 1):
    DiskMeanValue 1 (fun a:ℂ=>(f (Fin.cons a x)).re) ∧ DiskMeanValue 1 (fun a:ℂ=>(f (Fin.cons a x)).im):=by
  have H:=hf.2 (Fin.cons 0 x) (cons_mem_polydisc 0 (by norm_num) x hx) 0
  have he:∀ a:ℂ,Function.update (Fin.cons (α:=fun _:Fin (n+1)=>ℂ) (0:ℂ) x) 0 a=Fin.cons (α:=fun _:Fin (n+1)=>ℂ) a x:=by
    intro a
    funext j
    cases j using Fin.cases <;> simp [Function.update_of_ne,Fin.succ_ne_zero]
  simpa only [he] using H

theorem harmonic_slice_head_continuous {n:ℕ} (f:(Fin (n+1)→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (x:Fin n→ℂ) (hx:x∈polydisc n 1) (R:HardyRadius):
    ContinuousOn (fun a:ℂ=>f (Fin.cons a x)) (closedBall 0 R.val):=by
  apply hf.1.comp
  · have H:Continuous (fun a:ℂ=>Fin.cons (α:=fun _:Fin (n+1)=>ℂ) a x):=by
      apply continuous_pi
      intro j
      cases j using Fin.cases with
      | zero=>exact continuous_id
      | succ i=>exact continuous_const
    exact H.continuousOn
  · intro a ha
    apply cons_mem_polydisc _ _ _ hx
    have H:‖a‖≤R.val:=by simpa [mem_closedBall,dist_zero_right] using ha
    exact H.trans_lt R.2.2

/-- Actual product Poisson representation for separately harmonic complex functions. -/
theorem actual_product_poisson_harmonic {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (R:HardyRadius) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val):
    (∫ ξ:Fin d→Torus1,(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ) ∂torusMeasure d)=f w:=by
  induction d with
  | zero=>
    have H:∀ ξ:Fin 0→Torus1,f (radialPoint R.val ξ)=f w:=fun ξ=>congrArg f (Subsingleton.elim _ _)
    simp [H,torusMeasure,Measure.real,Measure.pi_empty_univ]
  | succ n ih=>
    let G:(Fin (n+1)→Torus1)→ℂ:=fun ξ=>(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ)
    have hG:Continuous G:=(continuous_finset_prod _ (fun j _=>
      Complex.continuous_ofReal.comp ((poissonKernel_continuous _ R.2.1 _ (hw j)).comp (continuous_apply j)))).mul
      (harmonic_radial_continuous f hf R)
    change (∫ ξ,G ξ ∂torusMeasure (n+1))=f w
    rw [integral_torusProduct_split G hG]
    have hEqual:∀ a:Torus1,(∫ y:Fin n→Torus1,G (Fin.cons a y) ∂torusMeasure n)=
      (↑(poissonKernel R.val (w 0) a):ℂ)*f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (Fin.tail w)):=by
      intro a
      have ha:‖(↑R.val:ℂ)*circlePoint a‖<1:=by
        rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1];exact R.2.2
      have H:=ih (fun y=>f (Fin.cons ((↑R.val:ℂ)*circlePoint a) y)) (harmonic_slice_tail f hf _ ha)
        (Fin.tail w) (fun j=>hw j.succ)
      calc
        _=∫ y:Fin n→Torus1,(↑(poissonKernel R.val (w 0) a):ℂ)*
          ((∏ j:Fin n,(↑(poissonKernel R.val (w j.succ) (y j)):ℂ))*f (Fin.cons ((↑R.val:ℂ)*circlePoint a) (radialPoint R.val y))) ∂torusMeasure n:=by
          apply integral_congr_ae
          filter_upwards with y
          unfold G
          rw [Fin.prod_univ_succ,Fin.cons_zero,mul_assoc]
          simp only [Fin.cons_succ]
          congr 2
          apply congrArg f
          funext j
          cases j using Fin.cases <;> rfl
        _=_:=by rw [integral_const_mul];exact congrArg (fun t=>(↑(poissonKernel R.val (w 0) a):ℂ)*t) H
    simp only [hEqual]
    have htail:Fin.tail w∈polydisc n 1:=fun j=>(hw j.succ).trans R.2.2
    have H:=harmonic_slice_head f hf (Fin.tail w) htail
    have Hmean:=actual_poisson_complex_harmonic R.val R.2.1
      (fun a=>f (Fin.cons a (Fin.tail w))) (harmonic_slice_head_continuous f hf _ htail R)
      (H.1.mono R.2.2.le) (H.2.mono R.2.2.le) (w 0) (hw 0)
    dsimp only at Hmean
    rw [Fin.cons_self_tail] at Hmean
    exact Hmean

theorem actual_product_poisson_harmonic_norm {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscHarmonic f)
    (R:HardyRadius) (w:Fin d→ℂ) (hw:∀ j,‖w j‖<R.val):
    ‖f w‖≤∫ ξ:Fin d→Torus1,(∏ j,poissonKernel R.val (w j) (ξ j))*‖f (radialPoint R.val ξ)‖ ∂torusMeasure d:=by
  rw [←actual_product_poisson_harmonic f hf R w hw]
  calc
    _≤∫ ξ:Fin d→Torus1,‖(∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ)‖ ∂torusMeasure d:=
      norm_integral_le_integral_norm _
    _=_:=by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [norm_mul,norm_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (poissonKernel_nonneg R.val R.2.1 _ (hw j) _)]

/-- Actual harmonic h^s embeddings for all s>1, as asserted separately in
Theorem 1.1, with the standard local mean-value definition. -/
theorem hardy_harmonic_embedding_from_packing {ι:Type u} {d:ℕ}
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (θ:ι→Fin d→Torus1) (hθ:∀ i j,z i j=(↑‖z i j‖:ℂ)*circlePoint (θ i j))
    (N:ℕ) (P:ℝ≥0∞)
    (hPack:∀ J:Finset ι,ENNReal.ofReal (∑ i∈J,hardyWeight (z i))≤
      P*torusMeasure d (⋃ i∈J,receiverRectangle N (z i) (θ i)))
    (s:ℝ) (hs:1<s) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscHarmonic f):
    (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤
      P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^s*
      (ENNReal.ofReal (2^s)*(ENNReal.ofReal s*4)/ENNReal.ofReal (s-1))^d*hardyPowerIntegral d s f:=by
  have H:=hardy_embedding_from_poisson_majorant z hz θ hθ N P hPack 1 s (by norm_num) hs
    f (harmonic_radial_continuous f hf)
    (fun R w hw=>by simpa only [Real.rpow_one] using actual_product_poisson_harmonic_norm f hf R w hw)
  simpa only [one_mul] using H

theorem hardySI_harmonic_embedding {ι:Type u} {d:ℕ} (hd:0<d) {p:ℝ} [Fact (1≤p)] (hp:2<p)
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (hSI:SimplyInterpolating (p:=p) z)
    (s:ℝ) (hs:1<s):
    ∃ C:ℝ≥0∞,C≠∞∧∀ f:(Fin d→ℂ)→ℂ,PolydiscHarmonic f→
      (∑' i,ENNReal.ofReal (hardyWeight (z i))*ENNReal.ofReal (‖f (z i)‖^s))≤C*hardyPowerIntegral d s f:=by
  choose θ hθ using (fun i j=>circle_angle_exists (z i j))
  obtain ⟨N,P,hP,hPack⟩:=hardySI_receiver_packing hd hp z hz hSI θ hθ
  let C:ℝ≥0∞:=ENNReal.ofReal P*((ENNReal.ofReal (2048*(2*(2:ℝ)^N)))^d)^s*
    (ENNReal.ofReal (2^s)*(ENNReal.ofReal s*4)/ENNReal.ofReal (s-1))^d
  have hC:C≠∞:=by
    unfold C
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by linarith) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)))) ?_
    apply ENNReal.pow_ne_top
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (by linarith)))
  exact ⟨C,hC,fun f hf=>hardy_harmonic_embedding_from_packing z hz θ hθ N (ENNReal.ofReal P) hPack s hs f hf⟩
end
end R466
