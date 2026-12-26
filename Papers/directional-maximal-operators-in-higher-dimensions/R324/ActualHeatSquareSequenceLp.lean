import R324.ActualHeatSquareLp
import R324.ActualLocalizedAnnulusOperators
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}
theorem actual_heatReal_monotone_square_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {g:Plane→ℝ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}(hM:∀x,|g x|≤M)(hp:1<p):
    (∫⁻x,squareMoment (fun i:Fin N=>heatReal (t i.succ) g x-heatReal (t i.castSucc) g x) p)≤
      heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|g x|^p)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_square_Lp (n:=N) s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmg hg hM hp
  refine (lintegral_mono (fun x=>?_)).trans h
  unfold squareMoment
  apply ENNReal.rpow_le_rpow _ (by positivity:p/2≥0)
  let b:Fin (N+1)→ℝ≥0∞:=fun j=>ENNReal.ofReal (‖heatReal (s (j.val+1)+s (j.val+1)) g x-heatReal (s j.val+s j.val) g x‖^2)
  have he:∀i:Fin N,ENNReal.ofReal (‖heatReal (t i.succ) g x-heatReal (t i.castSucc) g x‖^2)=b i.rev.castSucc:=by
    intro i
    have h1:s i.rev.val+s i.rev.val=t i.succ:=by
      change reversedHalfTimes u i.rev.castSucc.val+reversedHalfTimes u i.rev.castSucc.val=_
      rw [reversedHalfTimes_twice]
      simp [u,←Fin.rev_succ]
    have h2:s (i.rev.val+1)+s (i.rev.val+1)=t i.castSucc:=by
      change reversedHalfTimes u i.rev.succ.val+reversedHalfTimes u i.rev.succ.val=_
      rw [reversedHalfTimes_twice]
      simp [u,←Fin.rev_castSucc]
    unfold b
    change _=ENNReal.ofReal (‖heatReal (s (i.rev.val+1)+s (i.rev.val+1)) g x-heatReal (s i.rev.val+s i.rev.val) g x‖^2)
    rw [h1,h2,norm_sub_rev]
  simp_rw [he]
  change (∑i:Fin N,b i.rev.castSucc)≤∑j:Fin (N+1),b j
  rw [show (∑i:Fin N,b i.rev.castSucc)=∑i:Fin N,b i.castSucc from Equiv.sum_comp (Fin.revPerm (n:=N)) (fun i=>b i.castSucc),
    ←Finset.sum_image (f:=b) (fun i _ j _ h=>Fin.castSucc_injective _ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>bot_le)

theorem actual_complex_heat_monotone_square_Lp (t:Time N→ℝ≥0)(ht:Monotone t)
    {g:Plane→ℂ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}(hM:∀x,‖g x‖≤M)(hp:1<p):
    (∫⁻x,squareMoment (fun i:Fin N=>heatConvolution (t i.succ) g x-heatConvolution (t i.castSucc) g x) p)≤
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  let fr:Plane→ℝ:=fun x=>(g x).re
  let fi:Plane→ℝ:=fun x=>(g x).im
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmg
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmg
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hg
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hg
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  let R:Plane→ℝ≥0∞:=fun x=>squareMoment (fun i:Fin N=>heatReal (t i.succ) fr x-heatReal (t i.castSucc) fr x) p
  let I:Plane→ℝ≥0∞:=fun x=>squareMoment (fun i:Fin N=>heatReal (t i.succ) fi x-heatReal (t i.castSucc) fi x) p
  have hPt:∀x,squareMoment (fun i:Fin N=>heatConvolution (t i.succ) g x-heatConvolution (t i.castSucc) g x) p≤
      2^(p/2)*(R x+I x):=by
    intro x
    unfold squareMoment R I
    have hEq:∀i:Fin N,ENNReal.ofReal (‖heatConvolution (t i.succ) g x-heatConvolution (t i.castSucc) g x‖^2)=
      ENNReal.ofReal (‖heatReal (t i.succ) fr x-heatReal (t i.castSucc) fr x‖^2)+
      ENNReal.ofReal (‖heatReal (t i.succ) fi x-heatReal (t i.castSucc) fi x‖^2):=by
      intro i
      rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,heatConvolution_re _ hmg hM,heatConvolution_re _ hmg hM,
        heatConvolution_im _ hmg hM,heatConvolution_im _ hmg hM]
      simp only [Real.norm_eq_abs,sq_abs]
      rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      congr 1
      ring
    simp_rw [hEq,Finset.sum_add_distrib]
    exact ennreal_rpow_add_coarse _ _ (by positivity)
  have hmR:Measurable R:=squareMoment_measurable _ (fun i=>(heatReal_measurable _ hmr).sub (heatReal_measurable _ hmr)) _
  have hmI:Measurable I:=squareMoment_measurable _ (fun i=>(heatReal_measurable _ hmi).sub (heatReal_measurable _ hmi)) _
  have hR:=actual_heatReal_monotone_square_Lp t ht hmr hr hMr hp
  have hI:=actual_heatReal_monotone_square_Lp t ht hmi hi hMi hp
  have hBr:(∫⁻x,ENNReal.ofReal (|fr x|^p))≤∫⁻x,ENNReal.ofReal (‖g x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_re_le_norm _) (by linarith))
  have hBi:(∫⁻x,ENNReal.ofReal (|fi x|^p))≤∫⁻x,ENNReal.ofReal (‖g x‖^p):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (Complex.abs_im_le_norm _) (by linarith))
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hmR.add hmI),lintegral_add_left hmR]
  exact (mul_le_mul_left' (add_le_add (hR.trans (mul_le_mul_left' hBr _)) (hI.trans (mul_le_mul_left' hBi _))) _).trans_eq (by ring)

theorem actual_heatDifference_square_Lp (S:Finset ℤ){g:Plane→ℂ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}
    (hM:∀x,‖g x‖≤M)(hp:1<p):
    (∫⁻x,(∑j∈S,ENNReal.ofReal (‖heatDifference j g x‖^2))^(p/2))≤
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  by_cases hs:S.Nonempty
  · let a:=S.min' hs
    let b:=S.max' hs
    let n:ℕ:=(b-a+1).toNat
    have hn:(n:ℤ)=b-a+1:=Int.toNat_of_nonneg (by linarith [Finset.min'_le S b (Finset.max'_mem _ _)])
    let t:Time n→ℝ≥0:=fun i=>heatScale (a+(i.val:ℤ))
    have ht:Monotone t:=fun i j hij=>heatScale_mono (by change a+(i.val:ℤ)≤a+(j.val:ℤ);exact add_le_add_left (by exact_mod_cast hij) _)
    have h:=actual_complex_heat_monotone_square_Lp t ht hmg hg hM hp
    refine (lintegral_mono (fun x=>?_)).trans h
    unfold squareMoment
    apply ENNReal.rpow_le_rpow _ (by positivity:p/2≥0)
    have he:∀i:Fin n,ENNReal.ofReal (‖heatConvolution (t i.succ) g x-heatConvolution (t i.castSucc) g x‖^2)=
      ENNReal.ofReal (‖heatDifference (a+(i.val:ℤ)) g x‖^2):=by
      intro i
      unfold t heatDifference
      simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      change ENNReal.ofReal (‖heatConvolution (heatScale (a+((i.val:ℤ)+1))) g x-heatConvolution (heatScale (a+(i.val:ℤ))) g x‖^2)=_
      rw [norm_sub_rev,add_assoc]
    simp_rw [he]
    let e:=fun i:Fin n=>a+(i.val:ℤ)
    have hInject:Function.Injective e:=fun i j h=>Fin.ext (by unfold e at h;exact_mod_cast add_left_cancel h)
    change (∑j∈S,ENNReal.ofReal (‖heatDifference j g x‖^2))≤∑i:Fin n,ENNReal.ofReal (‖heatDifference (e i) g x‖^2)
    rw [←Finset.sum_image (f:=fun j=>ENNReal.ofReal (‖heatDifference j g x‖^2)) hInject.injOn]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _=>bot_le)
    intro j hj
    have hja:=Finset.min'_le S j hj
    have hjb:=Finset.le_max' S j hj
    have hej:a+((j-a).toNat:ℤ)=j:=by rw [Int.toNat_of_nonneg (sub_nonneg.mpr hja)];ring
    have hjn:(j-a).toNat<n:=by
      rw [←Int.ofNat_lt,Int.toNat_of_nonneg (sub_nonneg.mpr hja),hn];linarith
    exact Finset.mem_image.mpr ⟨⟨(j-a).toNat,hjn⟩,Finset.mem_univ _,hej⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [ENNReal.zero_rpow_of_pos (show 0<p/2 by linarith)]
end
end R324
