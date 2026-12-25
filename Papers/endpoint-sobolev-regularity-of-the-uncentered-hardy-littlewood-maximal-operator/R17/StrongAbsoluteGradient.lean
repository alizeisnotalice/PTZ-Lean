import R17.WeakGradientAbsolute
import R17.WeakMaxSubsequence
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}[Nonempty (Fin d)]

lemma signedAbsGradient_same_sign_norm (u:X d→ℝ)(F H:X d→X d)(x:X d):
    ‖signedAbsGradient u F x-signedAbsGradient u H x‖=‖F x-H x‖:=by
  unfold signedAbsGradient
  split_ifs
  · rfl
  · rw [show -F x - -H x = -(F x-H x) by abel,norm_neg]

theorem actual_strong_abs_gradient {u:X d→ℝ}{F:X d→X d}
    (hu:Integrable u volume)(hm:Measurable u)(hF:WeakGradient u F)(hmF:Measurable F)
    (us:ℕ→X d→ℝ)(Fs:ℕ→X d→X d)(hus:∀n,Integrable (us n) volume)
    (hms:∀n,Measurable (us n))(hFs:∀n,Integrable (Fs n) volume)(hmFs:∀n,Measurable (Fs n))
    (huT:Tendsto (fun n=>∫x,|us n x-u x|) atTop (𝓝 0))
    (hFT:Tendsto (fun n=>∫x,‖Fs n x-F x‖) atTop (𝓝 0)):
    Tendsto (fun n=>∫x,‖signedAbsGradient (us n) (Fs n) x-signedAbsGradient u F x‖) atTop (𝓝 0):=by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨k,hk,hE⟩:=actual_joint_error_subsequence hu hF.1 (us∘ns) (Fs∘ns)
    (fun n=>hus (ns n)) (fun n=>hFs (ns n)) (huT.comp hns) (hFT.comp hns) (A:=0) le_rfl
  refine ⟨k,?_⟩
  let j:=ns∘k
  have hj:Tendsto j atTop atTop:=hns.comp hk.tendsto_atTop
  let e:=fun n x=>‖signedAbsGradient (us (j n)) F x-signedAbsGradient u F x‖
  have heM(n:ℕ):Measurable (e n):=
    ((signedAbsGradient_measurable (hms (j n)) hmF).sub (signedAbsGradient_measurable hm hmF)).norm
  have heD(n:ℕ)(x:X d):e n x≤2*‖F x‖:=by
    unfold e
    refine (norm_sub_le _ _).trans ?_
    rw [signedAbsGradient_norm,signedAbsGradient_norm]
    ring_nf
    rfl
  have heI:Integrable (fun x=>2*‖F x‖) volume:=hF.1.norm.const_mul 2
  have heI'(n:ℕ):Integrable (e n) volume:=heI.mono' (heM n).aestronglyMeasurable
    (Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact heD n x)
  have hAe:∀ᵐx∂(volume:Measure (X d)),Tendsto (fun n=>e n x) atTop (𝓝 0):=by
    filter_upwards [hE,weakGradient_zero_on_value_zero hu hm hF hmF] with x hx hZero
    have huT':Tendsto (fun n=>us (j n) x) atTop (𝓝 (u x)):=hx.1
    by_cases he:u x=0
    · have h0:=hZero he
      have hE:∀n,e n x=0:=by
        intro n
        unfold e signedAbsGradient
        rw [h0]
        split_ifs <;> simp
      simpa only [hE] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop))
    · rcases lt_or_gt_of_ne he with hneg|hpos
      · have hEv:∀ᶠ n in atTop,e n x=0:=by
          filter_upwards [huT'.eventually (Iio_mem_nhds hneg)] with n hn
          unfold e signedAbsGradient
          rw [if_neg (not_le_of_gt hn),if_neg (not_le_of_gt hneg),sub_self,norm_zero]
        exact tendsto_const_nhds.congr' (hEv.mono fun _ h=>h.symm)
      · have hEv:∀ᶠ n in atTop,e n x=0:=by
          filter_upwards [huT'.eventually (Ioi_mem_nhds hpos)] with n hn
          unfold e signedAbsGradient
          rw [if_pos hn.le,if_pos hpos.le,sub_self,norm_zero]
        exact tendsto_const_nhds.congr' (hEv.mono fun _ h=>h.symm)
  have hET:Tendsto (fun n=>∫x,e n x) atTop (𝓝 0):=by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun x=>2*‖F x‖)
      (fun n=>(heM n).aestronglyMeasurable) heI
      (fun n=>Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact heD n x) hAe
  have hT:Tendsto (fun n=>(∫x,‖Fs (j n) x-F x‖)+(∫x,e n x)) atTop (𝓝 0):=by
    simpa using (hFT.comp hj).add hET
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT
    (fun _=>integral_nonneg fun _=>norm_nonneg _)
  intro n
  change (∫x,‖signedAbsGradient (us (j n)) (Fs (j n)) x-signedAbsGradient u F x‖)≤(∫x,‖Fs (j n) x-F x‖)+(∫x,e n x)
  rw [←integral_add (show Integrable (fun x=>‖Fs (j n) x-F x‖) volume from ((hFs (j n)).sub hF.1).norm) (heI' n)]
  have hI:Integrable (fun x=>‖signedAbsGradient (us (j n)) (Fs (j n)) x-signedAbsGradient u F x‖) volume:=by
    have h1:Integrable (signedAbsGradient (us (j n)) (Fs (j n))) volume:=(hFs (j n)).norm.mono'
      (signedAbsGradient_measurable (hms (j n)) (hmFs (j n))).aestronglyMeasurable (Eventually.of_forall fun x=>by rw [signedAbsGradient_norm])
    have h2:Integrable (signedAbsGradient u F) volume:=(actual_weakGradient_abs hu hm hF hmF).1
    exact (h1.sub h2).norm
  apply integral_mono hI (((hFs (j n)).sub hF.1).norm.add (heI' n))
  intro x
  unfold e
  have h:=dist_triangle (signedAbsGradient (us (j n)) (Fs (j n)) x)
    (signedAbsGradient (us (j n)) F x) (signedAbsGradient u F x)
  simp only [dist_eq_norm,signedAbsGradient_same_sign_norm] at h
  exact h

end
end R17
