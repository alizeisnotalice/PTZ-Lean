import R324.ActualHeatSquareSequenceLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3400000
lemma heatScale_succ_four (j:ℤ):heatScale (j+1)=4*heatScale j:=by
  unfold heatScale
  rw [zpow_add₀ (by norm_num:(2:ℝ≥0)≠0),zpow_one,mul_pow]
  norm_num [mul_comm]
def heatPairDifference (u v:ℝ≥0)(j:ℤ)(f:Plane→ℂ)(x:Plane):ℂ:=
  heatConvolution (u*heatScale j) f x-heatConvolution (v*heatScale j) f x
lemma heatPairTime_monotone {n:ℕ}(a:ℤ)(u v:ℝ≥0)(huv:u≤v)(hv:v≤4*u):
    Monotone (fun i:Fin (2*n+1)=>(if i.val%2=0 then u else v)*heatScale (a+(i.val/2:ℕ))) :=by
  intro i j hij
  dsimp only
  have hI:i.val≤j.val:=hij
  have hQ:i.val/2≤j.val/2:=Nat.div_le_div_right hI
  by_cases he:i.val/2=j.val/2
  · have hR:i.val%2≤j.val%2:=by omega
    have hS:(if i.val%2=0 then u else v)≤(if j.val%2=0 then u else v):=by
      split_ifs <;> first | exact le_rfl | exact huv | omega
    rw [he]
    exact mul_le_mul_right' hS _
  · have hQ':i.val/2+1≤j.val/2:=by omega
    have hs:heatScale (a+(i.val/2:ℕ)+1)≤heatScale (a+(j.val/2:ℕ)):=heatScale_mono (by push_cast; omega)
    have hI':(if i.val%2=0 then u else v)≤v:=by split_ifs <;> first | exact le_rfl | exact huv
    have hJ':u≤(if j.val%2=0 then u else v):=by split_ifs <;> first | exact le_rfl | exact huv
    calc
      _≤v*heatScale (a+(i.val/2:ℕ)):=mul_le_mul_right' hI' _
      _≤(4*u)*heatScale (a+(i.val/2:ℕ)):=mul_le_mul_right' hv _
      _=u*heatScale (a+(i.val/2:ℕ)+1):=by rw [heatScale_succ_four];ring
      _≤u*heatScale (a+(j.val/2:ℕ)):=mul_le_mul_left' hs _
      _≤_:=mul_le_mul_right' hJ' _

/-- Genuine heat ℓ² estimate at independently scaled dyadic pairs,
whose endpoints interlace because v≤4u. All finite sparse j subsets
are embedded as actual adjacent intervals, without arbitrary pair
assumptions. -/
theorem actual_heatPairDifference_square_Lp (u v:ℝ≥0)(huv:u≤v)(hv:v≤4*u)(S:Finset ℤ)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M p:ℝ}(hM:∀x,‖f x‖≤M)(hp:1<p):
    (∫⁻x,(∑j∈S,ENNReal.ofReal (‖heatPairDifference u v j f x‖^2))^(p/2))≤
      2*2^(p/2)*heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  by_cases hs:S.Nonempty
  · let a:=S.min' hs
    let b:=S.max' hs
    let n:ℕ:=(b-a+1).toNat
    have hn:(n:ℤ)=b-a+1:=Int.toNat_of_nonneg (by linarith [Finset.min'_le S b (Finset.max'_mem _ _)])
    let t:Time (2*n)→ℝ≥0:=fun i=>(if i.val%2=0 then u else v)*heatScale (a+(i.val/2:ℕ))
    have ht:Monotone t:=heatPairTime_monotone a u v huv hv
    have h:=actual_complex_heat_monotone_square_Lp t ht hmf hf hM hp
    refine (lintegral_mono (fun x=>?_)).trans h
    unfold squareMoment
    apply ENNReal.rpow_le_rpow _ (by positivity)
    let e:=fun i:Fin n=>(⟨2*i.val,by omega⟩:Fin (2*n))
    have hInject:Function.Injective e:=fun i j he=>Fin.ext (by have hh:=congrArg Fin.val he;unfold e at hh;dsimp at hh;omega)
    let B:=fun i:Fin (2*n)=>ENNReal.ofReal (‖heatConvolution (t i.succ) f x-heatConvolution (t i.castSucc) f x‖^2)
    have he:∀i:Fin n,B (e i)=ENNReal.ofReal (‖heatPairDifference u v (a+(i.val:ℤ)) f x‖^2):=by
      intro i
      have hu:t (e i).castSucc=u*heatScale (a+(i.val:ℤ)):=by
        change (if (2*i.val)%2=0 then u else v)*heatScale (a+((2*i.val)/2:ℕ))=_
        rw [show (2*i.val)%2=0 by omega,if_pos rfl,show (2*i.val)/2=i.val by omega]
      have hv':t (e i).succ=v*heatScale (a+(i.val:ℤ)):=by
        change (if (2*i.val+1)%2=0 then u else v)*heatScale (a+((2*i.val+1)/2:ℕ))=_
        rw [if_neg (show (2*i.val+1)%2≠0 by omega),show (2*i.val+1)/2=i.val by omega]
      unfold B heatPairDifference
      rw [hu,hv',norm_sub_rev]
    have hPay:∑i:Fin n,ENNReal.ofReal (‖heatPairDifference u v (a+(i.val:ℤ)) f x‖^2)≤∑i:Fin (2*n),B i:=by
      simp_rw [←he]
      rw [←Finset.sum_image (f:=B) hInject.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>bot_le)
    refine le_trans ?_ hPay
    let k:=fun i:Fin n=>a+(i.val:ℤ)
    have hInj:Function.Injective k:=fun i j h=>Fin.ext (by unfold k at h;exact_mod_cast add_left_cancel h)
    change (∑j∈S,ENNReal.ofReal (‖heatPairDifference u v j f x‖^2))≤∑i:Fin n,ENNReal.ofReal (‖heatPairDifference u v (k i) f x‖^2)
    rw [←Finset.sum_image (f:=fun j=>ENNReal.ofReal (‖heatPairDifference u v j f x‖^2)) hInj.injOn]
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
