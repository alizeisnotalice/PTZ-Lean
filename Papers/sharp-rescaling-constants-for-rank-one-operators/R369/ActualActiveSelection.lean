import R369.ActualSeriesBasics
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
variable {𝕜:Type*} [RCLike 𝕜]
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

def Active (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):= {i:ℕ // m i≠0 ∧ ψ i≠0 ∧ φ i≠0}

def activeEmbedding (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F):Active m ψ φ↪ℕ:=
  ⟨Subtype.val,Subtype.val_injective⟩

lemma factor_sq_relation {a b m:𝕜} (h:a*star b=m) (hm:m≠0):
    0<‖a‖^2 ∧ 0<‖b‖^2 ∧ ‖b‖^2=‖m‖^2/‖a‖^2:=by
  have ha:a≠0:=by intro hz;rw [hz,zero_mul] at h;exact hm h.symm
  have hb:b≠0:=by intro hz;rw [hz,star_zero,mul_zero] at h;exact hm h.symm
  have hA:0<‖a‖^2:=pow_pos (norm_pos_iff.mpr ha) _
  have hB:0<‖b‖^2:=pow_pos (norm_pos_iff.mpr hb) _
  refine ⟨hA,hB,(eq_div_iff hA.ne').mpr ?_⟩
  rw [←h,norm_mul,norm_star]
  ring

lemma scaledMoment {a:𝕜} (f x:E):
    ‖inner 𝕜 (a • f) x‖^2=‖a‖^2*‖inner 𝕜 f x‖^2:=by
  rw [inner_smul_left,norm_mul,starRingEnd_apply,norm_star,mul_pow]

/-- Obtain simultaneous weights on every nonvanishing term by genuine
compactness from arbitrary finite actual rescaling factors. -/
theorem active_weights (m:ℕ→𝕜) (ψ:ℕ→E) (φ:ℕ→F) {M:ℝ} (hM:0<M)
    (h:∀ s:Finset (Active m ψ φ),
      rescalingCost (fun i:↥s=>m i.1.1) (fun i=>ψ i.1.1) (fun i=>φ i.1.1)<M):
    ∃ t:Active m ψ φ→ℝ,(∀ i,0<t i) ∧
      (∀ s:Finset (Active m ψ φ),∀ y:F,‖y‖≤1→
        ∑ i∈s,t i*‖inner 𝕜 (φ i.1) y‖^2≤M) ∧
      (∀ s:Finset (Active m ψ φ),∀ x:E,‖x‖≤1→
        ∑ i∈s,‖m i.1‖^2/t i*‖inner 𝕜 (ψ i.1) x‖^2≤M):=by
  classical
  let I:=Active m ψ φ
  let lo:=fun i:I=>‖m i.1‖^2*‖ψ i.1‖^2/M
  let hi:=fun i:I=>M/‖φ i.1‖^2
  let r:=fun i:I=>‖m i.1‖
  have hlo (i:I):0<lo i:=div_pos (mul_pos (pow_pos (norm_pos_iff.mpr i.2.1) _) (pow_pos (norm_pos_iff.mpr i.2.2.1) _)) hM
  have hLocal (s:Finset I):∃ t:↥s→ℝ,
      (∀ i,t i∈Icc (lo i.1) (hi i.1)) ∧
      (∀ y:F,‖y‖≤1→∑ i:↥s,t i*‖inner 𝕜 (φ i.1.1) y‖^2≤M) ∧
      (∀ x:E,‖x‖≤1→∑ i:↥s,(r i.1)^2/t i*‖inner 𝕜 (ψ i.1.1) x‖^2≤M):=by
    obtain ⟨α,β,hfac,hA,hB⟩:=finite_factor_lt (fun i:↥s=>m i.1.1) (fun i=>ψ i.1.1) (fun i=>φ i.1.1) (h s)
    let t:=fun i:↥s=>‖α i‖^2
    have ht (i:↥s):0<t i ∧ 0<‖β i‖^2 ∧ ‖β i‖^2=(r i.1)^2/t i:=factor_sq_relation (hfac i) i.1.2.1
    refine ⟨t,?_,?_,?_⟩
    · intro i
      have hIφ:=((bessel_individual_bound (𝕜:=𝕜) (fun i:↥s=>α i • φ i.1.1) i).trans hA.le)
      have hIψ:=((bessel_individual_bound (𝕜:=𝕜) (fun i:↥s=>β i • ψ i.1.1) i).trans hB.le)
      rw [norm_smul,mul_pow] at hIφ hIψ
      change ‖α i‖^2*‖φ i.1.1‖^2≤M at hIφ
      rw [(ht i).2.2] at hIψ
      constructor
      · unfold lo
        apply (div_le_iff₀ hM).mpr
        have H: (r i.1)^2*‖ψ i.1.1‖^2≤M*t i:=by
          rw [div_mul_eq_mul_div] at hIψ
          exact (div_le_iff₀ (ht i).1).mp hIψ
        simpa [r,mul_comm] using H
      · unfold hi
        exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr i.1.2.2.2) _)).mpr hIφ
    · intro y hy
      have H:=(besselSum_le_bound (𝕜:=𝕜) (fun i:↥s=>α i • φ i.1.1) hy).trans hA.le
      simpa only [besselSum,momentVector,scaledMoment,t] using H
    · intro x hx
      have H:=(besselSum_le_bound (𝕜:=𝕜) (fun i:↥s=>β i • ψ i.1.1) hx).trans hB.le
      simpa only [besselSum,momentVector,scaledMoment,(fun i:↥s=>(ht i).2.2)] using H
  have hbox (i:I):lo i≤hi i:=by
    obtain ⟨t,ht,_,_⟩:=hLocal {i}
    have H:=ht ⟨i,by simp⟩
    exact H.1.trans H.2
  obtain ⟨t,ht,hP,hQ⟩:=positiveBox_selection lo hi r hlo hbox
    (fun i (y:closedBall (0:F) 1)=>‖inner 𝕜 (φ i.1) y.1‖^2)
    (fun i (x:closedBall (0:E) 1)=>‖inner 𝕜 (ψ i.1) x.1‖^2) M
    (fun i y=>sq_nonneg _) (fun i x=>sq_nonneg _) (by
      intro s;obtain ⟨t,ht,hP,hQ⟩:=hLocal s
      exact ⟨t,ht,fun y=>hP y.1 (by rw [←dist_zero_right];exact mem_closedBall.mp y.2),
        fun x=>hQ x.1 (by rw [←dist_zero_right];exact mem_closedBall.mp x.2)⟩)
  exact ⟨t,fun i=>(hlo i).trans_le (ht i).1,
    fun s y hy=>hP s ⟨y,by simpa [mem_closedBall,dist_zero_right] using hy⟩,
    fun s x hx=>hQ s ⟨x,by simpa [mem_closedBall,dist_zero_right] using hx⟩⟩

end
end R369.Actual
