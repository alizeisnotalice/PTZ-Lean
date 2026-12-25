import R17.VectorAverageContinuity
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Pure compact-window selection principle. This proof does not require
any selector to be unique or measurable. It only uses an actual limiting
sample at every positive-radius compact cluster. -/
theorem pointwise_max_compactness
    (U g:ℝ)(H:X d)(Un gn:ℕ→ℝ)(Hn:ℕ→X d)
    (s:ℝ×X d→ℝ)(v:ℝ×X d→X d)
    (sn:ℕ→ℝ×X d→ℝ)(vn:ℕ→ℝ×X d→X d)
    (hU:Tendsto Un atTop (𝓝 U))(hg:Tendsto gn atTop (𝓝 g))
    (hContact:U=g→H=0)
    (hSelect:∀n,(Un n=gn n∧Hn n=0)∨∃p:ℝ×X d,0<p.1∧‖p.2‖≤1∧Un n=sn n p∧Hn n=vn n p)
    (hMax:∀p:ℝ×X d,0<p.1→‖p.2‖≤1→s p=U→v p=H)
    (hStable:∀ (k:ℕ→ℕ),Tendsto k atTop atTop → ∀ (ps:ℕ→ℝ×X d) (p:ℝ×X d),
      Tendsto ps atTop (𝓝 p) → 0<p.1 →
      Tendsto (fun n=>sn (k n) (ps n)) atTop (𝓝 (s p)) ∧
      Tendsto (fun n=>vn (k n) (ps n)) atTop (𝓝 (v p)))
    (hSmall:∀e:ℝ,0<e→∃t:ℝ,0<t ∧ ∀ᶠ n in atTop,∀p:ℝ×X d,0<p.1→p.1<t→‖p.2‖≤1→
      Un n=sn n p→‖vn n p-H‖<e)
    (hLarge:∀e:ℝ,0<e→∃R:ℝ,0<R ∧ ∀ᶠ n in atTop,∀p:ℝ×X d,R<p.1→‖p.2‖≤1→
      Un n=sn n p→‖vn n p-H‖<e):
    Tendsto Hn atTop (𝓝 H):=by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC:∀ᶠ n in atTop,Un n=gn n→Hn n=0→‖Hn n-H‖<ε:=by
    by_cases h:U=g
    · exact Eventually.of_forall fun n _ hn=>by rw [hn,hContact h,sub_zero,norm_zero];exact hε
    · have hT:(Tendsto (fun n=>Un n-gn n) atTop (𝓝 (U-g))):=hU.sub hg
      have hne:U-g≠0:=sub_ne_zero.mpr h
      filter_upwards [hT.eventually_ne hne] with n hn he _
      exact False.elim (hn (sub_eq_zero.mpr he))
  obtain ⟨t,ht,hS⟩:=hSmall ε hε
  obtain ⟨R,hR,hL⟩:=hLarge ε hε
  let K:Set (ℝ×X d):=Icc t (max t R) ×ˢ closedBall 0 1
  have hK:IsCompact K:=isCompact_Icc.prod (isCompact_closedBall _ _)
  have hW:∀ᶠ n in atTop,∀p∈K,Un n=sn n p→‖vn n p-H‖<ε:=by
    by_contra h
    have hf:∃ᶠ n:ℕ in atTop,∃p∈K,Un n=sn n p∧ε≤‖vn n p-H‖:=by
      simpa only [not_eventually,not_forall,Classical.not_imp,not_lt,exists_prop] using h
    classical
    let p:ℕ→ℝ×X d:=fun n=>if he:∃q∈K,Un n=sn n q∧ε≤‖vn n q-H‖ then Classical.choose he else (t,0)
    have hp(n:ℕ):p n∈K:=by
      unfold p
      split_ifs with he
      · exact (Classical.choose_spec he).1
      · exact ⟨⟨le_rfl,le_max_left _ _⟩,by simp⟩
    -- Take only bad indices in the compact window, then a true convergent subsequence.
    obtain ⟨φ,hφT,hBad⟩:=exists_seq_forall_of_frequently hf
    have hpb(n:ℕ):Un (φ n)=sn (φ n) (p (φ n))∧ε≤‖vn (φ n) (p (φ n))-H‖:=by
      have he:=hBad n
      simp only [p,dif_pos he]
      exact (Classical.choose_spec he).2
    obtain ⟨q,hq,ψ,hψ,hqT⟩:=hK.tendsto_subseq (x:=p∘φ) (fun n=>hp (φ n))
    let k:=φ∘ψ
    have hk:Tendsto k atTop atTop:=hφT.comp hψ.tendsto_atTop
    have hqT':Tendsto (p∘k) atTop (𝓝 q):=hqT
    have hqpos:0<q.1:=ht.trans_le hq.1.1
    have hqnorm:‖q.2‖≤1:=by simpa using hq.2
    obtain ⟨hSn,hVn⟩:=hStable k hk (p∘k) q hqT' hqpos
    have hUn:Tendsto (fun n=>Un (k n)) atTop (𝓝 (s q)):=hSn.congr fun n=>(hpb (ψ n)).1.symm
    have hEq:s q=U:=tendsto_nhds_unique hUn (hU.comp hk)
    have hVq:v q=H:=hMax q hqpos hqnorm hEq
    rw [hVq] at hVn
    obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp hVn ε hε
    exact (not_lt_of_ge (hpb (ψ N)).2) (by simpa only [dist_eq_norm] using hN N le_rfl)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (hC.and (hS.and (hL.and hW)))
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_eq_norm]
  obtain hc|⟨p,hp,hz,hu,hv⟩:=hSelect n
  · exact (hN n hn).1 hc.1 hc.2
  · rw [hv]
    by_cases hpt:p.1<t
    · exact (hN n hn).2.1 p hp hpt hz hu
    · by_cases hpR:R<p.1
      · exact (hN n hn).2.2.1 p hpR hz hu
      · have hpk:p∈K:=⟨⟨le_of_not_gt hpt,(le_of_not_gt hpR).trans (le_max_right _ _)⟩,by simpa using hz⟩
        exact (hN n hn).2.2.2 p hpk hu

end
end R17
