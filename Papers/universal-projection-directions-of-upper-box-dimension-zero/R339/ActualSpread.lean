import R339.ActualRetained
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def singularScales {D:ℕ}(Θ:Set (Param D))(x:Param D)(j:ℕ)(β:ℝ):Finset ℕ:=
  (Finset.range (j+1)).filter fun i=>actualSingular Θ x (dyScale i) β

lemma spreadBeta_pos {D B M:ℕ}(hD:0<D)(hB:0<B):0<spreadBeta D B M:=by
  unfold spreadBeta geomBeta dyScale scaleBudgetK
  have hL:1<(2:ℝ)^D:=one_lt_pow₀ (by norm_num) hD.ne'
  have hp:0<1-((2:ℝ)^D)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hp1:1-((2:ℝ)^D)⁻¹<1:=sub_lt_self _ (by positivity)
  have hlog:0< -Real.log (1-((2:ℝ)^D)⁻¹):=neg_pos.mpr (Real.log_neg hp hp1)
  have hden:0<Real.log 2*((B*(M+1):ℕ):ℝ):=mul_pos (Real.log_pos (by norm_num)) (by exact_mod_cast Nat.mul_pos hB (Nat.succ_pos M))
  exact lt_min (by positivity) (lt_min (div_pos hlog hden) (by norm_num))
lemma spreadBeta_le_geom(D B M:ℕ):spreadBeta D B M ≤ geomBeta D B M:=min_le_left _ _
lemma spreadBeta_le_rate(D B M:ℕ):spreadBeta D B M ≤ (-Real.log (1-((2:ℝ)^D)⁻¹))/(Real.log 2*(scaleBudgetK B M:ℝ)):=
  (min_le_right _ _).trans (min_le_left _ _)

lemma actual_scale_marks {D B:ℕ}(hB:3 ≤ B)(m:ℕ→ℕ)(hm:∀j,1 ≤ m j)(hm_mono:Monotone m)
    (N:ℕ)(Θ:Set (Param D))(ω:Paths D):
    let n:=fun a=>activeLevel B m (a+1)
    let hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
    let A:=prefixCount n hn N
    let M:=m (B*N)
    (singularScales Θ (digitPoint (2^B) n ω) (B*N) (spreadBeta D B M)).card ≤ 
      scaleBudgetH D B M+scaleBudgetK B M*treeMarks (retained (2^B) n Θ A) (pathRestrict A ω):=by
  dsimp only
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let A:=prefixCount n hn N
  let M:=m (B*N)
  let T:=retained (2^B) n Θ A
  let w:=pathRestrict A ω
  let S:=singularScales Θ (digitPoint (2^B) n ω) (B*N) (spreadBeta D B M)
  let early:=S.filter fun i=>singularDepth D B i ≤ N-M
  let late:=S.filter fun i=>N-M<singularDepth D B i
  have hSplit:S.card=early.card+late.card:=by
    unfold early late
    simpa only [not_le] using (Finset.filter_card_add_filter_neg_card_eq_card (s:=S)
      (fun i=>singularDepth D B i ≤ N-M)).symm
  have hLate:late.card ≤ scaleBudgetH D B M:=by
    apply (Finset.card_le_card (show late⊆(Finset.range (B*N+1)).filter (fun i=>N-M<singularDepth D B i) from ?_)).trans
      (depth_late_count D B M N (by omega))
    intro i hi
    have H:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H.1).1,H.2⟩
  have hb:8 ≤ 2^B:=by exact (show 8=2^3 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) hB)
  have hNext:∀i∈early, n (prefixCount n hn (singularDepth D B i)) ≤ N :=by
    intro i hi
    have hh:singularDepth D B i ≤ N-M:=(Finset.mem_filter.mp hi).2
    have H:=nextActive_le hm hm_mono (j:=B*N) (N:=N) (h:=singularDepth D B i) le_rfl (hh.trans (Nat.sub_le _ _))
    have hM: M ≤ N:=by
      apply le_of_not_gt
      intro h
      have hzero:N-M=0:=Nat.sub_eq_zero_of_le h.le
      rw [hzero] at hh
      have hd:0<singularDepth D B i:=Nat.succ_pos _
      exact hd.not_le hh
    change n (prefixCount n hn (singularDepth D B i)) ≤ N
    change n (prefixCount n hn (singularDepth D B i)) ≤ singularDepth D B i+M at H
    exact H.trans (Nat.add_le_of_le_sub hM hh)
  have hIn:∀i∈early,prefixCount n hn (singularDepth D B i)<A:=by
    intro i hi
    apply lt_of_not_ge
    intro h
    exact (prefixCount_spec n hn N).not_le ((hn.monotone h).trans (hNext i hi))
  have hEarly:early.card ≤ scaleBudgetK B M*treeMarks T w:=by
    by_cases hA:0<A
    · let f:ℕ→Fin A:=fun i=> if hi:prefixCount n hn (singularDepth D B i)<A then ⟨_,hi⟩ else ⟨0,hA⟩
      have hf:∀i∈early,(f i).val=prefixCount n hn (singularDepth D B i):=fun i hi=>by simp [f,hIn i hi]
      apply charge_budget T w early f
      · intro i hi
        apply retained_mark
        have hDepth:singularDepth D B i<n (f i).val:=by rw [hf i hi];exact prefixCount_spec n hn _
        have hBall:=depth_inside_ball D B i (by omega)
        have hBeta:spreadBeta D B M*dyScale i ≤ (baseInv (2^B))^(n (f i).val):=by
          apply (mul_le_mul_of_nonneg_right (spreadBeta_le_geom D B M) (by unfold dyScale;positivity)).trans
          apply beta_le_child_scale D B i M _ (by omega)
          rw [hf i hi]
          exact nextActive_le hm hm_mono (j:=B*N) (N:=N) (h:=singularDepth D B i) le_rfl
            ((Finset.mem_filter.mp hi).2.trans (Nat.sub_le _ _))
        have hSing:actualSingular Θ (digitPoint (2^B) n ω) (dyScale i) (spreadBeta D B M):=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        exact actual_missing_child hb n hn Θ ω hDepth hBall hBeta hSing
      · intro a
        apply depth_fiber_count D B M (n a.val) (by omega)
        intro i hi
        have hi':i∈early:=(Finset.mem_filter.mp hi).1
        have he: f i=a:=(Finset.mem_filter.mp hi).2
        have hEq: a.val=prefixCount n hn (singularDepth D B i):=by rw [←he,hf i hi']
        rw [hEq]
        exact ⟨prefixCount_spec n hn _,nextActive_le hm hm_mono (j:=B*N) (N:=N) (h:=singularDepth D B i) le_rfl
          ((Finset.mem_filter.mp hi').2.trans (Nat.sub_le _ _))⟩
    · have he:early=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun i hi=>hA (Nat.zero_lt_of_lt (hIn i hi))
      simp [he]
  change S.card ≤ scaleBudgetH D B M+scaleBudgetK B M*treeMarks T w
  omega

end
end R339.Actual
