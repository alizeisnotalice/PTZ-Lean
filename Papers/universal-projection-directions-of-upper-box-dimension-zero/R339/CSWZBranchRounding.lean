import R339.CSWZBranchCompact
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchRounded (n:ℕ)(p:ℝ×ℝ):ℝ×ℝ:=
  ((⌈(n:ℝ)*p.1⌉₊:ℝ)/(n:ℝ),(⌊(n:ℝ)*p.2⌋₊:ℝ)/(n:ℝ))

lemma branchRounded_bounds {n:ℕ}(hn:0 < n){p:ℝ×ℝ}(hp:0 ≤ p.1)(hp':p.1 ≤ p.2):
    p.1 ≤ (branchRounded n p).1 ∧ (branchRounded n p).1 ≤ p.1+1/(n:ℝ)∧
    p.2-1/(n:ℝ) ≤ (branchRounded n p).2 ∧ (branchRounded n p).2 ≤ p.2:=by
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn
  have H0:0 ≤ (n:ℝ)*p.1:=mul_nonneg hnR.le hp
  have H1:0 ≤ (n:ℝ)*p.2:=mul_nonneg hnR.le (hp.trans hp')
  dsimp [branchRounded]
  refine ⟨(le_div_iff₀ hnR).mpr ?_,(div_le_iff₀ hnR).mpr ?_,(le_div_iff₀ hnR).mpr ?_,(div_le_iff₀ hnR).mpr ?_⟩
  · simpa [mul_comm p.1] using Nat.le_ceil ((n:ℝ)*p.1)
  · have H:= (Nat.ceil_lt_add_one H0).le
    rw [add_mul,div_mul_cancel₀ _ hnR.ne']
    simpa [mul_comm p.1] using H
  · rw [sub_mul,div_mul_cancel₀ _ hnR.ne']
    have H:=Nat.lt_floor_add_one ((n:ℝ)*p.2)
    linarith only [H,show p.2*(n:ℝ)=(n:ℝ)*p.2 from mul_comm _ _]
  · simpa [mul_comm p.2] using Nat.floor_le H1

lemma branchLinear_restrict {f:ℝ→ℝ}{s eps a b A B:ℝ}(he:0 ≤ eps)(hab:a < b)
    (hA:a ≤ A)(hAB:A < B)(hB:B ≤ b)(hW:b-a ≤ 2*(B-A))
    (h:branchAlmostLinear f s eps a b):
    branchAlmostLinear f s (8*eps) A B:=by
  have ha:=h.2 A ⟨hA,hAB.le.trans hB⟩
  have hb:=h.2 B ⟨hA.trans hAB.le,hB⟩
  let v:=branchSlope f a b
  have hS:|branchSlope f A B-v| ≤ 4*eps:=by
    unfold branchSlope
    rw [div_sub' (sub_ne_zero.mpr hAB.ne'),mul_comm (B-A) v,abs_div,abs_of_pos (sub_pos.mpr hAB)]
    change |f B-f A-v*(B-A)|/(B-A) ≤ 4*eps
    apply (div_le_iff₀ (sub_pos.mpr hAB)).mpr
    rw [show f B-f A-v*(B-A)=(f B-f a-v*(B-a))-(f A-f a-v*(A-a)) by ring]
    exact (abs_sub _ _).trans (by nlinarith only [ha,hb,mul_le_mul_of_nonneg_left hW he])
  refine ⟨?_,?_⟩
  · have H: s-eps ≤ v:=h.1
    linarith only [H,(abs_le.mp hS).1,he]
  · intro y hy
    have hY:=h.2 y ⟨hA.trans hy.1,hy.2.trans hB⟩
    have hD:|f y-f A-v*(y-A)| ≤ 4*eps*(B-A):=by
      rw [show f y-f A-v*(y-A)=(f y-f a-v*(y-a))-(f A-f a-v*(A-a)) by ring]
      exact (abs_sub _ _).trans (by nlinarith only [hY,ha,mul_le_mul_of_nonneg_left hW he])
    have hE:|(branchSlope f A B-v)*(y-A)| ≤ 4*eps*(B-A):=by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
      exact mul_le_mul hS (sub_le_sub_right hy.2 _) (sub_nonneg.mpr hy.1) (by positivity)
    rw [show f y-f A-branchSlope f A B*(y-A)=(f y-f A-v*(y-A))-(branchSlope f A B-v)*(y-A) by ring]
    exact (abs_sub _ _).trans (by linarith only [hD,hE])

lemma branchSuperlinear_restrict {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)
    {s eps a b A B r:ℝ}(he:0 ≤ eps)(hr:0 ≤ r)
    (hA:a ≤ A)(hAB:A < B)(hB:B ≤ b)(hW:b-a ≤ 2*(B-A))
    (hAerr:A-a ≤ r)(hBerr:b-B ≤ r)(hBudget:2*((D:ℝ)+|s|)*r ≤ eps*(B-A))
    (h:branchAlmostSuperlinear f s eps a b):
    branchAlmostSuperlinear f s (8*eps) A B:=by
  let F:=fun x=>f x-s*x
  have hFa:|F A-F a| ≤ ((D:ℝ)+|s|)*r:=by
    have H:=hf.dist_le_mul A a
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hA)] at H
    unfold F
    rw [show f A-s*A-(f a-s*a)=(f A-f a)-s*(A-a) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hA)]
    exact (add_le_add H (le_rfl)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hAerr D.coe_nonneg,mul_le_mul_of_nonneg_left hAerr (abs_nonneg s)])
  have hFb:|F b-F B| ≤ ((D:ℝ)+|s|)*r:=by
    have H:=hf.dist_le_mul b B
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hB)] at H
    unfold F
    rw [show f b-s*b-(f B-s*B)=(f b-f B)-s*(b-B) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hB)]
    exact (add_le_add H (le_rfl)).trans (by nlinarith only [mul_le_mul_of_nonneg_left hBerr D.coe_nonneg,mul_le_mul_of_nonneg_left hBerr (abs_nonneg s)])
  have hW0:0 < b-a:=by linarith
  have hF:|F b-F a| ≤ eps*(b-a):=by
    have H:=h.1
    unfold branchSlope at H
    rw [div_sub' hW0.ne',abs_div,abs_of_pos hW0] at H
    have H':=(div_le_iff₀ hW0).mp H
    convert H' using 1
    unfold F
    congr 1
    ring
  refine ⟨?_,?_⟩
  · unfold branchSlope
    rw [div_sub' (sub_ne_zero.mpr hAB.ne'),abs_div,abs_of_pos (sub_pos.mpr hAB)]
    apply (div_le_iff₀ (sub_pos.mpr hAB)).mpr
    have H:|F B-F A| ≤ 3*eps*(B-A):=by
      rw [show F B-F A=(F b-F a)-(F b-F B)-(F A-F a) by ring]
      exact ((abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)).trans (by nlinarith only [hF,hFa,hFb,hBudget,mul_le_mul_of_nonneg_left hW he])
    have heq:f B-f A-(B-A)*s=F B-F A:=by unfold F;ring
    rw [heq]
    exact H.trans (by nlinarith only [mul_nonneg he (sub_nonneg.mpr hAB.le)])
  · intro y hy
    have hY:=h.2 y ⟨hA.trans hy.1,hy.2.trans hB⟩
    have hFa':F A-F a ≤ ((D:ℝ)+|s|)*r:=(abs_le.mp hFa).2
    unfold F at hFa'
    nlinarith only [hY,hFa',hBudget,mul_le_mul_of_nonneg_left hW he,mul_nonneg (add_nonneg D.coe_nonneg (abs_nonneg s)) hr,mul_nonneg he (sub_nonneg.mpr hAB.le)]

lemma finite_interval_sum_le_one (L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (∑p∈L,(p.2-p.1)) ≤ 1:=by
  have hV:volume (gapOpenUnion L)=ENNReal.ofReal (∑p∈L,(p.2-p.1)):=by
    unfold gapOpenUnion
    rw [measure_biUnion_finset hD (fun _ _=>measurableSet_Ioo),ENNReal.ofReal_sum_of_nonneg (fun p hp=>sub_nonneg.mpr (hB p hp).2.1.le)]
    exact Finset.sum_congr rfl fun p hp=>Real.volume_Ioo
  have hSub:gapOpenUnion L⊆Icc (0:ℝ) 1:=by
    intro x hx
    obtain ⟨p,hp,hx⟩:=Set.mem_iUnion₂.mp hx
    exact ⟨(hB p hp).1.trans hx.1.le,hx.2.le.trans (hB p hp).2.2⟩
  have H:=measure_mono (μ:=volume) hSub
  rw [hV,Real.volume_Icc,sub_zero] at H
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp H

end
end R339.CSWZ
