import R339.EndpointMissingChild
import R339.EndpointScaleBudget
namespace R339.Actual
open R339.CSWZ MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

def endpointRetained {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(Θ:Set (Param D))(A:ℕ):Finset (Fin A→Word D):=
  Finset.univ.filter fun w=>∃ω:Paths D,endpointPoint b n ω∈Θ∧pathRestrict A ω=w

lemma endpointRetained_mem {D b:ℕ}{n:ℕ→ℕ}{Θ:Set (Param D)}{A:ℕ}{w:Fin A→Word D}:
    w∈endpointRetained b n Θ A↔∃ω:Paths D,endpointPoint b n ω∈Θ∧pathRestrict A ω=w:=by simp [endpointRetained]

lemma endpointRetained_mark {D b:ℕ}{n:ℕ→ℕ}{Θ:Set (Param D)}{A:ℕ}{ω:Paths D}{a:Fin A}
    (h:∃w:Word D,∀ξ∈prefixCylinder a.val ω,ξ a.val=w→endpointPoint b n ξ∉Θ):
    treeMark (endpointRetained b n Θ A) (pathRestrict A ω) a:=by
  obtain ⟨v,hv⟩:=h
  refine ⟨v,?_⟩
  intro w hw hEq hwv
  obtain ⟨ξ,hξ,he⟩:=endpointRetained_mem.mp hw
  apply hv ξ _ _ hξ
  · intro j hj
    let i:Fin A:=⟨j,hj.trans a.isLt⟩
    have H:=hEq i hj
    rw [←he] at H
    exact H
  · rwa [←he] at hwv

/-- No ambiguity from endpoint base-cell boundaries is used: the
retained cylinder count is proved directly on the independent product
path space, where prefix cylinders have their exact masses. -/
lemma endpointRetained_measure_le {D b:ℕ}(hb:4 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n)(Θ:Set (Param D))
    (hΘ:MeasurableSet Θ)(A:ℕ):
    endpointLaw b n Θ ≤ ((endpointRetained b n Θ A).card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A:=by
  let T:=endpointRetained b n Θ A
  have hSub:(endpointPoint b n)⁻¹'Θ⊆⋃w∈T,prefixCylinder A (pathExtend w):=by
    intro ω hω
    let w:=pathRestrict A ω
    have hw:w∈T:=endpointRetained_mem.mpr ⟨ω,hω,rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨w,hw,?_⟩
    intro j hj
    simp [pathExtend,w,pathRestrict,hj]
  calc
    endpointLaw b n Θ=pathMeasure D ((endpointPoint b n)⁻¹'Θ):=
      Measure.map_apply (endpointPoint_continuous hb n hn).measurable hΘ
    _ ≤ pathMeasure D (⋃w∈T,prefixCylinder A (pathExtend w)):=measure_mono hSub
    _ ≤ ∑w∈T,pathMeasure D (prefixCylinder A (pathExtend w)):=measure_biUnion_finset_le _ _
    _=_:=by simp only [prefixCylinder_mass,Finset.sum_const,nsmul_eq_mul];rfl

/-- Actual singular-scale count at each ordinary dyadic j for any
active schedule satisfying the original finite block hypothesis. -/
lemma endpoint_scale_marks {D B M j:ℕ}(hD:0 < D)(hB:0 < B)(hb:8 ≤ 2^B)
    (n:ℕ→ℕ)(hn:StrictMono n)(hn0:0 < n 0)
    (hGap:∀a:ℕ,a+M ≤ j/B→∃i:ℕ,a < n i∧n i ≤ a+M)
    (Θ:Set (Param D))(ω:Paths D):
    let A:=prefixCount n hn (j/B)
    (endpointSingularScales Θ (endpointPoint (2^B) n ω) j (endpointBeta D B M)).card ≤ endpointH D B M+endpointK B M*treeMarks (endpointRetained (2^B) n Θ A) (pathRestrict A ω):=by
  dsimp only
  let N:=j/B
  let A:=prefixCount n hn N
  let T:=endpointRetained (2^B) n Θ A
  let w:=pathRestrict A ω
  let S:=endpointSingularScales Θ (endpointPoint (2^B) n ω) j (endpointBeta D B M)
  let early:=S.filter fun i=>endpointDepth D B i ≤ N-M
  let late:=S.filter fun i=>N-M < endpointDepth D B i
  have hSplit:S.card=early.card+late.card:=by
    unfold early late
    simpa only [not_le] using (Finset.filter_card_add_filter_neg_card_eq_card (s:=S)
      (fun i=>endpointDepth D B i ≤ N-M)).symm
  have hLate:late.card ≤ endpointH D B M:=by
    apply (Finset.card_le_card (show late⊆(Finset.range (j+1)).filter (fun i=>N-M < endpointDepth D B i) from ?_)).trans
      (endpoint_depth_late_count D B M j hB)
    intro i hi
    have H:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H.1).1,H.2⟩
  have hNext:∀i∈early,n (prefixCount n hn (endpointDepth D B i)) ≤ endpointDepth D B i+M:=by
    intro i hi
    have hh:endpointDepth D B i ≤ N-M:=(Finset.mem_filter.mp hi).2
    have hPos:0 < endpointDepth D B i:=Nat.succ_pos _
    have hM:M ≤ N:=by
      apply le_of_not_gt
      intro H
      rw [Nat.sub_eq_zero_of_le H.le] at hh
      exact hPos.not_le hh
    exact endpoint_nextActive_le n hn (Nat.add_le_of_le_sub hM hh) hGap
  have hEnd:∀i∈early,n (prefixCount n hn (endpointDepth D B i)) ≤ N:=by
    intro i hi
    have hh:endpointDepth D B i ≤ N-M:=(Finset.mem_filter.mp hi).2
    have hPos:0 < endpointDepth D B i:=Nat.succ_pos _
    have hM:M ≤ N:=by
      apply le_of_not_gt
      intro H
      rw [Nat.sub_eq_zero_of_le H.le] at hh
      exact hPos.not_le hh
    exact (hNext i hi).trans (Nat.add_le_of_le_sub hM hh)
  have hIn:∀i∈early,prefixCount n hn (endpointDepth D B i) < A:=by
    intro i hi
    apply lt_of_not_ge
    intro h
    exact (prefixCount_spec n hn N).not_le ((hn.monotone h).trans (hEnd i hi))
  have hEarly:early.card ≤ endpointK B M*treeMarks T w:=by
    by_cases hA:0 < A
    · let f:ℕ→Fin A:=fun i=>if hi:prefixCount n hn (endpointDepth D B i) < A then ⟨_,hi⟩ else ⟨0,hA⟩
      have hf:∀i∈early,(f i).val=prefixCount n hn (endpointDepth D B i):=fun i hi=>by simp [f,hIn i hi]
      apply charge_budget T w early f
      · intro i hi
        apply endpointRetained_mark
        have hDepth:endpointDepth D B i < n (f i).val:=by rw [hf i hi];exact prefixCount_spec n hn _
        have hBall:=endpoint_offset_inside hD hB i
        have hBeta:endpointBeta D B M*dyScale i ≤ ((2^B:ℕ):ℝ)*(baseInv (2^B))^(n (f i).val)/8:=by
          apply endpoint_beta_child hD hB (hn0.trans_le (hn.monotone (Nat.zero_le _)))
          rw [hf i hi]
          exact hNext i hi
        have hSing:endpointSingular Θ (endpointPoint (2^B) n ω) (dyScale i) (endpointBeta D B M):=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        exact endpoint_missing_child hb n hn Θ ω hDepth hBall hBeta hSing
      · intro a
        apply endpoint_depth_fiber_count D B M (n a.val) hB (hn0.trans_le (hn.monotone (Nat.zero_le _)))
        intro i hi
        have hi':i∈early:=(Finset.mem_filter.mp hi).1
        have he:f i=a:=(Finset.mem_filter.mp hi).2
        have hEq:a.val=prefixCount n hn (endpointDepth D B i):=by rw [←he,hf i hi']
        rw [hEq]
        exact ⟨prefixCount_spec n hn _,hNext i hi'⟩
    · have he:early=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun i hi=>hA (Nat.zero_lt_of_lt (hIn i hi))
      simp [he]
  change S.card ≤ endpointH D B M+endpointK B M*treeMarks T w
  omega

lemma endpoint_mass_rate {D B M ℓ s:ℕ}(hD:0 < D)(hM:0 < M)
    (h:ℓ ≤ endpointH D B M+endpointK B M*s):
    (1-((2:ℝ)^D)⁻¹)^s ≤ endpointConst D B M*(2:ℝ)^(-endpointBeta D B M*(ℓ:ℝ)):=by
  let p:=1-((2:ℝ)^D)⁻¹
  let β:=endpointBeta D B M
  let K:ℝ:=endpointK B M
  let H:ℝ:=endpointH D B M
  have hL:1 < (2:ℝ)^D:=one_lt_pow₀ (by norm_num) hD.ne'
  have hp:0 < p:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hβ:0 < β:=endpoint_beta_pos hD hM
  have hK:0 < K:=by unfold K endpointK;exact_mod_cast Nat.mul_pos hM (Nat.succ_pos B)
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hRate0:β ≤ endpointC D/K:=(min_le_right _ _).trans (min_le_left _ _)
  have hRate1:β*K ≤ endpointC D:=(le_div_iff₀ hK).mp hRate0
  have hRate:β*(Real.log 2*K) ≤ -Real.log p:=by
    have HH:=mul_le_mul_of_nonneg_right hRate1 hlog.le
    unfold endpointC at HH
    rw [div_mul_cancel₀ _ hlog.ne'] at HH
    change β*(Real.log 2*K) ≤ _
    nlinarith only [HH]
  have hh:(ℓ:ℝ) ≤ H+K*(s:ℝ):=by unfold H K;exact_mod_cast h
  have h1:β*Real.log 2*((ℓ:ℝ)-H) ≤ β*Real.log 2*K*(s:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hβ.le hlog.le)]
  have h2:β*Real.log 2*K*(s:ℝ) ≤ -Real.log p*(s:ℝ):=by
    rw [mul_assoc β (Real.log 2) K]
    exact mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg _)
  have hExp:(s:ℝ)*Real.log p ≤ (β*H-β*(ℓ:ℝ))*Real.log 2:=by nlinarith only [h1,h2]
  change p^s ≤ (2:ℝ)^(β*H)*(2:ℝ)^(-β*(ℓ:ℝ))
  rw [←Real.rpow_add (by norm_num:0 < (2:ℝ)),Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ)),
     ←Real.exp_log (pow_pos hp s),Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith only [hExp]

/-- Literal §3 Lemma 3.1, public Hexagon 2612.07287v2: independent
endpoint digits 0,b−1 on arbitrary infinitely many active levels, all
ordinary dyadic j, the printed finite block condition, and exactly
the printed β_M,C_M. In fact the Borel set need not be restricted to
support, since the endpoint law charges only its actual path image. -/
theorem literal_finite_branching {D B M j:ℕ}(hD:0 < D)(hM:0 < M)
    (hb:(32:ℝ)*Real.sqrt (D:ℝ) ≤ ((2^B:ℕ):ℝ))
    (n:ℕ→ℕ)(hn:StrictMono n)(hn0:0 < n 0)
    (hGap:∀a:ℕ,a+M ≤ j/B→∃i:ℕ,a < n i∧n i ≤ a+M)
    (ℓ:ℕ)(Θ:Set (Param D))(hΘ:MeasurableSet Θ)
    (hSing:∀x∈Θ,ℓ ≤ (endpointSingularScales Θ x j (endpointBeta D B M)).card):
    endpointLaw (2^B) n Θ ≤ ENNReal.ofReal (endpointConst D B M*(2:ℝ)^(-endpointBeta D B M*(ℓ:ℝ))):=by
  have hD1:1 ≤ (D:ℝ):=by exact_mod_cast (show 1 ≤ D by omega)
  have hs:1 ≤ Real.sqrt (D:ℝ):=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD1
  have hb8:8 ≤ 2^B:=by
    have H:8 ≤ ((2^B:ℕ):ℝ):=by linarith only [hb,hs]
    exact_mod_cast H
  have hB:0 < B:=by
    by_contra! H
    have HE:B=0:=by omega
    rw [HE,pow_zero] at hb8
    omega
  let N:=j/B
  let A:=prefixCount n hn N
  let T:=endpointRetained (2^B) n Θ A
  have hMass:=endpointRetained_measure_le (by omega:4 ≤ 2^B) n hn Θ hΘ A
  refine hMass.trans ?_
  change (T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A ≤ _
  by_cases hT:T.Nonempty
  · obtain ⟨w,hw,hmin⟩:=Finset.exists_min_image T (treeMarks T) hT
    let s:=treeMarks T w
    obtain ⟨ω,hω,he⟩:=endpointRetained_mem.mp hw
    have hMarks:=endpoint_scale_marks hD hB hb8 n hn hn0 hGap Θ ω
    change (endpointSingularScales Θ (endpointPoint (2^B) n ω) j (endpointBeta D B M)).card ≤ endpointH D B M+endpointK B M*treeMarks T (pathRestrict A ω) at hMarks
    rw [he] at hMarks
    have hℓ:=(hSing _ hω).trans hMarks
    have hL:2 ≤ Fintype.card (Word D):=by simp [Word,Fintype.card_fun];exact (show 2=2^1 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hC:=actual_branching_card hL T hmin
    have hFac:(Fintype.card (Word D):ℝ)=(2:ℝ)^D:=by simp [Word,Fintype.card_fun]
    rw [hFac] at hC
    have hp:0 < ((2:ℝ)^D):=by positivity
    have hR:(T.card:ℝ)*(((2:ℝ)^D)⁻¹)^A ≤ (1-((2:ℝ)^D)⁻¹)^s:=by
      have hh:=mul_le_mul_of_nonneg_right hC (pow_nonneg (inv_nonneg.mpr hp.le) A)
      refine hh.trans_eq ?_
      change ((2:ℝ)^D)^A*(1-((2:ℝ)^D)⁻¹)^s*(((2:ℝ)^D)⁻¹)^A=(1-((2:ℝ)^D)⁻¹)^s
      simp only [inv_pow]
      field_simp [hp.ne'] <;> ring
    have hRate:=endpoint_mass_rate hD hM hℓ
    have hFin:(T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A≠⊤:=ENNReal.mul_ne_top (by simp)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero D (by norm_num))))
    apply (ENNReal.toReal_le_toReal hFin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_pow]
    norm_num only [ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by unfold endpointConst;positivity)]
    exact hR.trans hRate
  · have hEmpty:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hT
    simp [hEmpty]

end
end R339.Actual
