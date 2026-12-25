import R17.ActualWhitneyStrictGap
import Mathlib.MeasureTheory.Covering.Besicovitch
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Deterministic concentration exclusion, with no auxiliary weak-* limit.
Uniform eventual compact bounds by a finite Lebesgue-a.c. measure and
arbitrarily fine small eventual ball bounds at almost every point for
that measure imply vanishing on each compact. The proof uses actual
Besicovitch disjoint closed balls, Lebesgue-null boundaries, compact
inner regularity and a finite open subcover. -/
theorem deterministic_local_concentration (μ:Measure (X d))[IsFiniteMeasure μ]
    (hμ:μ≪volume)(ν:ℕ→Measure (X d)){C:ℝ}(hC:0≤C)
    (hCompact:∀K:Set (X d),IsCompact K→∀η:ℝ,0<η→
      ∀ᶠn:ℕ in atTop,ν n K≤ENNReal.ofReal C*μ K+ENNReal.ofReal η)
    (hFine:∀ᵐ x ∂μ,∀ε:ℝ,0<ε→∀δ:ℝ,0<δ→∃r:ℝ,0<r∧r<δ∧
      ∀ᶠn:ℕ in atTop,ν n (closedBall x r)≤ENNReal.ofReal ε*volume (closedBall x r)):
    ∀K:Set (X d),IsCompact K→Tendsto (fun n=>ν n K) atTop (𝓝 0):=by
  intro K hK
  obtain ⟨R,hR⟩:∃R:ℝ,K⊆closedBall 0 R:=(Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  let W:=closedBall (0:X d) (R+1)
  have hW:volume W≠⊤:=measure_closedBall_lt_top.ne
  have hEvent:∀ε:ℝ,0<ε→∀ᶠn:ℕ in atTop,ν n K≤ENNReal.ofReal ε:=by
    intro ε hε
    let η:=ε/(4*(C+1))
    let ζ:=ε/(4*((volume W).toReal+1))
    have hC1:0<C+1:=by linarith
    have hη:0<η:=by unfold η;positivity
    have hζ:0<ζ:=by unfold ζ;positivity
    let S:Set (X d):=K∩{x|∀δ:ℝ,0<δ→∃r:ℝ,0<r∧r<δ∧
      ∀ᶠn:ℕ in atTop,ν n (closedBall x r)≤ENNReal.ofReal ζ*volume (closedBall x r)}
    have hS:μ (K\S)=0:=by
      have H:∀ᵐ x ∂μ,x∉K\S:=by
        filter_upwards [hFine] with x hx
        intro h
        exact h.2 ⟨h.1,hx ζ hζ⟩
      rwa [ae_iff,show {x|¬x∉K\S}=K\S by ext x;simp] at H
    let f:=fun x:X d=>{r:ℝ|∀ᶠn:ℕ in atTop,ν n (closedBall x r)≤ENNReal.ofReal ζ*volume (closedBall x r)}
    have hf:∀x∈S,∀δ>0,(f x∩Ioo 0 δ).Nonempty:=by
      intro x hx δ hδ
      obtain ⟨r,hr,hr',hrr⟩:=hx.2 δ hδ
      exact ⟨r,hrr,hr,hr'⟩
    obtain ⟨T,r,hTc,hTS,hr,hCov,hDisj⟩:=
      Besicovitch.exists_disjoint_closedBall_covering_ae μ f S hf (fun _=>1) (by intro;norm_num)
    let O:=⋃x∈T,ball x (r x)
    have hO:IsOpen O:=isOpen_biUnion (fun _ _=>isOpen_ball)
    have hBound(x:X d)(hx:x∈T):closedBall x (r x)⊆W:=by
      intro y hy
      have hX:‖x‖≤R:=by simpa using hR ((hTS hx).1)
      have hY:dist y x≤r x:=hy
      have hRy:r x<1:=(hr x hx).2.2
      change dist y 0≤R+1
      have H:=dist_triangle y x 0
      simp only [dist_zero_right] at H ⊢
      linarith
    have hBoundary(x:X d):μ (closedBall x (r x)\ball x (r x))=0:=by
      apply hμ
      have H:=Measure.addHaar_closedBall_eq_addHaar_ball (volume:Measure (X d)) x (r x)
      rw [measure_diff ball_subset_closedBall measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,H,tsub_self]
    have hDiff:μ ((⋃x∈T,closedBall x (r x))\O)=0:=by
      apply measure_mono_null (show (⋃x∈T,closedBall x (r x))\O⊆⋃x∈T,(closedBall x (r x)\ball x (r x)) from by
        intro y hy
        obtain ⟨x,hx⟩:=mem_iUnion.mp hy.1
        obtain ⟨hxT,hxy⟩:=mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxT,hxy,fun H=>hy.2 (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxT,H⟩⟩)⟩⟩)
      exact (measure_biUnion_null_iff hTc).mpr (fun x _=>hBoundary x)
    have hKO:μ (K\O)=0:=by
      apply measure_mono_null (show K\O⊆(K\S)∪(S\⋃x∈T,closedBall x (r x))∪((⋃x∈T,closedBall x (r x))\O) from by
        intro x hx
        by_cases hxs:x∈S
        · by_cases hxT:x∈⋃x∈T,closedBall x (r x)
          · exact Or.inr ⟨hxT,hx.2⟩
          · exact Or.inl (Or.inr ⟨hxs,hxT⟩)
        · exact Or.inl (Or.inl ⟨hx.1,hxs⟩))
      exact measure_union_null (measure_union_null hS hCov) hDiff
    obtain ⟨K',hK's,hK',hK'diff⟩:=(hK.measurableSet.inter hO.measurableSet).exists_isCompact_diff_lt
      (μ:=μ) (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hη)
    have hK'O:K'⊆⋃x:T,ball (x:X d) (r x):=by
      intro x hx
      obtain ⟨z,hz⟩:=mem_iUnion.mp (hK's hx).2
      obtain ⟨hzT,hzx⟩:=mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨⟨z,hzT⟩,hzx⟩
    obtain ⟨P,hP⟩:=hK'.elim_finite_subcover (fun x:T=>ball (x:X d) (r x)) (fun _=>isOpen_ball) hK'O
    let V:Set (X d):=⋃x∈P,ball (x:X d) (r x)
    let M:=K\V
    have hV:IsOpen V:=isOpen_biUnion (fun _ _=>isOpen_ball)
    have hM:IsCompact M:=hK.diff hV
    have hMμ:μ M≤ENNReal.ofReal η:=by
      have hSub:M⊆(K\O)∪((K∩O)\K'):=by
        intro x hx
        by_cases hox:x∈O
        · exact Or.inr ⟨⟨hx.1,hox⟩,fun h=>hx.2 (hP h)⟩
        · exact Or.inl ⟨hx.1,hox⟩
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans (by rw [hKO,zero_add];exact hK'diff.le))
    have hPmass(n:ℕ):ν n K≤ν n M+∑x∈P,ν n (closedBall (x:X d) (r x)):=by
      have hSub:K⊆M∪⋃x∈P,closedBall (x:X d) (r x):=by
        intro y hy
        by_cases hyV:y∈V
        · obtain ⟨x,hx⟩:=mem_iUnion.mp hyV
          obtain ⟨hxP,hyx⟩:=mem_iUnion.mp hx
          exact Or.inr (mem_iUnion.mpr ⟨x,mem_iUnion.mpr ⟨hxP,ball_subset_closedBall hyx⟩⟩)
        · exact Or.inl ⟨hy,hyV⟩
      exact (measure_mono hSub).trans ((measure_union_le _ _).trans
        (add_le_add_left (measure_biUnion_finset_le _ _) _))
    have hVol:∑x∈P,volume (closedBall (x:X d) (r x))≤volume W:=by
      rw [←measure_biUnion_finset (show (↑P:Set T).PairwiseDisjoint (fun x=>closedBall (x:X d) (r x)) from by
        intro x hx y hy hne
        exact hDisj x.2 y.2 (fun he=>hne (Subtype.ext he))) (fun _ _=>measurableSet_closedBall)]
      apply measure_mono
      intro y hy
      obtain ⟨x,hx⟩:=mem_iUnion.mp hy
      obtain ⟨_,hyx⟩:=mem_iUnion.mp hx
      exact hBound x x.2 hyx
    have hEvt:∀ᶠ n:ℕ in atTop,∀x∈P,ν n (closedBall (x:X d) (r x))≤ENNReal.ofReal ζ*volume (closedBall (x:X d) (r x)):=
      ((Filter.eventually_all_finset P).mpr fun x _=>(hr x x.2).1)
    filter_upwards [hCompact M hM (ε/4) (by positivity),hEvt] with n hn hnP
    calc
      _≤ν n M+∑x∈P,ν n (closedBall (x:X d) (r x)):=hPmass n
      _≤(ENNReal.ofReal C*μ M+ENNReal.ofReal (ε/4))+
        ∑x∈P,ENNReal.ofReal ζ*volume (closedBall (x:X d) (r x)):=add_le_add hn (Finset.sum_le_sum hnP)
      _≤(ENNReal.ofReal C*ENNReal.ofReal η+ENNReal.ofReal (ε/4))+ENNReal.ofReal ζ*volume W:=by
        rw [←Finset.mul_sum]
        exact add_le_add (add_le_add_right (mul_le_mul_left' hMμ _) _) (mul_le_mul_left' hVol _)
      _≤ENNReal.ofReal ε:=by
        rw [←ENNReal.ofReal_toReal hW,←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul hζ.le,
          ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1:C*η≤ε/4:=by
          unfold η
          rw [mul_div]
          apply (div_le_iff₀ (by positivity:0<4*(C+1))).mpr
          linarith [hε]
        have h2:ζ*(volume W).toReal≤ε/4:=by
          unfold ζ
          rw [div_mul_eq_mul_div]
          apply (div_le_iff₀ (by positivity:0<4*((volume W).toReal+1))).mpr
          linarith [hε]
        linarith
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases hTop:ε=⊤
  · filter_upwards [hEvent 1 zero_lt_one] with n hn
    rw [hTop]
    exact le_top
  · have hε':0<ε.toReal:=ENNReal.toReal_pos hε.ne' hTop
    filter_upwards [hEvent (ε.toReal/2) (by positivity)] with n hn
    exact hn.trans ((ENNReal.ofReal_le_ofReal (show ε.toReal/2≤ε.toReal by linarith)).trans_eq (ENNReal.ofReal_toReal hTop))

end
end R17
