import R17.GeneralUniformDrop
import R17.GeneralBodyOrder
import R17.GeneralConeDetection
import R17.GenericDirectionEnergy

namespace R17
open MeasureTheory Metric Set Real Finset Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 4300000
variable {n:ℕ}
/-- The full normalized-scale Euclidean single-scale reverse lemma,
uniform in all apertures in the fixed compact positive interval [amin,A].
This is the actual source uniformity required in the endpoint theorem. -/
theorem general_singleScale_reverse (hd:2≤n+1) {B ρ δ R D:ℝ}
    (hB:0≤B) (hρ:0<ρ) (hδ:0<δ) (hR:0≤R) (hD:0≤D) :
    ∃ C:ℝ,0≤C ∧ ∀ {ι I:Type} [Fintype ι] [Fintype I] [Nonempty I] [DecidableEq I]
      (F:I→GeneralPair (n+1) B ρ δ) (g:X (n+1)→ℝ) (_:ContDiff ℝ 1 g) (_:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1))
      (σ:ConeIndex (n+1)→X (n+1)→ℝ) (β:ConeIndex (n+1)→ι→X (n+1)→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (_:∀j x,0≤σ j x) (_:∀j,Integrable (σ j) volume)
      (_:∀j,∀x∈closedBall a (R+6),
        fderiv ℝ g x (coneVec e i0 j)=σ j x+∑ i,β j i x),
      (∫ x in reverseConeSet (generalFiniteBand F g J) a (e i0) R (generalEta (n+1)),
        ‖gradient (generalFiniteBand F g J) x‖ ∂volume) ≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let d:=n+1
  let η:=generalEta d
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have hη:0<η:=by dsimp [η,generalEta,d];positivity
  let ε:=min 1 (1/(32*(d:ℝ)*(2+ρ)))
  have he:0<ε:=lt_min one_pos (by positivity)
  have he1:ε≤1:=min_le_left _ _
  have hbud:ε*(2+ρ)≤1/(32*(d:ℝ)):=by
    have H:=mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (1/(32*(d:ℝ)*(2+ρ))))
      (add_nonneg (by norm_num : (0:ℝ)≤2) hρ.le)
    refine H.trans_eq ?_
    have h1:0<32*(d:ℝ)*(2+ρ):=by positivity
    field_simp [show (d:ℝ)≠0 by linarith,show 2+ρ≠0 by linarith] <;> ring
  obtain ⟨Cd,hCd,hDrop⟩:=general_band_drop (d:=d) (δ:=δ) hd hB hρ he he1 hbud hD
  obtain ⟨Cl,hCl,hLine⟩:=generic_reverse_direction_energy (n:=n) hη hR hδ
  let C:ℝ:=(Fintype.card (ConeIndex d):ℝ)*(Cl*Cd)
  have hC:0≤C:=mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCl hCd)
  refine ⟨C,hC,?_⟩
  intro ι I _ _ _ _ F g hg hgS K hLip J hJ hJn hJsub e i0 a σ β E hσn hσI hdecomp
  let G:=generalFiniteBand F g J
  let W:=testConeDirection e i0
  let M:ℝ:=∑ j,∑ i,errorCost (E j i)
  have hM:0≤M:=by
    exact sum_nonneg fun j _=>sum_nonneg fun i _=>mul_nonneg
      (Real.sqrt_nonneg _) (integral_nonneg fun _=>abs_nonneg _)
  have hWdrop (j:ConeIndex d):∀x∈closedBall a R,∀t:ℝ,0≤t→t≤1→
      x+t • W j∈closedBall a R→G x-G (x+t • W j)≤Cd*M := by
    intro x hx t ht ht1 _
    have hsub:closedBall x (6)⊆closedBall a (R+6):=by
      intro y hy
      have h1:dist y x≤6:=hy
      have h2:dist x a≤R:=hx
      exact (dist_triangle y x a).trans (by linarith)
    exact hDrop F g hg hgS J hJ hJn hJsub e i0 x (W j)
      (testConeDirection_properties e i0 hd j).1
      (testConeDirection_properties e i0 hd j).2 t ht ht1 σ β E hσn hσI
      (fun k y hy=>hdecomp k y (hsub hy))
  have hL (j:ConeIndex d):
      (∫ x in bandReverseSet G a (W j) R η,‖gradient G x‖ ∂volume)≤Cl*(Cd*M) := by
    obtain ⟨b,hb⟩:=orthonormalBasis_first i0 (W j) (testConeDirection_properties e i0 hd j).1
    have hG:=generalFiniteBand_lipschitz F hρ.le hLip hJ hJn
    have H := hLine G hG a b i0 (Cd*M) (mul_nonneg hCd hM)
      (by rw [hb];exact hWdrop j)
    have hback:∀x,gradient G x≠0→@inner ℝ _ _ (gradient G x) (b i0)≤ -η*‖gradient G x‖→
        ∀t:ℝ,0≤t→t≤δ→G x≤G (x-t • b i0):=by
      intro x hp hdir t ht ht'
      have hdiff:DifferentiableAt ℝ G x:=not_not.mp (fun hn=>hp (gradient_eq_zero_of_not_differentiableAt hn))
      exact generalFiniteBand_back_order F hρ.le hg.continuous hJ hJn one_pos
        (fun r hr=>(hJsub hr).1) hδ.le hdiff.hasGradientAt hp
        (b.orthonormal.norm_eq_one i0) hdir ht (by simpa using ht')
    have H':=H hback
    rwa [hb] at H'
  let S:=reverseConeSet G a (e i0) R η
  let T:ConeIndex d→Set (X (n+1)):=fun j=>bandReverseSet G a (W j) R η
  let f:X (n+1)→ℝ:=fun x=>‖gradient G x‖
  have hSm:MeasurableSet S:=reverseConeSet_measurable G a (e i0) R η
  have hTm:∀j,MeasurableSet (T j):=fun j=>bandReverseSet_measurable G a (W j) R η
  have hfm:Measurable f:=(actual_gradient_measurable G).norm
  have hfn:∀x,0≤f x:=fun _=>norm_nonneg _
  have hfb:∀x,f x≤K:=fun x=>by
    dsimp [f]
    rw [gradient_norm_eq];exact norm_fderiv_le_of_lipschitz ℝ (generalFiniteBand_lipschitz F hρ.le hLip hJ hJn)
  have hSI:Integrable (S.indicator f) volume:=by
    have hSsub:Function.support (S.indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈S:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator hSm).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hSsub) K.coe_nonneg
    intro x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hTI (j:ConeIndex d):Integrable ((T j).indicator f) volume:=by
    have hTsub:Function.support ((T j).indicator f)⊆closedBall a R:=by
      intro x hx
      have h:x∈T j:=not_not.mp (fun hx'=>hx (indicator_of_notMem hx' _))
      exact h.1
    apply integrable_of_compact_support_bounded (hfm.indicator (hTm j)).aestronglyMeasurable
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hTsub) K.coe_nonneg
    intro x
    by_cases hx:x∈T j
    · rw [indicator_of_mem hx,Real.norm_of_nonneg (hfn x)];exact hfb x
    · rw [indicator_of_notMem hx,norm_zero];exact K.coe_nonneg
  have hmon (x:X (n+1)):S.indicator f x≤∑ j,(T j).indicator f x:=by
    have hnon:∀j:ConeIndex d,0≤(T j).indicator f x:=fun j=>
      indicator_nonneg (fun y _=>hfn y) x
    by_cases hx:x∈S
    · rw [indicator_of_mem hx]
      by_cases hp:gradient G x=0
      · rw [show f x=0 by simp [f,hp]]
        exact sum_nonneg (fun j _=>hnon j)
      · obtain ⟨w,hW,_,_,hθ⟩:=general_cone_detect e i0 hd hp hx.2
        have hex:∃j:ConeIndex d,W j=w:=by
          rcases hW with hbase|⟨i,hi,b,hb⟩
          · exact ⟨none,hbase.symm⟩
          · exact ⟨some (i,b),by simp [W,testConeDirection,hi,hb]⟩
        obtain ⟨j,hj⟩:=hex
        have hxT:x∈T j:=⟨hx.1,hp,by rw [hj,real_inner_comm];exact hθ⟩
        have H:=single_le_sum (fun k _=>hnon k) (mem_univ j)
        rwa [indicator_of_mem hxT] at H
    · rw [indicator_of_notMem hx]
      exact sum_nonneg (fun j _=>hnon j)
  have hSumTI : Integrable (fun x=>∑ j,(T j).indicator f x) volume:=
    integrable_finset_sum _ (fun j _=>hTI j)
  have H:=integral_mono hSI hSumTI hmon
  rw [integral_indicator hSm,integral_finset_sum _ (fun j _=>hTI j)] at H
  simp_rw [integral_indicator (hTm _)] at H
  have H' := H.trans (sum_le_sum (fun j _=>hL j))
  simp only [sum_const,card_univ,nsmul_eq_mul] at H'
  have hEq : (Fintype.card (ConeIndex d):ℝ)*(Cl*(Cd*M))=C*M:=by unfold C;ring
  exact H'.trans_eq hEq

end
end R17
