import R17.SectionEnergy
import R17.ProductIBP

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

def bandReverseSet (G:X (n+1)→ℝ) (a w:X (n+1)) (R η:ℝ):Set (X (n+1)) :=
  {x∈closedBall a R | gradient G x≠0 ∧
    @inner ℝ _ _ (gradient G x) w ≤ -η*‖gradient G x‖}

lemma actual_gradient_measurable (G:X (n+1)→ℝ):
    Measurable (gradient G) :=
  (InnerProductSpace.toDual ℝ (X (n+1))).symm.continuous.measurable.comp
    (measurable_fderiv ℝ G)

lemma bandReverseSet_measurable (G:X (n+1)→ℝ) (a w:X (n+1)) (R η:ℝ):
    MeasurableSet (bandReverseSet G a w R η) := by
  have hG:=actual_gradient_measurable G
  have h1:MeasurableSet {x:X (n+1)|gradient G x≠0}:=
    (hG (measurableSet_singleton (0:X (n+1)))).compl
  have h2:MeasurableSet {x:X (n+1)|
      @inner ℝ _ _ (gradient G x) w ≤ -η*‖gradient G x‖} :=
    measurableSet_le ((continuous_id.inner continuous_const).measurable.comp hG)
      (measurable_const.mul hG.norm)
  exact measurableSet_closedBall.inter (h1.inter h2)

/-- Lift the actual one-dimensional reverse-gradient theorem to the
full Euclidean ball for one fixed unit direction. For the supplied
pointwise drop budget D, the constant is independent of the input,
direction, and finite band. All slicing and finite interval sums refer
to literal Lebesgue measures. -/
theorem actual_band_reverse_direction_energy
    {α rmin η R:ℝ} (hα:0<α) (hrmin:0<rmin) (hη:0<η) (hR:0≤R):
    ∃ C:ℝ,0≤C ∧ ∀ (g:X (n+1)→ℝ) {K:ℝ≥0} (_:LipschitzWith K g)
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty) (_:J⊆Set.Ici rmin)
      (a:X (n+1)) (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i:Fin (n+1))
      (D:ℝ) (_:0≤D)
      (_:∀ x∈closedBall a R,∀t:ℝ,0≤t→t≤1→x+t • e i∈closedBall a R→
        signedBand J α g x-signedBand J α g (x+t • e i)≤D),
      (∫ x in bandReverseSet (signedBand J α g) a (e i) R η,
        ‖gradient (signedBand J α g) x‖ ∂volume)≤C*D := by
  let δ:=min 1 (2*rmin*α*η)
  have hδ:0<δ:=lt_min one_pos (by positivity)
  have hδ1:δ≤1:=min_le_left _ _
  have hδ2:δ≤2*rmin*α*η:=min_le_right _ _
  obtain ⟨N,hN⟩:=exists_nat_gt ((2*R+2)/δ)
  have hN':2*R+2<(N:ℝ)*δ:=(div_lt_iff₀ hδ).mp hN
  let a0:= -R-1
  let C:ℝ:=(volume (closedBall (0:Fin n→ℝ) R)).toReal*((N:ℝ)/η)
  have hC:0≤C:=mul_nonneg ENNReal.toReal_nonneg (div_nonneg (Nat.cast_nonneg _) hη.le)
  refine ⟨C,hC,?_⟩
  intro g K hg J hJ hJn hJsub a e i D hD hdrop
  let G:=signedBand J α g
  let w:=e i
  let S:=bandReverseSet G a w R η
  let H:X (n+1)→ℝ:=S.indicator (fun x=>‖gradient G x‖)
  have hG:=signedBand_lipschitz hg hJ hJn hα.le
  have hw:‖w‖=1:=e.orthonormal.norm_eq_one i
  have hS:MeasurableSet S:=bandReverseSet_measurable G a w R η
  have hHm:Measurable H:=(actual_gradient_measurable G).norm.indicator hS
  have hHn:∀x,0≤H x:=fun x=>indicator_nonneg (fun _ _=>norm_nonneg _) x
  have hHs:Function.support H⊆closedBall a R:=by
    intro x hx
    have hs:x∈S:=by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    exact hs.1
  have hGnorm (x:X (n+1)): ‖gradient G x‖≤K:=by
    rw [gradient_norm_eq]
    exact norm_fderiv_le_of_lipschitz ℝ hG
  have hHnorm (x:X (n+1)):‖H x‖≤K:=by
    change ‖S.indicator (fun x=>‖gradient G x‖) x‖≤_
    by_cases hs:x∈S
    · rw [indicator_of_mem hs,Real.norm_of_nonneg (norm_nonneg _)]
      exact hGnorm x
    · rw [indicator_of_notMem hs,norm_zero]
      exact K.coe_nonneg
  have hHc:HasCompactSupport H:=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall a R) hHs
  have hHI:Integrable H volume:=integrable_of_compact_support_bounded hHm.aestronglyMeasurable
    hHc K.coe_nonneg hHnorm
  have hline : ∀z∈closedBall (0:Fin n→ℝ) R,
      (∫ t:ℝ,H (a+lineChart e i (0,z)+t • w) ∂volume)≤(N:ℝ)*(D/η) := by
    intro z hz
    let c:=a+lineChart e i (0,z)
    let Y:ℝ→X (n+1):=fun t=>c+t • w
    let F:ℝ→ℝ:=fun t=>H (Y t)
    let E0:=Y ⁻¹' S
    have hYm:Measurable Y:=by dsimp [Y];fun_prop
    have hE0:MeasurableSet E0:=hS.preimage hYm
    have hFms:Measurable F:=hHm.comp hYm
    have hFs:Function.support F⊆Set.Ioc a0 (a0+(N:ℝ)*δ):=by
      intro t ht
      have hphys:=hHs ht
      have hphys' : affineLineChart e i a (t,z)∈closedBall a R:=by
        suffices heq : affineLineChart e i a (t,z)=Y t by rwa [heq]
        unfold affineLineChart Y c w
        rw [lineChart_affine e i t z]
        abel
      have hh := (abs_le.mp (affineLineChart_ball_coords e i a hphys').1)
      exact ⟨by dsimp [a0];linarith [hh.1],by dsimp [a0];linarith [hh.2]⟩
    have hFInt:Integrable F volume:=by
      have hI : Integrable ((Set.Ioc a0 (a0+(N:ℝ)*δ)).indicator (fun _=>(K:ℝ))) volume:=by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const measure_Ioc_lt_top.ne
      apply hI.mono' hFms.aestronglyMeasurable
      apply Eventually.of_forall
      intro t
      by_cases hx:t∈Set.Ioc a0 (a0+(N:ℝ)*δ)
      · rw [indicator_of_mem hx]
        exact hHnorm (Y t)
      · rw [indicator_of_notMem hx]
        have hm:F t=0:=not_not.mp (fun hn=>hx (hFs hn))
        simp [hm]
    have hbound (k:ℕ) (hk:k<N):
        (∫ t in Set.Ioc (a0+(k:ℝ)*δ) (a0+((k+1:ℕ):ℝ)*δ),F t ∂volume)≤D/η := by
      let l:=a0+(k:ℝ)*δ
      let r:=a0+((k+1:ℕ):ℝ)*δ
      let E:=Set.Ioc l r ∩ E0
      have hE:MeasurableSet E:=measurableSet_Ioc.inter hE0
      have hEsub:E⊆Set.Ioc l r:=inter_subset_left
      have hlr:r-l=δ:=by dsimp [r,l];push_cast;ring
      have hlr' : l≤r:=by linarith
      have hEgrad:∀t∈E,DifferentiableAt ℝ G (Y t):=by
        intro t ht
        exact not_not.mp (fun hn=>ht.2.2.1 (gradient_eq_zero_of_not_differentiableAt hn))
      have hEneg:∀t∈E,gradient G (Y t)≠0 ∧
        @inner ℝ _ _ (gradient G (Y t)) w≤ -η*‖gradient G (Y t)‖:=fun t ht=>ht.2.2
      have hEpre:∀t∈E,t∈E0:=fun t ht=>ht.2
      have hDline:∀t∈E,∀s∈E,t≤s→G (Y t)-G (Y s)≤D:=by
        intro t ht s hs hts
        have hst:0≤s-t:=sub_nonneg.mpr hts
        have hst1:s-t≤1:=by linarith [ht.1.1,hs.1.2]
        have hy:Y t+(s-t) • w=Y s:=by unfold Y;rw [sub_smul];abel
        have hy' : Y t+(s-t) • e i=Y s:=hy
        have hd := hdrop (Y t) ht.2.1 (s-t) hst hst1 (by rw [hy'];exact hs.2.1)
        change G (Y t)-G (Y t+(s-t) • w)≤D at hd
        rw [hy] at hd
        exact hd
      have HB := actual_band_reverse_line hg hJ hJn hα hrmin hJsub hη hlr'
        (by rw [hlr];exact hδ2) hD c w hw hE hEsub hEgrad hEneg hDline
      have HBD : (∫ t in E,‖gradient G (Y t)‖ ∂volume)≤D/η :=
        (le_div_iff₀ hη).mpr (by rw [mul_comm];exact HB)
      have heq : F=E0.indicator (fun t=>‖gradient G (Y t)‖) := by
        funext t
        change S.indicator _ (Y t)=_
        by_cases hx:Y t∈S
        · rw [indicator_of_mem hx,indicator_of_mem (show t∈E0 from hx)]
        · rw [indicator_of_notMem hx,indicator_of_notMem (show t∉E0 from hx)]
      change (∫ t in Set.Ioc l r,F t ∂volume)≤D/η
      rw [heq,setIntegral_indicator hE0]
      exact HBD
    change (∫t,F t ∂volume)≤_
    exact finite_interval_energy hFInt a0 δ hδ.le N hFs hbound
  have HMain:=oriented_section_energy e i a hHI hHm hHn hR
    (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hD hη.le)) hHs hline
  unfold H at HMain
  rw [integral_indicator hS] at HMain
  change (∫ x in S,‖gradient G x‖ ∂volume)≤C*D
  refine HMain.trans_eq ?_
  unfold C
  ring

end
end R17
