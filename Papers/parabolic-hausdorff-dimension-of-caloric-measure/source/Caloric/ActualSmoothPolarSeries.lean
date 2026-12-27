import Caloric.ActualHausdorffNullBalls
import Caloric.ActualSmoothPolarTerm

/-! Explicit positive heat supersolution series on any H^d-null set.
It is finite almost everywhere globally and can be made arbitrarily
small at any positive-distance pole. Every summand is a genuine
classical C² supersolution, not an assumed polar/hypertemperature.
The comparison and monotone-sum closure are handled independently.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Function
set_option maxHeartbeats 1800000

theorem actual_smooth_polar_ball_families {n:ℕ}(hn:0<n){E:Set (SpaceTime n)}
    (hEn:E.Nonempty)(hE:μH[(n:ℝ)] E=0){ε:ℝ}(hε:0<ε):
    ∃(x:ℕ→ℕ→SpaceTime n)(r:ℕ→ℕ→ℝ),
      (∀m j,x m j∈E)∧(∀m j,0<r m j)∧(∀m,E⊆⋃j,ball (x m j) (r m j))∧
      (∑'m,∑'j,ENNReal.ofReal ((r m j)^n))≤ENNReal.ofReal ε:=by
  let b(m:ℕ):ℝ:=ε*(1/2:ℝ)^(m+1)
  have hb(m:ℕ):0<b m:=by unfold b;positivity
  choose x r hx hr hCover hBudget using
    fun m=>actual_hausdorff_null_ball_cover hn hEn hE (hb m)
  refine ⟨x,r,hx,hr,hCover,(ENNReal.tsum_le_tsum hBudget).trans_eq ?_⟩
  have he(m:ℕ):ENNReal.ofReal (b m)=ENNReal.ofReal ε*(2⁻¹:ℝ≥0∞)^(m+1):=by
    unfold b
    rw [ENNReal.ofReal_mul hε.le,ENNReal.ofReal_pow (by norm_num:0≤(1/2:ℝ))]
    rw [show (1/2:ℝ)=2⁻¹ by norm_num,ENNReal.ofReal_inv_of_pos (by norm_num),show ENNReal.ofReal (2:ℝ)=2 by norm_num]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one]
  have h:1-(2⁻¹:ℝ≥0∞)=2⁻¹:=by norm_num
  rw [h,inv_inv,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num),mul_one]

theorem actual_smooth_polar_series_ae_finite {n:ℕ}
    (w:ℕ→SpaceTime n)(r:ℕ→ℝ)(hr:∀j,0<r j)
    (hSum:(∑'j,ENNReal.ofReal ((r j)^n))<⊤):
    ∀ᵐ z∂(volume:Measure (OrdinaryST n)),
      (∑'j,ENNReal.ofReal (actualPolarSmoothTerm (w j) (r j) z))≠⊤:=by
  let F(z:OrdinaryST n):ℝ≥0∞:=∑'j,ENNReal.ofReal (actualPolarSmoothTerm (w j) (r j) z)
  have hF:Measurable F:=Measurable.tsum fun j=>ENNReal.measurable_ofReal.comp
    (actualPolarSmoothTerm_contDiff (w j) (hr j)).continuous.measurable
  let S(k:ℕ):Set (OrdinaryST n):=univ×ˢIcc (-(k:ℝ)) (k:ℝ)
  have hS(k:ℕ):MeasurableSet (S k):=MeasurableSet.univ.prod measurableSet_Icc
  have hInt(k:ℕ):(∫⁻ z in S k,F z)<⊤:=by
    let f(j:ℕ)(z:OrdinaryST n):ℝ≥0∞:=ENNReal.ofReal (actualPolarSmoothTerm (w j) (r j) z)
    have hM(j:ℕ):AEMeasurable (f j) ((volume:Measure (OrdinaryST n)).restrict (S k)):=(ENNReal.measurable_ofReal.comp
      (actualPolarSmoothTerm_contDiff (w j) (hr j)).continuous.measurable).aemeasurable
    change (∫⁻ z in S k,∑'j,f j z)<⊤
    rw [lintegral_tsum hM]
    unfold f
    have hB:(∑'j,ENNReal.ofReal ((r j)^n/actualPolarKernelC n))<⊤:=by
      simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (pow_nonneg (hr _).le _)]
      rw [ENNReal.tsum_mul_right]
      exact ENNReal.mul_lt_top hSum ENNReal.ofReal_lt_top
    calc
      _≤∑'j,ENNReal.ofReal ((r j)^n/actualPolarKernelC n)*volume (Icc (-(k:ℝ)) (k:ℝ)):=
        ENNReal.tsum_le_tsum fun j=>actualPolarSmoothTerm_window (w j) (hr j) _ _
      _<⊤:=by
        rw [ENNReal.tsum_mul_right,Real.volume_Icc]
        exact ENNReal.mul_lt_top hB ENNReal.ofReal_lt_top
  have hAE(k:ℕ):∀ᵐ z∂(volume:Measure (OrdinaryST n)),z∈S k→F z≠⊤:=
    (ae_restrict_iff' (hS k)).1 ((ae_lt_top hF (hInt k).ne).mono fun _ hz=>hz.ne)
  have hAll:∀ᵐ z∂(volume:Measure (OrdinaryST n)),∀k:ℕ,z∈S k→F z≠⊤:=
    ae_all_iff.2 hAE
  filter_upwards [hAll] with z hz
  obtain ⟨k,hk⟩:=exists_nat_ge |z.2|
  apply hz k
  exact ⟨mem_univ _,abs_le.mp hk⟩

theorem actual_heat_polar_smooth_series {n:ℕ}(hn:0<n){E:Set (SpaceTime n)}
    (hE:μH[(n:ℝ)] E=0){ε:ℝ}(hε:0<ε):
    ∃v:ℕ→OrdinaryST n→ℝ,
      (∀j,ContDiff ℝ 2 (v j)∧(∀z,0≤v j z∧physDefect (v j) z≤0))∧
      (∀ᵐz∂(volume:Measure (OrdinaryST n)),(∑'j,ENNReal.ofReal (v j z))≠⊤)∧
      (∀z∈E,(∑'j,ENNReal.ofReal (v j (paraValue z)))=⊤)∧
      (∀z:SpaceTime n,∀δ>0,(∀w∈E,δ≤dist z w)→
        (∑'j,ENNReal.ofReal (v j (paraValue z)))≤
          ENNReal.ofReal (ε/actualPolarKernelC n*actualPolarAwayC n δ)):=by
  by_cases hEn:E.Nonempty
  · obtain ⟨x,r,hx,hr,hCover,hSum⟩:=actual_smooth_polar_ball_families hn hEn hE hε
    let index:ℕ≃ℕ×ℕ:=Nat.pairEquiv.symm
    let w(j:ℕ):SpaceTime n:=x (index j).1 (index j).2
    let R(j:ℕ):ℝ:=r (index j).1 (index j).2
    let v(j:ℕ):OrdinaryST n→ℝ:=actualPolarSmoothTerm (w j) (R j)
    have hR(j:ℕ):0<R j:=hr _ _
    have hS:(∑'j,ENNReal.ofReal ((R j)^n))≤ENNReal.ofReal ε:=by
      let f(p:ℕ×ℕ):ℝ≥0∞:=ENNReal.ofReal ((r p.1 p.2)^n)
      change (∑' j,f (index j))≤_
      rw [index.tsum_eq f,ENNReal.tsum_prod']
      exact hSum
    refine ⟨v,fun j=>⟨actualPolarSmoothTerm_contDiff (w j) (hR j),
      fun z=>⟨actualPolarSmoothTerm_nonneg (w j) (hR j) z,
        actualPolarSmoothTerm_super (w j) (hR j) z⟩⟩,
      actual_smooth_polar_series_ae_finite w R hR (hS.trans_lt ENNReal.ofReal_lt_top),?_,?_⟩
    · intro z hz
      let f(p:ℕ×ℕ):ℝ≥0∞:=ENNReal.ofReal (actualPolarSmoothTerm (x p.1 p.2) (r p.1 p.2) (paraValue z))
      change (∑'j,f (index j))=⊤
      rw [index.tsum_eq f,ENNReal.tsum_prod']
      apply top_le_iff.mp
      rw [←ENNReal.tsum_const_eq_top_of_ne_zero (α:=ℕ) (show (1:ℝ≥0∞)≠0 by norm_num)]
      apply ENNReal.tsum_le_tsum
      intro m
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover m hz)
      have hLower:(1:ℝ≥0∞)≤f (m,j):=by
        change (1:ℝ≥0∞)≤ENNReal.ofReal (actualPolarSmoothTerm (x m j) (r m j) (paraValue z))
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (actualPolarSmoothTerm_ball_lower (x m j) z (hr m j) hj)
      exact hLower.trans (le_tsum (fun b=>f (m,b)) j)
    · intro z δ hδ hDist
      have hCpos:0<actualPolarAwayC n δ:=actualPolarAwayC_pos n hδ
      have hTerm(j:ℕ):ENNReal.ofReal (v j (paraValue z))≤
          ENNReal.ofReal ((R j)^n)*
            ENNReal.ofReal ((actualPolarKernelC n)⁻¹*actualPolarAwayC n δ):=by
        have he:=actualPolarSmoothTerm_away (w j) z (hR j) hδ (hDist _ (hx _ _))
        refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
        rw [←ENNReal.ofReal_mul (pow_nonneg (hR j).le _)]
        congr 1
        ring
      refine (ENNReal.tsum_le_tsum hTerm).trans ?_
      rw [ENNReal.tsum_mul_right]
      refine (mul_le_mul_left hS _).trans_eq ?_
      rw [←ENNReal.ofReal_mul hε.le]
      congr 1
      ring
  · have hEmpty:E=∅:=not_nonempty_iff_eq_empty.mp hEn
    refine ⟨fun _ _=>0,?_,?_,?_,?_⟩
    · intro j;refine ⟨contDiff_const,?_⟩
      intro z
      unfold physDefect physLap ordinarySecond ordinaryPartial
      simp
    · simp
    · simp [hEmpty]
    · simp

end Caloric.Actual
