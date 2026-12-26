import R339.ActualHighMass
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def highMassLimsup {D:ℕ}(σ:Measure (Param D))(t:ℝ):Set (Param D):=
    ⋂J:ℕ,⋃j:ℕ,highMass σ t (J+j)
lemma highMassLimsup_measurable {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:ℝ):
    MeasurableSet (highMassLimsup σ t):=
    MeasurableSet.iInter fun J=>MeasurableSet.iUnion fun j=>highMass_measurable σ t (J+j)
lemma dyScale_pos (j:ℕ):0<dyScale j:=by unfold dyScale;positivity
lemma dyScale_le (j k:ℕ)(h:j≤k):dyScale k≤dyScale j:=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma dyScale_mul (j k:ℕ):dyScale (j+k)=dyScale j*dyScale k:=by unfold dyScale;rw [pow_add]
lemma dyScale_rpow (j:ℕ)(s:ℝ):(ENNReal.ofReal (dyScale j))^s=((ENNReal.ofReal ((2:ℝ)⁻¹))^s)^j:=by
  rw [dyScale,ENNReal.ofReal_pow (by positivity),←ENNReal.rpow_natCast_mul, mul_comm,
    ENNReal.rpow_mul,ENNReal.rpow_natCast]
lemma diam_ball_two {D:ℕ}(x:Param D)(r:ℝ)(hr:0≤r):EMetric.diam (ball x (2*r))≤ENNReal.ofReal (4*r):=by
  apply EMetric.diam_le
  intro y hy z hz
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hy':dist y x<2*r:=hy
  have hz':dist x z<2*r:=by rw [dist_comm];exact hz
  linarith [dist_triangle y x z]

lemma actual_highMass_dim {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal):
    dimH (highMassLimsup σ t)≤(t:ℝ≥0∞):=by
  apply le_of_not_gt
  intro h
  obtain ⟨s,hts,hs⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hsR:(t:ℝ)<(s:ℝ):=by exact_mod_cast hts
  have hsPos:0<(s:ℝ):=lt_of_le_of_lt t.coe_nonneg hsR
  let q:=ENNReal.ofReal ((2:ℝ)⁻¹)
  let ρ:=q^((s:ℝ)-(t:ℝ))
  have hq0:q≠0:=by unfold q;norm_num
  have hqT:q≠⊤:=ENNReal.ofReal_ne_top
  have hρ:ρ<1:=by
    unfold ρ
    calc
      q^((s:ℝ)-(t:ℝ)) < (1:ℝ≥0∞)^((s:ℝ)-(t:ℝ)):=ENNReal.rpow_lt_rpow (by unfold q;norm_num) (sub_pos.mpr hsR)
      _=1:=ENNReal.one_rpow _
  have hρT:ρ≠⊤:=hρ.ne_top
  choose T hCover hCard using highMass_cover σ (t:ℝ)
  let I:ℕ→Type:=fun J=>Σj:ℕ,↥(T (J+j))
  let C:∀J:ℕ,I J→Set (Param D):=fun J p=>ball p.2.val (2*dyScale (J+p.1))
  let rad:ℕ→ℝ≥0∞:=fun J=>ENNReal.ofReal (4*dyScale J)
  have hRad:Tendsto rad atTop (nhds 0):=by
    unfold rad dyScale
    have H:Tendsto (fun j:ℕ=>4*(((2:ℝ)⁻¹)^j)) atTop (nhds (0:ℝ)):=by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)).const_mul (4:ℝ)
    have HH:=ENNReal.tendsto_ofReal H
    rw [ENNReal.ofReal_zero] at HH
    exact HH
  have hDiam:∀ᶠ J in atTop,∀p:I J,EMetric.diam (C J p)≤rad J:=Eventually.of_forall fun J p=>
    (diam_ball_two p.2.val _ (dyScale_pos _).le).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dyScale_le J (J+p.1) (Nat.le_add_right _ _)) (by norm_num)))
  have hCov:∀ᶠ J in atTop,highMassLimsup σ t⊆⋃p:I J,C J p:=Eventually.of_forall fun J x hx=>by
    obtain ⟨j,hj⟩:=mem_iUnion.mp (mem_iInter.mp hx J)
    obtain ⟨c,hc⟩:=mem_iUnion.mp (hCover (J+j) hj)
    obtain ⟨hcT,hxc⟩:=mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨j,⟨c,hcT⟩⟩,hxc⟩
  have hHaus:=Measure.hausdorffMeasure_le_liminf_tsum (s:ℝ) (highMassLimsup σ t) rad hRad C hDiam hCov
  let constant:ℝ≥0∞:=σ univ * (4:ℝ≥0∞)^(s:ℝ)
  have hconst:constant≠⊤:=ENNReal.mul_ne_top (measure_ne_top σ _) (ENNReal.rpow_ne_top_of_nonneg hsPos.le (by norm_num))
  have hBound:∀J:ℕ,(∑'p:I J,(EMetric.diam (C J p))^(s:ℝ))≤constant*(1-ρ)⁻¹*ρ^J:=by
    intro J
    change (∑'p:(Σj:ℕ,↥(T (J+j))),(EMetric.diam (C J p))^(s:ℝ))≤_
    rw [ENNReal.tsum_sigma (fun j c=>(EMetric.diam (C J ⟨j,c⟩))^(s:ℝ))]
    have hStep:∀j:ℕ,(∑'c:↥(T (J+j)),(EMetric.diam (C J ⟨j,c⟩))^(s:ℝ))≤constant*ρ^(J+j):=by
      intro j
      let k:=J+j
      let e:=ENNReal.ofReal (dyScale k)
      have he0:e≠0:=(ENNReal.ofReal_pos.mpr (dyScale_pos k)).ne'
      have heT:e≠⊤:=ENNReal.ofReal_ne_top
      have hBudget:(T k).card*(e^(t:ℝ))≤σ univ:=by
        rw [ENNReal.ofReal_rpow_of_nonneg (dyScale_pos k).le t.coe_nonneg]
        exact hCard k
      calc
        _≤∑'c:↥(T k),(ENNReal.ofReal (4*dyScale k))^(s:ℝ):=
          ENNReal.tsum_le_tsum fun c=>ENNReal.rpow_le_rpow (diam_ball_two c.val _ (dyScale_pos _).le) hsPos.le
        _=((T k).card:ℝ≥0∞)*((4:ℝ≥0∞)^(s:ℝ)*e^(s:ℝ)):=by
          rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,ENNReal.ofReal_mul (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ hsPos.le]
          norm_num
          rfl
        _=((T k).card*(e^(t:ℝ)))*((4:ℝ≥0∞)^(s:ℝ)*e^((s:ℝ)-(t:ℝ))):=by
          have heP:e^(s:ℝ)=e^(t:ℝ)*e^((s:ℝ)-(t:ℝ)):=by
            rw [←ENNReal.rpow_add _ _ he0 heT]
            congr 1;ring
          rw [heP]
          ring
        _≤constant*ρ^k:=by
          unfold constant
          rw [←dyScale_rpow k ((s:ℝ)-(t:ℝ))]
          calc
            _ ≤ σ univ * ((4:ℝ≥0∞)^(s:ℝ)*e^((s:ℝ)-(t:ℝ))):=mul_le_mul_right' hBudget _
            _ = _ := by rw [mul_assoc]
    refine (ENNReal.tsum_le_tsum hStep).trans_eq ?_
    simp_rw [pow_add,←mul_assoc]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    ring
  have hTend:Tendsto (fun J:ℕ=>constant*(1-ρ)⁻¹*ρ^J) atTop (nhds 0):=by
    have hInv:(1-ρ)⁻¹≠⊤:=ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne'
    have hCT:constant*(1-ρ)⁻¹≠⊤:=ENNReal.mul_ne_top hconst hInv
    have H:=ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul H (Or.inr hCT)
  have hLim:=liminf_le_liminf (f:=atTop) (Eventually.of_forall hBound)
  rw [hTend.liminf_eq] at hLim
  have hh:μH[(s:ℝ)] (highMassLimsup σ t)=0:=le_antisymm (hHaus.trans hLim) (zero_le _)
  rw [hausdorffMeasure_of_lt_dimH hs] at hh
  exact ENNReal.top_ne_zero hh

end
end R339.Actual
