import R17.JointCompactConcentration
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}[Nonempty (Fin d)] {a A:ℝ}(P:JointConcentrationData (d:=d) a A)

lemma cube_subset_enlarged_ball (x:X d){R:ℝ}(hR:0<R):
    openCube x (3*R)⊆ball x (4*(d:ℝ)*R):=by
  intro y hy
  rw [mem_ball,dist_eq_norm]
  have H:‖y-x‖≤(d:ℝ)*(3*R):=by
    refine (euclidean_norm_le_coord_sum _).trans ?_
    simp only [PiLp.sub_apply]
    exact (Finset.sum_le_sum fun i _=>(hy i).le).trans_eq (by simp)
  have hd:0<(d:ℝ):=by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d))
  linarith [mul_pos hd hR]

lemma closedBall_half_subset_openCube (x:X d){R:ℝ}(hR:0<R):
    closedBall x (R/2)⊆openCube x R:=by
  intro y hy i
  have H:|y i-x i|≤‖y-x‖:=by simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) i
  rw [mem_closedBall,dist_eq_norm] at hy
  linarith

lemma local_cube_error_small {g:X d→ℝ}(hg:LocallyIntegrable g volume)(x:X d)
    (hL:strongApproxValue g x (g x)){κ:ℝ}(hκ:0<κ):
    ∀ᶠ R:ℝ in 𝓝[>] 0, (∫y in openCube x (3*R),|g y-g x|)≤κ*(volume (closedBall x (R/2))).toReal:=by
  let D:ℝ:=8*(d:ℝ)
  have hd:0<(d:ℝ):=by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d))
  have hD:0<D:=by unfold D;positivity
  have hT:Tendsto (fun R:ℝ=>4*(d:ℝ)*R) (𝓝[>] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (tendsto_const_nhds (x:=4*(d:ℝ))).mul (show Tendsto (fun R:ℝ=>R) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with R hR
      change 0<4*(d:ℝ)*R
      exact mul_pos (show 0<4*(d:ℝ) by positivity) (show 0<R from hR)
  have hLT:=ENNReal.tendsto_nhds_zero.mp (hL.comp hT) (ENNReal.ofReal (κ/D^d)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hLT,self_mem_nhdsWithin] with R hLR hR
  have hR0:0<R:=hR
  let r:=4*(d:ℝ)*R
  have hr:0<r:=by unfold r;positivity
  let v:=volume (ball x r)
  have hv:0<v:=measure_ball_pos volume _ hr
  have hvt:v≠⊤:=measure_ball_lt_top.ne
  have hV: v=ENNReal.ofReal (D^d)*volume (closedBall x (R/2)):=by
    unfold v r
    rw [Measure.addHaar_closedBall_eq_addHaar_ball,volume_ball_scale x hr,volume_ball_scale x (by positivity:0<R/2)]
    have hh:(4*(d:ℝ)*R)^d=D^d*(R/2)^d:=by rw [←mul_pow];congr 1;unfold D;ring
    rw [hh,ENNReal.ofReal_mul (by positivity),mul_assoc]
  change (∫⁻y in ball x r,ENNReal.ofReal |g y-g x|)/v≤ENNReal.ofReal (κ/D^d) at hLR
  have hB:(∫⁻y in ball x r,ENNReal.ofReal |g y-g x|)≤ENNReal.ofReal κ*volume (closedBall x (R/2)):=by
    have HH:=(ENNReal.div_le_iff_le_mul (Or.inl hv.ne') (Or.inl hvt)).mp hLR
    rw [hV,←mul_assoc,←ENNReal.ofReal_mul (by positivity)] at HH
    have he:κ/D^d*D^d=κ:=div_mul_cancel₀ _ (pow_ne_zero _ hD.ne')
    rwa [he] at HH
  have hI:IntegrableOn (fun y=>|g y-g x|) (openCube x (3*R)) volume:=
    (localIntegrable_cube (datum_sub_const_locallyIntegrable hg (g x)) x _).abs
  have hE:ENNReal.ofReal (∫y in openCube x (3*R),|g y-g x|)≤ENNReal.ofReal κ*volume (closedBall x (R/2)):=by
    rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
    exact (lintegral_mono' (Measure.restrict_mono (cube_subset_enlarged_ball x hR0) le_rfl) le_rfl).trans hB
  have hF:ENNReal.ofReal κ*volume (closedBall x (R/2))≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  exact (by simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hκ.le,ENNReal.toReal_ofReal (integral_nonneg fun _=>abs_nonneg _)]
    using ENNReal.toReal_mono hF hE)

lemma JointConcentrationData.input_strict_ae (ha:0<a):
    ∀ᵐx∂P.inputMass,P.g x<actualMaxReal P.α P.g x:=by
  have hα:0<P.α:=ha.trans_le P.haα
  let G:=P.inputPolar
  let S:=strongContinuityLocus P.g
  have hL:∀ᵐx∂G.mass,strongApproxValue P.g x (P.g x):=P.inputMass_ac.ae_le (actualStrongApprox_lebesgue_ae P.hg.locallyIntegrable)
  have hSG:∀ᵐx∂G.mass,x∈S:=hL.mono fun x hx=>⟨P.g x,hx⟩
  have hR:G.mass.restrict S=G.mass:=Measure.restrict_eq_self_of_ae_mem hSG
  have hStrict:=actual_strongContinuity_strict_contact P.α hα P.hg P.hN G
  rw [show strongContinuityLocus P.g=S from rfl,hR] at hStrict
  filter_upwards [hL,hStrict,P.inputMass_ac.ae_le (posMax_nonnegative_ae_finite hα.le P.hg P.hN)] with x hx hxs hfin
  have he:P.g x=actualPreciseRep P.g x:=(strongApproxValue_eq_preciseRep P.hg x hx).symm
  rw [←he] at hxs
  exact (ENNReal.ofReal_lt_iff_lt_toReal (P.hN x) hfin).mp hxs

/-- Positive fixed-radius sample persists on a whole small cube after
L1 data and aperture perturbations, outside only the infinite-max null set. -/
lemma JointConcentrationData.strict_gap_neighborhood (ha:0<a)(x:X d)
    (hL:strongApproxValue P.g x (P.g x))(hStrict:P.g x<actualMaxReal P.α P.g x):
    ∃ ε ρ:ℝ,0<ε∧0<ρ∧∀R:ℝ,0<R→R<ρ→
      ∀ᶠj:ℕ in atTop,∀ᵐy∂(volume:Measure (X d)),y∈openCube x R→
        P.g x+2*ε<actualMaxReal (P.αj j) (P.gj j) y:=by
  obtain ⟨r,hr,z,hz,hMax⟩:=strict_actual_maximizing_pair P.hg P.hm P.hN P.hF (ha.trans_le P.haα) x hL hStrict
  let ε:ℝ:=(actualMaxReal P.α P.g x-P.g x)/4
  have hε:0<ε:=by unfold ε;linarith
  let c:=x+(P.α*r) • z
  have Hcont:ContinuousAt (fun c':X d=>ballAvg P.g c' r) c:=by
    have hc:Continuous (fun c':X d=>(c',r)):=continuous_id.prodMk continuous_const
    exact ContinuousAt.comp_of_eq (f:=fun c':X d=>(c',r)) (x:=c)
      (actual_ballAvg_joint_derivative P.hg P.hF (c,r) hr).continuousAt hc.continuousAt rfl
  obtain ⟨δ,hδ,Hδ⟩:=Metric.continuousAt_iff.mp Hcont ε hε
  have hd:0<(d:ℝ):=by exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d))
  let ρ:=δ/(2*(d:ℝ))
  have hρ:0<ρ:=by unfold ρ;positivity
  refine ⟨ε,ρ,hε,hρ,?_⟩
  intro R hR hRρ
  let v:ℝ:=(volume (ball (0:X d) r)).toReal
  have hv:0<v:=ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have hαL:=Metric.tendsto_atTop.mp P.hαT (δ/(2*r)) (by positivity)
  obtain ⟨N,hN⟩:=hαL
  filter_upwards [P.hgT.eventually (Iio_mem_nhds (show 0<ε*v by positivity)),eventually_ge_atTop N] with j hj hjN
  filter_upwards [posMax_nonnegative_ae_finite (ha.le.trans (P.haj j)) (P.hgj j) (P.hNj j)] with y hf hy
  let c':=y+(P.αj j*r) • z
  have hyD:‖y-x‖≤(d:ℝ)*R:=by
    refine (euclidean_norm_le_coord_sum _).trans ?_
    simp only [PiLp.sub_apply]
    exact (Finset.sum_le_sum fun i _=>(hy i).le).trans_eq (by simp)
  have hαD:‖((P.αj j-P.α)*r) • z‖<δ/2:=by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos hr]
    have H:=hN j hjN
    rw [Real.dist_eq] at H
    calc
      _≤|P.αj j-P.α| * r*1:=mul_le_mul_of_nonneg_left hz (by positivity)
      _<δ/2:=by rw [mul_one,←lt_div_iff₀ hr];convert H using 1;ring
  have hCdist:dist c' c<δ:=by
    rw [dist_eq_norm]
    have he:c'-c=(y-x)+((P.αj j-P.α)*r) • z:=by
      unfold c' c
      rw [sub_mul,sub_smul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    have H:(d:ℝ)*R<δ/2:=by
      have hh:=(lt_div_iff₀ (by positivity:0<2*(d:ℝ))).mp hRρ
      nlinarith
    linarith
  have H1:=Hδ hCdist
  rw [Real.dist_eq] at H1
  have H2:=ballAvg_sub_abs_le (z:=c') (s:=r) (P.hgj j).integrableOn P.hg.integrableOn
  have he:(volume (ball c' r)).toReal=v:=by unfold v;rw [volume_ball_scale c' hr,volume_ball_scale (0:X d) hr]
  rw [he] at H2
  have hSmall:(∫w in ball c' r,|P.gj j w-P.g w|)<ε*v:=
    (setIntegral_le_integral ((P.hgj j).sub P.hg).abs (Eventually.of_forall fun _=>abs_nonneg _)).trans_lt hj
  have H3:|ballAvg (P.gj j) c' r-ballAvg P.g c' r|<ε:=H2.trans_lt ((div_lt_iff₀ hv).mpr hSmall)
  have H4:=actual_sample_le_max (P.hgj j) (P.hNj j) (ha.le.trans (P.haj j)) hr y z hz hf
  change ballAvg (P.gj j) c' r≤_ at H4
  change ballAvg P.g c r=actualMaxReal P.α P.g x at hMax
  have h1:=abs_lt.mp H1
  have h3:=abs_lt.mp H3
  unfold ε at *
  linarith
end
end R17
