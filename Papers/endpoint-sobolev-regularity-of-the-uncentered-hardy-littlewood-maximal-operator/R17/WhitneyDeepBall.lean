import R17.ActualWhitneyLocalCharge
import R136.ActualLargeRadiusLipschitz
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}[Nonempty (Fin d)]

def whitneyError (g:X d→ℝ)(c:X d)(R m:ℝ):X d→ℝ:=
  (openCube c (3*R)).indicator (fun x=>|g x-m|)
def whitneyExceptional (g:X d→ℝ)(c:X d)(R m ε L A:ℝ):Set (X d):=
  {x|ENNReal.ofReal (ε/((L+A+2)^d))<R136.posMax 0 (fun y=>ENNReal.ofReal (whitneyError g c R m y)) x}

lemma whitneyError_nonneg (g:X d→ℝ)(c:X d)(R m:ℝ)(x:X d):0≤whitneyError g c R m x:=by
  unfold whitneyError
  exact indicator_nonneg (fun _ _=>abs_nonneg _) _
lemma whitneyError_integrable {g:X d→ℝ}(hg:LocallyIntegrable g volume)(c:X d)(R m:ℝ):
    Integrable (whitneyError g c R m) volume:=
  (integrable_indicator_iff (openCube_measurable _ _)).mpr
    (localIntegrable_cube (datum_sub_const_locallyIntegrable hg m) c (3*R)).abs
lemma whitneyExceptional_open (g:X d→ℝ)(c:X d)(R m ε L A:ℝ):
    IsOpen (whitneyExceptional g c R m ε L A):=
  (posMax_lowerSemicontinuous (α:=0) (by norm_num) _).isOpen_preimage _

/-- The precise exceptional open set is small by the actual centered
weak (1,1) estimate, with the source L-dependent threshold. -/
lemma whitneyExceptional_volume_bound {g:X d→ℝ}(hg:LocallyIntegrable g volume)(c:X d)(R m:ℝ)
    {ε L A:ℝ}(hε:0<ε)(hL:0<L)(hA:0≤A):
    volume (whitneyExceptional g c R m ε L A)≤
    ENNReal.ofReal (((3:ℝ)^d*(L+A+2)^d)/ε)*
      ENNReal.ofReal (∫y in openCube c (3*R),|g y-m|):=by
  let b:=whitneyError g c R m
  have hb:=whitneyError_integrable hg c R m
  have hB:∀x,0≤b x:=whitneyError_nonneg g c R m
  let T:=ε/(L+A+2)^d
  have hT:0<T:=by unfold T;positivity
  have hLAP:0<L+A+2:=by positivity
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have H:=R136.aperture_weak_11 hd (α:=0) (by norm_num) (fun x=>ENNReal.ofReal (b x))
    (by rw [←ofReal_integral_eq_lintegral_ofReal hb (Eventually.of_forall hB)];exact ENNReal.ofReal_ne_top)
    (c:=ENNReal.ofReal T) (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top
  rw [←ofReal_integral_eq_lintegral_ofReal hb (Eventually.of_forall hB),show (1+(0:ℝ))^d=1 by simp,ENNReal.ofReal_one,one_mul] at H
  change volume (whitneyExceptional g c R m ε L A)≤_ at H
  have hI:(∫x,b x)=∫x in openCube c (3*R),|g x-m|:=integral_indicator (openCube_measurable _ _)
  rw [hI] at H
  refine H.trans_eq ?_
  rw [←show ENNReal.ofReal ((3:ℝ)^d)=(3:ℝ≥0∞)^d by rw [ENNReal.ofReal_pow (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat],
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_div_of_pos hT,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold T
  field_simp [hLAP.ne',hε.ne']
  <;> ring <;> simp

/-- If a sufficiently small actual admissible average is above m+ε,
the ball of radius L times its radius lies entirely in the centered
exceptional open set. This is the actual support/volume argument in
the manuscript, not an assumed depth property. -/
theorem actual_whitney_deep_ball {g:X d→ℝ}(hg:LocallyIntegrable g volume)(c x z:X d)
    {R t s m ε L A α:ℝ}(hR:0<R)(hs:0<s)(hst:s≤t)(htr:(1+A)*t≤R)
    (hε:0<ε)(hL:0<L)(hα:0≤α)(hαA:α≤A)
    (hx:x∈openCube c R)(hz:‖z‖≤1)
    (hAvg:m+ε<ballAvg g (x+(α*s) • z) s):
    ball x (L*s)⊆whitneyExceptional g c R m ε L A:=by
  let y:=x+(α*s) • z
  let b:=whitneyError g c R m
  let D:ℝ:=L+A+2
  have hA0:0≤A:=hα.trans hαA
  have ht:0<t:=hs.trans_le hst
  have hD:0<D:=by unfold D;positivity
  have hb:=whitneyError_integrable hg c R m
  have hbn:∀x,0≤b x:=whitneyError_nonneg g c R m
  let p:ℝ×X d:=(s,-(α • z))
  have hp:p∈bandParam (Ioc 0 t) α:=by
    refine ⟨⟨hs,hst⟩,?_⟩
    rw [mem_closedBall,dist_zero_right]
    change ‖-(α • z)‖≤α
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hα]
    exact (mul_le_mul_of_nonneg_left hz hα).trans_eq (mul_one _)
  have hy:x-p.1 • p.2=y:=by
    unfold p y
    simp only [smul_neg,sub_neg_eq_add,smul_smul]
    rw [mul_comm s α]
  have hSub:ball y s⊆openCube c (3*R):=by
    have H:=smallBand_cube_sample_subset hα ((mul_le_mul_of_nonneg_right (by linarith:1+α≤1+A) ht.le).trans htr) hx hp
    rw [hy] at H
    exact H.trans (closedCube_subset_openCube c (by linarith))
  have hV:0<(volume (ball y s)).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ hs).ne' measure_ball_lt_top.ne
  have hInt:ε*(volume (ball y s)).toReal<∫v in ball y s,b v:=by
    have H':ε<ballAvg (fun v=>g v-m) y s:=by
      rw [ballAvg_sub_const hg y hs m]
      linarith
    unfold ballAvg at H'
    have H:ε*(volume (ball y s)).toReal<∫v in ball y s,g v-m:=(lt_div_iff₀ hV).mp H'
    refine H.trans_le ?_
    apply setIntegral_mono_on (localIntegrable_ball (datum_sub_const_locallyIntegrable hg m) y s) hb.integrableOn measurableSet_ball
    intro v hv
    unfold whitneyError
    rw [indicator_of_mem (hSub hv)]
    exact le_abs_self _
  intro x' hx'
  have hB:ball y s⊆ball x' (D*s):=by
    intro v hv
    have h1:dist v y<s:=hv
    have h2:dist y x≤α*s:=by
      rw [dist_eq_norm,show y-x=(α*s) • z by unfold y;abel,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (mul_one _)
    have h3:dist x' x<L*s:=hx'
    have H1:=dist_triangle v y x
    have H2:=dist_triangle v x x'
    rw [dist_comm x x'] at H2
    change dist v x'<D*s
    unfold D
    nlinarith
  have hI:ε*(volume (ball y s)).toReal<∫v in ball x' (D*s),b v:=
    hInt.trans_le (setIntegral_mono_set hb.integrableOn (Eventually.of_forall hbn) (Eventually.of_forall hB))
  have hω:0<(volume (ball (0:X d) 1)).toReal:=unitVolume_real_pos d
  have hVeq: (ε/D^d)*(volume (ball x' (D*s))).toReal=ε*(volume (ball y s)).toReal:=by
    rw [volume_ball_scale x' (mul_pos hD hs),volume_ball_scale y hs,unitVolume,
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (by positivity) _),
      ENNReal.toReal_ofReal (pow_nonneg hs.le _),mul_pow]
    field_simp [hD.ne']
    <;> ring <;> simp
  have hV':0<(volume (ball x' (D*s))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (mul_pos hD hs)).ne' measure_ball_lt_top.ne
  have Havg:ε/D^d<ballAvg b x' (D*s):=by
    unfold ballAvg
    apply (lt_div_iff₀ hV').mpr
    rwa [hVeq]
  have Hpos:ENNReal.ofReal (ε/D^d)<R136.posBallAvg (fun y=>ENNReal.ofReal (b y)) x' (D*s):=by
    rw [←actual_ballAvg_ofReal hb hbn x' (mul_pos hD hs)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans (div_pos hε (pow_pos hD _)) Havg)).mpr Havg
  exact Hpos.trans_le (R136.posAvg_le_max (mul_pos hD hs) (by simp:dist x' x'≤0*(D*s)))

end
end R17
