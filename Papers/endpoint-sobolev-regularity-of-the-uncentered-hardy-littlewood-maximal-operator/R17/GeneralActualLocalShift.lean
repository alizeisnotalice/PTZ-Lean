import R17.GeneralArbitraryBand
import R17.GenericApertureLocalReceiver
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]{B ρ δ:ℝ}
variable {I0:Type*}[Nonempty I0](F:I0→GeneralPair d B ρ δ)

lemma general_sample_cube {c x y:X d}{r s t:ℝ}
    (hr:0<r)(hs:0<s)(hst:s≤t)(htr:2*t≤r)(hx:x∈openCube c r)
    {b:X d}(hb:‖b‖≤1)(hy:‖y-(x-s • b)‖≤s):
    y∈closedCube c (2*r):=by
  have h1:‖y-x‖≤2*s:=by
    have H:=norm_sub_le_norm_sub_add_norm_sub y (x-s • b) x
    have H':‖x-s • b-x‖≤s:=by
      rw [show x-s • b-x=-(s • b) by abel,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left hb hs.le).trans_eq (mul_one _)
    linarith
  intro i
  have hi:|y i-x i|≤‖y-x‖:=by
    simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (y-x) i
  have H:=abs_add_le (y i-x i) (x i-c i)
  rw [show y i-x i+(x i-c i)=y i-c i by ring] at H
  linarith [hx i]

lemma generalParameter_const_shift {J:Set ℝ}{g w:X d→ℝ}(hg:Integrable g volume)(hw:Integrable w volume)
    {c x:X d}{r t m:ℝ}(hr:0<r)(ht:0<t)(htr:2*t≤r)(hx:x∈openCube c r)
    (hJ:J⊆Ioc 0 t)(hLocal:∀y∈closedCube c (2*r),g y-w y=m)
    (p:GeneralParameter F J):
    generalParameterValue F g x p-generalParameterValue F w x p=m:=by
  let k:=(F p.i).κ
  let z:=x-p.r • p.b
  have hs:0<p.r:=(hJ p.hr).1
  have hst:p.r≤t:=(hJ p.hr).2
  have hb:‖p.b‖≤1:=by simpa using (F p.i).L.bounded_body p.hb
  unfold generalParameterValue pairValue
  rw [kernelAvg_density k g z hs,kernelAvg_density k w z hs,
    ←integral_sub (kernelAvg_product_integrable k hg z hs) (kernelAvg_product_integrable k hw z hs)]
  have he:∀y,g y*scaledDensity k p.r (y-z)-w y*scaledDensity k p.r (y-z)=m*scaledDensity k p.r (y-z):=by
    intro y
    by_cases h:scaledDensity k p.r (y-z)=0
    · simp [h]
    · have hy:‖y-(x-p.r • p.b)‖≤p.r:=by
        simpa [z] using scaledDensity_support k hs h
      rw [←sub_mul,hLocal y (general_sample_cube hr hs hst htr hx hb hy)]
  simp_rw [he]
  rw [integral_const_mul]
  have hMass:∫y,scaledDensity k p.r (y-z)=1:=by
    simpa [kernelAvg,densityLaw_probability k] using (kernelAvg_density k (fun _=>1) z hs).symm
  rw [hMass,mul_one]

/-- True local signed-shift for arbitrary, even uncountably indexed,
actual source kernels and convex bodies. Only pointwise agreement
up to a constant on the doubled cube is required. -/
theorem generalBand_local_signed_shift (hρ:0≤ρ):
    LocalSignedBandShift (fun I g=>generalBand F g I):=by
  intro J _ hJn t ht hJ g hg w hw c r hr htr m hLocal
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  have hFin(q:X d→ℝ)(hq:Integrable q volume):
      ∀ᵐ x ∂volume,R136.posMax 1 (fun y=>ENNReal.ofReal |q y|) x≠⊤:=
    apertureMax_ae_finite (by
      have H:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
      omega) (by norm_num) _ (by
        rw [←ofReal_integral_eq_lintegral_ofReal hq.abs (Eventually.of_forall fun _=>abs_nonneg _)]
        exact ENNReal.ofReal_ne_top)
  filter_upwards [ae_restrict_mem (μ:=volume) (openCube_measurable c r),ae_restrict_of_ae (hFin g hg),ae_restrict_of_ae (hFin w hw)] with x hx hMg hMw
  have hB(q:X d→ℝ)(hq:Integrable q volume)(hMq:R136.posMax 1 (fun y=>ENNReal.ofReal |q y|) x≠⊤):
      BddAbove (range (generalParameterValue F q x (J:=J))):=by
    refine ⟨generalKernelBallRatio d B*maxReal 1 (fun y=>|q y|) x,?_⟩
    rintro _ ⟨p,rfl⟩
    exact (le_abs_self _).trans (generalParameterValue_abs_le_max F hq (fun r hr=>(hJ hr).1) x p hMq)
  have hV(p:GeneralParameter F J):generalParameterValue F g x p=generalParameterValue F w x p+m:=by
    linarith [generalParameter_const_shift F hg hw hr ht htr hx hJ hLocal p]
  have he:generalBand F g J x=generalBand F w J x+m:=by
    unfold generalBand
    apply le_antisymm
    · apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      rw [hV p]
      exact add_le_add_right (le_csSup (hB w hw hMw) (mem_range_self p)) m
    · apply (le_sub_iff_add_le).mp
      apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      apply (le_sub_iff_add_le).mpr
      rw [←hV p]
      exact le_csSup (hB g hg hMg) (mem_range_self p)
  change generalBand F g J x-generalBand F w J x=m
  linarith

end
end R17
