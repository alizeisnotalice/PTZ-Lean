import R324.ActualPlanarRawAllLp
import R324.ActualPlanarRawMaxL2
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def planarAllC (kind:Fin 3)(p q:ℝ):ℝ:=(planarAllRadiiMomentC kind p q+1).toReal^(1/p)
lemma planarAllC_pos (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):0<planarAllC kind p q:=by
  unfold planarAllC
  exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (ne_of_gt ((by norm_num:0<(1:ℝ≥0∞)).trans_le le_add_self))
    (ENNReal.add_ne_top.mpr ⟨planarAllRadiiMomentC_finite kind hp hq,ENNReal.one_ne_top⟩)) _
lemma planarAllC_power (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):
    ENNReal.ofReal ((planarAllC kind p q)^p)=planarAllRadiiMomentC kind p q+1:=by
  unfold planarAllC
  rw [←Real.rpow_mul ENNReal.toReal_nonneg,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],
    Real.rpow_one,ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨planarAllRadiiMomentC_finite kind hp hq,ENNReal.one_ne_top⟩)]
theorem actual_PlanarFiniteVariationAt_all {p q:ℝ}(hp:1<p)(hq:2<q):
    PlanarFiniteVariationAt p q (planarAllC 1 p q):=by
  intro N r R hr hR K g hmK hmg hZero hB A hA hMod
  obtain ⟨M,hM⟩:=hB
  have h:=actual_planar_raw_all_Lp hmK hZero hA hMod 1 r hr (fun i=>(hR i).1) R (fun i=>(hR i).2.le)
    hmg hM hp hq (lam:=1) (by norm_num)
  simp_rw [pathNorm_pow_var] at h
  refine h.trans ?_
  rw [Real.mul_rpow (planarAllC_pos _ hp hq).le hA.le,ENNReal.ofReal_mul (Real.rpow_nonneg (planarAllC_pos _ hp hq).le _),
    planarAllC_power _ hp hq,←ENNReal.ofReal_rpow_of_nonneg hA.le (by linarith)]
  exact mul_le_mul_right' (mul_le_mul_right' le_self_add _) _
theorem actual_PlanarFiniteJumpAt_all {p q:ℝ}(hp:1<p)(hq:2<q):
    PlanarFiniteJumpAt (p/2) (planarAllC 2 p q):=by
  intro N r R hr hR K g hmK hmg hZero hB A u hA hu hMod
  obtain ⟨M,hM⟩:=hB
  have h:=actual_planar_raw_all_Lp hmK hZero hA hMod 2 r hr (fun i=>(hR i).1) R (fun i=>(hR i).2.le)
    hmg hM hp hq hu
  simp_rw [pathNorm_pow_jump,ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤p/2)] at h
  have hm:=jumpCount_ennreal_measurable (fun x i=>planeAnnulus K g (r i) R x) (fun i=>planeAnnulus_measurable hmK hmg (r i) R) u
  rw [lintegral_const_mul _ (hm.pow_const (p/2)),ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity:0≤p/2),
    ←Real.rpow_natCast,←Real.rpow_mul hu.le,show (2:ℕ)*(p/2)=p by push_cast;ring] at h
  rw [show 2*(p/2)=p by ring]
  apply (ENNReal.mul_le_mul_left (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu p))) ENNReal.ofReal_ne_top).1
  refine h.trans ?_
  rw [←mul_assoc,←ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),←Real.mul_rpow hu.le (div_nonneg (mul_nonneg (planarAllC_pos _ hp hq).le hA.le) hu.le)]
  have he:u*(planarAllC 2 p q*A/u)=planarAllC 2 p q*A:=by field_simp [hu.ne'] <;> ring
  rw [he,Real.mul_rpow (planarAllC_pos _ hp hq).le hA.le,
    ENNReal.ofReal_mul (Real.rpow_nonneg (planarAllC_pos _ hp hq).le _),planarAllC_power _ hp hq,
    ←ENNReal.ofReal_rpow_of_nonneg hA.le (by linarith)]
  exact mul_le_mul_right' (mul_le_mul_right' le_self_add _) _
def planarAllPairsMomentC (p:ℝ):ℝ≥0∞:=2^p*planarAllRadiiMomentC 0 p 3
lemma planarAllPairsMomentC_finite {p:ℝ}(hp:1<p):planarAllPairsMomentC p≠⊤:=
  ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)) (planarAllRadiiMomentC_finite _ hp (by norm_num))
lemma actual_planar_raw_allPairs_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0){A:ℝ}(hA:0<A)(hMod:orliczModular circleProb K A≤1)
    (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M){p:ℝ}(hp:1<p):
    (∫⁻x,(finiteRawAnnulusMaxSq K g r x)^(p/2))≤
      planarAllPairsMomentC p*(ENNReal.ofReal A)^p*(∫⁻x,ENNReal.ofReal (‖g x‖^p)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_equiv (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK hA (hMod.trans_lt ENNReal.one_lt_top)
  let R:=r (Fin.last N)
  let z:=fun x i=>planeAnnulus K g (r i) R x
  have hR:∀i,r i≤R:=fun i=>hr (Fin.le_last _)
  have hPt:∀x,finiteRawAnnulusMaxSq K g r x≤4*finiteMaxSq (z x):=by
    intro x
    unfold finiteRawAnnulusMaxSq
    apply Finset.sup_le
    intro i hi
    by_cases hh:i.1 ≤ i.2
    · have hEq:planeAnnulus K g (r i.1) (r i.2) x=z x i.1-z x i.2:=by
        let y:=e.symm x
        have he:∀j k,euclideanPlaneAnnulus K f (r j) (r k) y=planeAnnulus K g (r j) (r k) x:=by
          intro j k
          rw [actual_euclideanPlaneAnnulus_eq_all hmK hK hmf hfB (hr0 j) y]
          simp [f,e,y]
        unfold z R
        rw [←he,←he,←he,←actual_radial_annulus_add hmK hK hmf hfB y (hr0 i.1) (hr hh) (hR i.2)]
        ring
      rw [hEq]
      have hB:‖z x i.1-z x i.2‖^2≤2*(‖z x i.1‖^2+‖z x i.2‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖z x i.1‖-‖z x i.2‖)])
      refine (ENNReal.ofReal_le_ofReal hB).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      exact (mul_le_mul_left' (add_le_add (finiteMaxSq_ge _ _) (finiteMaxSq_ge _ _)) _).trans_eq (by ring)
    · have he:Set.Ioc (r i.1) (r i.2)=∅:=Set.Ioc_eq_empty (not_lt_of_ge (hr (le_of_not_ge hh)))
      simp [planeAnnulus,radialResponse,he]
  have h:=actual_planar_raw_all_Lp hmK hZero hA hMod 0 r hr hr0 R hR hmg hM hp (q:=3) (lam:=1) (by norm_num) (by norm_num)
  unfold pathNorm longGaugeSq at h
  simp only [if_pos rfl,←ENNReal.rpow_mul,show (1/2:ℝ)*p=p/2 by ring] at h
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (by positivity:0≤p/2))).trans ?_
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤p/2)]
  rw [lintegral_const_mul _ ((finiteMaxSq_measurable _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R)).pow_const (p/2))]
  refine (mul_le_mul_left' h _).trans_eq ?_
  unfold planarAllPairsMomentC
  rw [show (4:ℝ≥0∞)=(2:ℝ≥0∞)^2 by norm_num,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(p/2)=p by push_cast;ring]
  ring
end
end R324
