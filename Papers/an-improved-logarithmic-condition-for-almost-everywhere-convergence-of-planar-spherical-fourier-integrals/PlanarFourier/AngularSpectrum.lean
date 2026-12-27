import PlanarFourier.AngularTree
import PlanarFourier.SparseAveraging

/- Canonical consolidated source component: PlanarFourier.AngularSupport -/


namespace PlanarFourier
open Set MeasureTheory R210.Actual Metric
open scoped Classical ENNReal RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 2200000

lemma abs_difference_triangle (a b:ℝ):|a|-|b|≤|a-b|:=by
  have H:|a|≤|a-b|+|b|:=by simpa only [sub_zero] using (abs_sub_le a b 0)
  linarith

def polarPoint (r a:ℝ):E:=planeChart.symm (r*Real.cos a,r*Real.sin a)
lemma polarPoint_zero (r a:ℝ):polarPoint r a 0=r*Real.cos a:=rfl
lemma polarPoint_one (r a:ℝ):polarPoint r a 1=r*Real.sin a:=rfl
lemma polarPoint_continuous:Continuous (fun p:ℝ×ℝ=>polarPoint p.1 p.2):=by
  let C:=PiLp.continuousLinearEquiv (𝕜:=ℝ) (p:=2) (β:=fun _:Fin 2=>ℝ)
  apply C.symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p:ℝ×ℝ=>p.1*Real.cos p.2)
    fun_prop
  · change Continuous (fun p:ℝ×ℝ=>p.1*Real.sin p.2)
    fun_prop
lemma norm_polarPoint (r a:ℝ):‖polarPoint r a‖=|r|:=by
  have H:=plane_norm_pair (r*Real.cos a,r*Real.sin a)
  have he:(r*Real.cos a)^2+(r*Real.sin a)^2=r^2:=by
    calc _=r^2*(Real.cos a^2+Real.sin a^2):=by ring
         _=_:=by rw [Real.cos_sq_add_sin_sq,mul_one]
  rw [he,←sq_abs r] at H
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg (polarPoint r a)) (abs_nonneg r)).mp H.le)
    ((sq_le_sq₀ (abs_nonneg r) (norm_nonneg (polarPoint r a))).mp H.ge)
lemma polarPoint_tac (r a θ:ℝ):
    tac θ (polarPoint r a)=r*Real.sin (a-θ):=by
  unfold tac
  simp only [polarPoint_zero,polarPoint_one,Real.sin_sub]
  ring
lemma polarPoint_det (r s a b:ℝ):
    determinantPair (polarPoint r a) (polarPoint s b)=r*s*Real.sin (b-a):=by
  unfold determinantPair
  simp only [polarPoint_zero,polarPoint_one,Real.sin_sub]
  ring
lemma polarPoint_sign (ξ:E):ξ=projectiveSign ξ • polarPoint ‖ξ‖ (projectiveAngle ξ):=by
  apply PiLp.ext
  intro i
  have H:=projective_coordinates ξ
  fin_cases i
  · change ξ 0=(projectiveSign ξ • polarPoint ‖ξ‖ (projectiveAngle ξ)) 0
    rw [PiLp.smul_apply,polarPoint_zero,smul_eq_mul]
    calc _=‖ξ‖*projectiveSign ξ*Real.cos (projectiveAngle ξ):=H.1
         _=_:=by ring
  · change ξ 1=(projectiveSign ξ • polarPoint ‖ξ‖ (projectiveAngle ξ)) 1
    rw [PiLp.smul_apply,polarPoint_one,smul_eq_mul]
    calc _=‖ξ‖*projectiveSign ξ*Real.sin (projectiveAngle ξ):=H.2
         _=_:=by ring

def closedAngularSector (h i:ℕ)(R w:ℝ):Set E:=
  let s:=Real.pi*angularScale h
  let P:=(fun p:ℝ×ℝ=>polarPoint p.1 p.2) '' (Icc R (R+w) ×ˢ Icc ((i:ℝ)*s) (((i:ℝ)+1)*s))
  P∪(-P)
lemma closedAngularSector_compact (h i:ℕ)(R w:ℝ):IsCompact (closedAngularSector h i R w):=by
  unfold closedAngularSector
  exact (IsCompact.prod isCompact_Icc isCompact_Icc |>.image polarPoint_continuous).union
    ((IsCompact.prod isCompact_Icc isCompact_Icc |>.image polarPoint_continuous).neg)
lemma closedAngularSector_measurable (h i:ℕ)(R w:ℝ):MeasurableSet (closedAngularSector h i R w):=
  (closedAngularSector_compact h i R w).isClosed.measurableSet

lemma sector_mem_closure {h i:ℕ}{R w:ℝ}{ξ:E}(hξ:ξ∈angularSector h i)
    (hn:R≤‖ξ‖∧‖ξ‖≤R+w):ξ∈closedAngularSector h i R w:=by
  have hangle:=angularSector_bounds hξ
  have hh:=polarPoint_sign ξ
  unfold closedAngularSector
  have hp:polarPoint ‖ξ‖ (projectiveAngle ξ)∈
      (fun p:ℝ×ℝ=>polarPoint p.1 p.2) '' (Icc R (R+w) ×ˢ Icc ((i:ℝ)*(Real.pi*angularScale h))
          (((i:ℝ)+1)*(Real.pi*angularScale h))) :=
    ⟨ (‖ξ‖,projectiveAngle ξ),⟨hn,⟨hangle.1,hangle.2.le⟩⟩,rfl⟩
  unfold projectiveSign at hh
  split at hh
  · right
    rw [neg_one_smul] at hh
    have hneg:=Set.neg_mem_neg.mpr hp
    rwa [←hh] at hneg
  · left
    rw [one_smul] at hh
    rwa [←hh] at hp

lemma closedSector_witness {h i:ℕ}{R w:ℝ}{ξ:E}(hξ:ξ∈closedAngularSector h i R w):
    ∃r a σ:ℝ,R≤r∧r≤R+w∧
      (i:ℝ)*(Real.pi*angularScale h)≤a∧a≤((i:ℝ)+1)*(Real.pi*angularScale h)∧
      |σ|=1∧ξ=σ•polarPoint r a:=by
  unfold closedAngularSector at hξ
  rcases hξ with hpos|hneg
  · obtain ⟨p,hp,rfl⟩:=hpos
    exact ⟨p.1,p.2,1,hp.1.1,hp.1.2,hp.2.1,hp.2.2,by norm_num,by simp⟩
  · have he: -ξ∈ (fun p:ℝ×ℝ=>polarPoint p.1 p.2) '' (Icc R (R+w) ×ˢ
       Icc ((i:ℝ)*(Real.pi*angularScale h)) (((i:ℝ)+1)*(Real.pi*angularScale h))):=by
      exact Set.mem_neg.mp hneg
    obtain ⟨p,hp,he⟩:=he
    change polarPoint p.1 p.2=-ξ at he
    exact ⟨p.1,p.2,-1,hp.1.1,hp.1.2,hp.2.1,hp.2.2,by norm_num,by rw [he,neg_one_smul,neg_neg]⟩

lemma signed_polar_norm {r a σ:ℝ}(hr:0≤r)(hs:|σ|=1):‖σ•polarPoint r a‖=r:=by
  rw [norm_smul,Real.norm_eq_abs,hs,one_mul,norm_polarPoint,abs_of_nonneg hr]
lemma signed_polar_tac (r a θ σ:ℝ)(hs:|σ|=1)(hr:0≤r):
    |tac θ (σ•polarPoint r a)|=r* |Real.sin (a-θ)|:=by
  have H:tac θ (σ•polarPoint r a)=σ*tac θ (polarPoint r a):=by
    unfold tac;simp only [PiLp.smul_apply,smul_eq_mul];ring
  rw [H,abs_mul,hs,one_mul,polarPoint_tac,abs_mul,abs_of_nonneg hr]
lemma signed_polar_det (r s a b σ σ':ℝ)(hσ:|σ|=1)(hσ':|σ'|=1)(hr:0≤r)(hs:0≤s):
    |determinantPair (σ•polarPoint r a) (σ'•polarPoint s b)|=
      r*s* |Real.sin (b-a)|:=by
  have H:determinantPair (σ•polarPoint r a) (σ'•polarPoint s b)=
       σ*σ'*determinantPair (polarPoint r a) (polarPoint s b):=by
    unfold determinantPair;simp only [PiLp.smul_apply,smul_eq_mul];ring
  rw [H,polarPoint_det]
  simp only [abs_mul,hσ,hσ',abs_of_nonneg hr,abs_of_nonneg hs,mul_one,one_mul]

lemma supportBox_norm {lam mu θ:ℝ}{z:E}(hlam:0<lam)(hmu:0< mu)(hz:z∈supportBox lam mu θ):
    ‖z‖≤localizationEta/mu+localizationEta/lam:=by
  have H:=rotated_squared_norm θ z
  have H₁:‖z‖≤|coord θ z|+|tac θ z|:=by
    nlinarith [norm_nonneg z,abs_nonneg (coord θ z),abs_nonneg (tac θ z),sq_abs (coord θ z),
      sq_abs (tac θ z),mul_nonneg (abs_nonneg (coord θ z)) (abs_nonneg (tac θ z))]
  exact H₁.trans (add_le_add hz.1 hz.2)
lemma supportBox_compact {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ):IsCompact (supportBox lam mu θ):=by
  have hclosed:IsClosed (supportBox lam mu θ):=(isClosed_le (coord_continuous θ).abs continuous_const).inter
    (isClosed_le (tac_continuous θ).abs continuous_const)
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨hclosed, (Metric.isBounded_closedBall (x:=(0:E)) (r:=localizationEta/mu+localizationEta/lam)).subset ?_⟩
  intro z hz
  simpa [Metric.mem_closedBall,dist_zero_right] using supportBox_norm hlam hmu hz

def thickAngularSector (h i:ℕ)(R w lam mu θ:ℝ):Set E:=
  closedAngularSector h i R w + supportBox lam mu θ
lemma thickAngularSector_measurable {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(h i:ℕ)(R w θ:ℝ):
    MeasurableSet (thickAngularSector h i R w lam mu θ):=
  ((closedAngularSector_compact h i R w).add (supportBox_compact hlam hmu θ)).isClosed.measurableSet

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AngularThickGeometry -/

namespace PlanarFourier
open Set MeasureTheory R210.Actual
open scoped Classical ENNReal RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 3000000

lemma angularScale_le_one (h:ℕ):angularScale h≤1:=by
  unfold angularScale
  exact (inv_le_one₀ (by positivity)).mpr (one_le_pow₀ (by norm_num:1≤(2:ℝ)))

lemma angular_arc_bounds {h i:ℕ}{a:ℝ}(hi:i<2^h)
    (ha:(i:ℝ)*(Real.pi*angularScale h)≤a∧a≤((i:ℝ)+1)*(Real.pi*angularScale h)):
    0≤a∧a≤Real.pi:=by
  have hτ:=angularScale_pos h
  constructor
  · exact (by positivity:0≤ (i:ℝ)*(Real.pi*angularScale h)).trans ha.1
  · apply ha.2.trans
    have H:(i:ℝ)+1≤ (2:ℝ)^h:=by exact_mod_cast (show i+1≤2^h by omega)
    calc
      _≤ (2:ℝ)^h*(Real.pi*angularScale h):=mul_le_mul_of_nonneg_right H (by positivity)
      _=Real.pi:=by rw [←mul_left_comm,angularScale_eq,mul_one]

lemma angularCenter_mem (h i:ℕ):
    (i:ℝ)*(Real.pi*angularScale h)≤angularCenter h i∧
      angularCenter h i≤((i:ℝ)+1)*(Real.pi*angularScale h):=by
  unfold angularCenter
  have H:0≤Real.pi*angularScale h:=(mul_pos Real.pi_pos (angularScale_pos h)).le
  constructor <;> nlinarith

lemma arc_distance_bounds {h i k:ℕ}{a b:ℝ}(hi:i<2^h)(hk:k<2^h)
    (ha:(i:ℝ)*(Real.pi*angularScale h)≤a∧a≤((i:ℝ)+1)*(Real.pi*angularScale h))
    (hb:(k:ℝ)*(Real.pi*angularScale h)≤b∧b≤((k:ℝ)+1)*(Real.pi*angularScale h)):
    ((circleGap (2^h) i k:ℝ)-1)*(Real.pi*angularScale h)≤projectiveDistance a b∧
    projectiveDistance a b≤((circleGap (2^h) i k:ℝ)+1)*(Real.pi*angularScale h):=by
  apply circle_interval_distance (mul_pos Real.pi_pos (angularScale_pos h)) _ hi hk ha hb
  push_cast
  rw [←mul_left_comm,angularScale_eq,mul_one]

lemma sector_tac_bound {h i k:ℕ}{R w:ℝ}(hi:i<2^h)(hk:k<2^h)(hR:0≤R)(hRw:R+w≤2)
    (hgap:circleGap (2^h) i k≤3){ξ:E}(hξ:ξ∈closedAngularSector h k R w):
    |tac (angularCenter h i) ξ|≤8*Real.pi*angularScale h:=by
  obtain ⟨r,a,σ,hr,hr',ha,ha',hσ,rfl⟩:=closedSector_witness hξ
  have h0:0≤r:=hR.trans hr
  have h1:r≤2:=hr'.trans hRw
  have hangle:=angular_arc_bounds hk ⟨ha,ha'⟩
  have hcen:=angular_arc_bounds hi (angularCenter_mem h i)
  have hd:= (arc_distance_bounds hk hi ⟨ha,ha'⟩ (angularCenter_mem h i)).2
  have hgap':(circleGap (2^h) k i:ℝ)≤3:=by rw [circleGap_comm];exact_mod_cast hgap
  have hτ:=angularScale_pos h
  have hsin:|Real.sin (a-angularCenter h i)|≤4*Real.pi*angularScale h:=
    (projective_sin_upper hangle hcen).trans (hd.trans (by nlinarith [mul_le_mul_of_nonneg_right hgap' (show 0≤Real.pi*angularScale h by positivity)]))
  rw [signed_polar_tac _ _ _ _ hσ h0]
  exact (mul_le_mul h1 hsin (abs_nonneg _) (by norm_num)).trans_eq (by ring)

lemma sector_det_lower {h i k:ℕ}{R w:ℝ}(hi:i<2^h)(hk:k<2^h)(hR:1≤R)
    (hgap:2≤circleGap (2^h) i k){ξ η:E}
    (hξ:ξ∈closedAngularSector h i R w)(hη:η∈closedAngularSector h k R w):
    2*angularScale h≤|determinantPair ξ η|:=by
  obtain ⟨r,a,σ,hr,hr',ha,ha',hσ,rfl⟩:=closedSector_witness hξ
  obtain ⟨s,b,σ',hs,hs',hb,hb',hσ',rfl⟩:=closedSector_witness hη
  have hr1:1≤r:=hR.trans hr
  have hs1:1≤s:=hR.trans hs
  have hangleA:=angular_arc_bounds hi ⟨ha,ha'⟩
  have hangleB:=angular_arc_bounds hk ⟨hb,hb'⟩
  have hd:Real.pi*angularScale h≤projectiveDistance b a:=by
    have H:2≤circleGap (2^h) k i:=by rwa [circleGap_comm]
    have Hc:(2:ℝ)≤(circleGap (2^h) k i:ℝ):=by exact_mod_cast H
    have H1:Real.pi*angularScale h≤((circleGap (2^h) k i:ℝ)-1)*(Real.pi*angularScale h):=by
      calc
        _=1*(Real.pi*angularScale h):=by ring
        _≤_:=mul_le_mul_of_nonneg_right (by linarith) (mul_pos Real.pi_pos (angularScale_pos h)).le
    exact H1.trans (arc_distance_bounds hk hi ⟨hb,hb'⟩ ⟨ha,ha'⟩).1
  have H:=projective_sin_lower hangleB hangleA
  have H':2*angularScale h≤|Real.sin (b-a)|:=by
    have H1:=mul_le_mul_of_nonneg_left hd (by positivity:0≤2/Real.pi)
    refine (le_of_eq ?_).trans (H1.trans H)
    field_simp [Real.pi_pos.ne'] <;> ring
  rw [signed_polar_det _ _ _ _ _ _ hσ hσ' (by linarith) (by linarith)]
  calc
    _≤|Real.sin (b-a)|:=H'
    _≤_:=le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [mul_le_mul hr1 hs1 (by norm_num:0≤(1:ℝ)) (by linarith:0≤r)])

lemma sector_norm_bounds {h i:ℕ}{R w:ℝ}(hR:0≤R){ξ:E}(hξ:ξ∈closedAngularSector h i R w):
    R≤‖ξ‖∧‖ξ‖≤R+w:=by
  obtain ⟨r,a,σ,hr,hr',ha,ha',hs,rfl⟩:=closedSector_witness hξ
  rw [signed_polar_norm (hR.trans hr) hs]
  exact ⟨hr,hr'⟩

lemma thick_shift_bounds {h:ℕ}{w θ:ℝ}(hw:0<w)(hwh:w≤ (angularScale h)^2)
    {z:E}(hz:z∈supportBox (angularScale h/w) w⁻¹ θ):
    |coord θ z|≤localizationEta*w ∧ |tac θ z|≤localizationEta*w/angularScale h ∧
      ‖z‖≤2*localizationEta*w/angularScale h ∧
      ‖z‖≤2*localizationEta*angularScale h ∧ ‖z‖^2≤4*localizationEta^2*w:=by
  let τ:=angularScale h
  have hτ:0<τ:=angularScale_pos h
  have hτ1:τ≤1:=angularScale_le_one h
  have hEta:=localizationEta_pos
  have hc:|coord θ z|≤localizationEta*w:=by
    have H:=hz.1
    simpa [div_eq_mul_inv] using H
  have ht:|tac θ z|≤localizationEta*w/τ:=by
    have H:=hz.2
    simpa [div_div_eq_mul_div] using H
  have hn:‖z‖≤2*localizationEta*w/τ:=by
    have H:=supportBox_norm (div_pos hτ hw) (inv_pos.mpr hw) hz
    have H1:localizationEta*w≤localizationEta*w/τ:=by
      rw [le_div_iff₀ hτ]
      nlinarith [mul_le_mul_of_nonneg_left hτ1 (mul_pos hEta hw).le]
    rw [div_inv_eq_mul,div_div_eq_mul_div] at H
    refine H.trans ((add_le_add_right H1 (localizationEta*w/τ)).trans_eq ?_)
    ring
  have hnt:‖z‖≤2*localizationEta*τ:=hn.trans (by
    rw [div_le_iff₀ hτ];nlinarith [mul_le_mul_of_nonneg_left hwh (by positivity:0≤2*localizationEta)])
  have hns:‖z‖^2≤4*localizationEta^2*w:=by
    refine (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans ?_
    rw [div_pow,div_le_iff₀ (sq_pos_of_pos hτ)]
    nlinarith [mul_le_mul_of_nonneg_left hwh hw.le,
      mul_le_mul_of_nonneg_left (show w*w≤w*τ^2 by nlinarith [mul_le_mul_of_nonneg_left hwh hw.le])
      (show 0≤4*localizationEta^2 by positivity)]
  exact ⟨hc,ht,hn,hnt,hns⟩

lemma thick_radius_stability {h i k:ℕ}{R w:ℝ}(hi:i<2^h)(hk:k<2^h)
    (hw:0<w)(hwh:w≤ (angularScale h)^2)(hR:1≤R)(hRw:R+w≤2)
    (hgap:circleGap (2^h) i k≤3)
    {ξ:E}(hξ:ξ∈thickAngularSector h k R w (angularScale h/w) w⁻¹ (angularCenter h i)):
    R^2-w≤‖ξ‖^2∧‖ξ‖^2≤R^2-w+6*w:=by
  obtain ⟨p,hp,z,hz,rfl⟩:=hξ
  let θ:=angularCenter h i
  let τ:=angularScale h
  have hs:=thick_shift_bounds hw hwh hz
  have hn:=sector_norm_bounds (by linarith:0≤R) hp
  have ht:=sector_tac_bound hi hk (by linarith:0≤R) hRw hgap hp
  have hcp:|coord θ p|≤2:=(coord_abs_le_norm θ p).trans (hn.2.trans hRw)
  have hτ:0<τ:=angularScale_pos h
  have hη:=localizationEta_pos
  have hi:|inner ℝ p z|≤ (2+8*Real.pi)*localizationEta*w:=by
    rw [rotated_dot θ]
    refine (abs_add ..).trans ?_
    simp only [abs_mul]
    have H₁:=mul_le_mul hcp hs.1 (abs_nonneg _) (by norm_num:0≤ (2:ℝ))
    have H₂:=mul_le_mul ht hs.2.1 (abs_nonneg _) (by positivity:0≤8*Real.pi*τ)
    have H₂':|tac θ p| * |tac θ z|≤8*Real.pi*localizationEta*w:=H₂.trans_eq (by field_simp [hτ.ne'];ring)
    nlinarith
  have hπ:Real.pi<4:=Real.pi_lt_four
  have hshift:|‖p+z‖^2-‖p‖^2|≤w:=by
    rw [norm_add_sq_real]
    have he:‖p‖^2+2*inner ℝ p z+‖z‖^2-‖p‖^2=2*inner ℝ p z+‖z‖^2:=by ring
    rw [he]
    refine (abs_add ..).trans ?_
    simp only [abs_mul,abs_of_nonneg (by norm_num:0≤ (2:ℝ)),abs_of_nonneg (sq_nonneg ‖z‖)]
    have H:=mul_le_mul_of_nonneg_right hπ.le (mul_nonneg hη.le hw.le)
    norm_num [localizationEta] at hi hs H ⊢
    nlinarith [hi,hs.2.2.2.2,H]
  have hlow: R^2≤‖p‖^2:=pow_le_pow_left₀ (by linarith) hn.1 2
  have hhigh: ‖p‖^2≤ (R+w)^2:=pow_le_pow_left₀ (norm_nonneg _) hn.2 2
  have hdiff:(R+w)^2≤R^2+4*w:=by nlinarith [mul_le_mul_of_nonneg_right hRw hw.le,mul_le_mul_of_nonneg_right (show R≤2 by linarith) hw.le]
  have Hs:=abs_le.mp hshift
  constructor<;>linarith

lemma thick_det_stability {h i k:ℕ}{R w:ℝ}(hi:i<2^h)(hk:k<2^h)
    (hw:0<w)(hwh:w≤ (angularScale h)^2)(hR:1≤R)(hRw:R+w≤2)
    (hgap:2≤circleGap (2^h) i k)
    {ξ η:E}
    (hξ:ξ∈thickAngularSector h i R w (angularScale h/w) w⁻¹ (angularCenter h i))
    (hη:η∈thickAngularSector h k R w (angularScale h/w) w⁻¹ (angularCenter h i)):
    angularScale h≤|determinantPair ξ η|:=by
  obtain ⟨p,hp,z,hz,rfl⟩:=hξ
  obtain ⟨q,hq,u,hu,rfl⟩:=hη
  let τ:=angularScale h
  have hτ:0<τ:=angularScale_pos h
  have hτ1:τ≤1:=angularScale_le_one h
  have hnP:‖p‖≤2:=(sector_norm_bounds (by linarith:0≤R) hp).2.trans hRw
  have hnQ:‖q‖≤2:=(sector_norm_bounds (by linarith:0≤R) hq).2.trans hRw
  have hnZ:‖z‖≤2*localizationEta*τ:=(thick_shift_bounds hw hwh hz).2.2.2.1
  have hnU:‖u‖≤2*localizationEta*τ:=(thick_shift_bounds hw hwh hu).2.2.2.1
  have hpq:=sector_det_lower hi hk hR hgap hp hq
  have hEta:=localizationEta_pos
  have H1:|determinantPair z q|≤4*localizationEta*τ:=
    (determinantPair_cauchy z q).trans (by nlinarith [mul_le_mul hnZ hnQ (norm_nonneg _) (by positivity:0≤2*localizationEta*τ)])
  have H2:|determinantPair p u|≤4*localizationEta*τ:=
    (determinantPair_cauchy p u).trans (by nlinarith [mul_le_mul hnP hnU (norm_nonneg _) (by norm_num:0≤ (2:ℝ))])
  have H3:|determinantPair z u|≤4*localizationEta^2*τ^2:=
    (determinantPair_cauchy z u).trans (by nlinarith [mul_le_mul hnZ hnU (norm_nonneg _) (by positivity:0≤2*localizationEta*τ)])
  have H:|determinantPair p q-determinantPair (p+z) (q+u)|≤τ:=by
    rw [determinantPair_add]
    have he:determinantPair p q-(determinantPair p q+determinantPair z q+determinantPair p u+determinantPair z u)=
      -(determinantPair z q+determinantPair p u+determinantPair z u):=by ring
    rw [he,abs_neg]
    refine (abs_add ..).trans ((add_le_add_right (abs_add ..) _).trans ?_)
    norm_num [localizationEta] at H1 H2 H3 ⊢
    nlinarith [mul_le_mul_of_nonneg_left hτ1 hτ.le]
  have Hd:=abs_difference_triangle (determinantPair p q) (determinantPair (p+z) (q+u))
  linarith [Hd.trans H,hpq]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AngularDeepest -/

namespace PlanarFourier
open MeasureTheory Set R210.Actual
open scoped Classical ENNReal RealInnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 2200000

def deepWidth:ℝ:=4096
lemma deepWidth_pos:0<deepWidth:=by norm_num [deepWidth]

lemma deep_coord_abs {h i:ℕ}{R w:ℝ}(hi:i<2^h)(hw:0<w)
    (hwh:w≤ (angularScale h)^2)(hh:(angularScale h)^2≤2*w)(hR:1≤R)(hRw:R+w≤2)
    {ξ:E}(hx:ξ∈thickAngularSector h i R w (angularScale h/w) w⁻¹ (angularCenter h i)):
    abs (|coord (angularCenter h i) ξ| - R)≤deepWidth*w∧
      |tac (angularCenter h i) ξ|≤deepWidth*angularScale h:=by
  let θ:=angularCenter h i
  let τ:=angularScale h
  have hτ:0<τ:=angularScale_pos h
  obtain ⟨p,hp,z,hz,rfl⟩:=hx
  have hn:=sector_norm_bounds (by linarith:0≤R) hp
  have htn:=sector_tac_bound hi hi (by linarith:0≤R) hRw
    (by simp [circleGap,rankGap]) hp
  have hπ:=Real.pi_lt_four
  have ht:|tac θ p|≤32*τ:=htn.trans (by nlinarith [mul_le_mul_of_nonneg_right hπ.le hτ.le])
  have hc:|coord θ p|≤‖p‖:=coord_abs_le_norm θ p
  have hcp:|coord θ p|≤R+w:=hc.trans hn.2
  have hnorm:1≤‖p‖:=hR.trans hn.1
  have hP:‖p‖-|coord θ p|≤ (tac θ p)^2:=by
    have H:=rotated_squared_norm θ p
    have H1:(‖p‖-|coord θ p|)*(‖p‖+|coord θ p|)=(tac θ p)^2:=by nlinarith [sq_abs (coord θ p)]
    exact (le_mul_of_one_le_right (sub_nonneg.mpr hc) (by linarith [abs_nonneg (coord θ p)])).trans_eq H1
  have hT2:(tac θ p)^2≤1024*τ^2:=by
    have H:=pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs,mul_pow] at H
    norm_num at H
    exact H
  have hlow:R-2048*w≤|coord θ p|:=by linarith [hh,hT2,hP,hn.1]
  have hs:=thick_shift_bounds hw hwh hz
  have hη:=localizationEta_pos
  have hzT:|tac θ z|≤localizationEta*τ:=hs.2.1.trans (by
    rw [div_le_iff₀ hτ]
    nlinarith [mul_le_mul_of_nonneg_left hwh hη.le])
  rw [rotated_coord_add,rotated_tac_add]
  have Hc1:=abs_difference_triangle (coord θ p+coord θ z) (coord θ p)
  have Hc2:=abs_difference_triangle (coord θ p) (coord θ p+coord θ z)
  rw [show coord θ p+coord θ z-coord θ p=coord θ z from by ring] at Hc1
  rw [show coord θ p-(coord θ p+coord θ z)= -coord θ z from by ring,abs_neg] at Hc2
  constructor
  · apply abs_le.mpr
    norm_num [deepWidth,localizationEta] at hs ⊢
    constructor <;> linarith [Hc1,Hc2,hcp,hlow,hs.1]
  · refine (abs_add ..).trans ?_
    norm_num [deepWidth,localizationEta] at hzT ⊢
    linarith [ht,hzT]

def deepestFrequencySet (θ R w τ:ℝ):Set E:=
  (rotationPair θ)⁻¹'
    (((Icc (R-deepWidth*w) (R+deepWidth*w))×ˢ Icc (-deepWidth*τ) (deepWidth*τ)) ∪
     ((Icc (-R-deepWidth*w) (-R+deepWidth*w))×ˢ Icc (-deepWidth*τ) (deepWidth*τ)))
lemma deepestFrequency_volume (θ R:ℝ){w τ:ℝ}(hw:0<w)(ht:0<τ):
    volume (deepestFrequencySet θ R w τ)≤ENNReal.ofReal (8*deepWidth^2*w*τ):=by
  unfold deepestFrequencySet
  have hm:MeasurableSet (((Icc (R-deepWidth*w) (R+deepWidth*w))×ˢ Icc (-deepWidth*τ) (deepWidth*τ)) ∪
     ((Icc (-R-deepWidth*w) (-R+deepWidth*w))×ˢ Icc (-deepWidth*τ) (deepWidth*τ))):=
       (measurableSet_Icc.prod measurableSet_Icc).union (measurableSet_Icc.prod measurableSet_Icc)
  rw [←Measure.map_apply (rotationPair_preserving θ).measurable hm,(rotationPair_preserving θ).map_eq]
  refine (measure_union_le _ _).trans_eq ?_
  have hDW:0<deepWidth:=by norm_num [deepWidth]
  rw [Measure.volume_eq_prod ℝ ℝ,Measure.prod_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,
    show R+deepWidth*w-(R-deepWidth*w)=2*deepWidth*w from by ring,
    show -R+deepWidth*w-(-R-deepWidth*w)=2*deepWidth*w from by ring,
    show deepWidth*τ- -deepWidth*τ=2*deepWidth*τ from by ring,
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1;ring

lemma deep_thick_support_volume {h i:ℕ}{R w:ℝ}(hi:i<2^h)(hw:0<w)
    (hwh:w≤ (angularScale h)^2)(hh:(angularScale h)^2≤2*w)(hR:1≤R)(hRw:R+w≤2):
    volume (thickAngularSector h i R w (angularScale h/w) w⁻¹ (angularCenter h i))≤
      ENNReal.ofReal (8*deepWidth^2*w*angularScale h):=by
  refine (measure_mono (show thickAngularSector h i R w (angularScale h/w) w⁻¹ (angularCenter h i)⊆
    deepestFrequencySet (angularCenter h i) R w (angularScale h) from ?_)).trans
      (deepestFrequency_volume _ _ hw (angularScale_pos h))
  intro x hx
  have H:=deep_coord_abs hi hw hwh hh hR hRw hx
  unfold deepestFrequencySet
  rw [Set.mem_preimage,Set.mem_union]
  change ((coord _ x∈Icc _ _)∧ (tac _ x∈Icc _ _))∨((coord _ x∈Icc _ _)∧ (tac _ x∈Icc _ _))
  have ht:tac (angularCenter h i) x∈Icc (-deepWidth*angularScale h) (deepWidth*angularScale h):=by
    simpa only [neg_mul] using (abs_le.mp H.2)
  rcases le_total 0 (coord (angularCenter h i) x) with h|h
  · left
    rw [abs_of_nonneg h] at H
    exact ⟨⟨by linarith [(abs_le.mp H.1).1],by linarith [(abs_le.mp H.1).2]⟩,ht⟩
  · right
    rw [abs_of_nonpos h] at H
    exact ⟨⟨by linarith [(abs_le.mp H.1).2],by linarith [(abs_le.mp H.1).1]⟩,ht⟩

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AngularBilinear -/

namespace PlanarFourier
open MeasureTheory Set R210.Actual
open scoped Classical ENNReal RealInnerProductSpace Pointwise
open Filter
noncomputable section
set_option maxHeartbeats 2800000

lemma grid_mesh_inverse (j:ℕ):meshStep j*(gridSide j)^2=1:=by
  rw [side_square,meshStep,inv_mul_cancel₀ (by positivity)]
lemma grid_rect_sides (j h:ℕ)(hwh:meshStep j≤ (angularScale h)^2):
    gridSide j≤angularScale h/meshStep j ∧ gridSide j≤ (meshStep j)⁻¹:=by
  let w:=meshStep j
  let τ:=angularScale h
  have hw:0<w:=meshStep_pos j
  have hτ:0<τ:=angularScale_pos h
  have hτ1:τ≤1:=angularScale_le_one h
  have hL:=gridSide_pos j
  have H:=grid_mesh_inverse j
  change w*(gridSide j)^2=1 at H
  have H1:(gridSide j*w)^2=w:=by nlinarith [congrArg (fun x:ℝ=>w*x) H]
  have H2:gridSide j*w≤τ:=by nlinarith
  refine ⟨(le_div_iff₀ hw).mpr H2,?_⟩
  change gridSide j≤w⁻¹
  rw [←one_div]
  exact (le_div_iff₀ hw).mpr (H2.trans hτ1)

lemma localized_sector_support {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(h i:ℕ)(R w θ:ℝ)
    (s:Spectrum)(hs:∀ξ∉closedAngularSector h i R w,s ξ=0)(y:E):
    ∀ξ∉thickAngularSector h i R w lam mu θ,((localizer lam mu θ hlam hmu y).product s) ξ=0:=by
  have H:=Spectrum.product_support (localizer_support hlam hmu θ y) hs
  intro ξ hξ
  apply H
  rw [add_comm]
  exact hξ

def spectralEnergyReal (s:Spectrum):ℝ:=∫ξ:E,‖s ξ‖^2
lemma spectralEnergyReal_nonneg (s:Spectrum):0≤spectralEnergyReal s:=integral_nonneg (fun _=>sq_nonneg _)
lemma spectrum_energy_ofReal (s:Spectrum):energy volume s.inverse=ENNReal.ofReal (spectralEnergyReal s):=by
  rw [spectrum_energy]
  unfold energy spectralEnergyReal
  rw [←ofReal_integral_eq_lintegral_ofReal (spectrum_sq_integrable s) (Eventually.of_forall (fun _=>sq_nonneg _))]
lemma eRoot_ofReal {x:ℝ}(hx:0≤x):eroot (ENNReal.ofReal x)=ENNReal.ofReal (Real.sqrt x):=by
  unfold eroot
  rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
lemma spectrum_root_product_le_sum (s t:Spectrum):
    eroot (energy volume s.inverse)*eroot (energy volume t.inverse)≤
      energy volume s.inverse+energy volume t.inverse:=by
  rw [spectrum_energy_ofReal,spectrum_energy_ofReal,
    eRoot_ofReal (spectralEnergyReal_nonneg s),eRoot_ofReal (spectralEnergyReal_nonneg t),
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_add (spectralEnergyReal_nonneg s) (spectralEnergyReal_nonneg t)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (Real.sqrt (spectralEnergyReal s)-Real.sqrt (spectralEnergyReal t)),
      Real.sq_sqrt (spectralEnergyReal_nonneg s),Real.sq_sqrt (spectralEnergyReal_nonneg t)]

def sectorBilinearConstant :ℝ:=64*(1+localizerMass2)
lemma sectorBilinearConstant_pos:0<sectorBilinearConstant:=by unfold sectorBilinearConstant;(have hpos0:=localizerMass2_nonneg; positivity)

/-- The genuine separated-sector bound on the sparse spatial set, uniform
over every angular scale down to the square-root uncertainty scale. -/
theorem actual_sparse_separated_sector (j h i k:ℕ)(hi:i<2^h)(hk:k<2^h)
    (hwh:meshStep j≤ (angularScale h)^2)(R:ℝ)(hR:1≤R)(hRw:R+meshStep j≤2)
    (hgap:2≤circleGap (2^h) i k∧circleGap (2^h) i k≤3)
    {δ:ℝ}(hδ:0≤δ)(B:Set E)(hB:MeasurableSet B)
    (hDensity:∀q,volume (B∩gridSquare j q)≤ENNReal.ofReal (δ*(gridSide j)^2))
    (s t:Spectrum)(hs:∀ξ∉closedAngularSector h i R (meshStep j),s ξ=0)
    (ht:∀ξ∉closedAngularSector h k R (meshStep j),t ξ=0):
    (∫⁻x in B,ENNReal.ofReal (‖s.inverse x‖*‖t.inverse x‖))≤
      ENNReal.ofReal (sectorBilinearConstant*Real.sqrt δ)*(energy volume s.inverse+energy volume t.inverse):=by
  let w:=meshStep j
  let τ:=angularScale h
  let lam:=τ/w
  let mu:=w⁻¹
  let θ:=angularCenter h i
  have hw:0<w:=meshStep_pos j
  have hτ:0<τ:=angularScale_pos h
  have hlam:0<lam:=div_pos hτ hw
  have hmu:0< mu:=inv_pos.mpr hw
  let D:ℝ≥0∞:=ENNReal.ofReal (36*δ*mu*lam)
  let K:ℝ≥0∞:=ENNReal.ofReal (72*w^2/τ)
  have hD:∀y:E,volume (B∩rotRect θ mu lam y)≤D:=by
    intro y
    exact sparse_rotRect_mass hδ j (grid_rect_sides j h hwh).2 (grid_rect_sides j h hwh).1 B hB hDensity θ y
  have hK:∀y:E,energy volume (fun x:E=>((localizer lam mu θ hlam hmu y).product s).inverse x*
          star (((localizer lam mu θ hlam hmu y).product t).inverse x))≤
      K*localizedEnergy hlam hmu θ s y*localizedEnergy hlam hmu θ t y:=by
    intro y
    let S:=(localizer lam mu θ hlam hmu y).product s
    let T:=(localizer lam mu θ hlam hmu y).product t
    let A:=thickAngularSector h i R w lam mu θ
    let C:=thickAngularSector h k R w lam mu θ
    apply actual_overlap_bilinear (thickAngularSector_measurable hlam hmu h i R w θ)
      (thickAngularSector_measurable hlam hmu h k R w θ)
      (localized_sector_support hlam hmu h i R w θ s hs y)
      (localized_sector_support hlam hmu h k R w θ t ht y) K
    intro u
    have H:=rotated_overlap_measure (show 0≤6*w by positivity) hτ
      (fun ξ hξ=>thick_radius_stability hi hi hw hwh hR hRw (by simp [circleGap,rankGap]) hξ)
      (fun η hη=>thick_radius_stability hi hk hw hwh hR hRw hgap.2 hη)
      (fun ξ hξ η hη=>thick_det_stability hi hk hw hwh hR hRw hgap.1 hξ hη) u
    refine H.trans_eq ?_
    congr 1;ring
  have H:=sparse_bilinear_average hlam hmu θ s t B hB D K hD hK
  have hDK:D*K=ENNReal.ofReal (2592*δ):=by
    unfold D K lam mu
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hw.ne',hτ.ne']
    ring
  have hroot:eroot (D*K)≤ENNReal.ofReal (64*Real.sqrt δ):=by
    rw [hDK,eRoot_ofReal (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have H:=Real.sqrt_le_sqrt (show 2592*δ≤64^2*δ by nlinarith)
    simpa [←mul_pow,Real.sqrt_mul (by norm_num:0≤ (64:ℝ)^2),Real.sqrt_sq (by norm_num:0≤ (64:ℝ))] using H
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr (by positivity:0<4*mu*lam)).ne'
    ENNReal.ofReal_ne_top).mp
  refine H.trans ?_
  have hM:ENNReal.ofReal (lam*mu*localizerMass2)≤ENNReal.ofReal (4*mu*lam)*ENNReal.ofReal (1+localizerMass2):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (mul_pos hlam hmu).le localizerMass2_nonneg,mul_pos hlam hmu]
  calc
    _≤ (ENNReal.ofReal (64*Real.sqrt δ)*(ENNReal.ofReal (4*mu*lam)*ENNReal.ofReal (1+localizerMass2)))*
      (energy volume s.inverse+energy volume t.inverse):=by
      calc
        _=(eroot (D*K)*ENNReal.ofReal (lam*mu*localizerMass2))*
          (eroot (energy volume s.inverse)*eroot (energy volume t.inverse)):=by ac_rfl
        _≤_:=mul_le_mul' (mul_le_mul' hroot hM) (spectrum_root_product_le_sum s t)
    _=_:=by
      unfold sectorBilinearConstant
      have he:ENNReal.ofReal (64*Real.sqrt δ)*(ENNReal.ofReal (4*mu*lam)*ENNReal.ofReal (1+localizerMass2))=
          ENNReal.ofReal (4*mu*lam)*ENNReal.ofReal (64*(1+localizerMass2)*Real.sqrt δ):=by
        rw [←ENNReal.ofReal_mul (by positivity:0≤4*mu*lam),←ENNReal.ofReal_mul (by positivity:0≤64*Real.sqrt δ),
           ←ENNReal.ofReal_mul (by positivity:0≤4*mu*lam)]
        congr 1;ring
      rw [he,mul_assoc]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AngularSingle -/

namespace PlanarFourier
open MeasureTheory Set R210.Actual
open scoped Classical ENNReal RealInnerProductSpace Pointwise
open Filter
noncomputable section
set_option maxHeartbeats 2300000

lemma spectral_bound_of_support (s:Spectrum){A:Set E}(hA:MeasurableSet A)
    (hs:∀ξ∉A,s ξ=0)(x:E):
    ENNReal.ofReal (‖s.inverse x‖^2)≤volume A*energy volume s.inverse:=by
  have hInt:(∫ξ:E,‖s ξ‖)=∫ξ in A,‖s ξ‖:=by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx=>by simp [hs x hx])
  have H:=lintegral_CS (volume.restrict A) (fun _=>1) (fun ξ:E=>ENNReal.ofReal ‖s ξ‖)
    measurable_const s.meas.norm.ennreal_ofReal
  simp only [one_mul,one_pow,lintegral_one,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  have h:ENNReal.ofReal ‖s.inverse x‖≤eroot (volume A)*eroot (energy volume s.inverse):=by
    refine (ENNReal.ofReal_le_ofReal (s.inverse_bound x)).trans ?_
    rw [hInt,ofReal_integral_eq_lintegral_ofReal s.int.norm.integrableOn (Eventually.of_forall (fun _=>norm_nonneg _))]
    refine H.trans ?_
    apply mul_le_mul_left'
    apply eroot_mono
    rw [spectrum_energy]
    unfold energy
    simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [mul_pow,pow_two (eroot (volume A)),eroot_mul_self,pow_two (eroot (energy volume s.inverse)),eroot_mul_self]

lemma localized_single_average {lam mu:ℝ}(hlam:0<lam)(hmu:0< mu)(θ:ℝ)(s:Spectrum)
    (B:Set E)(hB:MeasurableSet B)(D K:ℝ≥0∞)
    (hD:∀y:E,volume (B∩rotRect θ mu lam y)≤D)
    (hK:∀y x:E,ENNReal.ofReal (‖((localizer lam mu θ hlam hmu y).product s).inverse x‖^2)≤
      K*localizedEnergy hlam hmu θ s y):
    ENNReal.ofReal (4*mu*lam)*(∫⁻x in B,ENNReal.ofReal (‖s.inverse x‖^2))≤
      D*K*ENNReal.ofReal (lam*mu*localizerMass2)*energy volume s.inverse:=by
  rw [←centered_rectangle_lintegral hmu.le hlam.le θ B hB _
    ((s.inverse_continuous.norm.pow 2).measurable.ennreal_ofReal)]
  have H:∀y:E,(∫⁻x in B∩rotRect θ mu lam y,ENNReal.ofReal (‖s.inverse x‖^2))≤
      D*K*localizedEnergy hlam hmu θ s y:=by
    intro y
    let C:=B∩rotRect θ mu lam y
    have hC:MeasurableSet C:=hB.inter (rotRect_measurable _ _ _ _)
    calc
      _≤∫⁻x in C,K*localizedEnergy hlam hmu θ s y:=by
        apply lintegral_mono_ae
        refine (ae_restrict_iff' hC).mpr (Eventually.of_forall (fun x hx=>?_))
        have hL:=localizer_inverse_large hlam hmu θ y x hx.2
        refine (ENNReal.ofReal_le_ofReal ?_).trans (hK y x)
        rw [Spectrum.inverse_product,norm_mul,mul_pow]
        exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
      _=(K*localizedEnergy hlam hmu θ s y)*volume C:=by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      _≤_:=by rw [mul_comm,mul_assoc];exact mul_le_mul_right' (hD y) _
  refine (lintegral_mono H).trans_eq ?_
  rw [lintegral_const_mul _ (localizedEnergy_measurable hlam hmu θ s),localizedEnergy_integral hlam hmu θ]
  ac_rfl

def sectorSingleConstant :ℝ:=288*deepWidth^2*(1+localizerMass2)
lemma sectorSingleConstant_pos:0<sectorSingleConstant:=by unfold sectorSingleConstant;(have hpos0:=deepWidth_pos; have hpos1:=localizerMass2_nonneg; positivity)

/-- The genuine deepest-sector concentration bound, with O (δ) rather
than O (√δ) because the support lies in two uncertainty rectangles. -/
theorem actual_sparse_deep_sector (j h i:ℕ)(hi:i<2^h)
    (hwh:meshStep j≤ (angularScale h)^2)(hh:(angularScale h)^2≤2*meshStep j)
    (R:ℝ)(hR:1≤R)(hRw:R+meshStep j≤2)
    {δ:ℝ}(hδ:0≤δ)(B:Set E)(hB:MeasurableSet B)
    (hDensity:∀q,volume (B∩gridSquare j q)≤ENNReal.ofReal (δ*(gridSide j)^2))
    (s:Spectrum)(hs:∀ξ∉closedAngularSector h i R (meshStep j),s ξ=0):
    (∫⁻x in B,ENNReal.ofReal (‖s.inverse x‖^2))≤
      ENNReal.ofReal (sectorSingleConstant*δ)*energy volume s.inverse:=by
  let w:=meshStep j
  let τ:=angularScale h
  let lam:=τ/w
  let mu:=w⁻¹
  let θ:=angularCenter h i
  have hw:0<w:=meshStep_pos j
  have hτ:0<τ:=angularScale_pos h
  have hlam:0<lam:=div_pos hτ hw
  have hmu:0< mu:=inv_pos.mpr hw
  let D:ℝ≥0∞:=ENNReal.ofReal (36*δ*mu*lam)
  let K:ℝ≥0∞:=ENNReal.ofReal (8*deepWidth^2*w*τ)
  have hD:∀y:E,volume (B∩rotRect θ mu lam y)≤D:=fun y=>
    sparse_rotRect_mass hδ j (grid_rect_sides j h hwh).2 (grid_rect_sides j h hwh).1 B hB hDensity θ y
  have hK:∀y x:E,ENNReal.ofReal (‖((localizer lam mu θ hlam hmu y).product s).inverse x‖^2)≤
      K*localizedEnergy hlam hmu θ s y:=by
    intro y x
    exact (spectral_bound_of_support _ (thickAngularSector_measurable hlam hmu h i R w θ)
      (localized_sector_support hlam hmu h i R w θ s hs y) x).trans
      (mul_le_mul_right' (deep_thick_support_volume hi hw hwh hh hR hRw) _)
  have H:=localized_single_average hlam hmu θ s B hB D K hD hK
  have hDK:D*K≤ENNReal.ofReal (576*deepWidth^2*δ):=by
    unfold D K lam mu
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have he:36*δ*w⁻¹*(τ/w)*(8*deepWidth^2*w*τ)=288*deepWidth^2*δ*(τ^2/w):=by
      field_simp [hw.ne'];ring
    rw [he]
    calc
      _≤(288*deepWidth^2*δ)*2:=mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hw).mpr hh) (by positivity)
      _=_:=by ring
  have hmass:ENNReal.ofReal (lam*mu*localizerMass2)≤
      ENNReal.ofReal (4*mu*lam)*ENNReal.ofReal ((1+localizerMass2)/2):=by
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg (mul_pos hlam hmu).le localizerMass2_nonneg,mul_pos hlam hmu]
  apply (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr (by positivity:0<4*mu*lam)).ne'
      ENNReal.ofReal_ne_top).mp
  refine H.trans ?_
  calc
    _≤ENNReal.ofReal (576*deepWidth^2*δ)*
      (ENNReal.ofReal (4*mu*lam)*ENNReal.ofReal ((1+localizerMass2)/2))*energy volume s.inverse:=
      mul_le_mul_right' (mul_le_mul' hDK hmass) _
    _=_:=by
      unfold sectorSingleConstant
      have he:ENNReal.ofReal (576*deepWidth^2*δ)*
        (ENNReal.ofReal (4*mu*lam)*ENNReal.ofReal ((1+localizerMass2)/2))=
          ENNReal.ofReal (4*mu*lam)*ENNReal.ofReal (288*deepWidth^2*(1+localizerMass2)*δ):=by
        rw [←ENNReal.ofReal_mul (by positivity:0≤4*mu*lam),←ENNReal.ofReal_mul (by positivity:0≤576*deepWidth^2*δ),
          ←ENNReal.ofReal_mul (by positivity:0≤4*mu*lam)]
        congr 1;ring
      rw [he,mul_assoc]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AngularSpectrum -/

namespace PlanarFourier
open MeasureTheory Set Finset R210.Actual
open scoped Classical ENNReal Pointwise BigOperators
open Filter
noncomputable section
set_option maxHeartbeats 2200000

def sectorSpectrum (s:Spectrum)(h:ℕ)(i:Fin (2^h)):Spectrum:=⟨
  (angularSector h i.val).indicator s.fn,
  s.meas.indicator (angularSector_measurable _ _),
  s.int.indicator (angularSector_measurable _ _),
  by
    obtain ⟨C,hC⟩:=s.bound
    exact ⟨C,fun ξ=>by
      by_cases hξ:ξ∈angularSector h i.val
      · simpa [hξ] using hC ξ
      · simpa [hξ] using (norm_nonneg (s ξ)).trans (hC ξ)⟩⟩
lemma sectorSpectrum_apply (s:Spectrum)(h:ℕ)(i:Fin (2^h))(ξ:E):
    sectorSpectrum s h i ξ=if angularRank h ξ=i.val then s ξ else 0:=by
  by_cases hh:angularRank h ξ=i.val <;> simp [sectorSpectrum,angularSector,hh]
lemma sectorSpectrum_support (s:Spectrum)(h:ℕ)(i:Fin (2^h)){R w:ℝ}
    (hs:∀ξ,¬ (R≤‖ξ‖∧‖ξ‖≤R+w)→s ξ=0):
    ∀ξ∉closedAngularSector h i.val R w,sectorSpectrum s h i ξ=0:=by
  intro ξ hξ
  rw [sectorSpectrum_apply]
  split_ifs with H
  · apply hs
    intro hn
    exact hξ (sector_mem_closure H hn)
  · rfl
lemma sectorSpectrum_sum (s:Spectrum)(h:ℕ)(ξ:E):
    (∑i:Fin (2^h),sectorSpectrum s h i ξ)=s ξ:=by
  let k:Fin (2^h):=⟨angularRank h ξ,angularRank_lt h ξ⟩
  rw [Finset.sum_eq_single k]
  · rw [sectorSpectrum_apply,if_pos rfl]
  · intro i hi hne
    exact (sectorSpectrum_apply s h i ξ).trans (if_neg (fun h=>hne (Fin.ext h.symm)))
  · simp
lemma sectorSpectrum_energy_point (s:Spectrum)(h:ℕ)(ξ:E):
    (∑i:Fin (2^h),‖sectorSpectrum s h i ξ‖^2)=‖s ξ‖^2:=by
  let k:Fin (2^h):=⟨angularRank h ξ,angularRank_lt h ξ⟩
  rw [Finset.sum_eq_single k]
  · rw [sectorSpectrum_apply,if_pos rfl]
  · intro i hi hne
    rw [sectorSpectrum_apply,if_neg (fun h=>hne (Fin.ext h.symm)),norm_zero]
    norm_num
  · simp

lemma spectrum_sum_inverse (s:Spectrum)(h:ℕ)(x:E):
    (∑i:Fin (2^h),(sectorSpectrum s h i).inverse x)=s.inverse x:=by
  rw [←sumSpectrum_inverse]
  exact congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall (sectorSpectrum_sum s h))) x
lemma spectrum_sector_energy (s:Spectrum)(h:ℕ):
    (∑i:Fin (2^h),energy volume (sectorSpectrum s h i).inverse)=energy volume s.inverse:=by
  simp_rw [spectrum_energy]
  unfold energy
  rw [←lintegral_finset_sum _ (fun i _=>((sectorSpectrum s h i).meas.norm.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr
  intro ξ
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _),sectorSpectrum_energy_point]

lemma sectorSpectrum_refine (s:Spectrum)(h:ℕ)(i:Fin (2^h))(ξ:E):
    (∑b:Fin 2,sectorSpectrum s (h+1) ((angularChildren h) (i,b)) ξ)=sectorSpectrum s h i ξ:=by
  let k:=angularRank (h+1) ξ
  have hk:k<2^(h+1):=angularRank_lt _ _
  have hp:k/2=angularRank h ξ:=angular_floor_parent h ξ
  rw [Fin.sum_univ_two,sectorSpectrum_apply,sectorSpectrum_apply,sectorSpectrum_apply]
  change (if k=2*i.val+0 then s ξ else 0)+(if k=2*i.val+1 then s ξ else 0)=_
  rw [←hp]
  by_cases hh:k/2=i.val
  · have ha:k=2*i.val∨k=2*i.val+1:=by omega
    rcases ha with ha|ha
    · simp [ha,hh]
    · have HH:(2*i.val+1)/2=i.val:=by omega
      simp [ha,HH]
  · have ha:k≠2*i.val:=by omega
    have hb:k≠2*i.val+1:=by omega
    simp [ha,hb,hh]
lemma sectorInverse_refine (s:Spectrum)(h:ℕ)(i:Fin (2^h))(x:E):
    (∑b:Fin 2,(sectorSpectrum s (h+1) ((angularChildren h) (i,b))).inverse x)=
      (sectorSpectrum s h i).inverse x:=by
  rw [←sumSpectrum_inverse]
  exact congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall (sectorSpectrum_refine s h i))) x

def angularDepth (j:ℕ):ℕ:=j/2
lemma depth_uncertainty (j h:ℕ)(hh:h≤angularDepth j):meshStep j≤ (angularScale h)^2:=by
  have H:2*h≤j:=by unfold angularDepth at hh;omega
  unfold meshStep angularScale
  rw [inv_pow,←pow_mul]
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)
lemma deepest_uncertainty (j:ℕ):(angularScale (angularDepth j))^2≤2*meshStep j:=by
  let h:=angularDepth j
  have H:j≤2*h+1:=by dsimp [h,angularDepth];omega
  have H':2*h≤j:=by dsimp [h,angularDepth];omega
  have he:j=2*h∨j=2*h+1:=by omega
  change (angularScale h)^2≤2*meshStep j
  unfold angularScale meshStep
  rw [inv_pow,←pow_mul,show h*2=2*h by omega]
  rcases he with he|he
  · rw [he]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [he,pow_succ,mul_inv]
    have he1:(2:ℝ)*(2:ℝ)⁻¹=1:=by norm_num
    rw [mul_left_comm,he1,mul_one]

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.polarPoint_zero
#print axioms PlanarFourier.polarPoint_one
#print axioms PlanarFourier.polarPoint_continuous
#print axioms PlanarFourier.norm_polarPoint
#print axioms PlanarFourier.polarPoint_tac
#print axioms PlanarFourier.polarPoint_det
#print axioms PlanarFourier.polarPoint_sign
#print axioms PlanarFourier.closedAngularSector_compact
#print axioms PlanarFourier.closedAngularSector_measurable
#print axioms PlanarFourier.sector_mem_closure
#print axioms PlanarFourier.closedSector_witness
#print axioms PlanarFourier.signed_polar_norm
#print axioms PlanarFourier.signed_polar_tac
#print axioms PlanarFourier.signed_polar_det
#print axioms PlanarFourier.supportBox_norm
#print axioms PlanarFourier.supportBox_compact
#print axioms PlanarFourier.thickAngularSector_measurable
#print axioms PlanarFourier.angularScale_le_one
#print axioms PlanarFourier.angular_arc_bounds
#print axioms PlanarFourier.angularCenter_mem
#print axioms PlanarFourier.arc_distance_bounds
#print axioms PlanarFourier.sector_tac_bound
#print axioms PlanarFourier.sector_det_lower
#print axioms PlanarFourier.sector_norm_bounds
#print axioms PlanarFourier.thick_shift_bounds
#print axioms PlanarFourier.thick_radius_stability
#print axioms PlanarFourier.thick_det_stability
#print axioms PlanarFourier.deepWidth_pos
#print axioms PlanarFourier.deep_coord_abs
#print axioms PlanarFourier.deepestFrequency_volume
#print axioms PlanarFourier.deep_thick_support_volume
#print axioms PlanarFourier.grid_mesh_inverse
#print axioms PlanarFourier.grid_rect_sides
#print axioms PlanarFourier.localized_sector_support
#print axioms PlanarFourier.spectralEnergyReal_nonneg
#print axioms PlanarFourier.spectrum_energy_ofReal
#print axioms PlanarFourier.eRoot_ofReal
#print axioms PlanarFourier.spectrum_root_product_le_sum
#print axioms PlanarFourier.sectorBilinearConstant_pos
#print axioms PlanarFourier.actual_sparse_separated_sector
#print axioms PlanarFourier.spectral_bound_of_support
#print axioms PlanarFourier.localized_single_average
#print axioms PlanarFourier.sectorSingleConstant_pos
#print axioms PlanarFourier.actual_sparse_deep_sector
#print axioms PlanarFourier.sectorSpectrum_apply
#print axioms PlanarFourier.sectorSpectrum_support
#print axioms PlanarFourier.sectorSpectrum_sum
#print axioms PlanarFourier.sectorSpectrum_energy_point
#print axioms PlanarFourier.spectrum_sum_inverse
#print axioms PlanarFourier.spectrum_sector_energy
#print axioms PlanarFourier.sectorSpectrum_refine
#print axioms PlanarFourier.sectorInverse_refine
#print axioms PlanarFourier.depth_uncertainty
#print axioms PlanarFourier.deepest_uncertainty
