import R136.BVAxialLeftProfile
import R136.Blowup
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2200000

def dyadicRadius (k:ℕ):ℝ:=((2:ℝ)⁻¹)^k
lemma dyadicRadius_pos (k:ℕ):0<dyadicRadius k:=by unfold dyadicRadius;positivity
lemma dyadicRadius_tends:Tendsto dyadicRadius atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma globalMonotone_profile_localIntegrable {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (e:BVSpace d):
    LocallyIntegrable (fun x=>F (@inner ℝ _ _ e x)) volume:=by
  rw [locallyIntegrable_iff]
  intro K hK
  have hC:Continuous (fun x:BVSpace d=>@inner ℝ _ _ e x):=continuous_const.inner continuous_id
  obtain ⟨B,hB⟩:=(hK.image hC).isBounded.exists_norm_le
  have hM:∀ x∈K,‖F (@inner ℝ _ _ e x)‖  ≤  max |F (-B)| |F B| :=by
    intro x hx
    have H:|@inner ℝ _ _ e x| ≤ B:=by simpa [Real.norm_eq_abs] using hB _ ⟨x,hx,rfl⟩
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨(neg_le_neg (le_max_left |F (-B)| |F B|)).trans ((neg_abs_le _).trans (hF (abs_le.mp H).1)),
      (hF (abs_le.mp H).2).trans ((le_abs_self _).trans (le_max_right _ _))⟩
  letI:IsFiniteMeasure (volume.restrict K):=⟨by simpa using hK.measure_lt_top (μ:=volume)⟩
  apply (integrable_const (max |F (-B)| |F B|)).mono' ((hF.measurable.comp hC.measurable).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) hK.measurableSet] with x hx
  exact hM x hx

lemma positive_open_ae_point {d:ℕ} {S D:Set (BVSpace d)} (hS:IsOpen S) (hne:S.Nonempty) (hSD:S⊆D)
    {p:BVSpace d→Prop} (hp:∀ᵐ x ∂volume.restrict D,p x):∃ x∈S,p x:=by
  have hp':∀ᵐ x ∂volume.restrict S,p x:=ae_mono (Measure.restrict_mono hSD (le_refl _)) hp
  have hx:∀ᵐ x ∂volume.restrict S,x∈S:=ae_restrict_mem hS.measurableSet
  haveI:NeBot (ae (volume.restrict S)):=by
    rw [ae_neBot]
    intro h
    have H:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
    simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at H
    exact (hS.measure_pos volume hne).ne' H
  exact (hx.and hp').exists

lemma shifted_profile_nonconstant {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F)
    (e:BVSpace d) (he:‖e‖=1) {a b c ε t ρ l:ℝ} (hε:0<ε) (ht:t∈Ioo a b)
    (hρ:0< ρ) (hρb:t+ρ< b) (hl:F t< l)
    (htouch:c-ε/(t-a)=F t) (hsupp:∀ z∈Ioc a b,c-ε/(z-a)  ≤  F z):
    ¬∃ K:ℝ,(fun x=>min (F (@inner ℝ _ _ e x)) l)=ᵐ[volume.restrict (ball (t•e) ρ)] fun _=>K:=by
  intro H
  obtain ⟨K,hK⟩:=H
  let D:=ball (t•e) ρ
  let DL:=D∩{x:BVSpace d|@inner ℝ _ _ e x< t}
  let DR:=D∩{x:BVSpace d|t< @inner ℝ _ _ e x ∧ @inner ℝ _ _ e x< b}
  have hDL:IsOpen DL:=isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have hDR:IsOpen DR:=by
    change IsOpen (D ∩ ({x:BVSpace d|t< @inner ℝ _ _ e x} ∩ {x:BVSpace d|@inner ℝ _ _ e x< b}))
    exact isOpen_ball.inter ((isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const))
  have hdist(z:ℝ):dist (z•e) (t•e)=|z-t|:=by rw [dist_eq_norm,←sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
  have hDLne:DL.Nonempty:=by
    refine ⟨(t-ρ/2)•e,?_,?_⟩
    · change dist ((t-ρ/2)•e) (t•e)< ρ
      rw [hdist];rw [abs_lt];constructor <;> linarith
    · change @inner ℝ _ _ e ((t-ρ/2)•e)< t
      rw [axial_point_coord e he];linarith
  have hDRne:DR.Nonempty:=by
    refine ⟨(t+ρ/2)•e,?_,?_⟩
    · change dist ((t+ρ/2)•e) (t•e)< ρ
      rw [hdist,abs_lt];constructor <;> linarith
    · change t< @inner ℝ _ _ e ((t+ρ/2)•e) ∧ @inner ℝ _ _ e ((t+ρ/2)•e)< b
      rw [axial_point_coord e he];constructor <;> linarith
  obtain ⟨x,hx,hxK⟩:=positive_open_ae_point hDL hDLne inter_subset_left hK
  obtain ⟨y,hy,hyK⟩:=positive_open_ae_point hDR hDRne inter_subset_left hK
  have hlow:K  ≤  F t:=by
    change min (F (@inner ℝ _ _ e x)) l=K at hxK
    rw [←hxK]
    exact (min_le_left _ _).trans (hF hx.2.le)
  have hyI:@inner ℝ _ _ e y∈Ioc a b:=⟨ht.1.trans hy.2.1,hy.2.2.le⟩
  have hstrict:F t<F (@inner ℝ _ _ e y):=by
    have Hdiv:ε/(@inner ℝ _ _ e y-a)<ε/(t-a):=div_lt_div_of_pos_left hε (sub_pos.mpr ht.1) (by linarith [hy.2.1])
    linarith [hsupp _ hyI]
  have hh:F t< min (F (@inner ℝ _ _ e y)) l:=lt_min hstrict hl
  change min (F (@inner ℝ _ _ e y)) l=K at hyK
  linarith

/-- An actual dyadic shifted-ball witness and a local truncation which cannot
be constant, from a nonconstant left-continuous monotone axial profile. -/
theorem shifted_profile_witness {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (hLeft:∀ t,ContinuousWithinAt F (Iic t) t)
    (e:BVSpace d) (he:‖e‖=1) {α R:ℝ} (hα:0<α) (hR:0< R)
    (hnc:∃ t b:ℝ,t∈Ioo (-R) R ∧ b∈Ioo (-R) R ∧ F t<F b):
    ∃ (k:ℕ) (t l:ℝ),let s:=dyadicRadius k;let y₀:=t•e;let z:=y₀+(s*α/2)•e;
      t∈Ioo (-R) R ∧ F t< l ∧ l< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s ∧
      ball z s⊆ball 0 R ∧ ball y₀ (s*α/2)⊆ball 0 R ∧
      (∀ y∈ball y₀ (s*α/2),dist z y ≤ α*s ∧ ball y (4*s)⊆ball 0 R) ∧
      ¬∃ K:ℝ,(fun x=>min (F (@inner ℝ _ _ e x)) l)=ᵐ[volume.restrict (ball y₀ (s*α/2))]fun _=>K:=by
  obtain ⟨t₁,b,ht₁,hb,hjump⟩:=hnc
  have htb:t₁< b:=lt_of_not_ge (fun hh=>hjump.not_le (hF hh))
  obtain ⟨a,ha,hate⟩:=exists_between ht₁.1
  have haR:a∈Ioo (-R) R:=⟨ha,hate.trans ht₁.2⟩
  obtain ⟨ε,c,t,hε,ht,htouch,hsupp,_,hderpos⟩:=smooth_lower_support hate htb (hF.monotoneOn _)
    (fun t _=>hLeft t) ⟨F a,fun z hz=>hF hz.1.le⟩ hjump
  have htR:t∈Ioo (-R) R:=⟨ha.trans ht.1,ht.2.trans hb.2⟩
  let A:=α*(ε/(t-a)^2)/2
  let C:=(2*ε/(t-a)^3)*(α/2+1)^2
  have hA:0<A:=by dsimp [A];positivity
  have hC:0 ≤ C:=by have H:0 < t-a:=sub_pos.mpr ht.1;dsimp [C];positivity
  let δ:=min (min ((t-a)/2) (b-t)/(α/2+1)) (min ((R-|t|)/(α/2+4)) (A/(2*(C+1))))
  have hδ:0<δ:=by
    dsimp [δ]
    exact lt_min (div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) (by positivity))
      (lt_min (div_pos (sub_pos.mpr (abs_lt.mpr htR)) (by positivity)) (by positivity))
  obtain ⟨k,hk⟩:=(dyadicRadius_tends.eventually (Iio_mem_nhds hδ)).exists
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  have hsmall:s*(α/2+1) ≤ min ((t-a)/2) (b-t):=by
    exact ((lt_div_iff₀ (by positivity:0<α/2+1)).mp (hk.trans_le (min_le_left _ _))).le
  have hspace:|t|+(α/2+4)*s< R:=by
    have H:=hk.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have H':s*(α/2+4)< R-|t|:=(lt_div_iff₀ (by positivity:0<α/2+4)).mp H
    linarith
  have herr:s*C<A/2:=by
    have H:=hk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have H':s*(2*(C+1))<A:=(lt_div_iff₀ (by positivity:0<2*(C+1))).mp H
    nlinarith
  let y₀:=t•e
  let z:=y₀+(s*α/2)•e
  let ρ:=s*α/2
  have hρ:0< ρ:=by dsimp [ρ];positivity
  have hρb:t+ρ< b:=by
    have H:=hsmall.trans (min_le_right _ _)
    dsimp [ρ];nlinarith
  have hy₀:‖y₀‖=|t|:=by rw [norm_smul,he,mul_one,Real.norm_eq_abs]
  have hz:dist z y₀=ρ:=by dsimp [z,ρ];rw [dist_eq_norm,add_sub_cancel_left,norm_smul,he,mul_one,Real.norm_eq_abs,abs_of_pos hρ]
  have hzsub:ball z s⊆ball (0:BVSpace d) R:=by
    intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x z 0
    have H':=dist_triangle z y₀ 0
    simp only [hz,dist_zero_right,hy₀] at H'
    simp only [dist_zero_right] at H
    have hx':dist x z< s:=hx
    dsimp [ρ] at H'
    linarith
  have hDsub:ball y₀ ρ⊆ball (0:BVSpace d) R:=by
    intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x y₀ 0
    simp only [dist_zero_right,hy₀] at H
    have hx':dist x y₀< ρ:=hx
    dsimp [ρ] at hx';linarith
  have hL:=globalMonotone_profile_localIntegrable F hF e
  have hInt:IntegrableOn (fun x=>F (@inner ℝ _ _ x e)) (ball z s) volume:=by
    simpa only [real_inner_comm] using localIntegrable_ball hL z s
  have hycoord:@inner ℝ _ _ y₀ e=t:=by rw [real_inner_comm,axial_point_coord e he]
  have H:=shifted_ball_avg_lower_bound (F:=F) (a:=a) (b:=b) (c:=c) (ε:=ε) (α:=α) (s:=s) (e:=e) (y₀:=y₀) he hα hs hε
    (by rwa [hycoord]) (by rwa [hycoord]) hsupp (by rwa [hycoord]) hInt
  rw [hycoord] at H
  have havg:F t< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
    have H':F t+s*A-C*s^2 ≤ ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by
      rw [show F t+s*A-C*s^2=F t+1/2*s*α*(ε/(t-a)^2)-C*s^2 by dsimp [A];ring]
      simpa only [C,z,real_inner_comm] using H
    have HH:0< s*(A-C*s):=mul_pos hs (by linarith)
    nlinarith
  let l:=(F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2
  have hl:F t< l:=by change F t < (F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2;linarith
  have hla:l< ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s:=by change (F t+ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s)/2 < ballAvg (fun x=>F (@inner ℝ _ _ e x)) z s;linarith
  refine ⟨k,t,l,htR,hl,hla,hzsub,hDsub,?_,shifted_profile_nonconstant F hF e he hε ht hρ hρb hl htouch hsupp⟩
  intro y hy
  change y∈ball y₀ ρ at hy
  have hy':dist y y₀< ρ:=hy
  constructor
  · have H:=dist_triangle z y₀ y
    rw [hz,dist_comm y₀ y] at H
    dsimp [ρ] at H hy';linarith
  · intro x hx
    rw [mem_ball,dist_zero_right]
    have H:=dist_triangle x y 0
    have H':=dist_triangle y y₀ 0
    simp only [dist_zero_right,hy₀] at H'
    simp only [dist_zero_right] at H
    have hx':dist x y<4*s:=hx
    dsimp [ρ] at hy';linarith

end
end R136
