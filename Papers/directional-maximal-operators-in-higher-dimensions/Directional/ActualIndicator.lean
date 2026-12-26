import Directional.TubeScaling
import Directional.GeometricRealization
namespace Directional
open MeasureTheory Set Metric Bornology
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def lineAverage (f:V→ℝ≥0∞) (x u:V) (t:ℝ):ℝ≥0∞:=
  (ENNReal.ofReal (2*t))⁻¹ * ∫⁻ s in Icc (-t) t, f (x+s•u)

def lineMax (S:Set V) (f:V→ℝ≥0∞) (x:V):ℝ≥0∞ :=
  ⨆ u:S, ⨆ t:{t:ℝ // 0<t}, lineAverage f x u.val t.val

def axisAllowed (S:Set V) (v:V):Prop:=
  ∃ u∈S,∃ b:ℝ,b≠0∧v=b•u

def tubeProper (P:ActualTube V):Prop:=
  0<‖P.displacement‖ ∧ 0<P.radius ∧ P.radius≤‖P.displacement‖

def tubeAverage (μ:Measure V) (f:V→ℝ≥0∞) (P:ActualTube V):ℝ≥0∞:=
  (μ (P.set 1))⁻¹ * ∫⁻ y in P.set 1, f y ∂μ

def tubeMax (μ:Measure V) (S:Set V) (f:V→ℝ≥0∞) (x:V):ℝ≥0∞:=
  ⨆ P:{P:ActualTube V // tubeProper P ∧ axisAllowed S P.displacement ∧ x∈P.set 1},
    tubeAverage μ f P.val

def ind (E:Set V):V→ℝ≥0∞:=E.indicator (fun _=>1)

lemma ind_of_mem {E:Set V} {x:V} (hx:x∈E):ind E x=1:=by
  classical
  exact indicator_of_mem hx _

lemma ind_ge (E:Set V) (x:V): 0 ≤ ind E x := zero_le _

lemma lineAverage_le (S:Set V) (f:V→ℝ≥0∞) (x:V) {u:V} (hu:u∈S)
    {t:ℝ} (ht:0<t):lineAverage f x u t≤lineMax S f x:=
  (le_iSup (fun t:{t:ℝ // 0<t}=>lineAverage f x u t.val) ⟨t,ht⟩).trans
    (le_iSup (fun u:S=>⨆ t:{t:ℝ // 0<t},lineAverage f x u.val t.val) ⟨u,hu⟩)

lemma actual_line_indicator_tube {S E:Set V} {x:V} {P:ActualTube V}
    {A:ℝ} (hA:1≤A) (hP:tubeProper P) (haxis:axisAllowed S P.displacement)
    (hx:x∈P.set A) (hPE:P.set 1⊆E):
    ENNReal.ofReal (1/(A+1))≤lineMax S (ind E) x:=by
  obtain ⟨u,hu,b,hb,hbv⟩:=haxis
  let v:=P.displacement
  have hv:v≠0:=norm_ne_zero_iff.mp hP.1.ne'
  let a:=axialParam v (x-P.center)
  have ha:|a|≤A/2:=hx.1
  let r:ℝ:=(A+1)*|b| /2
  have hbabs : 0 < |b| :=abs_pos.mpr hb
  have hr:0<r:=by dsimp [r];positivity
  let l:ℝ:= -b*a-|b| /2
  let t:ℝ:= -b*a+|b| /2
  have hI:Icc l t⊆Icc (-r) r:=by
    intro s hs
    have hsabs:|s+b*a| ≤|b| /2:=abs_le.mpr (by dsimp [l,t] at hs;constructor <;> linarith [hs.1,hs.2])
    have hbnd:|s| ≤|b| /2+|b| *(A/2):=by
      have H:=abs_sub (s+b*a) (b*a)
      rw [add_sub_cancel_right,abs_mul] at H
      exact H.trans (add_le_add hsabs (mul_le_mul_of_nonneg_left ha (abs_nonneg _)))
    exact abs_le.mp (hbnd.trans (by dsimp [r];ring_nf;exact le_rfl))
  have hcont:∀ s∈Icc l t,x+s•u∈E:=by
    intro s hs
    apply hPE
    change |axialParam v (x+s•u-P.center)|≤1/2 ∧ ‖transversePart v (x+s•u-P.center)‖≤P.radius
    have he:x+s•u-P.center=(x-P.center)+(s/b)•v:=by
      change _=(x-P.center)+(s/b)•P.displacement
      rw [hbv,smul_smul,div_mul_cancel₀ _ hb]
      abel
    rw [he,axialParam_add_smul hv,transversePart_add_smul hv]
    refine ⟨?_,hx.2⟩
    change |a+s/b| ≤1/2
    have hsabs:|s+b*a| ≤|b| /2:=abs_le.mpr (by dsimp [l,t] at hs;constructor <;> linarith [hs.1,hs.2])
    rw [show a+s/b=(s+b*a)/b by field_simp [hb] <;> ring,abs_div]
    exact (div_le_iff₀ hbabs).mpr (by linarith)
  have hmono:volume (Icc l t)≤∫⁻ s in Icc (-r) r,ind E (x+s•u):=by
    calc
      volume (Icc l t)=∫⁻ s in Icc l t,(1:ℝ≥0∞):=by simp [setLIntegral_const]
      _=∫⁻ s in Icc l t, ind E (x+s•u):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Icc:MeasurableSet (Icc l t))] with s hs
        rw [ind_of_mem (hcont s hs)]
      _≤_:=lintegral_mono_set hI
  rw [Real.volume_Icc,show t-l=|b| by dsimp [t,l];ring] at hmono
  refine le_trans ?_ (lineAverage_le S (ind E) x hu hr)
  unfold lineAverage
  have H:=mul_le_mul_left' hmono (ENNReal.ofReal (2*r))⁻¹
  have he:ENNReal.ofReal (1/(A+1))=(ENNReal.ofReal (2*r))⁻¹*ENNReal.ofReal |b|:=by
    rw [←ENNReal.div_eq_inv_mul,←ENNReal.ofReal_div_of_pos (by positivity:0<2*r)]
    congr 1
    dsimp [r]
    field_simp [hbabs.ne',show A+1≠0 by linarith]
    <;> ring
  rw [he]
  exact H

def extendTube (P:ActualTube V) (A:ℝ):ActualTube V:=
  ⟨P.center,A•P.displacement,P.radius⟩

lemma extendTube_set {P:ActualTube V} {A:ℝ} (hA:0<A): (extendTube P A).set 1=P.set A:=by
  have hf (w:V):axialParam (A•P.displacement) w=(axialParam P.displacement w)/A:=by
    unfold axialParam
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hA]
    by_cases hv:‖P.displacement‖=0
    · simp [hv]
    · field_simp [hA.ne',hv];ring
  have ht (w:V):transversePart (A•P.displacement) w=transversePart P.displacement w:=by
    simp only [transversePart,hf,smul_smul,div_mul_cancel₀ _ hA.ne']
  ext x
  change (|axialParam (A•P.displacement) (x-P.center)|≤1/2 ∧
    ‖transversePart (A•P.displacement) (x-P.center)‖≤P.radius)↔_
  rw [hf,ht,abs_div,abs_of_pos hA]
  change (|axialParam P.displacement (x-P.center)|/A≤1/2 ∧ _)↔
    (|axialParam P.displacement (x-P.center)|≤A/2 ∧ _)
  rw [div_le_iff₀ hA, show (1:ℝ)/2*A=A/2 by ring]

lemma extendTube_proper {P:ActualTube V} {A:ℝ} (hA:1≤A) (hP:tubeProper P):tubeProper (extendTube P A):=by
  have hpos:0<A:=by linarith
  change 0<‖A•P.displacement‖ ∧ 0<P.radius ∧ P.radius≤‖A•P.displacement‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
  exact ⟨mul_pos hpos hP.1,hP.2.1,hP.2.2.trans (le_mul_of_one_le_left hP.1.le hA)⟩

lemma extendTube_axis {S:Set V} {P:ActualTube V} {A:ℝ} (hA:1≤A) (hP:axisAllowed S P.displacement):
    axisAllowed S (extendTube P A).displacement:=by
  obtain ⟨u,hu,b,hb,he⟩:=hP
  refine ⟨u,hu,A*b,mul_ne_zero (by linarith) hb,?_⟩
  change A•P.displacement=(A*b)•u
  rw [he,smul_smul]

lemma actual_tube_indicator_tube (μ:Measure V) [μ.IsAddHaarMeasure] {S E:Set V} {x:V}
    {P:ActualTube V} {A:ℝ} (hA:1≤A) (hP:tubeProper P) (haxis:axisAllowed S P.displacement)
    (hx:x∈P.set A) (hPE:P.set 1⊆E):
    ENNReal.ofReal (1/A)≤tubeMax μ S (ind E) x:=by
  have hA':0<A:=by linarith
  have hv:P.displacement≠0:=norm_ne_zero_iff.mp hP.1.ne'
  let Q:=extendTube P A
  have hQ:Q.set 1=P.set A:=extendTube_set hA'
  have hpos:0<μ.real (P.set 1):=by
    let P' :ActualTube V:=P
    -- Positivity requires nonzero length rather than the optional length-one floor.
    have hcore:(strictTube P.center P.displacement P.radius 1).Nonempty:=by
      refine ⟨P.center,?_⟩
      have H:=extended_segment_strict (c:=P.center) hv hP.2.1 (show |(0:ℝ)|<1/2 by norm_num)
      simpa using H
    have hμp:0<μ (strictTube P.center P.displacement P.radius 1):=
      (strictTube_open _ _ _ _).measure_pos μ hcore
    exact ENNReal.toReal_pos (hμp.trans_le (measure_mono (strictTube_subset _ _ _ _))).ne'
      ((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne
  have hpfin:μ (P.set 1)≠⊤:=((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne
  have hpnz:μ (P.set 1)≠0:=by intro h;change 0<(μ (P.set 1)).toReal at hpos;rw [h,ENNReal.toReal_zero] at hpos;exact (lt_irrefl _ hpos)
  have hPQ:P.set 1⊆Q.set 1:=by
    rw [hQ]
    intro z hz
    exact ⟨hz.1.trans (by linarith),hz.2⟩
  have H:μ (P.set 1)≤∫⁻ y in Q.set 1,ind E y ∂μ:=by
    calc
      μ (P.set 1)=∫⁻ y in P.set 1,(1:ℝ≥0∞) ∂μ:=by simp [setLIntegral_const]
      _=∫⁻ y in P.set 1,ind E y ∂μ:=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (circularTube_closed _ _ _ _).measurableSet] with y hy
        rw [ind_of_mem (hPE hy)]
      _≤_:=lintegral_mono_set hPQ
  have hQP:μ (Q.set 1)=ENNReal.ofReal A*μ (P.set 1):=by
    rw [hQ]
    exact actual_tube_volume_scaling μ hv _ hA'.le
  have hQA:ENNReal.ofReal (1/A)=(μ (Q.set 1))⁻¹*μ (P.set 1):=by
    rw [hQP,ENNReal.mul_inv, mul_assoc, ENNReal.inv_mul_cancel hpnz hpfin,mul_one,
      ENNReal.ofReal_div_of_pos hA',ENNReal.ofReal_one,one_div]
    · exact Or.inr hpfin
    · exact Or.inl ENNReal.ofReal_ne_top
  refine (hQA.le.trans (mul_le_mul_left' H _)).trans ?_
  exact le_iSup (fun P:{P:ActualTube V // tubeProper P ∧ axisAllowed S P.displacement ∧ x∈P.set 1}=>tubeAverage μ (ind E) P.val)
    ⟨Q,extendTube_proper hA hP,extendTube_axis hA haxis,by rw [hQ];exact hx⟩
end
end Directional
