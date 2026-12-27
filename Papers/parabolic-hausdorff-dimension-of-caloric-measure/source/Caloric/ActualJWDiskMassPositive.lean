import Caloric.ActualJWInfinityEnergyScaling
import Caloric.ActualJWGreenBoundary
import Caloric.ActualJWExteriorHarmonic
import Mathlib.Analysis.Complex.AbsMax
/-! Strict positive actual equilibrium mass of every separated
positive-radius disk. If its mass were zero, the log potential
would be harmonic across the whole disk. A true positive-capacity
disk contains an equilibrium equality point. The resulting
nonnegative Green potential would have a zero inside the
connected complement of the remaining disks, hence would vanish
there by the genuine complex maximum-modulus principle on local
holomorphic primitives. Its true logarithmic growth at infinity
contradicts this. Source-only. -/
noncomputable section
open scoped Classical ENNReal Topology
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex
open InnerProductSpace

theorem jw_closedDisk_positive_capacity (c:ℂ){r:ℝ}(hr:0<r):
    0<jwLogCapacity (closedBall c r):=by
  let d:=min (r/2) (1/2:ℝ)
  have hd:0<d:=lt_min (by positivity) (by norm_num)
  have hd1:d≤1:=(min_le_right _ _).trans (by norm_num)
  have hdR:d≤r:=(min_le_left _ _).trans (by linarith)
  let A:=jwAffineHomeomorph d c hd.ne'
  have hSeg:(jwSegment 0).Nonempty:=⟨0,⟨0,by norm_num,by simp⟩⟩
  have hCap:jwLogCapacity (A '' jwSegment 0)=d*jwLogCapacity (jwSegment 0):=
    jwLogCapacity_affine_contraction _ (jwSegment_compact 0) hSeg
      (jwSegment_diameter_one 0) d c hd hd1
  have hPos:0<jwLogCapacity (A '' jwSegment 0):=by
    rw [hCap];exact mul_pos hd (jwSegment_positive_capacity 0)
  apply hPos.trans_le (jwLogCapacity_mono_actual ?_)
  rintro w ⟨z,⟨t,ht,rfl⟩,rfl⟩
  rw [mem_closedBall,dist_eq_norm]
  change ‖d•((0+t:ℝ):ℂ)+c-c‖≤r
  rw [add_sub_cancel_right,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos hd,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact (mul_le_mul_of_nonneg_left ht.2 hd.le).trans (by simpa using hdR)

theorem jw_green_zero_eventually (μ:Measure ℂ)[IsFiniteMeasure μ]
    {G:Set ℂ}(hG:IsCompact G)(γ:ℝ)
    (hNonneg:∀z∉G,0≤jwExteriorPotential μ G z+γ)
    {x:ℂ}(hx:x∉G)(hZero:jwExteriorPotential μ G x+γ=0):
    ∀ᶠ z in 𝓝 x,jwExteriorPotential μ G z+γ=0:=by
  obtain ⟨F,hF,hEq⟩:=jwExteriorPotential_local_primitive μ hG hx
  let f:ℂ→ℂ:=fun z=>Complex.exp (-F z)
  have hD:∀ᶠz in 𝓝 x,DifferentiableAt ℂ f z:=
    hF.eventually_analyticAt.mono fun z hz=>
      hz.differentiableAt.neg.cexp
  have hX:jwExteriorPotential μ G x=(F x).re:=hEq.eq_of_nhds
  have hMax:IsLocalMax (norm∘f) x:=by
    filter_upwards [hG.isClosed.isOpen_compl.mem_nhds hx,hEq] with z hz hZ
    have h:=hNonneg z hz
    change ‖Complex.exp (-F z)‖≤‖Complex.exp (-F x)‖
    rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,Complex.neg_re]
    apply Real.exp_le_exp.mpr
    change jwExteriorPotential μ G z=(F z).re at hZ
    rw [hZ] at h
    rw [hX] at hZero
    linarith
  have hEqf:=Complex.eventually_eq_of_isLocalMax_norm hD hMax
  filter_upwards [hEqf,hEq] with z hz hZ
  have h:=congrArg norm hz
  change ‖Complex.exp (-F z)‖=‖Complex.exp (-F x)‖ at h
  rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,Complex.neg_re] at h
  have hh:=Real.exp_injective h
  change jwExteriorPotential μ G z=(F z).re at hZ
  rw [hZ]
  rw [hX] at hZero
  linarith

theorem jw_green_far_positive (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {G:Set ℂ}(hG:IsCompact G)(hSupp:μ Gᶜ=0){γ:ℝ}(hγ:0≤γ):
    ∃z∉G,0<jwExteriorPotential μ G z+γ:=by
  obtain ⟨R,hR,hBound⟩:=hG.isBounded.exists_pos_norm_lt
  let z:ℂ:=((R+2:ℝ):ℂ)
  have hZ:‖z‖=R+2:=by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hz:z∉G:=fun h=>by linarith [hBound z h]
  let ν:=μ.restrict G
  have hν:ν=μ:=Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hSupp)
  have hInt:Integrable (jwExteriorLog z) ν:=jwExteriorLog_integrableOn μ hG hz
  have hPoint:∀ᵐa∂ν,Real.log 2≤jwExteriorLog z a:=by
    filter_upwards [ae_restrict_mem (μ:=μ) hG.measurableSet] with a ha
    unfold jwExteriorLog
    have h:=norm_add_le (z-a) a
    rw [sub_add_cancel,hZ] at h
    apply Real.log_le_log (by norm_num)
    linarith [hBound a ha]
  have hIntLo:=integral_mono_ae (integrable_const (Real.log 2)) hInt hPoint
  rw [integral_const] at hIntLo
  have hh:ν univ=1:=by rw [hν,measure_univ]
  have hLo:Real.log 2≤∫a,jwExteriorLog z a∂ν:=by
    simpa [Measure.real,hh] using hIntLo
  refine ⟨z,hz,?_⟩
  unfold jwExteriorPotential
  change 0<(∫a,jwExteriorLog z a∂ν)+γ
  linarith [Real.log_pos (by norm_num:1<(2:ℝ))]

theorem jw_green_positive_preconnected (μ:Measure ℂ)[IsProbabilityMeasure μ]
    {G:Set ℂ}(hG:IsCompact G)(hSupp:μ Gᶜ=0)(hConn:IsPreconnected Gᶜ)
    {γ:ℝ}(hγ:0≤γ)
    (hNonneg:∀z∉G,0≤jwExteriorPotential μ G z+γ):
    ∀x∉G,0<jwExteriorPotential μ G x+γ:=by
  let F:ℂ→ℝ:=fun z=>jwExteriorPotential μ G z+γ
  let U:=Gᶜ
  let Z:={x:ℂ|x∈U∧F x=0}
  let V:={x:ℂ|x∈U∧0<F x}
  have hO:IsOpen U:=hG.isClosed.isOpen_compl
  have hZ:IsOpen Z:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hxU:x∈U:=hx.1
    have hEv:=jw_green_zero_eventually μ hG γ hNonneg hxU hx.2
    filter_upwards [hO.mem_nhds hxU,hEv] with y hy h
    exact ⟨hy,h⟩
  have hV:IsOpen V:=by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hContinuity:ContinuousAt F x:=
      (jwExteriorGreen_harmonicAt μ hG (show x∉G from hx.1) γ).1.continuousAt
    have hP:∀ᶠy in 𝓝 x,0<F y:=
      (hContinuity.tendsto.eventually (Ioi_mem_nhds hx.2))
    filter_upwards [hO.mem_nhds hx.1,hP] with y hy h
    exact ⟨hy,h⟩
  have hCover:U⊆Z∪V:=by
    intro x hx
    rcases (hNonneg x hx).eq_or_lt with he|he
    · exact Or.inl ⟨hx,he.symm⟩
    · exact Or.inr ⟨hx,he⟩
  have hDis:U∩(Z∩V)=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (ne_of_gt hx.2.2.2) hx.2.1.2
  rcases (isPreconnected_iff_subset_of_disjoint.mp hConn) Z V hZ hV hCover hDis with h|h
  · obtain ⟨z,hz,hPos⟩:=jw_green_far_positive μ hG hSupp hγ
    exact ((ne_of_gt hPos) (h hz).2).elim
  · exact fun x hx=>(h hx).2

theorem jw_equilibrium_separated_disk_mass_positive
    {K G:Set ℂ}(hG:IsCompact G)(hRest:IsPreconnected Gᶜ)
    (c:ℂ){r:ℝ}(hr:0<r)
    (hK:K=closedBall c r∪G)(hSep:Disjoint (closedBall c r) G)
    (μ:Measure ℂ)[IsProbabilityMeasure μ](hSupp:μ Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K)(hFin:jwLogEnergy μ≠∞)
    (hDiam:∀x∈K,∀a∈K,‖x-a‖≤1):
    0<μ (closedBall c r):=by
  let A:=closedBall c r
  have hKc:IsCompact K:=by rw [hK];exact (isCompact_closedBall c r).union hG
  have hA:A⊆K:=by rw [hK];exact subset_union_left
  have hGK:G⊆K:=by rw [hK];exact subset_union_right
  by_contra! hNo
  have hZA:μ A=0:=le_antisymm hNo bot_le
  have hSuppG:μ Gᶜ=0:=by
    apply measure_mono_null (t:=A∪Kᶜ)
    · intro x hx
      by_cases hh:x∈A
      · exact Or.inl hh
      · exact Or.inr (by rw [hK];exact fun hz=>hz.elim hh hx)
    · exact measure_union_null hZA hSupp
  let γ:ℝ:=(jwLogEnergy μ).toReal
  have hGKRestr:μ.restrict G=μ.restrict K:=by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hSuppG),
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hSupp)]
  have hPot:∀z,jwExteriorPotential μ G z=jwExteriorPotential μ K z:=by
    intro z;unfold jwExteriorPotential;rw [hGKRestr]
  have hNonneg:∀z∉G,0≤jwExteriorPotential μ G z+γ:=by
    intro z hz
    by_cases hzK:z∈K
    · have hSplit:=jw_exterior_logPotential_split μ hG hSuppG hz
      have hCorr:0≤∫a in G,max 0 (jwExteriorLog z a)∂μ:=
        integral_nonneg (fun a=>le_max_left _ _)
      have hCap:=jw_equilibrium_potential_cap_carrier hKc μ hSupp hMin hFin hDiam z hzK
      have hReal:=ENNReal.toReal_mono hFin hCap
      unfold γ
      linarith
    · rw [hPot]
      exact jw_equilibrium_green_nonnegative hKc μ hSupp hMin hFin z hzK
  have hEq:∃x∈A,jwLogPotential μ x=jwLogEnergy μ:=by
    by_contra! hNoEq
    have hZ:=jw_equilibrium_nonEquality_compact_capacity_zero hKc μ hSupp hMin hFin hDiam
      (isCompact_closedBall c r) (nonempty_closedBall.mpr hr.le)
      (fun x hx=>⟨hA hx,hNoEq x hx⟩)
    exact (ne_of_gt (jw_closedDisk_positive_capacity c hr)) hZ
  obtain ⟨x,hx,hEqx⟩:=hEq
  have hxG:x∉G:=fun h=>Set.disjoint_left.mp hSep hx h
  have hSplit:=jw_exterior_logPotential_split μ hG hSuppG hxG
  have hCorr:=jw_positiveLog_correction_near μ hG hSuppG
    (z:=x) (x:=x) hxG (fun a ha=>hDiam x (hA hx) a (hGK ha))
  rw [sub_self,norm_zero] at hCorr
  rw [hEqx] at hSplit
  have hPos:=jw_green_positive_preconnected μ hG hSuppG hRest
    (γ:=γ) ENNReal.toReal_nonneg hNonneg x hxG
  unfold γ at hPos
  linarith

#print axioms jw_closedDisk_positive_capacity
#print axioms jw_green_zero_eventually
#print axioms jw_green_positive_preconnected
#print axioms jw_equilibrium_separated_disk_mass_positive
end Caloric.Actual
