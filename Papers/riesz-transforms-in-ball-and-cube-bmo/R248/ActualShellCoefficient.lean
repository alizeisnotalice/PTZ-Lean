import R248.ActualShellDerivativeBridge
import R248.ActualSphereShellBounds
import R248.ActualSphereConstants
import Mathlib.Analysis.Calculus.MeanValue

/-! Exact shell geometry, coefficient bounds and Lipschitz receiver, from
the actual spherical derivative bounds. -/
namespace R248.Actual
open Real MeasureTheory Filter Set
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def shellWindow (d:ℕ):Set ℝ:=Icc (1-8/Real.sqrt (d:ℝ)) (1+8/Real.sqrt (d:ℝ))

theorem shellWindow_mem_iff (d:ℕ) (s:ℝ):
    s∈shellWindow d ↔|s-1| ≤ 8/Real.sqrt (d:ℝ):=by
  unfold shellWindow
  rw [Set.mem_Icc,abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem shellWindow_radius_bounds {d:ℕ} (hd:256≤d) {s:ℝ} (hs:s∈shellWindow d):
    1/2≤s ∧ s≤2:=by
  have hD:(256:ℝ)≤d:=by exact_mod_cast hd
  have hR:16≤Real.sqrt (d:ℝ):=(Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hE:8/Real.sqrt (d:ℝ)≤1/2:=(div_le_iff₀ (Real.sqrt_pos.2 (by linarith))).mpr (by linarith)
  change 1-8/Real.sqrt (d:ℝ)≤s ∧ s≤1+8/Real.sqrt (d:ℝ) at hs
  exact ⟨by linarith [hs.1],by linarith [hs.2]⟩

theorem shellInterval_radial_bounds {ω r:ℝ} (hω:1≤ω) (hr:r∈shellInterval ω):
    1≤r ∧ r≤3/2:=by
  change 1+(1/1000:ℝ)/ω^2≤r ∧ r≤1+(2/1000:ℝ)/ω^2 at hr
  have hP:0≤(1/1000:ℝ)/ω^2:=by positivity
  have H: (2/1000:ℝ)/ω^2≤2/1000:=div_le_self (by norm_num) (one_le_pow₀ hω)
  exact ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem shellParameter_bounds {d:ℕ} (hd:256≤d) {ω s r:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2))
    (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (hr:r∈shellInterval ω):
    0<s/r ∧ s/r<1 ∧
      1/(2000*ω^2)≤1-s/r ∧ 1-s/r≤3/(1000*ω^2) ∧ 1/(d:ℝ)≤1-s/r:=by
  have hω0:0<ω:=by linarith
  have hω2:0<ω^2:=by positivity
  obtain ⟨hs0,hs1⟩:=shellWindow_radius_bounds hd hs
  obtain ⟨hr0,hr1⟩:=shellInterval_radial_bounds hω hr
  have hrp:0<r:=by linarith
  have hS:=((shellWindow_mem_iff d s).mp hs).trans hMargin
  have hD1: (3/4000:ℝ)/ω^2≤r-s:=by
    have H1:1+(1/1000:ℝ)/ω^2≤r:=hr.1
    have H2:= (abs_le.mp hS).2
    have H3:(3/4000:ℝ)/ω^2=(1/1000:ℝ)/ω^2-1/(4000*ω^2):=by ring
    rw [H3]
    linarith
  have hD2:r-s≤(9/4000:ℝ)/ω^2:=by
    have H1:r≤1+(2/1000:ℝ)/ω^2:=hr.2
    have H2: -(1/(4000*ω^2))≤s-1:=(abs_le.mp hS).1
    rw [show (9/4000:ℝ)/ω^2=(2/1000:ℝ)/ω^2+1/(4000*ω^2) by ring]
    linarith
  have hPos:0<r-s:=(div_pos (by norm_num : 0<(3/4000:ℝ)) hω2).trans_le hD1
  have hρ:0<s/r:=div_pos (by linarith) hrp
  have hρ1:s/r<1:=(div_lt_one hrp).mpr (by linarith)
  rw [show 1-s/r=(r-s)/r by field_simp [hrp.ne']]
  have hlo:1/(2000*ω^2)≤(r-s)/r:=by
    apply (le_div_iff₀ hrp).mpr
    calc
      _≤1/(2000*ω^2)*(3/2:ℝ):=mul_le_mul_of_nonneg_left hr1 (by positivity)
      _=(3/4000:ℝ)/ω^2:=by ring
      _≤_:=hD1
  have hhi:(r-s)/r≤3/(1000*ω^2):=by
    apply (div_le_iff₀ hrp).mpr
    calc
      _≤(9/4000:ℝ)/ω^2:=hD2
      _≤3/(1000*ω^2):=by
        rw [show 3/(1000*ω^2)=(3/1000:ℝ)/ω^2 by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hω2.le
      _≤_:=le_mul_of_one_le_right (by positivity) hr0
  exact ⟨hρ,hρ1,hlo,hhi,hD.trans hlo⟩

def shellCoeff {d:ℕ} (ω s:ℝ) (i j:Fin d):ℝ:=
  (sphereRieszConstant d*Real.sqrt (d:ℝ))*ω/s*∫ r in shellInterval ω,sphereAngularB ω (s/r) i j

theorem shellInterval_volume {ω:ℝ} (hω:1≤ω):
    volume.real (shellInterval ω)=(1/1000:ℝ)/ω^2:=by
  unfold shellInterval Measure.real
  rw [Real.volume_Icc,ENNReal.toReal_ofReal]
  · ring
  · have H:0≤(1/1000:ℝ)/ω^2:=by positivity
    rw [show 1+(2/1000:ℝ)/ω^2-(1+(1/1000:ℝ)/ω^2)=(1/1000:ℝ)/ω^2 by ring]
    exact H

theorem shellAngularB_contOn {d:ℕ} (hd:256≤d) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (i j:Fin d):
    ContinuousOn (fun r=>sphereAngularB ω (s/r) i j) (shellInterval ω):=by
  intro r hr
  obtain ⟨hρ,hρ1,_,_,_⟩:=shellParameter_bounds hd hω hMargin hD hs hr
  obtain ⟨B',hB,_⟩:=sphereAngularB_hasDeriv (by omega : 3≤d) hρ hρ1 ω i j
  have hRp:0<r:=by linarith [(shellInterval_radial_bounds hω hr).1]
  have HC:ContinuousAt (fun x:ℝ=>s/x) r:=continuousAt_const.div continuousAt_id hRp.ne'
  exact (hB.continuousAt.comp HC).continuousWithinAt

theorem shellAngularB_integrableOn {d:ℕ} (hd:256≤d) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (i j:Fin d):
    IntegrableOn (fun r=>sphereAngularB ω (s/r) i j) (shellInterval ω):=
  (shellAngularB_contOn hd hω hMargin hD hs i j).integrableOn_compact isCompact_Icc

theorem shellAngularB_integral_bounds {d:ℕ} (hd:256≤d) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) {i j:Fin d} (hij:i≠j):
    (3/1000:ℝ)/ω≤(∫ r in shellInterval ω,sphereAngularB ω (s/r) i j) ∧
      (∫ r in shellInterval ω,sphereAngularB ω (s/r) i j)≤(1/20:ℝ)/ω:=by
  have hω0:0<ω:=by linarith
  have hI:=shellAngularB_integrableOn hd hω hMargin hD hs i j
  let μ:Measure ℝ:=volume.restrict (shellInterval ω)
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  have H:∀ r∈shellInterval ω,3*ω≤sphereAngularB ω (s/r) i j ∧ sphereAngularB ω (s/r) i j≤50*ω:=by
    intro r hr
    obtain ⟨hρ,hρ1,hlo,hhi,hdh⟩:=shellParameter_bounds hd hω hMargin hD hs hr
    exact sphereAngular_shell_B (by omega) hρ hρ1 hω hlo hhi hdh i j hij
  have hA:∀ᵐ r∂μ,3*ω≤sphereAngularB ω (s/r) i j ∧ sphereAngularB ω (s/r) i j≤50*ω:=by
    filter_upwards [ae_restrict_mem (show MeasurableSet (shellInterval ω) from measurableSet_Icc)] with r hr
    exact H r hr
  have hLo:=integral_mono_ae (integrable_const (3*ω)) hI (hA.mono fun _ h=>h.1)
  have hHi:=integral_mono_ae hI (integrable_const (50*ω)) (hA.mono fun _ h=>h.2)
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,shellInterval_volume hω] at hLo hHi
  have e1:(1/1000:ℝ)/ω^2*(3*ω)=(3/1000:ℝ)/ω:=by field_simp [hω0.ne'];ring
  have e2:(1/1000:ℝ)/ω^2*(50*ω)=(1/20:ℝ)/ω:=by field_simp [hω0.ne'];ring
  rw [e1] at hLo
  rw [e2] at hHi
  exact ⟨hLo,hHi⟩

theorem shellCoeff_bounds {d:ℕ} (hd:256≤d) {ω s:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) {i j:Fin d} (hij:i≠j):
    1/2000≤shellCoeff ω s i j ∧ shellCoeff ω s i j≤3/10:=by
  let C:=sphereRieszConstant d*Real.sqrt (d:ℝ)
  have hC:=sphereRieszConstant_scaled_bounds (by omega : 2≤d)
  change 1/2≤C ∧ C≤3 at hC
  have hC0:0≤C:=by linarith [hC.1]
  have hω0:0<ω:=by linarith
  obtain ⟨hs0,hs1⟩:=shellWindow_radius_bounds hd hs
  have hsp:0<s:=by linarith
  obtain ⟨hB0,hB1⟩:=shellAngularB_integral_bounds hd hω hMargin hD hs hij
  let B:=∫ r in shellInterval ω,sphereAngularB ω (s/r) i j
  have hB:0≤B:=(div_nonneg (by norm_num) hω0.le).trans hB0
  have hCL:(1/4:ℝ)*ω≤C*ω/s:=by
    apply (le_div_iff₀ hsp).mpr
    calc
      _≤(1/4:ℝ)*ω*2:=mul_le_mul_of_nonneg_left hs1 (by positivity)
      _=(1/2:ℝ)*ω:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hC.1 hω0.le
  have hCU:C*ω/s≤6*ω:=by
    apply (div_le_iff₀ hsp).mpr
    calc
      _≤3*ω:=mul_le_mul_of_nonneg_right hC.2 hω0.le
      _=6*ω*(1/2:ℝ):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hs0 (by positivity)
  change 1/2000≤C*ω/s*B ∧ C*ω/s*B≤3/10
  constructor
  · calc
      _≤((1/4:ℝ)*ω)*((3/1000:ℝ)/ω):=by
        rw [show ((1/4:ℝ)*ω)*((3/1000:ℝ)/ω)=3/4000 by field_simp [hω0.ne'] <;> ring]
        norm_num
      _≤_:=mul_le_mul hCL hB0 (by positivity) (by positivity)
  · calc
      _≤6*ω*((1/20:ℝ)/ω):=mul_le_mul hCU hB1 hB (by positivity)
      _=_:=by field_simp [hω0.ne'] <;> ring

theorem shellAngularB_s_lipschitz {d:ℕ} (hd:256≤d) {ω s t r:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (ht:t∈shellWindow d) (hr:r∈shellInterval ω) (i j:Fin d):
    |sphereAngularB ω (s/r) i j-sphereAngularB ω (t/r) i j| ≤ 6000*Real.sqrt (d:ℝ)*ω^2*|s-t|:=by
  let F:=fun x=>sphereAngularB ω (x/r) i j
  have hr1:= (shellInterval_radial_bounds hω hr).1
  have hrp:0<r:=by linarith
  have hDeriv:∀ x∈shellWindow d,∃ D:ℝ,HasDerivAt F D x ∧ |D| ≤ 6000*Real.sqrt (d:ℝ)*ω^2:=by
    intro x hx
    obtain ⟨hρ,hρ1,hlo,hhi,hdh⟩:=shellParameter_bounds hd hω hMargin hD hx hr
    obtain ⟨D,hD',hB⟩:=sphereAngularB_hasDeriv (by omega:3≤d) hρ hρ1 ω i j
    have hGap:1/(d:ℝ)≤1-(x/r)^2:=hdh.trans (by nlinarith)
    have hPos:0<1-(x/r)^2:=by nlinarith
    have Hinv:(1-(x/r)^2)⁻¹≤2000*ω^2:=(inv_le_comm₀ hPos (by positivity)).mpr
      (by simpa only [one_div] using hlo.trans (by nlinarith : 1-x/r≤1-(x/r)^2))
    have hDb:|D| ≤ 6000*Real.sqrt (d:ℝ)*ω^2:=by
      refine (hB hGap).trans ?_
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left Hinv (by positivity : 0≤3*Real.sqrt (d:ℝ))).trans_eq (by ring)
    have H:=hD'.comp x ((hasDerivAt_id x).div_const r)
    refine ⟨D*(1/r),by simpa only [F,Function.comp_def] using H,?_⟩
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/r)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by rwa [div_le_one hrp])).trans hDb
  have H:=Convex.norm_image_sub_le_of_norm_deriv_le (f:=F) (s:=shellWindow d)
    (fun x hx=>(hDeriv x hx).choose_spec.1.differentiableAt)
    (fun x hx=>by rw [(hDeriv x hx).choose_spec.1.deriv,Real.norm_eq_abs];exact (hDeriv x hx).choose_spec.2)
    (convex_Icc _ _) ht hs
  simpa only [F,Real.norm_eq_abs] using H

theorem shellAngularB_integral_lipschitz {d:ℕ} (hd:256≤d) {ω s t:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (ht:t∈shellWindow d) (i j:Fin d):
    |(∫ r in shellInterval ω,sphereAngularB ω (s/r) i j)-
     (∫ r in shellInterval ω,sphereAngularB ω (t/r) i j)| ≤ 6*Real.sqrt (d:ℝ)*|s-t|:=by
  have hω0:0<ω:=by linarith
  have hIs:=shellAngularB_integrableOn hd hω hMargin hD hs i j
  have hIt:=shellAngularB_integrableOn hd hω hMargin hD ht i j
  let μ:Measure ℝ:=volume.restrict (shellInterval ω)
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  rw [←integral_sub hIs hIt,←Real.norm_eq_abs]
  have H:=norm_integral_le_of_norm_le (μ:=μ)
    (integrable_const (6000*Real.sqrt (d:ℝ)*ω^2*|s-t|))
    (f:=fun r=>sphereAngularB ω (s/r) i j-sphereAngularB ω (t/r) i j)
    (by
      filter_upwards [ae_restrict_mem (show MeasurableSet (shellInterval ω) from measurableSet_Icc)] with r hr
      rw [Real.norm_eq_abs]
      exact shellAngularB_s_lipschitz hd hω hMargin hD hs ht hr i j)
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,shellInterval_volume hω] at H
  exact H.trans_eq (by field_simp [hω0.ne'];ring)


theorem shellCoeff_lipschitz {d:ℕ} (hd:256≤d) {ω s t:ℝ} (hω:1≤ω)
    (hMargin:8/Real.sqrt (d:ℝ)≤1/(4000*ω^2)) (hD:1/(d:ℝ)≤1/(2000*ω^2))
    (hs:s∈shellWindow d) (ht:t∈shellWindow d) {i j:Fin d} (hij:i≠j):
    |shellCoeff ω s i j-shellCoeff ω t i j| ≤ 100*(1+Real.sqrt (d:ℝ)*ω)*|s-t|:=by
  let C:=sphereRieszConstant d*Real.sqrt (d:ℝ)
  let Bs:=∫ r in shellInterval ω,sphereAngularB ω (s/r) i j
  let Bt:=∫ r in shellInterval ω,sphereAngularB ω (t/r) i j
  have hC:=sphereRieszConstant_scaled_bounds (by omega : 2≤d)
  change 1/2≤C ∧ C≤3 at hC
  have hC0:0≤C:=by linarith [hC.1]
  have hω0:0<ω:=by linarith
  obtain ⟨hs0,hs1⟩:=shellWindow_radius_bounds hd hs
  obtain ⟨ht0,ht1⟩:=shellWindow_radius_bounds hd ht
  have hsp:0<s:=by linarith
  have htp:0<t:=by linarith
  obtain ⟨hBt0,hBt1⟩:=shellAngularB_integral_bounds hd hω hMargin hD ht hij
  have hBt:0≤Bt:=(div_nonneg (by norm_num) hω0.le).trans hBt0
  have hDiff:=shellAngularB_integral_lipschitz hd hω hMargin hD hs ht i j
  change |Bs-Bt| ≤ 6*Real.sqrt (d:ℝ)*|s-t| at hDiff
  have hInvs:s⁻¹≤2:=(inv_le_iff_one_le_mul₀ hsp).mpr (by linarith)
  have hInvt:t⁻¹≤2:=(inv_le_iff_one_le_mul₀ htp).mpr (by linarith)
  have hInv:|s⁻¹-t⁻¹| ≤ 4*|s-t|:=by
    rw [show s⁻¹-t⁻¹=(t-s)/(s*t) by field_simp [hsp.ne',htp.ne'] <;> ring,abs_div,abs_sub_comm,abs_of_pos (mul_pos hsp htp)]
    have H:1/(s*t)≤4:=by
      have Hp:(1/4:ℝ)≤s*t:=by
        have HH:=mul_le_mul hs0 ht0 (by norm_num : 0≤(1/2:ℝ)) hsp.le
        linarith
      exact (div_le_iff₀ (mul_pos hsp htp)).mpr (by linarith)
    rw [div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (by simpa [one_div] using H) (abs_nonneg _)).trans_eq (by ring)
  have hP:|s⁻¹*Bs-t⁻¹*Bt| ≤ (12*Real.sqrt (d:ℝ)+(1/5:ℝ)/ω)*|s-t|:=by
    rw [show s⁻¹*Bs-t⁻¹*Bt=s⁻¹*(Bs-Bt)+(s⁻¹-t⁻¹)*Bt by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hsp.le),abs_of_nonneg hBt]
    have H1:s⁻¹*|Bs-Bt| ≤ 2*(6*Real.sqrt (d:ℝ)*|s-t|):=mul_le_mul hInvs hDiff (abs_nonneg _) (by norm_num)
    have H2:|s⁻¹-t⁻¹| * Bt≤4*|s-t| * ((1/20:ℝ)/ω):=mul_le_mul hInv hBt1 hBt (by positivity)
    exact (add_le_add H1 H2).trans_eq (by ring)
  change |C*ω/s*Bs-C*ω/t*Bt| ≤ _
  rw [show C*ω/s*Bs-C*ω/t*Bt=(C*ω)*(s⁻¹*Bs-t⁻¹*Bt) by ring,abs_mul,abs_of_nonneg (mul_nonneg hC0 hω0.le)]
  refine (mul_le_mul_of_nonneg_left hP (mul_nonneg hC0 hω0.le)).trans ?_
  calc
    _≤3*ω*((12*Real.sqrt (d:ℝ)+(1/5:ℝ)/ω)*|s-t|):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.2 hω0.le) (by positivity)
    _=(36*Real.sqrt (d:ℝ)*ω+3/5)*|s-t|:=by field_simp [hω0.ne'];ring
    _≤_:=mul_le_mul_of_nonneg_right (by nlinarith [show 0≤Real.sqrt (d:ℝ)*ω by positivity]) (abs_nonneg _)

end
end R248.Actual
