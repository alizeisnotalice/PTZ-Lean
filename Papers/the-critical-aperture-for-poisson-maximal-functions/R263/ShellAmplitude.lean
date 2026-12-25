import R263.ActualShell
import R263.ShellPhase
namespace R263
open Real Set
noncomputable section
set_option maxHeartbeats 1600000

def shellPrefactor (n:ℕ) (r α ρ u:ℝ):ℝ :=
  ((n:ℝ)+1)*shellT r α/(Real.pi*ρ*(1-u^2)^(3/2:ℝ)*√(shellD (shellT r α) (shellB r α) ρ u))
def shellAmplitude (n:ℕ) (p r α ρ u:ℝ):ℝ :=
  ((n:ℝ)+1)*shellT r α/Real.pi *
    (ρ^(n+1)*angularWeight n u / shellD (shellT r α) (shellB r α) ρ u^(((n:ℝ)+3)/2)) *
      ρ^(-((n:ℝ)+2)/p)*r^(((n:ℝ)+2)/p)

lemma shellPrefactor_pos (n:ℕ) {r α ρ u:ℝ} (hr:1<r) (hα:0<α) (hρ:0<ρ)
    (hu:u^2<1):0<shellPrefactor n r α ρ u := by
  have ht:=shellT_pos hr hα
  have hD:=shellD_positive (ρ:=ρ) hr hα hu
  have hU:0<1-u^2:=by linarith
  unfold shellPrefactor
  have hA:0<(1-u^2)^(3/2:ℝ):=Real.rpow_pos_of_pos hU _
  have hSD:0<√(shellD (shellT r α) (shellB r α) ρ u):=Real.sqrt_pos.mpr hD
  positivity

lemma shellAmplitude_identity (n:ℕ) {p r α ρ u:ℝ} (hp:1<p) (hr:1<r) (hα:0<α)
    (hρ:0<ρ) (hu:u^2<1):
    shellAmplitude n p r α ρ u =
      shellPrefactor n r α ρ u*exp (((n:ℝ)+2)*phaseG p r α ρ u) := by
  let t:=shellT r α
  let D:=shellD t (shellB r α) ρ u
  let U:=1-u^2
  have ht:0<t:=shellT_pos hr hα
  have hD:0<D:=shellD_positive hr hα hu
  have hU:0<U:=by dsimp[U];linarith
  have hr0:0<r:=by linarith
  have hp0:0<p:=by linarith
  have hN:0<(n:ℝ)+1:=by positivity
  have hπ:=Real.pi_pos
  unfold shellAmplitude shellPrefactor phaseG angularWeight
  change ((n:ℝ)+1)*t/Real.pi*(ρ^(n+1)*U^(((n:ℝ)-1)/2)/D^(((n:ℝ)+3)/2))*
      ρ^(-((n:ℝ)+2)/p)*r^(((n:ℝ)+2)/p) =
      ((n:ℝ)+1)*t/(Real.pi*ρ*U^(3/2:ℝ)*√D)*
        exp (((n:ℝ)+2)*(log r/p+(1-1/p)*log ρ+(1/2)*log (U/D)))
  have hP1:0<U^(((n:ℝ)-1)/2):=Real.rpow_pos_of_pos hU _
  have hP2:0<D^(((n:ℝ)+3)/2):=Real.rpow_pos_of_pos hD _
  have hP3:0<ρ^(-((n:ℝ)+2)/p):=Real.rpow_pos_of_pos hρ _
  have hP4:0<r^(((n:ℝ)+2)/p):=Real.rpow_pos_of_pos hr0 _
  have hP5:0<U^(3/2:ℝ):=Real.rpow_pos_of_pos hU _
  have hSD:0<√D:=Real.sqrt_pos.mpr hD
  apply Real.strictMonoOn_log.injOn (show _ ∈ Ioi (0:ℝ) by simp only [Set.mem_Ioi]; positivity)
    (show _ ∈ Ioi (0:ℝ) by simp only [Set.mem_Ioi]; positivity)
  rw [Real.log_mul (by positivity:0<((n:ℝ)+1)*t/Real.pi*(ρ^(n+1)*U^(((n:ℝ)-1)/2)/D^(((n:ℝ)+3)/2))*ρ^(-((n:ℝ)+2)/p)).ne' hP4.ne',
    Real.log_mul (by positivity:0<((n:ℝ)+1)*t/Real.pi*(ρ^(n+1)*U^(((n:ℝ)-1)/2)/D^(((n:ℝ)+3)/2))).ne' hP3.ne',
    Real.log_mul (by positivity:0<((n:ℝ)+1)*t/Real.pi).ne' (by positivity:0<ρ^(n+1)*U^(((n:ℝ)-1)/2)/D^(((n:ℝ)+3)/2)).ne',
    Real.log_div (by positivity:0<((n:ℝ)+1)*t).ne' hπ.ne',
    Real.log_div (by positivity:0<ρ^(n+1)*U^(((n:ℝ)-1)/2)).ne' hP2.ne',
    Real.log_mul (pow_pos hρ _).ne' hP1.ne',
    Real.log_mul (by positivity:0<((n:ℝ)+1)*t/(Real.pi*ρ*U^(3/2:ℝ)*√D)).ne' (exp_pos _).ne',
    Real.log_div (by positivity:0<((n:ℝ)+1)*t).ne' (by positivity:0<Real.pi*ρ*U^(3/2:ℝ)*√D).ne',
    Real.log_mul (by positivity:0<Real.pi*ρ*U^(3/2:ℝ)).ne' hSD.ne',
    Real.log_mul (mul_pos hπ hρ).ne' hP5.ne',
    Real.log_mul hπ.ne' hρ.ne',Real.log_exp,
    Real.log_div hU.ne' hD.ne',Real.log_sqrt hD.le,
    Real.log_pow,Real.log_rpow hU,Real.log_rpow hD,Real.log_rpow hρ,Real.log_rpow hr0,Real.log_rpow hU]
  push_cast
  ring

theorem critical_prefactor (n:ℕ) {A P r α ρ u w:ℝ} (hA:0<A) (hα:A≤α) (hαP:α^2≤P)
    (hr:1<r) (hr2:r≤3/2) (hw:0≤w) (hwE:w≤(r-1)/4)
    (hu:|u-shellUStar r|≤w) (hρ:|ρ-1|≤w):
    A/((1+P)*96*Real.pi)*((n:ℝ)+2)/(r-1) ≤ shellPrefactor n r α ρ u := by
  let e:=r-1
  let D:=shellD (shellT r α) (shellB r α) ρ u
  let U:=1-u^2
  have he:0<e:=by dsimp[e];linarith
  have he2:e≤1/2:=by dsimp[e];linarith
  have hα0:0<α:=hA.trans_le hα
  have hP:0≤P:=(sq_nonneg _).trans hαP
  have hP1:0<1+P:=by linarith
  have hwE':w≤e/4:=hwE
  obtain ⟨hu0,hu1,hlo,hhi⟩:=angular_rectangle_bounds hr hr2 hw hwE hu
  have hlo':e/3≤U:=hlo
  have hhi':U≤3*e:=hhi
  have hU:0<U:=lt_of_lt_of_le (by positivity:0<e/3) hlo'
  have hρB:ρ≤2:=by have h:=abs_le.mp hρ; linarith
  have hρ0:0<ρ:=by have h:=abs_le.mp hρ;linarith
  have hDpos:0<D:=shellD_positive hr hα0 (by linarith)
  have hDhi:D≤15*e:=shellD_upper_rectangle hr hr2 hw hwE hu hρ
  have hSU:√U≤2*√e:=by
    have H:U≤(2*√e)^2:=by rw [mul_pow,sq_sqrt he.le];linarith
    calc
      _≤√((2*√e)^2):=sqrt_le_sqrt H
      _=_:=sqrt_sq (by positivity)
  have hSD:√D≤4*√e:=by
    have H:D≤(4*√e)^2:=by rw [mul_pow,sq_sqrt he.le];linarith
    exact (sqrt_le_sqrt H).trans_eq (sqrt_sq (by positivity))
  have hU3:U^(3/2:ℝ)≤6*e*√e:=by
    rw [show (3/2:ℝ)=1+1/2 by ring,Real.rpow_add hU,Real.rpow_one,← Real.sqrt_eq_rpow]
    exact (mul_le_mul hhi' hSU (sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have hden:Real.pi*ρ*U^(3/2:ℝ)*√D≤48*Real.pi*e^2:=by
    have H:=mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hρB Real.pi_pos.le) hU3
      (Real.rpow_nonneg hU.le _) (by positivity)) hSD (sqrt_nonneg _) (by positivity)
    calc
      _≤Real.pi*2*(6*e*√e)*(4*√e):=H
      _=48*Real.pi*e^2:=by rw [show Real.pi*2*(6*e*√e)*(4*√e)=48*Real.pi*e*(√e)^2 by ring,sq_sqrt he.le];ring
  have htime:shellT r α≥A*e/(1+P):=by
    have hr0:0<r:=by linarith
    have htime1:shellT r α=α*e*(r+1)/((1+α^2)*r):=by
      unfold shellT
      rw [shellS_sub_one]
      dsimp[e]
      field_simp [hr0.ne',ne_of_gt (show 0<1+α^2 by positivity)]
      ring
    rw [htime1]
    have htmp: A*e/(1+P)≤α*e/(1+α^2):=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα he.le) (by positivity))
    exact htmp.trans (by
      rw [div_le_div_iff₀ (by positivity:0<1+α^2) (by positivity:0<(1+α^2)*r)]
      nlinarith [mul_nonneg (mul_nonneg hα0.le he.le) (show 0≤1+α^2 by positivity)])
  have htime0:0<shellT r α:=shellT_pos hr hα0
  have hdenpos:0<Real.pi*ρ*U^(3/2:ℝ)*√D:=by
    have h:=Real.rpow_pos_of_pos hU (3/2:ℝ)
    have h2:=sqrt_pos.mpr hDpos
    positivity
  have hnum:((n:ℝ)+2)/2*(A*e/(1+P))≤((n:ℝ)+1)*shellT r α:=by
    exact mul_le_mul (by nlinarith [show 0≤(n:ℝ) by positivity]) htime (by positivity) (by positivity)
  unfold shellPrefactor
  change A/((1+P)*96*Real.pi)*((n:ℝ)+2)/e≤((n:ℝ)+1)*shellT r α/(Real.pi*ρ*U^(3/2:ℝ)*√D)
  calc
    _=(((n:ℝ)+2)/2*(A*e/(1+P)))/(48*Real.pi*e^2):=by field_simp [he.ne',hP1.ne',Real.pi_pos.ne'];ring
    _≤((n:ℝ)+1)*shellT r α/(48*Real.pi*e^2):=div_le_div_of_nonneg_right hnum (by positivity)
    _≤_:=div_le_div_of_nonneg_left (by positivity) hdenpos hden
end
end R263
