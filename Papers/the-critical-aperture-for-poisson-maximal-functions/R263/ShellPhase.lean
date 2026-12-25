import R263.ShellGeometry
namespace R263
open Real Set
noncomputable section
set_option maxHeartbeats 1600000

theorem critical_rectangle_phase {p r α ρ u w:ℝ} (hp:1<p) (hr:1<r) (hr2:r≤3/2)
    (hα:0<α) (hw:0≤w) (hwE:w≤(r-1)/4)
    (hu:|u-shellUStar r|≤w) (hρ:|ρ-1|≤w):
    phaseG p r α ρ u ≥
      -(|p-1-α^2| *(r-1)+3*(r-1)^2+(|p-1-α^2|+3*(r-1))*w+20*w^2/(r-1)) := by
  let e:=r-1
  let s:=shellS r α
  let b:=shellB r α
  let U:=shellUStar r
  let q:=ρ-1
  let a:=α^2/((1+α^2)*s)
  let A:=(1-b*u)/(s*(1-u^2))
  let D:=shellD (shellT r α) b ρ u
  let δ:=|p-1-α^2|
  let H:=D/(s*(1-u^2))
  have he:0 < e:=by dsimp[e];linarith
  have he2:e≤1/2:=by dsimp[e];linarith
  have hwE':w≤e/4:=hwE
  have hwsmall:w≤1/2:=by linarith
  have hs1:1≤s:=(shellS_gt_one hr).le
  have hs:0 < s:=by linarith
  obtain ⟨hu0,hu1,hlo,hhi⟩:=angular_rectangle_bounds hr hr2 hw hwE hu
  have hlo':e/3≤1-u^2:=hlo
  have hu2:0<1-u^2:=lt_of_lt_of_le (by positivity:0 < e/3) hlo'
  have hD:0<D:=shellD_positive hr hα (by linarith)
  have hH:0 < H:=div_pos hD (mul_pos hs hu2)
  have hρ0:0<ρ:=by have h:=abs_le.mp hρ;linarith
  have hq2:q^2≤w^2:=by dsimp[q];nlinarith [abs_le.mp hρ |>.1,abs_le.mp hρ |>.2]
  have huq:(u-U)^2≤w^2:=by dsimp[U];nlinarith [abs_le.mp hu |>.1,abs_le.mp hu |>.2]
  have hden:e/3≤s*(1-u^2):=hlo'.trans (le_mul_of_one_le_left hu2.le hs1)
  have hEq:H-1=(u-U)^2/(1-u^2)+2*A*q+q^2/(s*(1-u^2)) := by
    dsimp[H,D,A,q,b,U,s]
    rw [shellD_expand hr]
    field_simp [hs.ne',hu2.ne']
    ring
  have hA:|A-a|≤15*w/e:=shell_ratio_difference hr hr2 hw hwE hu
  have hTerm1:(u-U)^2/(1-u^2)≤3*w^2/e := by
    calc
      _≤w^2/(1-u^2):=div_le_div_of_nonneg_right huq hu2.le
      _≤w^2/(e/3):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hlo'
      _=_:=by ring
  have hTerm3:q^2/(s*(1-u^2))≤3*w^2/e := by
    calc
      _≤w^2/(s*(1-u^2)):=div_le_div_of_nonneg_right hq2 (by positivity)
      _≤w^2/(e/3):=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _=_:=by ring
  have hTerm2:2*A*q≤2*a*q+30*w^2/e := by
    have hmul:(A-a)*q≤15*w/e*w:= (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul hA hρ (abs_nonneg _) (by positivity))
    calc
      _ = 2*a*q+2*((A-a)*q) := by ring
      _ ≤ 2*a*q+2*(15*w/e*w) := add_le_add_left (mul_le_mul_of_nonneg_left hmul (by norm_num)) _
      _ = _ := by ring
  have hLogH:log H ≤ 2*a*q+36*w^2/e :=
    (Real.log_le_sub_one_of_pos hH).trans (by
      rw [hEq]
      calc
        _≤3*w^2/e+(2*a*q+30*w^2/e)+3*w^2/e:=add_le_add (add_le_add hTerm1 hTerm2) hTerm3
        _=_:=by ring)
  have hLogρ: q-2*q^2≤log ρ:=by
    have h:=log_lower_quadratic (show |q|≤1/2 from hρ.trans hwsmall)
    simpa [q] using h
  have ha0:0≤1-1/p:=by
    rw [sub_nonneg,div_le_one (by linarith)]; linarith
  have ha1:1-1/p≤1:=sub_le_self _ (by positivity)
  have hqBudget:(1-1/p)*q^2≤w^2/e := by
    have h:=mul_le_of_le_one_left (sq_nonneg q) ha1
    exact (h.trans hq2).trans ((le_div_iff₀ he).mpr (mul_le_of_le_one_right (sq_nonneg _) (he2.trans (by norm_num))))
  have hcentral:centralPhase p r α≥-(δ*e+3*e^2):=centralPhase_lower hp hr hr2
  have hcoeff:|(1-1/p)-a|≤δ+3*e:=shell_central_coefficient hp hr hr2
  have hcoeffq:-(δ+3*e)*w≤((1-1/p)-a)*q := by
    have hM:=mul_le_mul hcoeff hρ (abs_nonneg _) (by positivity:0≤δ+3*e)
    have hMq:|((1-1/p)-a)*q|≤(δ+3*e)*w:=by rw [abs_mul];exact hM
    linarith [(abs_le.mp hMq).1]
  have hlogdecomp:phaseG p r α ρ u=centralPhase p r α+(1-1/p)*log ρ-(1/2)*log H := by
    unfold phaseG centralPhase
    have hratio:(1-u^2)/D=(s*H)⁻¹:=by dsimp[H];field_simp [hs.ne',hu2.ne',hD.ne'];ring
    change log r/p+(1-1/p)*log ρ+(1/2)*log ((1-u^2)/D)=_
    rw [hratio,Real.log_inv,Real.log_mul hs.ne' hH.ne']
    ring
  rw [hlogdecomp]
  have hlog1:=mul_le_mul_of_nonneg_left hLogρ ha0
  change _ ≥ -(δ*e+3*e^2+(δ+3*e)*w+20*w^2/e)
  calc
    _ ≥ centralPhase p r α+(1-1/p)*(q-2*q^2)-(1/2)*(2*a*q+36*w^2/e) := by linarith
    _ = centralPhase p r α+((1-1/p)-a)*q-2*((1-1/p)*q^2)-18*w^2/e := by ring
    _ ≥ -(δ*e+3*e^2) + (-(δ+3*e)*w) - 2*(w^2/e) - 18*w^2/e := by exact sub_le_sub_right (sub_le_sub (add_le_add hcentral hcoeffq) (mul_le_mul_of_nonneg_left hqBudget (by norm_num))) _
    _ = _ := by ring
end
end R263
