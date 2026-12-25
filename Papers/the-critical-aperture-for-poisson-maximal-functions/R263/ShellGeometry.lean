import R263.CriticalRectangle
namespace R263
open Real Set
noncomputable section
set_option maxHeartbeats 1600000

lemma angular_rectangle_bounds {r w u:ℝ} (hr:1<r) (hr2:r≤3/2) (hw:0≤w)
    (hwE:w≤(r-1)/4) (hu:|u-shellUStar r|≤w):
    0<u ∧ u<1 ∧ (r-1)/3≤1-u^2 ∧ 1-u^2≤3*(r-1) := by
  let e:=r-1
  have he:0<e:=by dsimp[e];linarith
  have hR:0<r:=by linarith
  have he2:e≤1/2:=by dsimp[e];linarith
  have hstar:1-shellUStar r=e/r:=by unfold shellUStar;dsimp[e];field_simp <;> ring
  have hlo:2*e/3≤e/r:=(le_div_iff₀ hR).mpr (by nlinarith [mul_nonneg he.le (show 0≤3/2-r by linarith)])
  have hhi:e/r≤e:=div_le_self he.le hr.le
  have hab:=abs_le.mp hu
  have h1:e/3≤1-u:=by linarith
  have h2:1-u≤(5/4)*e:=by linarith
  have hu0:0<u:=by nlinarith
  have hu1:u<1:=by linarith
  refine ⟨hu0,hu1,?_,?_⟩
  · calc
      _≤1-u:=h1
      _≤1-u^2:=by nlinarith [mul_nonneg hu0.le (show 0≤1-u by linarith)]
  · calc
      _=(1-u)*(1+u):=by ring
      _ ≤ (1-u)*2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := by linarith

lemma shellB_bounded {r α:ℝ} (hr:1<r) (hr2:r≤3/2):
    0<shellB r α ∧ shellB r α≤3 := by
  have hs:=shell_s_bounds (α:=α) hr hr2
  refine ⟨shellB_pos (α:=α) (by linarith),?_⟩
  unfold shellB
  exact (div_le_self (le_of_lt (lt_trans zero_lt_one hs.1)) hr.le).trans hs.2.2

lemma shellAstar_scaled {r α:ℝ} (hr:1<r):
    (α^2/((1+α^2)*shellS r α))*shellS r α=α^2/(1+α^2) := by
  field_simp [ne_of_gt (shellS_pos r α (by linarith)),ne_of_gt (show 0<1+α^2 by positivity)]
  ring

lemma shell_ratio_difference {r α w u:ℝ} (hr:1<r) (hr2:r≤3/2) (hw:0≤w)
    (hwE:w≤(r-1)/4) (hu:|u-shellUStar r|≤w):
    |(1-shellB r α*u)/(shellS r α*(1-u^2))-
      α^2/((1+α^2)*shellS r α)|≤15*w/(r-1) := by
  let s:=shellS r α
  let b:=shellB r α
  let U:=shellUStar r
  let a:=α^2/((1+α^2)*s)
  let e:=r-1
  have he:0<e:=by dsimp[e];linarith
  have hs:0<s:=shellS_pos r α (by linarith)
  have hs1:1≤s:=(shellS_gt_one hr).le
  obtain ⟨hb,hb3⟩:=shellB_bounded (α:=α) hr hr2
  obtain ⟨hu0,hu1,hlo,hhi⟩:=angular_rectangle_bounds hr hr2 hw hwE hu
  have hu2:0<1-u^2:=lt_of_lt_of_le (by positivity:0<e/3) hlo
  have hU:=shellUStar_mem_Ioo hr
  have hU0:0<U:=by dsimp[U,shellUStar]; positivity
  have hU2:0<1-U^2:=by dsimp[U]; nlinarith [mul_pos (show 0<shellUStar r by exact hU0) (show 0<1-shellUStar r by linarith [hU.2])]
  have hEq:(1-b*U)=a*(s*(1-U^2)) := by
    apply (div_eq_iff (by positivity : s*(1-U^2)≠0)).mp
    exact shell_central_ratio (α:=α) hr
  have hsA:a*s=α^2/(1+α^2):=shellAstar_scaled (α:=α) hr
  have hA0:0≤a*s:=by rw [hsA]; positivity
  have hA1:a*s≤1:=by rw [hsA,div_le_one (by positivity)]; nlinarith
  have hden:e/3≤s*(1-u^2):=hlo.trans (le_mul_of_one_le_left hu2.le hs1)
  have heq:(1-b*u)/(s*(1-u^2))-a=
      (u-U)*(-b+a*s*(u+U))/(s*(1-u^2)) := by
    field_simp [hs.ne',hu2.ne']
    linear_combination hEq
  change |(1-b*u)/(s*(1-u^2))-a|≤_
  rw [heq,abs_div,abs_of_nonneg (mul_nonneg hs.le hu2.le),abs_mul]
  have hC:|-b+a*s*(u+U)|≤5 := by
    calc
      _ ≤ |-b|+|a*s*(u+U)|:=abs_add_le _ _
      _ = b+a*s*(u+U):=by
        rw [abs_neg,abs_of_nonneg hb.le,abs_of_nonneg (mul_nonneg hA0 (add_nonneg hu0.le hU0.le))]
      _ ≤ 5 := by
        have hA:=mul_le_of_le_one_left (add_nonneg hu0.le hU0.le) hA1
        have hU1:U<1:=hU.2
        have hbB:b≤3:=hb3
        linarith only [hA,hu1,hU1,hbB]
  calc
    _ ≤ (w*5)/(s*(1-u^2)) := div_le_div_of_nonneg_right
      (mul_le_mul hu hC (abs_nonneg _) hw) (mul_nonneg hs.le hu2.le)
    _ ≤ (w*5)/(e/3) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by dsimp[e];field_simp [ne_of_gt (by linarith:0<r-1)] <;> ring

lemma shellD_expand {r α ρ u:ℝ} (hr:1<r):
    shellD (shellT r α) (shellB r α) ρ u =
      shellS r α*(1-u^2+(u-shellUStar r)^2)+2*(1-shellB r α*u)*(ρ-1)+(ρ-1)^2 := by
  rw [← shellD_one_eq (α:=α) (by linarith:r≠0) u]
  unfold shellD
  ring

lemma shellD_positive {r α ρ u:ℝ} (hr:1<r) (hα:0<α) (hu:u^2<1):
    0<shellD (shellT r α) (shellB r α) ρ u := by
  have ht:=shellT_pos hr hα
  have h:=sq_pos_of_pos ht
  have h2:=mul_nonneg (sq_nonneg (shellB r α)) (show 0≤1-u^2 by linarith)
  unfold shellD
  nlinarith [sq_nonneg (ρ-shellB r α*u)]

lemma shellD_upper_rectangle {r α ρ u w:ℝ} (hr:1<r) (hr2:r≤3/2) (hw:0≤w)
    (hwE:w≤(r-1)/4) (hu:|u-shellUStar r|≤w) (hρ:|ρ-1|≤w):
    shellD (shellT r α) (shellB r α) ρ u ≤ 15*(r-1) := by
  let e:=r-1
  have he:0<e:=by dsimp[e];linarith
  have he2:e≤1/2:=by dsimp[e];linarith
  have hwE':w≤e/4:=hwE
  let s:=shellS r α
  let b:=shellB r α
  let U:=shellUStar r
  obtain ⟨hS,hSB,hS3⟩:=shell_s_bounds (α:=α) hr hr2
  have hs:0<s:=by dsimp[s];linarith
  obtain ⟨hb,hb3⟩:=shellB_bounded (α:=α) hr hr2
  obtain ⟨hu0,hu1,hlo,hhi⟩:=angular_rectangle_bounds hr hr2 hw hwE hu
  have hcenter:1-b*U=α^2/(1+α^2)*(r^2-1)/r^2 := by
    dsimp[b,U]
    unfold shellB shellUStar shellS
    field_simp [ne_of_gt (show 0<r by linarith),ne_of_gt (show 0<1+α^2 by positivity)]
    ring
  have hcenter0:0≤1-b*U:=by rw [hcenter];exact div_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (by nlinarith)) (sq_nonneg _)
  have hcenterB:1-b*U≤3*e:=by
    rw [hcenter]
    have hc:α^2/(1+α^2)≤1:=(div_le_one (by positivity)).mpr (by linarith)
    have hrB:0≤r^2-1:=by nlinarith
    calc
      _ ≤ (r^2-1)/r^2 := by rw [mul_div_assoc];exact mul_le_of_le_one_left (by positivity) hc
      _ ≤ r^2-1 := div_le_self hrB (by nlinarith)
      _ ≤ _ := by dsimp[e];nlinarith
  have h1:|1-b*u|≤4*e:=by
    calc
      _=|(1-b*U)-b*(u-U)|:=by congr 1;ring
      _≤|1-b*U|+|b*(u-U)|:=abs_sub _ _
      _=1-b*U+b*|u-U|:=by rw [abs_of_nonneg hcenter0,abs_mul,abs_of_nonneg hb.le]
      _≤3*e+3*w:=add_le_add hcenterB (mul_le_mul hb3 hu (abs_nonneg _) (by norm_num))
      _≤3*e+3*(e/4):=add_le_add_left (mul_le_mul_of_nonneg_left hwE' (by norm_num)) _
      _≤4*e:=by dsimp[e] at *;linarith
  have hsqu: (u-U)^2≤w^2:=by nlinarith [abs_le.mp hu |>.1,abs_le.mp hu |>.2]
  have hsqr: (ρ-1)^2≤w^2:=by nlinarith [abs_le.mp hρ |>.1,abs_le.mp hρ |>.2]
  have hwsmall:w≤1:=by linarith
  have hw2:w^2≤e:=by
    rw [pow_two]
    exact (mul_le_of_le_one_right hw hwsmall).trans (hwE'.trans (div_le_self he.le (by norm_num)))
  have hterm1:s*(1-u^2+(u-U)^2)≤3*(3*e+w^2):=
    mul_le_mul hS3 (add_le_add hhi hsqu) (add_nonneg (by nlinarith:0≤1-u^2) (sq_nonneg _)) (by norm_num)
  have hterm2:2*(1-b*u)*(ρ-1)≤8*e*w:=by
    have H:=mul_le_mul h1 hρ (abs_nonneg _) (by positivity:0≤4*e)
    rw [← abs_mul] at H
    have H2: (1-b*u)*(ρ-1)≤4*e*w:=(le_abs_self _).trans H
    linarith
  have hew:8*e*w≤2*e:=by nlinarith [mul_nonneg he.le (show 0≤1/4-w by linarith)]
  rw [shellD_expand hr]
  change s*(1-u^2+(u-U)^2)+2*(1-b*u)*(ρ-1)+(ρ-1)^2≤_
  change _≤15*e
  linarith

end
end R263
