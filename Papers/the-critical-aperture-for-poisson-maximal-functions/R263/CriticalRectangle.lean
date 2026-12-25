import R263.LowerBound
import Mathlib
namespace R263
open Real Set
noncomputable section
set_option maxHeartbeats 1200000

lemma log_lower_quadratic {v:ℝ} (hv:|v|≤1/2) :
    v-2*v^2≤log (1+v) := by
  have h:=abs_le.mp hv
  have hpos:0<1+v:=by linarith
  have H:=Real.one_sub_inv_le_log_of_pos hpos
  apply le_trans _ H
  have hm: (v-2*v^2)*(1+v)≤v:=by nlinarith [sq_nonneg v,mul_nonneg (sq_nonneg v) (show 0≤1+2*v by linarith)]
  have hi: v-2*v^2≤v/(1+v):=(le_div_iff₀ hpos).mpr hm
  calc
    _ ≤ v/(1+v) := hi
    _ = 1-(1+v)⁻¹ := by field_simp <;> ring

lemma shell_s_bounds {r α:ℝ} (hr:1<r) (hr2:r≤3/2):
    1<shellS r α ∧ shellS r α-1≤3*(r-1) ∧ shellS r α≤3 := by
  have hs:=shellS_gt_one (α:=α) hr
  have hh:0<1+α^2:=by positivity
  have h1:shellS r α-1≤3*(r-1):=by
    rw [shellS_sub_one,div_le_iff₀ hh]
    have hq:0≤(r-1)*α^2:=mul_nonneg (by linarith) (sq_nonneg α)
    nlinarith [mul_nonneg (show 0≤r-1 by linarith) (show 0≤2-r by linarith)]
  exact ⟨hs,h1,by linarith⟩

lemma shell_central_ratio {r α:ℝ} (hr:1<r):
    (1-shellB r α*shellUStar r)/(shellS r α*(1-shellUStar r^2)) =
      α^2/((1+α^2)*shellS r α) := by
  have hs:=shellS_pos r α (by linarith)
  have hq:0<1+α^2:=by positivity
  have h1:r^2-1≠0:=by nlinarith
  unfold shellB shellUStar
  have h2:1-(1/r)^2≠0:=by
    intro h
    have H: (1/r)^2=1:=by linarith
    have hpos:0<1/r:=by positivity
    have hlt:1/r<1:=by rw [div_lt_one (by linarith)]; exact hr
    nlinarith
  field_simp [ne_of_gt (by linarith:0<r),ne_of_gt hs,ne_of_gt hq,h2]
  unfold shellS
  field_simp [ne_of_gt hq]
  ring

lemma shell_central_coefficient {p r α:ℝ} (hp:1<p) (hr:1<r) (hr2:r≤3/2):
    |(1-1/p)-α^2/((1+α^2)*shellS r α)|≤|p-1-α^2|+3*(r-1) := by
  let s:=shellS r α
  obtain ⟨hs,hsB,hs3⟩:=shell_s_bounds (α:=α) hr hr2
  have h0:0<1+α^2:=by positivity
  have hC:|(1-1/p)-α^2/(1+α^2)|≤|p-1-α^2|:=by
    have he:(1-1/p)-α^2/(1+α^2)=(p-1-α^2)/(p*(1+α^2)):=by
      field_simp [ne_of_gt (by linarith:0<p),ne_of_gt h0]; ring
    rw [he,abs_div,abs_of_nonneg (mul_nonneg (by linarith:0≤p) h0.le)]
    exact div_le_self (abs_nonneg _) (by nlinarith [mul_nonneg (show 0≤p by linarith) (sq_nonneg α)])
  have hD:|α^2/(1+α^2)-α^2/((1+α^2)*s)|≤3*(r-1):=by
    have he:α^2/(1+α^2)-α^2/((1+α^2)*s)=α^2/(1+α^2)*(s-1)/s :=by
      field_simp [ne_of_gt h0,ne_of_gt (show 0<s by dsimp [s]; linarith)]; ring
    rw [he,abs_of_nonneg (div_nonneg (mul_nonneg (div_nonneg (sq_nonneg α) h0.le) (by dsimp [s]; linarith)) (by dsimp [s]; linarith))]
    have hcoef:α^2/(1+α^2)≤1:=(div_le_one h0).mpr (by linarith)
    have hsb:0≤s-1:=by dsimp [s]; linarith
    calc
      _ ≤ (s-1)/s := by rw [mul_div_assoc]; exact mul_le_of_le_one_left (by positivity) hcoef
      _ ≤ s-1 := div_le_self hsb (by dsimp [s]; linarith)
      _ ≤ _ := hsB
  calc
    _ = |((1-1/p)-α^2/(1+α^2))+(α^2/(1+α^2)-α^2/((1+α^2)*s))| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hC hD)

lemma centralPhase_lower {p r α:ℝ} (hp:1<p) (hr:1<r) (hr2:r≤3/2):
    -(|p-1-α^2| *(r-1)+3*(r-1)^2) ≤ centralPhase p r α := by
  let e:=r-1
  have he:0<e:=by dsimp [e]; linarith
  have he2:e≤1/2:=by dsimp[e]; linarith
  have hp0:0<p:=by linarith
  have h0:0<1+α^2:=by positivity
  have hrlog:e-2*e^2≤log r:=by
    have h:=log_lower_quadratic (show |e|≤1/2 by rw [abs_of_pos he];exact he2)
    convert h using 2 <;> dsimp[e] <;> ring
  have hslog:log (shellS r α)≤(2*e+e^2)/(1+α^2):=by
    have h:=Real.log_le_sub_one_of_pos (shellS_pos r α (by linarith))
    rw [shellS_sub_one] at h
    convert h using 2 <;> dsimp [e] <;> ring
  have hcoef: -|p-1-α^2| ≤ 1/p-1/(1+α^2):=by
    have heq:1/p-1/(1+α^2)=-(p-1-α^2)/(p*(1+α^2)):=by field_simp [hp0.ne',h0.ne'];ring
    rw [heq]
    have hab:(p-1-α^2)/(p*(1+α^2))≤|p-1-α^2|:=by
      apply (div_le_iff₀ (mul_pos hp0 h0)).mpr
      exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by nlinarith [mul_nonneg hp0.le (sq_nonneg α)]))
    calc
      _ ≤ -((p-1-α^2)/(p*(1+α^2))) := neg_le_neg hab
      _ = _ := by ring
  have hmain: -|p-1-α^2| *e≤(1/p-1/(1+α^2))*e := mul_le_mul_of_nonneg_right hcoef he.le
  have herr: 2/p+1/(2*(1+α^2))≤3:=by
    have h1:2/p≤2:=(div_le_iff₀ hp0).mpr (by linarith)
    have h2:1/(2*(1+α^2))≤1:= (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hE:=mul_le_mul_of_nonneg_right herr (sq_nonneg e)
  unfold centralPhase
  change -(|p-1-α^2| *e+3*e^2)≤_
  have H1:=div_le_div_of_nonneg_right hrlog hp0.le
  have H2:=div_le_div_of_nonneg_right hslog (show (0:ℝ)≤2 by norm_num)
  calc
    _ ≤ (1/p-1/(1+α^2))*e-(2/p+1/(2*(1+α^2)))*e^2 := by linarith
    _ = (e-2*e^2)/p-(1/2)*((2*e+e^2)/(1+α^2)) := by field_simp [hp0.ne',h0.ne'];ring
    _ ≤ _ := by linarith
end
end R263
