import Gilbert.DimensionBudget
noncomputable section
open Filter
open scoped Topology
namespace GS.Multiscale
theorem powvanish {e:ℝ}(ep:e<0) : Tendsto (fun q:ℕ=>(q:ℝ)^e) atTop (𝓝 0) := by
  simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr ep)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
theorem scalar_budgets {p D δ a t Δ:ℝ}(hp:1/2<p)(p1:p<1)(Dp:0<D)(δp:0<δ)(ap:0<a)(Δp:0<Δ)
    (t1:t*(1-p)<1/4)(t2:t*p<(1/(2*(1-p)))*(2*p-1)) :
    ∀ᶠ q:ℕ in atTop,∀ K l:ℝ, a*(q:ℝ)^(1/(2*(1-p)))≤K → (q:ℝ)^(-t)≤l →
      4*D*K≤(K^p)^2*(l/2)^p*Δ ∧ K^(p-1)*D≤δ ∧ (q:ℝ)^(-(1/4:ℝ))*D^2≤δ^2 ∧
      l^(p-1)≤(q:ℝ)^(t*(1-p)) ∧
      2*((q:ℝ)^(-(1/4:ℝ))+(K^(p-1))^2)*(q:ℝ)^(t*(1-p))≤p/2 := by
  let h:=1/(2*(1-p));let f:=2*p-1; let v:=t*(1-p)
  have pp:0<p:=by linarith
  have fp:0<f:=by dsimp only [f];linarith
  have α:0<1-p:=sub_pos.mpr p1
  have sh : h*(p-1)= -(1/2:ℝ):=by dsimp only [h];field_simp;ring
  have gap:0<h*f-t*p:=sub_pos.mpr t2
  have vsmall:v<1/4:=t1
  have A0:0<a^(p-1):=Real.rpow_pos_of_pos ap _
  have cnt: Tendsto (fun q:ℕ=>((a^f)/(2:ℝ)^p*Δ)*(q:ℝ)^(h*f-t*p)) atTop atTop :=
     ((tendsto_rpow_atTop gap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop (by positivity)
  have err1:= (powvanish (by norm_num : -(1/2:ℝ)<0)).const_mul (a^(p-1)*D)
  have err2:= (powvanish (by norm_num : -(1/4:ℝ)<0)).mul_const (D^2)
  have err3 := ((powvanish (by linarith : -(1/4:ℝ)+v<0)).add ((powvanish (by linarith : -1+v<0)).const_mul ((a^(p-1))^2))).const_mul 2
  filter_upwards [eventually_ge_atTop (1:ℕ),cnt.eventually (eventually_ge_atTop (4*D)),
    err1.eventually_le_const (by simpa using δp),err2.eventually_le_const (by simpa using sq_pos_of_pos δp),
    err3.eventually_le_const (show 2*(0+(a^(p-1))^2*0)<p/2 by simpa using half_pos pp)] with q hq sz er1 er2 er3 K l Kl ll
  have qp:(0:ℝ)<q:=by exact_mod_cast hq
  have Kp:0<K:=(mul_pos ap (Real.rpow_pos_of_pos qp _)).trans_le Kl
  have lp:0<l:=(Real.rpow_pos_of_pos qp _).trans_le ll
  have neg:=Real.rpow_le_rpow_of_nonpos (mul_pos ap (Real.rpow_pos_of_pos qp h)) Kl (sub_nonpos.mpr p1.le)
  rw [Real.mul_rpow ap.le (Real.rpow_nonneg qp.le h),←Real.rpow_mul qp.le,sh] at neg
  have pos:=Real.rpow_le_rpow (mul_nonneg ap.le (Real.rpow_nonneg qp.le h)) Kl fp.le
  rw [Real.mul_rpow ap.le (Real.rpow_nonneg qp.le h),←Real.rpow_mul qp.le] at pos
  have lo:=Real.rpow_le_rpow (Real.rpow_nonneg qp.le _) ll pp.le
  rw [←Real.rpow_mul qp.le] at lo
  have sz' : 4*D≤K^f*l^p/(2:ℝ)^p*Δ := by
    apply sz.trans
    have E : ((a^f)/(2:ℝ)^p*Δ)*(q:ℝ)^(h*f-t*p)=((a^f*(q:ℝ)^(h*f))*(q:ℝ)^(-t*p))/(2:ℝ)^p*Δ:=by rw [show h*f-t*p=h*f+(-t*p) by ring,Real.rpow_add qp];ring
    rw [E]
    gcongr
  constructor
  · have Z:=mul_le_mul_of_nonneg_right sz' Kp.le
    have pc:2*p=f+1:=by dsimp only [f];ring
    rw [←Real.rpow_mul_natCast Kp.le,show p*((2:ℕ):ℝ)=2*p by push_cast;ring,pc,Real.rpow_add_one Kp.ne',Real.div_rpow lp.le (by norm_num:0≤(2:ℝ))];apply Z.trans_eq;ring
  refine ⟨?_,?_,?_,?_⟩
  · apply (mul_le_mul_of_nonneg_right neg Dp.le).trans; simpa [mul_assoc,mul_left_comm,mul_comm] using er1
  · simpa using er2
  · apply (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos qp _) ll (sub_nonpos.mpr p1.le)).trans_eq
    rw [←Real.rpow_mul qp.le];congr 1 <;> ring
  · have M:=pow_le_pow_left₀ (Real.rpow_nonneg Kp.le _) neg 2
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left M _) (by norm_num:0≤(2:ℝ))) (Real.rpow_nonneg qp.le v))
    change 2*((q:ℝ)^(-(1/4:ℝ))+(a^(p-1)*(q:ℝ)^(-(1/2:ℝ)))^2)*(q:ℝ)^v≤p/2
    rw [mul_pow,←Real.rpow_mul_natCast qp.le,show -(1/2:ℝ)*((2:ℕ):ℝ)= -1 by norm_num]
    change 2*((q:ℝ)^(-(1/4:ℝ)+v)+(a^(p-1))^2*(q:ℝ)^(-1+v))≤p/2 at er3
    rw [Real.rpow_add qp,Real.rpow_add qp] at er3
    linarith only [er3]
end GS.Multiscale
