import Gilbert.CrowdedLevels
noncomputable section
namespace GS.Multiscale
theorem light_normalize {p β A δ W M X Y Z:ℝ} (hp:1/2<p) (β0:0≤β) (β1:β≤1)
    (A0:0≤A)(A1:A≤1)(δ0:0≤δ)(δ1:δ≤1)(W0:0<W)(M0:0≤M)(MW:M≤W)
    (X0:0≤X)(Y0:0≤Y)(Z0:0≤Z)
    (margin:max (A^2) (β^(2*p-1))+9*δ ≤ 1)
    (ax:X≤A*M^p+δ*W^p) (tr:Y≤δ*M^p+Z)
    (low:Z^2≤(β*W)^(2*p-1)*(W-M)+(δ*W^p)^2) :
    X^2+Y^2 ≤ (W^p)^2 := by
  let F:=W^p
  let θ:=M/W
  let c:=β^(2*p-1)
  have fp:0<F:=Real.rpow_pos_of_pos W0 _
  have pp:0<p:=by linarith
  have e0:0<2*p-1:=by linarith
  have cp:0≤c:=Real.rpow_nonneg β0 _
  have c1:c≤1:=Real.rpow_le_one β0 β1 e0.le
  have θ0:0≤θ:=div_nonneg M0 W0.le
  have θ1:θ≤1:=(div_le_one W0).mpr MW
  have θp0:=Real.rpow_nonneg θ0 p
  have θp1:=Real.rpow_le_one θ0 θ1 pp.le
  have mEq:M=θ*W:=by dsimp only [θ];field_simp
  have mPower:M^p=θ^p*F := by rw [mEq,Real.mul_rpow θ0 W0.le]
  have θ2:(θ^p)^2≤θ := by
    rw [←Real.rpow_mul_natCast θ0]
    apply Real.rpow_le_self_of_le_one θ0 θ1 (by push_cast;linarith)
  have ax':X/F≤A*θ^p+δ := (div_le_iff₀ fp).mpr (by rw [mPower] at ax;dsimp only [F] at *;linarith only [ax])
  have tr':Y/F≤δ+Z/F := (div_le_iff₀ fp).mpr (by
    have z:Z/F*F=Z:=div_mul_cancel₀ _ fp.ne'
    have q:=mul_le_mul_of_nonneg_left θp1 (mul_nonneg δ0 fp.le)
    rw [mPower] at tr; rw [add_mul,z];linarith only [q,tr])
  have wrem:W-M=(1-θ)*W:=by rw [mEq];ring
  have power:W^(2*p-1)*W=F^2 := by dsimp only [F];rw [←Real.rpow_add_one W0.ne',show (2*p-1)+1=p*2 by ring,Real.rpow_mul W0.le,Real.rpow_two]
  have low':(Z/F)^2≤c*(1-θ)+δ^2 := by
    rw [div_pow];apply (div_le_iff₀ (sq_pos_of_pos fp)).mpr
    rw [Real.mul_rpow β0 W0.le,wrem] at low
    calc
      _ ≤ _ := low
      _ = _ := by change c*W^(2*p-1)*((1-θ)*W)+(δ*F)^2=_;rw [show c*W^(2*p-1)*((1-θ)*W)=c*(1-θ)*(W^(2*p-1)*W) by ring,power];ring
  have H:=light_glue θ0 θ1 θp0 θ2 A0 A1 cp c1 δ0 δ1 margin
    (div_nonneg X0 fp.le) (div_nonneg Y0 fp.le) (div_nonneg Z0 fp.le) ax' tr' low'
  rw [div_pow,div_pow,←add_div,div_le_one (sq_pos_of_pos fp)] at H
  exact H
end GS.Multiscale
