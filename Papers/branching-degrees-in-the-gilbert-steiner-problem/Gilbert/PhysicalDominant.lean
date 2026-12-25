import Gilbert.PhysicalMajority
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
theorem cat_inner {q:ℕ}(r s:ℝ)(u v:Space q) : ⟪cat r u,cat s v⟫=r*s+⟪u,v⟫ := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]
theorem actual_direction {q k:ℕ}{p l:ℝ}(pp:0<p)(p1:p<1)(kp:0<k)(E:ℝ→Fin k→Space q)
    (i:ℝ×(Fin k×Bool))(rp:0 < i.1)(fl:l ≤ i.1)(unit:∀ j,‖E i.1 j‖=1):
    ‖dir p l E i‖=1 ∧ (coeff p l i.1)*(2*(k:ℝ))^(p-1)∈Set.Icc (0:ℝ) ((2*(k:ℝ))^(p-1)) := by
  let K:=2*(k:ℝ);let b:=K^(p-1)
  have K1:1 ≤ K := by dsimp only [K];exact_mod_cast (show 1 ≤ 2*k by omega)
  have B:b∈Set.Icc (0:ℝ) 1 := ⟨Real.rpow_nonneg (by linarith) _,Real.rpow_le_one_of_one_le_of_nonpos K1 (by linarith)⟩
  have cr:=coeff_bounds pp p1.le rp fl
  have A:coeff p l i.1*b∈Set.Icc (0:ℝ) b := ⟨mul_nonneg cr.1 B.1,by simpa using mul_le_mul_of_nonneg_right cr.2 B.1⟩
  exact ⟨latitude_norm (by nlinarith only [mul_self_le_mul_self A.1 (A.2.trans B.2)]) (anti_norm _ unit _),A⟩
theorem actual_inner {q k:ℕ}{p l μ:ℝ}(pp:0<p)(p1:p<1)(kp:0<k)(μ0:0 ≤ μ)(E:ℝ→Fin k→Space q)
    (i j:ℝ×(Fin k×Bool))(ri:0 < i.1)(rj:0 < j.1)(li:l ≤ i.1)(lj:l ≤ j.1)
    (ui:∀ a,‖E i.1 a‖=1)(uj:∀ a,‖E j.1 a‖=1)
    (cross:⟪anti (E i.1) i.2,anti (E j.1) j.2⟫ ≤ μ) :
    ⟪dir p l E i,dir p l E j⟫  ≤  μ+((2*(k:ℝ))^(p-1))^2 := by
  let K:=2*(k:ℝ); let b:=K^(p-1)
  have Ki:= (actual_direction pp p1 kp E i ri li ui).2
  have Kj:= (actual_direction pp p1 kp E j rj lj uj).2
  have A:=mul_le_mul Ki.2 Kj.2 Kj.1 (Ki.1.trans Ki.2)
  have σi:=scale_in_unit (k:=k) pp p1 kp ri li
  have σj:=scale_in_unit (k:=k) pp p1 kp rj lj
  have C:=mul_le_mul σi.2 σj.2 σj.1 (by norm_num : (0:ℝ) ≤ 1)
  rw [one_mul] at C
  have base:=mul_nonneg σi.1 σj.1
  have S:=(mul_le_mul_of_nonneg_left cross base).trans (by simpa using mul_le_mul_of_nonneg_right C μ0)
  unfold dir latitude;rw [cat_inner,real_inner_smul_left,real_inner_smul_right]
  dsimp only [scale] at S; nlinarith only [A,S]
theorem physical_dominant {q k n:ℕ}{p x μ L β:ℝ}(hp:1/2<p)(p1:p<1)(kp:0<k)(xp:0<x)
    (μ0:0 ≤ μ)(β0:0<β)(β1:β ≤ 1)(tiny:((1-β)/β)^(2*p-1) ≤ p/2)
    (E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool)))(u:ℝ×(Fin k×Bool))(hu:u∈I)
    (inside:∀ i∈I,i.1∈ladder n x)(unit:∀ r∈ladder n x,∀ j,‖E r j‖=1)
    (dominant:β*(∑ i∈I,i.1)<u.1)
    (coh:∀ j∈I,u≠j → ⟪anti (E u.1) u.2,anti (E j.1) j.2⟫ ≤ μ)
    (scale: (floorScale n x)^(p-1)  ≤  L*x^(p-1)) (L0:0 ≤ L)
    (small:2*(μ+((2*(k:ℝ))^(p-1))^2)*L ≤ p/2)
    (IH:‖∑ j∈I.erase u,j.1^p • dir p (floorScale n x) E j‖  ≤  (∑ j∈I.erase u,j.1)^p) :
    ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖  ≤  (∑ i∈I,i.1)^p := by
  classical
  let J:=I.erase u; let l:=floorScale n x;let m:=u.1; let y:=(∑ j∈J,j.1)/m
  have pp:0<p:=by linarith
  have pos i (hi:i∈I):0 < i.1 := positive_levels _ (ladder_admissible _ _ xp).1 _ (inside i hi)
  have lim i (hi:i∈I) := ladder_range xp (inside i hi)
  have m0:0 < m:=pos _ hu
  have sum0:=Finset.sum_nonneg (s:=J) (fun j hj=>(pos j (Finset.mem_erase.mp hj).2).le)
  have y0:0 ≤ y:=div_nonneg sum0 m0.le
  have rem:m*y=(∑ j∈J,j.1):=by dsimp only [y];field_simp
  have W:m+(∑ j∈J,j.1)=(∑ j∈I,j.1):=Finset.add_sum_erase I Prod.fst hu
  have ym:y  ≤  (1-β)/β := by
    apply (le_div_iff₀ β0).mpr
    apply (mul_le_mul_right m0).mp
    rw [←W] at dominant;rw [←rem] at dominant;dsimp only [m] at *;nlinarith only [dominant]
  have tiny' : y^(2*p) ≤ p*y/2 := by
    have h:=(Real.rpow_le_rpow y0 ym (by linarith : 0 ≤ 2*p-1)).trans tiny
    have eq : y^(2*p)=y^(2*p-1)*y := by
      conv_lhs=>rw [show 2*p=(2*p-1)+1 by ring]
      exact Real.rpow_add_one' y0 (by linarith)
    rw [eq];linarith only [mul_le_mul_of_nonneg_right h y0]
  have massbound : (∑ i∈J,i.1^p) ≤ m^p*L*y := by
    have each i (hi:i∈J) : i.1^p  ≤  (L*m^(p-1))*i.1 := by
      have mem: i∈I := (Finset.mem_erase.mp hi).2
      have pw:=Real.rpow_le_rpow_of_nonpos (floorScale_positive n xp) (lim i mem).1 (by linarith : p-1 ≤ 0)
      have mn:=Real.rpow_le_rpow_of_nonpos m0 (lim _ hu).2 (by linarith : p-1 ≤ 0)
      have H:=pw.trans (scale.trans (mul_le_mul_of_nonneg_left mn L0))
      conv_lhs => rw [show p=(p-1)+1 by ring,Real.rpow_add_one (pos _ mem).ne']
      exact mul_le_mul_of_nonneg_right H (pos _ mem).le
    rw [show m^p*L*y=(L*m^(p-1))*(m*y) by rw [show m^p=m^(p-1)*m by rw [←Real.rpow_add_one m0.ne',show p-1+1=p by ring]];ring,rem,Finset.mul_sum]
    exact Finset.sum_le_sum each
  have T:=dominant_step J (dir p l E) Prod.fst hp p1 m0 y0 (add_nonneg μ0 (sq_nonneg _))
    (dir p l E u) (actual_direction pp p1 kp E u m0 (lim _ hu).1 (unit _ (inside _ hu))).1
    (fun j hj=>(pos j (Finset.mem_erase.mp hj).2).le)
    (fun j hj=>actual_inner pp p1 kp μ0 E u j m0 (pos _ (Finset.mem_erase.mp hj).2) (lim _ hu).1
      (lim _ (Finset.mem_erase.mp hj).2).1 (unit _ (inside _ hu)) (unit _ (inside _ (Finset.mem_erase.mp hj).2))
      (coh _ (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1.symm))
    massbound small tiny' (by rwa [rem])
  rw [←Finset.add_sum_erase I _ hu,←W,←rem]
  simpa only [mul_add,mul_one] using T
end GS.Multiscale
