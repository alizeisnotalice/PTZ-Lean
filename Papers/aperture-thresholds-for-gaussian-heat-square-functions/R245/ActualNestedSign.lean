import R245.ActualHeatRootCore
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma heatR_weighted_CS {d:ℕ} (t:ℝ) (ht:0≤t) {h z:HeatSpace d→ℝ}
    (hh:Measurable h) (hz:Measurable z) (ε M:ℝ) (he:0<ε) (hM:0≤M)
    (hhb:∀ y,ε≤h y∧h y≤M) (hzb:∀ y,|z y|≤M) (x:HeatSpace d):
    (heatR t z x)^2 ≤ heatR t h x*heatR t (fun y=>(z y)^2/h y) x := by
  let B:=M+M^2/ε
  have hB:0≤B:=by dsimp[B];positivity
  have hMB:M≤B:=by dsimp[B];linarith [div_nonneg (sq_nonneg M) he.le]
  let u:=fun y=>(z y)^2/h y
  have hu:Measurable u:=(hz.pow_const 2).div hh
  have hhb' (y:HeatSpace d):|h y|≤B:=by rw [abs_of_pos (he.trans_le (hhb y).1)];exact (hhb y).2.trans hMB
  have hub (y:HeatSpace d):|u y|≤B:=by
    dsimp[u]
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (he.trans_le (hhb y).1).le)]
    calc
      _≤(z y)^2/ε:=div_le_div_of_nonneg_left (sq_nonneg _) he (hhb y).1
      _≤M^2/ε:=div_le_div_of_nonneg_right (by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (hzb y) _) he.le
      _≤B:=by dsimp[B];linarith
  let A:=heatR t h x
  let D:=heatR t u x
  let C:=heatR t z x
  change C^2≤A*D
  have hquad (r:ℝ):0≤A*(r*r)+(2*C)*r+D:=by
    have hpoly (y:HeatSpace d):((r*h y+z y)^2/h y)=r^2*h y+2*r*z y+1*u y:=by
      dsimp[u]
      field_simp [(he.trans_le (hhb y).1).ne']
      ring
    have H:=heatR_nonneg t (fun y=>(r*h y+z y)^2/h y)
      (fun y=>div_nonneg (sq_nonneg _) (he.trans_le (hhb y).1).le) x
    simp_rw [hpoly,heatR_linear3 t _ _ _ ht hh hz hu B hB hhb' (fun y=>(hzb y).trans hMB) hub x] at H
    change 0≤r^2*A+(2*r)*C+1*D at H
    nlinarith
  have hdisc:=discrim_le_zero hquad
  unfold discrim at hdisc
  nlinarith

lemma heatR_add_bounded {d:ℕ} (t:ℝ) (ht:0≤t) {g h:HeatSpace d→ℝ}
    (hg:Measurable g) (hh:Measurable h) (M:ℝ) (hM:0≤M)
    (hgb:∀ y,|g y|≤M) (hhb:∀ y,|h y|≤M) (x:HeatSpace d):
    heatR t (fun y=>g y+h y) x=heatR t g x+heatR t h x:=by
  simpa using heatR_linear3 t 1 1 0 ht hg hh (k:=fun _=>0) measurable_const M hM hgb hhb (fun _=>by simpa using hM) x

lemma heatR_smul_bounded {d:ℕ} (t a:ℝ) (ht:0≤t) {g:HeatSpace d→ℝ}
    (hg:Measurable g) (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (x:HeatSpace d):
    heatR t (fun y=>a*g y) x=a*heatR t g x:=by
  simpa using heatR_linear3 t a 0 0 ht hg (h:=fun _=>0) measurable_const (k:=fun _=>0) measurable_const M hM hgb
    (fun _=>by simpa using hM) (fun _=>by simpa using hM) x

/-- In the interior, the interpolation functional is nonincreasing. Every
term is a true differentiated Gaussian integral. -/
theorem nested_heat_dt_nonpos {d:ℕ} {T p c ρ:ℝ}
    (hp:1<p) (hc:0<c) (hρ:0<ρ) (hcρ:c+ρ=1) (hρp:ρ≤p-1)
    (G:HeatSpace d→ℝ) (hG:Measurable G) (ε M:ℝ) (he:0<ε) (hM:0≤M)
    (hGb:∀ y,ε≤G y∧G y≤M) (s:ℝ) (hs:s∈Ioo (0:ℝ) T) (x:HeatSpace d):
    let H:=heatRootFamily T p hp G hG ε M he hM hGb
    let V:=H.evolve c hc
    let W:=V.square
    let Φ:=W.evolve ρ hρ
    Φ.dt s x≤0 := by
  intro H V W Φ
  have hsp:0<s:=hs.1
  have hcs:0≤c*s:=(mul_pos hc hsp).le
  have hrs:0≤ρ*s:=(mul_pos hρ hsp).le
  obtain ⟨B,hB,hBb⟩:=H.bounded s s hs.1 le_rfl hs.2
  have hHb (y:HeatSpace d):=hBb s (by exact ⟨le_rfl,le_rfl⟩) y
  let E:=ε^(1/p)
  have hE:0<E:=Real.rpow_pos_of_pos he _
  have hHp (y:HeatSpace d):E≤H.val s y:=heatRootFamily_positive T p hp G hG ε M he hM hGb s hs.2.le y
  let A:Fin d→HeatSpace d→ℝ:=fun i y=>(H.d1 s i y)^2/H.val s y
  have hAm (i:Fin d):Measurable (A i):=((H.d1M s i).pow_const 2).div (H.valM s)
  have hAn (i:Fin d) (y:HeatSpace d):0≤A i y:=div_nonneg (sq_nonneg _) (hE.trans_le (hHp y)).le
  have hAB (i:Fin d) (y:HeatSpace d):|A i y|≤B^2/E:=by
    rw [abs_of_nonneg (hAn i y)]
    dsimp[A]
    calc
      _≤(H.d1 s i y)^2/E:=div_le_div_of_nonneg_left (sq_nonneg _) hE (hHp y)
      _≤_:=div_le_div_of_nonneg_right (by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) ((hHb y).2.2 i).1 _) hE.le
  have hCS (i:Fin d) (y:HeatSpace d):(V.d1 s i y)^2≤V.val s y*heatR (c*s) (A i) y:=by
    exact heatR_weighted_CS _ hcs (H.valM s) (H.d1M s i) E B hE hB.le
      (fun z=>⟨hHp z,(le_abs_self _).trans (hHb z).1⟩) (fun z=>((hHb z).2.2 i).1) y
  have hVn (y:HeatSpace d):0≤V.val s y:=heatR_nonneg _ _ (fun z=>hE.le.trans (hHp z)) y
  have hVeq (y:HeatSpace d):V.dt s y+ρ*(∑ i,V.d2 s i y)=
      -(p-1)*(∑ i,heatR (c*s) (A i) y):=by
    have hDsumM:Measurable (fun z=>∑ i,H.d2 s i z):=Finset.measurable_sum _ fun i _=>H.d2M s i
    have hDb (z:HeatSpace d):|∑ i,H.d2 s i z|≤(d:ℝ)*B:=by
      calc
        _≤∑ i,|H.d2 s i z|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑ i:Fin d,B:=Finset.sum_le_sum fun i _=>((hHb z).2.2 i).2
        _=_:=by simp [nsmul_eq_mul]
    let D:=B+(d:ℝ)*B
    have hD:0≤D:=by dsimp[D];positivity
    have hBD:B≤D:=by dsimp[D];linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hB.le]
    have hdb:(d:ℝ)*B≤D:=by dsimp[D];linarith
    have hAdd:=heatR_add_bounded (c*s) hcs hDsumM (H.dtM s) D hD
      (fun z=>(hDb z).trans hdb) (fun z=>(hHb z).2.1.trans hBD) y
    rw [heatR_finsetSum (c*s) hcs Finset.univ _ (fun i _=>H.d2M s i) B hB.le
      (fun i _ z=>((hHb z).2.2 i).2) y] at hAdd
    have hroot (z:HeatSpace d):(∑ i,H.d2 s i z)+H.dt s z= -(p-1)*(∑ i,A i z):=
      heatRootFamily_pde T p hp G hG ε M he hM hGb s hs.2 z
    simp_rw [hroot] at hAdd
    have hAsumM:Measurable (fun z=>∑ i,A i z):=Finset.measurable_sum _ fun i _=>hAm i
    have hAsumB (z:HeatSpace d):|∑ i,A i z|≤(d:ℝ)*(B^2/E):=by
      calc
        _≤∑ i,|A i z|:=Finset.abs_sum_le_sum_abs _ _
        _≤∑ i:Fin d,B^2/E:=Finset.sum_le_sum fun i _=>hAB i z
        _=_:=by simp [nsmul_eq_mul]
    rw [heatR_smul_bounded (c*s) _ hcs hAsumM _ (by positivity) hAsumB y,
      heatR_finsetSum (c*s) hcs Finset.univ A (fun i _=>hAm i) _ (by positivity) (fun i _=>hAB i) y] at hAdd
    change c*(∑ i,heatR (c*s) (H.d2 s i) y)+heatR (c*s) (H.dt s) y+
      ρ*(∑ i,heatR (c*s) (H.d2 s i) y)=_
    nlinarith [show (c+ρ)*(∑ i,heatR (c*s) (H.d2 s i) y)=1*(∑ i,heatR (c*s) (H.d2 s i) y) by rw [hcρ]]
  have hVineq (y:HeatSpace d):ρ*(∑ i,(V.d1 s i y)^2)+
      V.val s y*(V.dt s y+ρ*(∑ i,V.d2 s i y))≤0:=by
    have hsum:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin d)))=>hCS i y)
    rw [←Finset.mul_sum] at hsum
    have hA:=Finset.sum_nonneg (fun i (_:i∈(Finset.univ:Finset (Fin d)))=>heatR_nonneg (c*s) (A i) (hAn i) y)
    rw [hVeq]
    nlinarith [mul_le_mul_of_nonneg_left hsum hρ.le,
      mul_nonneg (sub_nonneg.mpr hρp) (mul_nonneg (hVn y) hA)]
  obtain ⟨C,hC,hCb⟩:=W.bounded s s hs.1 le_rfl hs.2
  have hWb (y:HeatSpace d):=hCb s (by exact ⟨le_rfl,le_rfl⟩) y
  have hsumM:Measurable (fun y=>∑ i,W.d2 s i y):=Finset.measurable_sum _ fun i _=>W.d2M s i
  have hsumB (y:HeatSpace d):|∑ i,W.d2 s i y|≤(d:ℝ)*C:=by
    calc
      _≤∑ i,|W.d2 s i y|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ i:Fin d,C:=Finset.sum_le_sum fun i _=>((hWb y).2.2 i).2
      _=_:=by simp [nsmul_eq_mul]
  have hlinear:=heatR_linear3 (ρ*s) ρ 1 0 hrs hsumM (W.dtM s) (k:=fun _=>0) measurable_const
    (C+(d:ℝ)*C) (by positivity) (fun y=>(hsumB y).trans (by linarith))
    (fun y=>(hWb y).2.1.trans (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hC.le])) (fun _=>by simp;positivity) x
  rw [heatR_finsetSum (ρ*s) hrs Finset.univ _ (fun i _=>W.d2M s i) C hC.le
    (fun i _ y=>((hWb y).2.2 i).2) x] at hlinear
  simp only [zero_mul,add_zero,one_mul] at hlinear
  change ρ*(∑ i,heatR (ρ*s) (W.d2 s i) x)+heatR (ρ*s) (W.dt s) x≤0
  rw [←hlinear]
  have hpoint (y:HeatSpace d):ρ*(∑ i,W.d2 s i y)+W.dt s y≤0:=by
    have h:=hVineq y
    change ρ*(∑ i,2*((V.d1 s i y)^2+V.val s y*V.d2 s i y))+2*V.val s y*V.dt s y≤0
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
    nlinarith
  unfold heatR
  rw [if_neg (mul_pos hρ hsp).ne']
  exact integral_nonpos fun y=>mul_nonpos_of_nonneg_of_nonpos (heatKernel_nonneg _ _ _) (hpoint y)

#print axioms nested_heat_dt_nonpos
end
end R245
