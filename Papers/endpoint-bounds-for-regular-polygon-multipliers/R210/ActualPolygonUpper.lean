import R210.ActualPolygonRotation
import R210.ActualSmoothInterior
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000

lemma smoothDisk_inside_polygon {N:ℕ} (hN:128≤N) (α:ℝ) {J:ℕ} (hδ:1/(N:ℝ)≤coarseH J)
    {ξ:Plane} (h:smoothDiskFn J ξ≠0):ξ∈polygon N α:=by
  have H:16*(coarseH J)^2<radialDeficit ξ:=by
    by_contra! hn
    have H':radialDeficit ξ/(coarseH J)^2≤16:=(div_le_iff₀ (sq_pos_of_pos (coarseH_pos J))).mpr hn
    apply h
    unfold smoothDiskFn
    rw [discStep_zero H',Complex.ofReal_zero]
  have HA:=(apothem_deficit hN hδ).2
  have HP:=apothem_pos (by omega:3≤N)
  rw [radialDeficit_norm] at H
  apply inner_disk_subset N α
  rw [mem_closedBall,dist_zero_right]
  nlinarith [norm_nonneg ξ]

lemma polygon_decomp_symbol {N:ℕ} (hN:128≤N) (α:ℝ) {J:ℕ} (hδ:1/(N:ℝ)≤coarseH J) (ξ:Plane):
    polygonSymbol N α ξ=smoothDiskFn J ξ+polygonSymbol N α ξ*↑(boundaryFn J ξ):=by
  by_cases h:ξ∈polygon N α
  · have H:=polygon_subset_disk (by omega:3≤N) α h
    have Hn:‖ξ‖≤1:=by simpa [mem_closedBall,dist_zero_right] using H
    have H0:0≤radialDeficit ξ:=by rw [radialDeficit_norm];nlinarith [norm_nonneg ξ]
    have H1:boundaryFn J ξ=1-discStep (radialDeficit ξ/(coarseH J)^2):=
      boundaryProfile_inside (div_nonneg H0 (sq_nonneg _))
    simp [polygonSymbol,h,smoothDiskFn,H1]
  · have H:smoothDiskFn J ξ=0:=by by_contra hn;exact h (smoothDisk_inside_polygon hN α hδ hn)
    simp [polygonSymbol,h,H]

lemma polygon_inverse_decomp {N:ℕ} (hN:128≤N) (α:ℝ) {J:ℕ} (hδ:1/(N:ℝ)≤coarseH J)
    (s:Spectrum) (x:Plane):
    (s.apply (polygonSymbol N α)).inverse x=(diskInteriorSpectrum s J).inverse x+(rawBoundary s N α J).inverse x:=by
  let A:Fin 2→Spectrum:=![diskInteriorSpectrum s J,rawBoundary s N α J]
  calc
    _=(sumSpectrum A).inverse x:=by
      apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
      change polygonSymbol N α ξ*s ξ=∑ i,A i ξ
      rw [Fin.sum_univ_two]
      change _=smoothDiskFn J ξ*s ξ+polygonSymbol N α ξ*(↑(boundaryFn J ξ*1)*s ξ)
      rw [mul_one,←mul_assoc,←add_mul,←polygon_decomp_symbol hN α hδ]
    _=_:=by rw [sumSpectrum_inverse,Fin.sum_univ_two];rfl

lemma log2_scale {N:ℕ} (hN:1024≤N):
    10≤N.log2∧coarseH N.log2≤1/1024∧1/(N:ℝ)≤coarseH N.log2∧coarseH N.log2≤2/(N:ℝ):=by
  have hn:0<N:=by omega
  have hJ:10≤N.log2:=(Nat.le_log2 hn.ne').mpr (by norm_num;exact hN)
  have H:2^N.log2≤N:=(Nat.le_log2 hn.ne').mp le_rfl
  have H':N<2^(N.log2+1):=(Nat.log2_lt hn.ne').mp (by omega)
  have hn':0<(N:ℝ):=by exact_mod_cast hn
  have Hpow:0<(2:ℝ)^N.log2:=pow_pos (by norm_num) _
  have hJ':(1024:ℝ)≤(2:ℝ)^N.log2:=by
    convert pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) hJ using 1 <;> norm_num
  rw [coarseH_eq,←one_div]
  refine ⟨hJ,(div_le_div_iff₀ Hpow (by norm_num:0<(1024:ℝ))).mpr (by linarith),?_,?_⟩
  · exact (div_le_div_iff₀ hn' Hpow).mpr (by simp only [one_mul];exact_mod_cast H)
  · exact (div_le_div_iff₀ Hpow hn').mpr (by
      have HH:(N:ℝ)<(2:ℝ)^(N.log2+1):=by exact_mod_cast H'
      rw [pow_succ] at HH;linarith)

lemma log2_le_log {N:ℕ} (hN:0<N):
    (N.log2:ℝ)+2≤(3/Real.log 2)*Real.log (2+(N:ℝ)):=by
  have H:2^N.log2≤N:=(Nat.le_log2 hN.ne').mp le_rfl
  have H':(2:ℝ)^N.log2≤(N:ℝ):=by exact_mod_cast H
  have HP:0<Real.log 2:=Real.log_pos (by norm_num)
  have HL:Real.log ((2:ℝ)^N.log2)≤Real.log (N:ℝ):=Real.log_le_log (pow_pos (by norm_num) _) H'
  rw [Real.log_pow] at HL
  have H2:Real.log (N:ℝ)≤Real.log (2+(N:ℝ)):=Real.log_le_log (by positivity) (by linarith)
  have H3:Real.log 2≤Real.log (2+(N:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  rw [div_mul_eq_mul_div,le_div_iff₀ HP]
  nlinarith

def partialPolygon (N:ℕ) (α:ℝ) (s:Spectrum):ℕ→Spectrum
  | 0=>s
  | k+1=>(partialPolygon N α s k).apply (centeredHalfspace (normalAngle N α (k:ℤ)) (edgeCenter N α (k:ℤ)))

lemma scalar_halfspace_fourth (s:Spectrum) (θ:ℝ) (c:Plane):
    (∫ x,‖(s.apply (centeredHalfspace θ c)).inverse x‖^4)≤16*(∫ x,‖s.inverse x‖^4):=by
  have H:=common_halfspace_square_centers (fun _:Unit=>s) θ (fun _=>c)
  have H':=pow_le_pow_left₀ (show 0≤squareEnergy (fun _:Unit=>(s.apply (centeredHalfspace θ c)).inverse) from Real.sqrt_nonneg _) H 2
  rw [mul_pow,squareEnergy_sq,squareEnergy_sq] at H'
  simp only [squareProfile,Fintype.sum_unique] at H'
  simp_rw [←pow_mul] at H'
  norm_num at H'
  exact H'

lemma partialPolygon_bound (N:ℕ) (α:ℝ) (s:Spectrum) (k:ℕ):
    (∫ x,‖(partialPolygon N α s k).inverse x‖^4)≤(16:ℝ)^k*(∫ x,‖s.inverse x‖^4):=by
  induction k with
  | zero=>simp [partialPolygon]
  | succ k hk=>
    rw [partialPolygon]
    exact (scalar_halfspace_fourth _ _ _).trans ((mul_le_mul_of_nonneg_left hk (by norm_num)).trans_eq (by rw [pow_succ];ring))

lemma partialPolygon_fn (N:ℕ) (α:ℝ) (s:Spectrum) (k:ℕ) (ξ:Plane):
    partialPolygon N α s k ξ=(if ∀ j<k,coord (normalAngle N α (j:ℤ)) ξ≤apothem N then 1 else 0)*s ξ:=by
  induction k with
  | zero=>simp [partialPolygon]
  | succ k ih=>
    change centeredHalfspace (normalAngle N α (k:ℤ)) (edgeCenter N α k) ξ*partialPolygon N α s k ξ=_
    rw [ih]
    change (if coord (normalAngle N α (k:ℤ)) (ξ-edgeCenter N α k)≤0 then 1 else 0)*_=_
    simp only [coord_sub,edgeCenter_coord,sub_nonpos]
    by_cases hk:coord (normalAngle N α (k:ℤ)) ξ≤apothem N
    · have He:(∀ j<k+1,coord (normalAngle N α (j:ℤ)) ξ≤apothem N)↔∀ j<k,coord (normalAngle N α (j:ℤ)) ξ≤apothem N:=by
        constructor
        · intro H j hj;exact H j (by omega)
        · intro H j hj
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
          · exact H j h
          · rwa [h]
      simp [hk,He]
    · have H:¬∀ j<k+1,coord (normalAngle N α (j:ℤ)) ξ≤apothem N:=fun h=>hk (h k (by omega))
      simp [hk,H]

lemma small_polygon_bound {N:ℕ} (hN:0<N) (α:ℝ) (s:Spectrum):
    (∫ x,‖(s.apply (polygonSymbol N α)).inverse x‖^4)≤(16:ℝ)^N*(∫ x,‖s.inverse x‖^4):=by
  have H:(s.apply (polygonSymbol N α)).inverse=(partialPolygon N α s N).inverse:=by
    apply Spectrum.inverse_eq_ae _ _
    exact Eventually.of_forall fun ξ=>by
      change polygonSymbol N α ξ*s ξ=_
      rw [partialPolygon_fn]
      have H:ξ∈polygon N α↔∀ j<N,coord (normalAngle N α (j:ℤ)) ξ≤apothem N:=by
        rw [polygon_finite hN];constructor
        · intro h j hj;exact h ⟨j,hj⟩
        · intro h j;exact h j j.isLt
      by_cases h:ξ∈polygon N α
      · rw [if_pos (H.mp h)];simp [polygonSymbol,h]
      · rw [if_neg (fun hh=>h (H.mpr hh))];simp [polygonSymbol,h]
  rw [H]
  exact partialPolygon_bound N α s N

theorem actual_regular_polygon_spectral_upper :
    ∃ D:ℝ,0<D∧∀ (N:ℕ),3≤N→∀ (α:ℝ) (s:Spectrum),
      (∫ x,‖(s.apply (polygonSymbol N α)).inverse x‖^4)≤
        D*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨B,hB,HB⟩:=actual_boundary_upper
  obtain ⟨A,hA,HA⟩:=actual_smooth_disk_interior
  let L:=Real.log 2
  have hL:0<L:=Real.log_pos (by norm_num)
  let D:=1+8*(A*(3/L)^4+B)+(16:ℝ)^1024/L^4
  refine ⟨D,by unfold D;positivity,?_⟩
  intro N hN α s
  have hI:0≤∫ x,‖s.inverse x‖^4:=integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _
  have hlog:L≤Real.log (2+(N:ℝ)):=Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hlog0:0≤Real.log (2+(N:ℝ)):=hL.le.trans hlog
  by_cases hBig:1024≤N
  · let J:=N.log2
    obtain ⟨hJ,hd,h1,h2⟩:=log2_scale hBig
    have H1:=HB N (by omega) α J hd h1 h2 s
    have H2:=HA J (by omega) s
    have H3:=log2_le_log (by omega:0<N)
    have H4:=pow_le_pow_left₀ (show 0≤(J:ℝ)+2 by positivity) H3 4
    rw [mul_pow] at H4
    have H2':(∫ x,‖(diskInteriorSpectrum s J).inverse x‖^4)≤A*(3/L)^4*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=
      H2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H4 hA) hI).trans_eq (by ring))
    have HI:(∫ x,‖(s.apply (polygonSymbol N α)).inverse x‖^4)≤
      8*((∫ x,‖(diskInteriorSpectrum s J).inverse x‖^4)+(∫ x,‖(rawBoundary s N α J).inverse x‖^4)):=by
      rw [←integral_add (square_norm_integrable (diskInteriorSpectrum s J).inverse_mem4)
        (square_norm_integrable (rawBoundary s N α J).inverse_mem4),←integral_const_mul]
      apply integral_mono (square_norm_integrable (s.apply (polygonSymbol N α)).inverse_mem4)
        (((square_norm_integrable (diskInteriorSpectrum s J).inverse_mem4).add (square_norm_integrable (rawBoundary s N α J).inverse_mem4)).const_mul _)
      intro x
      change ‖(s.apply (polygonSymbol N α)).inverse x‖^4≤_
      rw [polygon_inverse_decomp (by omega:128≤N) α h1]
      have H:=finite_sum_fourth (univ:Finset (Fin 2)) (fun i=>![(diskInteriorSpectrum s J).inverse x,(rawBoundary s N α J).inverse x] i)
      norm_num [Fin.sum_univ_two] at H
      exact H
    have HH:=mul_le_mul_of_nonneg_left (add_le_add H2' H1) (by norm_num:0≤(8:ℝ))
    refine HI.trans (HH.trans ?_)
    have HD:8*(A*(3/L)^4+B)≤D:=by
      unfold D
      have H:0≤(16:ℝ)^1024/L^4:=by positivity
      linarith
    have Hmul:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HD (pow_nonneg hlog0 4)) hI
    convert Hmul using 1 <;> ring
  · have H:=small_polygon_bound (by omega:0<N) α s
    have HN:N≤1024:=by omega
    have H1:(16:ℝ)^N≤16^1024:=pow_le_pow_right₀ (by norm_num) HN
    have H2:16^1024≤D*(Real.log (2+(N:ℝ)))^4:=by
      have HD:(16:ℝ)^1024/L^4≤D:=by
        unfold D
        have H:0≤8*(A*(3/L)^4+B):=by positivity
        linarith
      have HE:=pow_le_pow_left₀ hL.le hlog 4
      calc
        _=(16:ℝ)^1024/L^4*L^4:=by field_simp [hL.ne']
        _≤D*(Real.log (2+(N:ℝ)))^4:=mul_le_mul HD HE (pow_nonneg hL.le _) (by unfold D;positivity)
    exact H.trans (mul_le_mul_of_nonneg_right (H1.trans H2) hI)

end
end R210.Actual
