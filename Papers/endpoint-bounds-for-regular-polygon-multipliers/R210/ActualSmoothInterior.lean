import R210.ActualSmoothDiskUpper
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def diskInteriorSpectrum (s:Spectrum) (J:ℕ):Spectrum:=(s.apply (spectrumOfSchwartz (smoothDiskSchwartz J)).symbol)

lemma smoothDisk_telescope {J:ℕ} (hj:6≤J) (ξ:Plane):
    smoothDiskFn J ξ=smoothDiskFn 6 ξ+∑ j∈Finset.Icc 7 J,(bandFn j ξ:ℂ):=by
  induction J,hj using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega),←add_assoc,←ih,←band_telescoping]
    ring

lemma diskInterior_inverse {J:ℕ} (hj:6≤J) (s:Spectrum) (x:Plane):
    (diskInteriorSpectrum s J).inverse x=(diskInteriorSpectrum s 6).inverse x+∑ j∈Finset.Icc 7 J,(rawBand s j).inverse x:=by
  let U:=Finset.Icc 7 J
  let A:Option U→Spectrum:=fun j=>match j with
    | none=>diskInteriorSpectrum s 6
    | some j=>rawBand s j
  calc
    _=(sumSpectrum A).inverse x:=by
      apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
      change smoothDiskFn J ξ*s ξ=∑ j,A j ξ
      rw [Fintype.sum_option]
      change _=smoothDiskFn 6 ξ*s ξ+∑ j:U,↑(bandFn j ξ*1)*s ξ
      rw [←Finset.sum_mul,←add_mul]
      congr 1
      simp only [mul_one]
      rw [smoothDisk_telescope hj]
      congr 1
      exact Finset.sum_attach U (fun j:ℕ=>(bandFn j ξ:ℂ)) |>.symm
    _=_:=by
      rw [sumSpectrum_inverse,Fintype.sum_option]
      change _ = _
      exact congrArg ((diskInteriorSpectrum s 6).inverse x+·) (Finset.sum_attach U (fun j:ℕ=>(rawBand s j).inverse x))

theorem actual_smooth_disk_interior :
    ∃ C:ℝ,0≤C∧∀ (J:ℕ),6≤J→∀ s:Spectrum,
      (∫ x,‖(diskInteriorSpectrum s J).inverse x‖^4)≤C*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨D,hD,HD⟩:=actual_smooth_disk_high
  let a:=smoothDiskSchwartz 6
  let B:ℝ:=1+∫ z:Plane,‖(spectrumOfSchwartz a).inverse z‖
  have hB0 : 0 ≤ ∫ z:Plane,‖(spectrumOfSchwartz a).inverse z‖ := integral_nonneg (fun z=>norm_nonneg _)
  have hB:0<B:=by unfold B;linarith [hB0]
  have hA:∀ x,‖a x‖≤1:=by intro ξ;change ‖(discStep (radialDeficit ξ/(coarseH 6)^2):ℂ)‖≤1;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (discStep_bounds _).1];exact (discStep_bounds _).2
  let C:=8*(32*B^2+D)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro J hJ s
  have H0:=actual_fixed_smooth_multiplier a (K:=1) (B:=B) (by norm_num) hB hA (by unfold B;linarith) s
  rw [one_pow,mul_one] at H0
  have H1:=HD J s
  let g:=fun x=>(diskInteriorSpectrum s 6).inverse x
  let h:=fun x=>∑ j∈Finset.Icc 7 J,(rawBand s j).inverse x
  have hg:MemLp g 4 volume:=(diskInteriorSpectrum s 6).inverse_mem4
  have hh:MemLp h 4 volume:=memLp_finset_sum _ (fun j _=>(rawBand s j).inverse_mem4)
  have HI:(∫ x,‖(diskInteriorSpectrum s J).inverse x‖^4)≤8*((∫ x,‖g x‖^4)+(∫ x,‖h x‖^4)):=by
    rw [←integral_add (square_norm_integrable hg) (square_norm_integrable hh),←integral_const_mul]
    apply integral_mono (square_norm_integrable (diskInteriorSpectrum s J).inverse_mem4)
      (((square_norm_integrable hg).add (square_norm_integrable hh)).const_mul _)
    intro x
    change ‖(diskInteriorSpectrum s J).inverse x‖^4≤8*(‖g x‖^4+‖h x‖^4)
    rw [diskInterior_inverse hJ]
    change ‖g x+h x‖^4≤8*(‖g x‖^4+‖h x‖^4)
    have H:=finite_sum_fourth (univ:Finset (Fin 2)) (fun i=>![g x,h x] i)
    norm_num [Fin.sum_univ_two] at H
    exact H
  have HE:1≤((J:ℝ)+2)^4:=one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) J])
  have hI:0≤∫ x,‖s.inverse x‖^4:=integral_nonneg fun x=>pow_nonneg (norm_nonneg _) _
  have H0' : (∫ x,‖g x‖^4)≤32*B^2*((J:ℝ)+2)^4*(∫ x,‖s.inverse x‖^4):=
    H0.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) HE) hI)
  exact HI.trans ((mul_le_mul_of_nonneg_left (add_le_add H0' H1) (by norm_num)).trans_eq (by unfold C;ring))
end
end R210.Actual
