import R210.ActualBoundaryUpper
import R210.ActualAngularPatches
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma coord_quarter (θ:ℝ) (ξ:Plane):coord θ (quarterRotate ξ)=coord (θ-Real.pi/2) ξ:=by
  unfold coord;rw [quarterRotate_apply,Real.cos_sub,Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
  simp
  ring

lemma coord_rotateIndex (θ:ℝ) (i:Fin 4) (ξ:Plane):
    coord θ (rotateIndex i ξ)=coord (θ-(i.val:ℝ)*Real.pi/2) ξ:=by
  fin_cases i
  · simp [rotateIndex]
  · simp [rotateIndex,coord_quarter]
  · simp [rotateIndex,coord_quarter]
    congr 1;ring
  · simp [rotateIndex,coord_quarter]
    congr 1;ring

lemma polygon_rotateIndex (N:ℕ) (α:ℝ) (i:Fin 4) (ξ:Plane):
    rotateIndex i ξ∈polygon N α↔ξ∈polygon N (α-(i.val:ℝ)*Real.pi/2):=by
  change (∀ j:ℤ,coord (normalAngle N α j) (rotateIndex i ξ)≤apothem N)↔_
  simp_rw [coord_rotateIndex]
  have H:∀ j:ℤ,normalAngle N α j-(i.val:ℝ)*Real.pi/2=normalAngle N (α-(i.val:ℝ)*Real.pi/2) j:=by intro j;unfold normalAngle;ring
  simp_rw [H]
  rfl

lemma polygon_rotateSymm (N:ℕ) (α:ℝ) (i:Fin 4) (ξ:Plane):
    (rotateIndex i).symm ξ∈polygon N α↔ξ∈polygon N (α+(i.val:ℝ)*Real.pi/2):=by
  have H:=polygon_rotateIndex N (α+(i.val:ℝ)*Real.pi/2) i ((rotateIndex i).symm ξ)
  rw [LinearIsometryEquiv.apply_symm_apply,add_sub_cancel_right] at H
  exact H.symm

lemma boundary_rotates (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1)
    (N:ℕ) (α:ℝ) (i:Fin 4) (J:ℕ) (x:Plane):
    (boundarySpectrum (s.rotate (rotateIndex i).symm) (Q ∘ (rotateIndex i).symm)
      (hQ.comp (rotateIndex i).symm.continuous) (fun ξ=>hQb ((rotateIndex i).symm ξ))
      N (α+(i.val:ℝ)*Real.pi/2) J).inverse x=
    (boundarySpectrum s Q hQ hQb N α J).inverse ((rotateIndex i).symm x):=by
  rw [←Spectrum.rotate_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
  let R:=(rotateIndex i).symm
  change polygonSymbol N (α+(i.val:ℝ)*Real.pi/2) ξ*(↑(boundaryFn J ξ*Q (R ξ))*s (R ξ))=
    polygonSymbol N α (R ξ)*(↑(boundaryFn J (R ξ)*Q (R ξ))*s (R ξ))
  have H:boundaryFn J (R ξ)=boundaryFn J ξ:=by unfold boundaryFn;rw [radialDeficit_rotate]
  rw [H]
  by_cases h:ξ∈polygon N (α+(i.val:ℝ)*Real.pi/2)
  · have h':R ξ∈polygon N α:=(polygon_rotateSymm N α i ξ).mpr h
    simp [polygonSymbol,h,h']
  · have h':R ξ∉polygon N α:=fun h'=>h ((polygon_rotateSymm N α i ξ).mp h')
    simp [polygonSymbol,h,h']

def rawBoundary (s:Spectrum) (N:ℕ) (α:ℝ) (J:ℕ):Spectrum:=boundarySpectrum s (fun _=>1) continuous_const (by simp) N α J

lemma boundary_norm_lower_scale {J:ℕ} (hd:coarseH J≤1/128) {ξ:Plane} (h:boundaryFn J ξ≠0):3/4≤‖ξ‖^2:=by
  have H:=boundary_support_deficit h
  rw [radialDeficit_norm] at H
  have H2:=pow_le_pow_left₀ (coarseH_pos J).le hd 2
  linarith [(abs_le.mp H).2]

lemma angularBoundary_sum (s:Spectrum) (N:ℕ) (α:ℝ) (J:ℕ) (hd:coarseH J≤1/128) (x:Plane):
    (rawBoundary s N α J).inverse x=∑ i:Fin 4,
      (boundarySpectrum s (angularPatch i) (angularPatch_smooth i).continuous
        (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) N α J).inverse x:=by
  rw [←sumSpectrum_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>?_))
  change polygonSymbol N α ξ*(↑(boundaryFn J ξ*1)*s ξ)=
    ∑ i:Fin 4,polygonSymbol N α ξ*(↑(boundaryFn J ξ*angularPatch i ξ)*s ξ)
  rw [←Finset.mul_sum,←Finset.sum_mul,←Complex.ofReal_sum,←Finset.mul_sum]
  by_cases H:boundaryFn J ξ=0
  · simp [H]
  · rw [angularPatch_sum ξ (boundary_norm_lower_scale hd H)]

theorem actual_boundary_upper :
    ∃ D:ℝ,0≤D∧∀ (N:ℕ) (hN:128≤N) (α:ℝ) (J:ℕ),
      coarseH J≤1/1024→1/(N:ℝ)≤coarseH J→coarseH J≤2/(N:ℝ)→∀ s:Spectrum,
      (∫ x,‖(rawBoundary s N α J).inverse x‖^4)
        ≤D*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=by
  have H (i:Fin 4):∃ D:ℝ,0≤D∧∀ (N:ℕ) (hN:128≤N) (α:ℝ) (J:ℕ),
      coarseH J≤1/1024→1/(N:ℝ)≤coarseH J→coarseH J≤2/(N:ℝ)→∀ s:Spectrum,
      (∫ x,‖(boundarySpectrum s (upperPatch i) (upperPatch_smooth i).continuous (upperPatch_bound i) N α J).inverse x‖^4)
      ≤D*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=
    actual_boundary_patch_upper _ (upperPatch_smooth i) (upperPatch_bound i) (upperPatch_support i)
  choose C hC HC using H
  let D:=64*∑ i,C i
  refine ⟨D,mul_nonneg (by norm_num) (sum_nonneg fun i _=>hC i),?_⟩
  intro N hN α J hd hd1 hd2 s
  let P:=fun i:Fin 4=>boundarySpectrum s (angularPatch i) (angularPatch_smooth i).continuous
      (fun ξ=>by rw [abs_of_nonneg (angularPatch_bounds i ξ).1];exact (angularPatch_bounds i ξ).2) N α J
  have hP:∀ i,(∫ x,‖(P i).inverse x‖^4)≤C i*(Real.log (2+(N:ℝ)))^4*(∫ x,‖s.inverse x‖^4):=by
    intro i
    let R:=(rotateIndex i).symm
    have Hi:=HC i N hN (α+(i.val:ℝ)*Real.pi/2) J hd hd1 hd2 (s.rotate R)
    rw [Spectrum.rotate_fourth] at Hi
    have he:∀ x,(boundarySpectrum (s.rotate R) (upperPatch i) (upperPatch_smooth i).continuous (upperPatch_bound i)
      N (α+(i.val:ℝ)*Real.pi/2) J).inverse x=(P i).inverse (R x):=by
      intro x
      exact boundary_rotates s (angularPatch i) (angularPatch_smooth i).continuous _ N α i J x
    simp_rw [he] at Hi
    have HM:=R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding (fun x:Plane=>‖(P i).inverse x‖^4)
    change (∫ x,‖(P i).inverse (R x)‖^4)=(∫ x,‖(P i).inverse x‖^4) at HM
    rw [HM] at Hi
    exact Hi
  simp_rw [angularBoundary_sum s N α J (show coarseH J≤1/128 by linarith)]
  change (∫ x,‖∑ i:Fin 4,(P i).inverse x‖^4)≤_
  have hI (i:Fin 4):MemLp (P i).inverse 4 volume:=(P i).inverse_mem4
  have hTot:MemLp (fun x=>∑ i:Fin 4,(P i).inverse x) 4 volume:=memLp_finset_sum _ (fun i _=>hI i)
  have hF (i:Fin 4):Integrable (fun x=>‖(P i).inverse x‖^4):=square_norm_integrable (hI i)
  have H1:(∫ x,‖∑ i:Fin 4,(P i).inverse x‖^4)≤64*∑ i:Fin 4,∫ x,‖(P i).inverse x‖^4:=by
    rw [←integral_finset_sum _ (fun i _=>hF i),←integral_const_mul]
    apply integral_mono (square_norm_integrable hTot) ((integrable_finset_sum _ (fun i _=>hF i)).const_mul 64)
    intro x
    have H:=finite_sum_fourth (univ:Finset (Fin 4)) (fun i=>(P i).inverse x)
    norm_num at H
    exact H
  refine H1.trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _=>hP i)) (by norm_num) |>.trans_eq ?_)
  unfold D
  rw [←sum_mul,←sum_mul]
  ring

end
end R210.Actual
