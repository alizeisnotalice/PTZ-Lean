import R493.BFBandAlgebra
namespace R493
open MeasureTheory Set Filter Metric
open scoped FourierTransform SchwartzMap RealInnerProductSpace Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def BFdilate {d:ℕ} (t:ℝ) (ht:0<t) (φ:𝓢(DVec d,ℂ)) : 𝓢(DVec d,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (dilationChange (d:=d) t ht.ne') φ

lemma BFdilate_apply {d:ℕ} (t:ℝ) (ht:0<t) (φ:𝓢(DVec d,ℂ)) (x:DVec d) :
    BFdilate t ht φ x=φ (t • x) := by
  change φ (dilationChange t ht.ne' x)=_
  rw [dilationChange_apply]

theorem BFband_dilate {d:ℕ} {ρ:ℝ} (φ:𝓢(DVec d,ℂ)) (hφ:BFBand ρ φ) (t:ℝ) (ht:0<t) :
    BFBand (t*ρ) (BFdilate t ht φ) := by
  intro ξ hξ
  change 𝓕 (fun x=>φ (dilationChange t ht.ne' x)) ξ=0
  rw [fourier_comp_actualLinearChange]
  apply mul_eq_zero_of_right
  apply hφ
  rw [dilationDual_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ht.le)]
  rw [←div_eq_inv_mul]
  exact (lt_div_iff₀ ht).mpr (by linarith [hξ])

theorem BFband_translate {d:ℕ} {ρ:ℝ} (φ:𝓢(DVec d,ℂ)) (hφ:BFBand ρ φ) (a:DVec d) :
    BFBand ρ (translateSchwartz a φ) := by
  intro ξ hξ
  rw [translateSchwartz_fourier,hφ ξ hξ,mul_zero]

theorem BFsmall_band_lower (d:ℕ) (hd:1≤d) :
    ∃ φ:𝓢(DVec d,ℂ), BFBand (1/4:ℝ) φ ∧ ∀ x, ‖x‖≤1→1≤‖φ x‖ := by
  obtain ⟨p,hband,hp⟩ := cutoff_exists d
  let t : ℝ := 1/4
  have ht:0<t := by norm_num [t]
  refine ⟨BFdilate t ht p,?_,?_⟩
  · have h := BFband_dilate p hband t ht
    simpa [t] using h
  · intro x hx
    rw [BFdilate_apply]
    apply hp
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    have hs : 1≤Real.sqrt (d:ℝ) := by
      exact (Real.sqrt_le_sqrt (show (1:ℝ)≤d by exact_mod_cast hd)).trans_eq' Real.sqrt_one.symm
    dsimp[t]
    linarith

/-- Build an actual, everywhere nonnegative Schwartz profile, positive on
the entire unit ball. The signed quadratic profile retains compact Fourier
support; it is not a prescribed frequency surrogate. -/
theorem BFprofile (d:ℕ) (hd:1≤d) :
    ∃ α:ℝ, 0<α ∧ ∃ (v:𝓢(DVec d,ℂ)) (q:DVec d→ℝ), BFBand 1 v ∧
      (∀ x, v x=(((1-‖x‖^2)*q x:ℝ):ℂ)) ∧
      (∀ x, 0≤q x) ∧ (∀ x,‖x‖≤1→α≤q x) ∧
      (∀ x,(1+‖x‖^2)*q x≤1) := by
  obtain ⟨p,hp,hlo⟩ := BFsmall_band_lower d hd
  let P := schwartzMul p (BFconjSchwartz p)
  have hPb : BFBand (1/2:ℝ) P := by
    have H := BFband_mul p (BFconjSchwartz p) hp (BFband_conj p hp)
    have hr : (1/4:ℝ)+(1/4:ℝ)=1/2 := by norm_num
    rw [hr] at H
    exact H
  have hP (x:DVec d) : P x=((‖p x‖^2:ℝ):ℂ) := by
    dsimp only [P]
    rw [schwartzMul_apply,BFconjSchwartz_apply,Complex.ofReal_pow]
    exact Complex.mul_conj' _
  let C0 := SchwartzMap.seminorm ℝ 0 0 P
  let C2 := SchwartzMap.seminorm ℝ 2 0 P
  have hC0 : 0≤C0 := apply_nonneg _ _
  have hC2 : 0≤C2 := apply_nonneg _ _
  let a := (1+C0+C2)⁻¹
  have ha : 0<a := by dsimp[a]; positivity
  let ψ : 𝓢(DVec d,ℂ) := ((a:ℝ):ℂ) • P
  let q := fun x => a*‖p x‖^2
  have hψb : BFBand (1/2:ℝ) ψ := BFband_smul hPb _
  have hψ (x:DVec d) : ψ x=(q x:ℂ) := by
    simp [ψ,q,SchwartzMap.smul_apply,smul_eq_mul,hP]
  have hq : ∀ x,0≤q x := fun x=>by dsimp[q]; positivity
  have hql : ∀ x,‖x‖≤1→a≤q x := by
    intro x hx
    have h := hlo x hx
    dsimp[q]
    simpa using mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h 2) ha.le
  have hqu (x:DVec d) : (1+‖x‖^2)*q x≤1 := by
    have h0 : ‖P x‖≤C0 := SchwartzMap.norm_le_seminorm ℝ P x
    have h2 : ‖x‖^2*‖P x‖≤C2 := by simpa using (SchwartzMap.le_seminorm ℝ 2 0 P x)
    rw [hP,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h0 h2
    dsimp[q,a]
    have hpos : 0<1+C0+C2 := by positivity
    rw [show (1+‖x‖^2)*((1+C0+C2)⁻¹*‖p x‖^2)=
      ((1+‖x‖^2)*‖p x‖^2)/(1+C0+C2) by ring,div_le_iff₀ hpos]
    nlinarith
  obtain ⟨Ψ,hΨ,hΨeval⟩ := BFband_radial_sq ψ hψb
  let v := ψ-Ψ
  have hvb : BFBand (1/2:ℝ) v := BFband_sub hψb hΨ
  refine ⟨a,ha,v,q,fun ξ hξ=>hvb ξ (by linarith),?_,hq,hql,hqu⟩
  intro x
  change ψ x-Ψ x=_
  rw [hΨeval,hψ]
  push_cast; ring
end
end R493
