import Gilbert.UniformUpper
noncomputable section
open scoped BigOperators
namespace GS
/-- Pointwise strong concavity of t^p on [0,2], including the nondifferentiable endpoint 0. -/
theorem power_strong_concavity {p z φ : ℝ} (hp : 0<p) (hp' : p<1)
    (hz : z∈Set.Icc (0:ℝ) 1) (hφ : φ∈Set.Icc (0:ℝ) 1) :
    (p*(1-p)*(2:ℝ)^(p-2)/2)*φ*(1-φ) ≤ (z+φ)^p-(1-φ)*z^p-φ*(z+1)^p := by
  let c := p*(1-p)*(2:ℝ)^(p-2)/2
  let f := fun t : ℝ => t^p+c*t^2
  let g := fun t : ℝ => p*t^(p-1)+c*(2*t)
  let h := fun t : ℝ => p*((p-1)*t^(p-1-1))+c*2
  have conc : ConcaveOn ℝ (Set.Icc (0:ℝ) 2) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=g) (f'':=h) (convex_Icc ..)
    · exact ((Real.continuous_rpow_const hp.le).add (continuous_const.mul (continuous_id.pow 2))).continuousOn
    · intro t ht; rw [interior_Icc] at ht
      apply HasDerivAt.hasDerivWithinAt
      have D := (Real.hasDerivAt_rpow_const (p:=p) (Or.inl ht.1.ne')).add
        (((hasDerivAt_id t).pow 2).const_mul c)
      convert D using 1 <;> simp [f,g, id_eq] <;> ring
    · intro t ht; rw [interior_Icc] at ht
      apply HasDerivAt.hasDerivWithinAt
      have D := ((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl ht.1.ne')).const_mul p).add
        (((hasDerivAt_id t).const_mul 2).const_mul c)
      convert D using 1 <;> simp [g,h,id_eq]
    · intro t ht; rw [interior_Icc] at ht
      have lower := Real.rpow_le_rpow_of_nonpos ht.1 ht.2.le (show p-2≤0 by linarith)
      have ma := mul_le_mul_of_nonneg_left lower (mul_nonneg hp.le (sub_nonneg.mpr hp'.le))
      dsimp only [h,c]
      rw [show p-1-1=p-2 by ring]; nlinarith only [ma]
  have expr := conc.2 (x:=z) (y:=z+1) (show z∈Set.Icc (0:ℝ) 2 from ⟨hz.1,by linarith [hz.2]⟩)
      (show z+1∈Set.Icc (0:ℝ) 2 from ⟨by linarith [hz.1],by linarith [hz.2]⟩)
      (show 0≤1-φ by linarith [hφ.2]) hφ.1 (show 1-φ+φ=1 by ring)
  simp only [smul_eq_mul,f] at expr
  rw [show (1-φ)*z+φ*(z+1)=z+φ by ring] at expr
  change c*φ*(1-φ)≤_
  nlinarith only [expr]

/-- Diminishing increments avoid a rearrangement/integration library:
A+t and T are complementary affine combinations of A and T+t. -/
theorem diminishing_increment {p A T t : ℝ} (hp : 0<p) (hp' : p≤1)
    (A0 : 0≤A) (AT : A≤T) (t0 : 0≤t) :
    (T+t)^p-T^p ≤ (A+t)^p-A^p := by
  by_cases pos : 0<T+t-A
  · let α := t/(T+t-A)
    have a0 : 0≤α := div_nonneg t0 pos.le
    have a1 : α≤1 := (div_le_one pos).mpr (by linarith)
    have conc := Real.concaveOn_rpow hp.le hp'
    have A' : A ∈ Set.Ici (0:ℝ) := A0
    have T' : T+t ∈ Set.Ici (0:ℝ) := by change 0≤T+t; linarith
    have u := conc.2 A' T' (show 0≤1-α by linarith) a0 (show 1-α+α=1 by ring)
    have v := conc.2 A' T' a0 (show 0≤1-α by linarith) (show α+(1-α)=1 by ring)
    have id : α*(T+t-A)=t := div_mul_cancel₀ t pos.ne'
    simp only [smul_eq_mul] at u v
    rw [show (1-α)*A+α*(T+t)=A+t by nlinarith only [id]] at u
    rw [show α*A+(1-α)*(T+t)=T by nlinarith only [id]] at v
    linarith
  · have : t=0 := by linarith
    simp [this]

/-- Local [T,T+x] contribution used to telescope the first axial-gap estimate.
Here A is the already selected mass below T, so A ≤ T. -/
theorem axial_step {p A T x φ : ℝ} (hp : 0<p) (hp' : p<1) (A0 : 0≤A)
    (AT : A≤T) (Tx : T≤x) (x0 : 0<x) (fr : φ∈Set.Icc (0:ℝ) 1) :
    φ*((T+x)^p-T^p)+(p*(1-p)*(2:ℝ)^(p-2)/4)*x^p*min φ (1-φ) ≤ (A+x*φ)^p-A^p := by
  let z := T/x
  have zbound : z∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (A0.trans AT) x0.le,(div_le_one x0).mpr Tx⟩
  have scaled := mul_le_mul_of_nonneg_left (power_strong_concavity hp hp' zbound fr)
    (Real.rpow_nonneg x0.le p)
  have norm (a : ℝ) (a0 : 0≤a) : x^p*(z+a)^p=(T+x*a)^p := by
    rw [←Real.mul_rpow x0.le (by linarith [zbound.1] : 0≤z+a),mul_add,show x*z=T by dsimp [z]; field_simp]
  have at0 := norm 0 le_rfl
  simp only [add_zero,mul_zero] at at0
  have at1 := norm 1 (by norm_num)
  simp only [mul_one] at at1
  have φnon : 0≤φ*(1-φ) := mul_nonneg fr.1 (by linarith [fr.2])
  have mn : min φ (1-φ) ≤ 2*(φ*(1-φ)) := by
    by_cases l : φ≤1/2
    · rw [min_eq_left (by linarith)]
      nlinarith only [mul_nonneg fr.1 (show 0≤1-2*φ by linarith)]
    · rw [min_eq_right (by linarith)]
      nlinarith only [mul_nonneg (show 0≤1-φ by linarith [fr.2]) (show 0≤2*φ-1 by linarith)]
  have gapPos : 0 < 1-p := sub_pos.mpr hp'
  have C : 0 ≤ (p*(1-p)*(2:ℝ)^(p-2)/4)*x^p := by positivity
  have small := mul_le_mul_of_nonneg_left mn C
  apply le_trans _ (diminishing_increment hp hp'.le A0 AT (mul_nonneg x0.le fr.1))
  have form : x^p*((z+φ)^p-(1-φ)*z^p-φ*(z+1)^p) =
      (T+x*φ)^p-(1-φ)*T^p-φ*(T+x)^p := by
    rw [←norm φ fr.1,←at0,←at1]; ring
  rw [form] at scaled
  nlinarith only [scaled,small]
end GS
