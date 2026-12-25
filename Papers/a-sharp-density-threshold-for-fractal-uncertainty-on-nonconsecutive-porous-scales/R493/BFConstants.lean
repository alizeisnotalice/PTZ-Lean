import Mathlib
namespace R493
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

def bfDelta (ν cA C : ℝ) : ℝ := (min (1/8) (cA*ν/(64*C)))^2
def bfGain (ν cA C : ℝ) : ℝ := cA*ν*Real.sqrt (bfDelta ν cA C)/32

lemma bfDelta_properties (ν cA C : ℝ) (hν : 0 < ν) (hA : 0 < cA) (hC : 0 < C) :
    0 < bfDelta ν cA C ∧ bfDelta ν cA C<1/16 ∧
      0 < bfGain ν cA C ∧ C*bfDelta ν cA C≤cA*ν*Real.sqrt (bfDelta ν cA C)/64 := by
  let s : ℝ := min (1/8) (cA*ν/(64*C))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1/8 := min_le_left _ _
  have hs2 : s ≤ cA*ν/(64*C) := min_le_right _ _
  have hsSq : Real.sqrt (bfDelta ν cA C)=s := Real.sqrt_sq hs.le
  have hδ : 0 < bfDelta ν cA C := by change 0 < s^2; positivity
  have hsBound : s^2 ≤ (1/8:ℝ)^2 := (sq_le_sq₀ hs.le (by norm_num)).2 hs1
  refine ⟨hδ,by change s^2<1/16; nlinarith,?_,?_⟩
  · unfold bfGain; rw [hsSq]; positivity
  · rw [hsSq]
    have HH := (le_div_iff₀ (by positivity : 0 < 64*C)).1 hs2
    have H := mul_le_mul_of_nonneg_right HH hs.le
    change C*s^2 ≤ cA*ν*s/64
    nlinarith

def bfOrder (ν P : ℝ) : ℕ := ⌊ν*P/8⌋₊

lemma bfOrder_bounds (ν P : ℝ) (hν : 0 < ν) (hP : 0 < P) (hH : 16/ν ≤ P) :
    0 < bfOrder ν P ∧ ν*P/16 ≤ bfOrder ν P ∧ (bfOrder ν P:ℝ) ≤ ν*P/8 := by
  have hh : 2 ≤ ν*P/8 := by
    have H := (div_le_iff₀ hν).1 hH
    nlinarith
  have hfloor := Nat.lt_floor_add_one (ν*P/8)
  have hfloor2 := Nat.floor_le (show 0 ≤ ν*P/8 by positivity)
  have hh' : (1:ℝ) ≤ (bfOrder ν P:ℝ) := by unfold bfOrder; linarith
  refine ⟨by exact_mod_cast hh',?_,hfloor2⟩
  unfold bfOrder
  linarith
lemma bfOrder_freq_width (ν r ℓ delta : ℝ) (hν : 0 < ν) (hr : 0 < r) (hδ : 0 < delta)
    (hℓ : 4/ν ≤ ℓ) :
    1+(bfOrder ν (r*ℓ):ℝ)/((1/2+2*delta)*r) ≤ ν*ℓ/2 := by
  have hνℓ := (div_le_iff₀ hν).1 hℓ
  have hℓ' : 0 < ℓ := (by positivity : 0 < 4/ν).trans_le hℓ
  have hf := Nat.floor_le (show 0 ≤ ν*(r*ℓ)/8 by positivity)
  have hb : 0 < (1/2+2*delta)*r := by positivity
  have hdiv : (bfOrder ν (r*ℓ):ℝ)/((1/2+2*delta)*r) ≤ ν*ℓ/4 := by
    apply (div_le_iff₀ hb).2
    unfold bfOrder
    exact hf.trans (by nlinarith [mul_nonneg (mul_nonneg hν.le hℓ'.le) (mul_nonneg hδ.le hr.le)])
  linarith

lemma bfExponent_gain (ν cA C P : ℝ) (hν : 0 < ν) (hA : 0 < cA) (hC : 0 < C)
    (hP : 0 < P) (hH : 16/ν ≤ P) :
    C*(1+bfDelta ν cA C*P)-cA*(bfOrder ν P:ℝ)*Real.sqrt (bfDelta ν cA C) ≤
      C-bfGain ν cA C*P := by
  obtain ⟨hδ,hδ',hg,hbal⟩ := bfDelta_properties ν cA C hν hA hC
  obtain ⟨hn,hnlo,hnhi⟩ := bfOrder_bounds ν P hν hP hH
  have H1 := mul_le_mul_of_nonneg_right hbal hP.le
  have H2 := mul_le_mul_of_nonneg_left hnlo (mul_nonneg hA.le (Real.sqrt_nonneg (bfDelta ν cA C)))
  unfold bfGain
  nlinarith only [H1,H2,mul_nonneg (mul_nonneg (mul_nonneg hA.le hν.le) hP.le)
    (Real.sqrt_nonneg (bfDelta ν cA C))]

lemma bfOrder_exp_upper (ν P : ℝ) (hν : 0 < ν) (hP : 0 < P) :
    (4:ℝ)^bfOrder ν P ≤ Real.exp (ν*Real.log 4/8*P) := by
  have hfloor : (bfOrder ν P:ℝ)≤ν*P/8 := Nat.floor_le (by positivity)
  have hlog := Real.log_pos (show 1 < (4:ℝ) by norm_num)
  have hh := mul_le_mul_of_nonneg_right hfloor hlog.le
  calc
    (4:ℝ)^bfOrder ν P = Real.exp ((bfOrder ν P:ℝ)*Real.log 4) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : 0 < (4:ℝ))]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [hh])

/-- Pure scalar final cap aggregation. Exponential coefficient from the
finite number of caps is absorbed into H, C, and c. -/
lemma bfAggregate_constants (C g b : ℝ) (K : ℕ) (hC : 0 < C) (hg : 0 < g) (hb : 0 ≤ b) :
    ∃ H Cf cf : ℝ,0 < H ∧ 0 < Cf ∧ 0 < cf ∧
      ∀ P : ℝ,H ≤ P→∀ X Y Z : ℝ,0 ≤ X→0 ≤ Y→
      Z ≤ X+2*(K:ℝ)*Real.exp (C-g*P)*(Real.exp (b*P)*X+Y) →
      Z ≤ Real.exp (Cf*P)*X+Real.exp (-cf*P)*Y := by
  let cf := g/2
  let Cf := C+2*(K:ℝ)+b+1
  let H := max 1 (2*(C+2*(K:ℝ))/g)
  have hcf : 0 < cf := by dsimp [cf]; positivity
  have hcf' : 0 < Cf := by dsimp [Cf]; positivity
  have hH : 0 < H := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨H,Cf,cf,hH,hcf',hcf,?_⟩
  intro P hHP X Y Z hX hY hZ
  have hP1 : 1 ≤ P := (le_max_left _ _).trans hHP
  have hlarge : 2*(C+2*(K:ℝ))/g ≤ P := (le_max_right _ _).trans hHP
  have hlarge' := (div_le_iff₀ hg).1 hlarge
  have hKexp : 2*(K:ℝ) ≤ Real.exp (2*(K:ℝ)) :=
    (by linarith : 2*(K:ℝ) ≤ 2*(K:ℝ)+1).trans (Real.add_one_le_exp _)
  have hYcoef : 2*(K:ℝ)*Real.exp (C-g*P) ≤ Real.exp (-cf*P) := by
    calc
      _ ≤ Real.exp (2*(K:ℝ))*Real.exp (C-g*P) :=
        mul_le_mul_of_nonneg_right hKexp (Real.exp_nonneg _)
      _ = Real.exp (C+2*(K:ℝ)-g*P) := by rw [←Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [cf]; linarith)
  have hXcoef : 1+2*(K:ℝ)*Real.exp (C-g*P)*Real.exp (b*P) ≤ Real.exp (Cf*P) := by
    have hh : 2*(K:ℝ)*Real.exp (C-g*P)*Real.exp (b*P) ≤ Real.exp ((C+2*(K:ℝ)+b)*P) := by
      calc
        _ ≤ Real.exp (2*(K:ℝ))*Real.exp (C-g*P)*Real.exp (b*P) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKexp (Real.exp_nonneg _)) (Real.exp_nonneg _)
        _ = Real.exp (2*(K:ℝ)+C-g*P+b*P) := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by
          have hP0 : 0≤P := by linarith
          have hK0 : 0≤C+2*(K:ℝ) := by positivity
          nlinarith only [mul_nonneg hg.le hP0,mul_nonneg hK0 (sub_nonneg.mpr hP1)])
    have hP0 : 0 ≤ P := by linarith
    have h1 : 1 ≤ Real.exp ((C+2*(K:ℝ)+b)*P) := Real.one_le_exp (by positivity)
    calc
      _ ≤ 2*Real.exp ((C+2*(K:ℝ)+b)*P) := by linarith
      _ ≤ Real.exp P*Real.exp ((C+2*(K:ℝ)+b)*P) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact (by linarith : (2:ℝ) ≤ P+1).trans (Real.add_one_le_exp _)
      _ = _ := by rw [←Real.exp_add]; congr 1; dsimp [Cf]; ring
  have hh := add_le_add (mul_le_mul_of_nonneg_right hXcoef hX) (mul_le_mul_of_nonneg_right hYcoef hY)
  exact hZ.trans (by nlinarith only [hh])

end
end R493
