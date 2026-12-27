import Caloric.ActualSpatialSeparation
import Caloric.ActualDisplacedFirstMoment
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Data.Real.Archimedean

/-! Exact finite Gaussian counting for 1-separated points on the real
line. Partition into two sides and natural unit bins around the pole;
there is at most one point per side/bin. The monotone sum/integral
comparison is for the genuine normalized one-dimensional Gaussian.
The two actual last-digit Cantor families give the source 4D^{-1/2}
bound, also at enlarged duration D+4r. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real Finset ProbabilityTheory

lemma releaseGaussian_antitone_positive {t:ℝ} (ht:0<t) : AntitoneOn (releaseGaussian t) (Ici 0) := by
  intro u hu v hv huv
  change 0≤u at hu
  change 0≤v at hv
  unfold releaseGaussian
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hu huv 2)) (by positivity)

lemma releaseGaussian_symm (t u:ℝ) : releaseGaussian t (-u)=releaseGaussian t u := by unfold releaseGaussian;rw [neg_sq]
lemma releaseGaussian_abs (t u:ℝ) : releaseGaussian t |u|=releaseGaussian t u := by unfold releaseGaussian;rw [sq_abs]

lemma separated_bins_injectiveOn {ι:Type*} (S:Finset ι) (x:ι→ℝ) (y:ℝ)
    (hSep:∀a∈S,∀b∈S,a≠b→1≤|x a-x b|) :
    Set.InjOn (fun e:ι=>(decide (y≤x e),⌊|x e-y|⌋₊)) (↑S:Set ι) := by
  classical
  intro a ha b hb hep
  by_contra hne
  have h1 := hSep a ha b hb hne
  have hside := congrArg Prod.fst hep
  have hfloor := congrArg Prod.snd hep
  have hA : (⌊|x a-y|⌋₊:ℝ)≤|x a-y| := Nat.floor_le (abs_nonneg _)
  have hB : (⌊|x b-y|⌋₊:ℝ)≤|x b-y| := Nat.floor_le (abs_nonneg _)
  have hA' : |x a-y|<(⌊|x a-y|⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hB' : |x b-y|<(⌊|x b-y|⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have hfloor' : (⌊|x a-y|⌋₊:ℝ)=⌊|x b-y|⌋₊ := by exact_mod_cast hfloor
  rw [hfloor'] at hA hA'
  have hDiff : abs (abs (x a-y)-abs (x b-y))<1 := abs_lt.2 ⟨by linarith,by linarith⟩
  have hSame : y≤x a↔y≤x b := by simpa using hside
  have hExact : abs (abs (x a-y)-abs (x b-y))=|x a-x b| := by
    by_cases ha':y≤x a
    · have hb':=hSame.mp ha'
      rw [abs_of_nonneg (sub_nonneg.2 ha'),abs_of_nonneg (sub_nonneg.2 hb'),show x a-y-(x b-y)=x a-x b by ring]
    · have hb':=not_congr hSame |>.mp ha'
      rw [abs_of_neg (sub_neg.2 (lt_of_not_ge ha')),abs_of_neg (sub_neg.2 (lt_of_not_ge hb')),
        show -(x a-y)- -(x b-y)= -(x a-x b) by ring,abs_neg]
  rw [hExact] at hDiff
  exact hDiff.not_ge h1

lemma actual_separated_gaussian_sum {ι:Type*} (S:Finset ι) (x:ι→ℝ)
    (hSep:∀a∈S,∀b∈S,a≠b→1≤|x a-x b|) (y:ℝ) {t:ℝ≥0} (ht:0<t) :
    (∑ e∈S,releaseGaussian (t:ℝ) (x e-y))≤2*releaseGaussian (t:ℝ) 0+1 := by
  classical
  let bin (e:ι) := (decide (y≤x e),⌊|x e-y|⌋₊)
  let I : Finset (Bool×ℕ) := S.image bin
  let N := I.sup Prod.snd+1
  have hI : I⊆univ.product (range N) := by
    intro p hp
    exact mem_product.2 ⟨mem_univ _,Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f:=Prod.snd) hp))⟩
  let f (p:Bool×ℕ) := releaseGaussian (t:ℝ) p.2
  have hW : ∀e∈S,releaseGaussian (t:ℝ) (x e-y)≤f (bin e) := by
    intro e he
    unfold f bin
    rw [←releaseGaussian_abs]
    apply releaseGaussian_antitone_positive ht
    · exact mem_Ici.mpr (Nat.cast_nonneg _)
    · exact mem_Ici.mpr (abs_nonneg _)
    · exact Nat.floor_le (abs_nonneg _)
  have hSum : (∑n∈range N,releaseGaussian (t:ℝ) n)≤releaseGaussian (t:ℝ) 0+1/2 := by
    have hN:0<N:=by unfold N;omega
    let K:=N-1
    have hEq:N=K+1:=by unfold K;omega
    rw [hEq,Finset.sum_range_succ']
    have hAnti:=releaseGaussian_antitone_positive (show (0:ℝ)<t from ht)
    have hAnti' : AntitoneOn (releaseGaussian (t:ℝ)) (Icc 0 (K:ℝ)) := hAnti.mono Icc_subset_Ici_self
    have hInt := hAnti'.sum_range_le_integral ((actual_releaseGaussian_integrable ht).integrableOn)
      (fun z _=>releaseGaussian_nonneg _ _)
    rw [actual_releaseGaussian_positive_half_real ht] at hInt
    linarith

  calc
    _≤∑ e∈S,f (bin e) := sum_le_sum hW
    _=∑ p∈I,f p := (Finset.sum_image (separated_bins_injectiveOn S x y hSep)).symm
    _≤∑ p∈univ.product (range N),f p := sum_le_sum_of_subset_of_nonneg hI (fun _ _ _=>releaseGaussian_nonneg _ _)
    _=2*(∑n∈range N,releaseGaussian (t:ℝ) n) := by
      change (∑ p∈((Finset.univ : Finset Bool) ×ˢ (range N)),f p)=_
      rw [Finset.sum_product];simp [f,two_mul]
    _≤_ := by linarith

/-- Actual small-duration Gaussian count over both last-digit families.
The parameter `t` may also be D+4r; no upper bound on t is needed.
The original D≤1 and t≥D are enough for the normalized conclusion. -/
theorem actual_cantor_gaussian_small {ρ D:ℝ} (hρ:0<ρ) (hρ3:ρ≤1/3)
    (hSep:2*ρ≤(1/2:ℝ)^18) {k:ℕ} (hk:0<k) (x:(Fin k→Bool)→ℝ)
    (hx:∀ e,x e∈rescaledCantorPiece ((1/2:ℝ)^18) ρ e)
    (y:ℝ) (hD:0<D) (hD1:D≤1) {t:ℝ≥0} (ht:D≤(t:ℝ)) :
    (∑ e:Fin k→Bool,releaseGaussian (t:ℝ) (x e-y))≤4*(D:ℝ)^(-1/2:ℝ) := by
  classical
  have ht0:0<t := show 0<(t:ℝ) from hD.trans_le ht
  let I (b:Bool) : Finset (Fin k→Bool) := univ.filter (fun e=>e ⟨k-1,by omega⟩=b)
  have hM (b:Bool) : ∀ e∈I b,∀ f∈I b,e≠f→1≤|x e-x f| := by
    intro e he f hf hef
    have h1: e ⟨k-1,by omega⟩=b := (mem_filter.1 he).2
    have h2: f ⟨k-1,by omega⟩=b := (mem_filter.1 hf).2
    exact rescaled_same_last_spacing (by norm_num) hρ hρ3 hSep hk hef (h1.trans h2.symm) (hx e) (hx f)
  have hC (b:Bool): (∑e∈I b,releaseGaussian (t:ℝ) (x e-y))≤2*releaseGaussian (t:ℝ) 0+1 :=
    actual_separated_gaussian_sum (I b) x (hM b) y ht0
  have hU : I false∪I true=Finset.univ := by ext e;cases h:e ⟨k-1,by omega⟩ <;> simp [I,h]
  have hDis : Disjoint (I false) (I true) := Finset.disjoint_left.2 (fun e he hf=>by
    have h1: e ⟨k-1,by omega⟩=false := (mem_filter.1 he).2
    have h2: e ⟨k-1,by omega⟩=true := (mem_filter.1 hf).2
    exact (by decide : false≠true) (h1.symm.trans h2))
  rw [←hU,sum_union hDis]
  apply (add_le_add (hC false) (hC true)).trans
  have h0 : releaseGaussian (t:ℝ) 0≤(1/2:ℝ)*D^(-1/2:ℝ) := by
    unfold releaseGaussian
    simp only [zero_pow (by norm_num : (2:ℕ)≠0),neg_zero,zero_div,Real.exp_zero,mul_one]
    rw [sqrt_mul (by positivity :0≤4*π),sqrt_mul (by norm_num :0≤(4:ℝ)) π]
    norm_num
    rw [Real.rpow_neg hD.le,←sqrt_eq_rpow]
    have hT : √D≤√(t:ℝ) := sqrt_le_sqrt ht
    have hP : 1≤√π := (le_sqrt (by norm_num) pi_pos.le).2 (by linarith [Real.pi_gt_three])
    have hIT : (√(t:ℝ))⁻¹≤(√D)⁻¹ := inv_anti₀ (sqrt_pos.2 hD) hT
    have hIP : (√π)⁻¹≤1 := by simpa using inv_anti₀ (by norm_num :0<(1:ℝ)) hP
    calc
      _≤(√D)⁻¹*((√π)⁻¹*(1/2)) := mul_le_mul_of_nonneg_right hIT (by positivity)
      _≤(√D)⁻¹*(1*(1/2)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hIP (by norm_num)) (by positivity)
      _=_ := by ring
  have h1 : 1≤D^(-1/2:ℝ) := by
    rw [show (-1/2:ℝ)= -(1/2:ℝ) by ring,Real.rpow_neg hD.le]
    exact (one_le_inv₀ (rpow_pos_of_pos hD _)).2 (rpow_le_one hD.le hD1 (by norm_num))
  linarith

end Caloric.Actual
