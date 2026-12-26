import R274.ActualPolynomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace R274
open Finset Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def cubeProbability (n:ℕ):Measure (Fin n→Bool):=
  ((2:ℝ≥0∞)^n)⁻¹ • Measure.count

instance cubeProbability_isProbability (n:ℕ):IsProbabilityMeasure (cubeProbability n):=by
  classical
  constructor
  unfold cubeProbability
  rw [Measure.smul_apply,smul_eq_mul,←Finset.coe_univ,Measure.count_apply_finset]
  simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

def cubeL1 {n:ℕ} (f:(Fin n→Bool)→ℂ):ℝ:=
  ∫ x,‖f x‖ ∂cubeProbability n

theorem cubeL1_eq_average {n:ℕ} (f:(Fin n→Bool)→ℂ):
    cubeL1 f=((2:ℝ)^n)⁻¹*∑ x,‖f x‖:=by
  unfold cubeL1 cubeProbability
  rw [integral_smul_measure,integral_count]
  simp [ENNReal.toReal_inv,ENNReal.toReal_pow,smul_eq_mul]

lemma cubeL1_pos_at {n:ℕ} {f:(Fin n→Bool)→ℂ} {x:Fin n→Bool} (hx:f x≠0):
    0<cubeL1 f:=by
  rw [cubeL1_eq_average]
  have ht:0<∑ x,‖f x‖:=(norm_pos_iff.mpr hx).trans_le
    (Finset.single_le_sum (fun y _=>norm_nonneg (f y)) (mem_univ x))
  positivity

lemma cubeSupNorm_attained {n:ℕ} (f:(Fin n→Bool)→ℂ):
    ∃ x,‖f‖=‖f x‖:=by
  classical
  obtain ⟨x,hx,he⟩:=Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n→Bool))
    Finset.univ_nonempty (fun x=>‖f x‖₊)
  exact ⟨x,by rw [Pi.norm_def,he];rfl⟩

/-- Literal optimal true sup norm over the actual uniform probability L1. -/
def actualN (n d:ℕ):ℝ:=
  sSup {a:ℝ|∃ f:(Fin n→Bool)→ℂ, HasDegreeLe n d f ∧ f≠0 ∧ a=‖f‖/cubeL1 f}

lemma pointRatio_bdd {n d:ℕ} (hd:d≤n):
    BddAbove {q:ℝ|∃ f:(Fin n→Bool)→ℂ,∃ x:Fin n→Bool,
      HasDegreeLe n d f ∧ f x≠0 ∧ q=‖f x‖/(((2:ℝ)^n)⁻¹*∑ x,‖f x‖)}:=by
  refine ⟨((n:ℝ)+2)^17*(D n ((d+1)/2):ℝ),?_⟩
  rintro q ⟨f,x,hf,hx,rfl⟩
  have hp:=cubeL1_pos_at hx
  rw [cubeL1_eq_average] at hp
  exact (div_le_iff₀ hp).mpr (main_upper_bound hd hf x)

theorem actualN_eq_N {n d:ℕ} (hd:d≤n):actualN n d=N n d:=by
  classical
  let S:Set ℝ:={q:ℝ|∃ f:(Fin n→Bool)→ℂ,∃ x:Fin n→Bool,
      HasDegreeLe n d f ∧ f x≠0 ∧ q=‖f x‖/(((2:ℝ)^n)⁻¹*∑ x,‖f x‖)}
  let T:Set ℝ:={a:ℝ|∃ f:(Fin n→Bool)→ℂ,HasDegreeLe n d f ∧ f≠0 ∧ a=‖f‖/cubeL1 f}
  have hS:BddAbove S:=pointRatio_bdd hd
  have hST:T⊆S:=by
    rintro a ⟨f,hf,hne,rfl⟩
    obtain ⟨x,hx⟩:=cubeSupNorm_attained f
    have hfx:f x≠0:=by
      intro he
      apply hne
      exact norm_eq_zero.mp (by rw [hx,he,norm_zero])
    exact ⟨f,x,hf,hfx,by rw [hx,cubeL1_eq_average]⟩
  have hT:BddAbove T:=hS.mono hST
  have hnT:T.Nonempty:=by
    let f:(Fin n→Bool)→ℂ:=fun _=>1
    exact ⟨‖f‖/cubeL1 f, f,hasDegreeLe_const 1,by intro h;have he:=congrFun h (zeroVec n);norm_num [f] at he,rfl⟩
  have hnS:S.Nonempty:=hnT.mono hST
  change sSup T=sSup S
  refine le_antisymm (csSup_le hnT (fun a ha=>le_csSup hS (hST ha))) ?_
  apply csSup_le hnS
  rintro a ⟨f,x,hf,hx,rfl⟩
  have hne:f≠0:=by intro h;exact hx (congrFun h x)
  have hm:‖f‖/cubeL1 f∈T:=⟨f,hf,hne,rfl⟩
  rw [←cubeL1_eq_average]
  exact (div_le_div_of_nonneg_right (norm_le_pi_norm f x) (cubeL1_pos_at hx).le).trans (le_csSup hT hm)

theorem actual_equation_1 {n d:ℕ} (hd:d≤n):
    (D n (d/2):ℝ)≤actualN n d ∧ actualN n d≤((n:ℝ)+2)^17*(D n ((d+1)/2):ℝ):=by
  rw [actualN_eq_N hd]
  exact eq1_bounds hd

theorem actual_entropy_log_bound {n d:ℕ} (hn:1≤n) (hd:d≤n):
    |Real.log (actualN n d)-(n:ℝ)*binEntropy ((d:ℝ)/(2*n))|≤20*Real.log ((n:ℝ)+2):=by
  rw [actualN_eq_N hd]
  exact polyanskiy_samorodnitsky_log_bound hn hd

theorem actual_PS_limit {d:ℕ→ℕ} (hd:∀ n,d n≤n) {θ:ℝ} (hθ:θ∈Set.Icc 0 1)
    (hlim:Tendsto (fun n:ℕ=>(d n:ℝ)/(n:ℝ)) atTop (𝓝 θ)):
    Tendsto (fun n:ℕ=>Real.log (actualN n (d n))/(n:ℝ)) atTop (𝓝 (binEntropy (θ/2))):=by
  exact (polyanskiy_samorodnitsky_conjecture hd hθ hlim).congr (fun n=>by rw [actualN_eq_N (hd n)])

theorem actual_uniform_counting_bound {n d:ℕ} (hn:1≤n) (hd:d≤n)
    (f:(Fin n→Bool)→ℂ) (hf:HasDegreeLe n d f):
    ‖f‖≤Real.exp (-(n:ℝ)*(Real.log 2-binEntropy ((d:ℝ)/(2*n)))+20*Real.log ((n:ℝ)+2))*∑ x,‖f x‖:=by
  by_cases hzero:f=0
  · simp [hzero]
  obtain ⟨x,hx⟩:=cubeSupNorm_attained f
  have hfx:f x≠0:=by
    intro he
    apply hzero
    exact norm_eq_zero.mp (by rw [hx,he,norm_zero])
  have hL:=cubeL1_pos_at hfx
  have hmem:‖f‖/cubeL1 f∈{a:ℝ|∃ g:(Fin n→Bool)→ℂ,HasDegreeLe n d g ∧ g≠0 ∧ a=‖g‖/cubeL1 g}:=
    ⟨f,hf,hzero,rfl⟩
  have hT:BddAbove {a:ℝ|∃ g:(Fin n→Bool)→ℂ,HasDegreeLe n d g ∧ g≠0 ∧ a=‖g‖/cubeL1 g}:=by
    refine ⟨((n:ℝ)+2)^17*(D n ((d+1)/2):ℝ),?_⟩
    rintro a ⟨g,hg,hg0,rfl⟩
    obtain ⟨y,hy⟩:=cubeSupNorm_attained g
    have hy':g y≠0:=by intro he;exact hg0 (norm_eq_zero.mp (by rw [hy,he,norm_zero]))
    rw [cubeL1_eq_average,hy]
    have H:=cubeL1_pos_at hy'
    rw [cubeL1_eq_average] at H
    exact (div_le_iff₀ H).mpr (main_upper_bound hd hg y)
  have hfN:‖f‖≤actualN n d*cubeL1 f:=(div_le_iff₀ hL).mp (le_csSup hT hmem)
  have hN:0<actualN n d:=(by exact_mod_cast D_pos n (d/2):0<(D n (d/2):ℝ)).trans_le (actual_equation_1 hd).1
  have hlog:= (abs_le.mp (actual_entropy_log_bound hn hd)).2
  have hNupper:actualN n d≤Real.exp ((n:ℝ)*binEntropy ((d:ℝ)/(2*n))+20*Real.log ((n:ℝ)+2)):=by
    rw [←Real.log_le_log_iff hN (Real.exp_pos _),Real.log_exp]
    linarith
  have H:=hfN.trans (mul_le_mul_of_nonneg_right hNupper hL.le)
  rw [cubeL1_eq_average] at H
  have he:Real.exp (-(n:ℝ)*(Real.log 2-binEntropy ((d:ℝ)/(2*n)))+20*Real.log ((n:ℝ)+2))=
      Real.exp ((n:ℝ)*binEntropy ((d:ℝ)/(2*n))+20*Real.log ((n:ℝ)+2))*((2:ℝ)^n)⁻¹:=by
    rw [show -(n:ℝ)*(Real.log 2-binEntropy ((d:ℝ)/(2*n)))+20*Real.log ((n:ℝ)+2)=
      ((n:ℝ)*binEntropy ((d:ℝ)/(2*n))+20*Real.log ((n:ℝ)+2)) - (n:ℝ)*Real.log 2 by ring,
      Real.exp_sub, ← Real.log_pow,Real.exp_log (by positivity : 0<(2:ℝ)^n),div_eq_mul_inv]
  rw [he]
  simpa only [mul_assoc] using H

end
end R274
