import R427.MatrixSharpCore

/-! Actual separated monomial peaks, with stronger scale separation allowing
at most one intermediate index (rather than two). -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

def peakMass (δ r : ℝ) (N : ℕ) : ℝ := (δ^2+r^(2*N))/(1+δ^2)

lemma sharpAlpha_exact {N : ℕ} (hN : 1≤N) :
    radialSharpAlpha N=1-1/(N:ℝ) := by
  unfold radialSharpAlpha
  rw [Nat.cast_sub hN]
  have hn : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  field_simp

lemma sharpAlpha_half {N : ℕ} (hN : 2≤N) : (1/2:ℝ)≤radialSharpAlpha N := by
  rw [sharpAlpha_exact (by omega)]
  have hn : (2:ℝ)≤N := by exact_mod_cast hN
  have h := (div_le_iff₀ (show (0:ℝ)<N by linarith)).2 (show (1:ℝ)≤(1/2)*N by linarith)
  linarith
lemma sharpAlpha_le_one {N : ℕ} (hN : 1≤N) : radialSharpAlpha N≤1 := by
  rw [sharpAlpha_exact hN]
  exact sub_le_self _ (by positivity)

lemma peak_ratio_exact {δ p : ℝ} {N : ℕ} (hδ : 0<δ) (hN : 1≤N) (z : ℂ) :
    ‖radialSharpTau δ p N z‖/(peakMass δ ‖z‖ N)^(p/2) =
      (‖z‖^N/δ)^(radialSharpAlpha N)/(1+(‖z‖^N/δ)^2)^(p/2) := by
  let r := ‖z‖
  let α := radialSharpAlpha N
  let t := r^N/δ
  have hr0 := norm_nonneg z
  have hα0 : 0≤α := by dsimp [α,radialSharpAlpha]; positivity
  have ht0 : 0≤t := div_nonneg (pow_nonneg hr0 _) hδ.le
  have hn0 : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  have hnα : (N:ℝ)*α=(N-1:ℕ) := by dsimp [α,radialSharpAlpha]; field_simp
  have hpow : r^(N-1)=(r^N)^α := by
    rw [← Real.rpow_natCast r N,← Real.rpow_mul hr0,hnα,Real.rpow_natCast]
  have hbase : peakMass δ r N=(δ^2*(1+t^2))/(1+δ^2) := by
    dsimp [peakMass,t]
    rw [pow_mul,show (r^2)^N=(r^N)^2 by rw [← pow_mul,← pow_mul,mul_comm 2 N]]
    field_simp <;> ring
  have hD : 0<1+δ^2 := by positivity
  unfold radialSharpTau
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_pow]
  change (δ^(p-α)/(1+δ^2)^(p/2)*r^(N-1))/(peakMass δ r N)^(p/2)=_
  rw [hpow,show r^N=δ*t by dsimp [t]; field_simp,Real.mul_rpow hδ.le ht0,
    hbase,Real.div_rpow (by positivity) hD.le,Real.mul_rpow (sq_nonneg δ) (by positivity),
    ← Real.rpow_natCast δ 2,← Real.rpow_mul hδ.le,show ((2:ℕ):ℝ)*(p/2)=p by push_cast; ring]
  simp only [Real.rpow_natCast]
  rw [mul_div_cancel_left₀ t (ne_of_gt hδ)]
  have he : δ^(p-α)*δ^α=δ^p := by rw [← Real.rpow_add hδ]; congr 1; ring
  rw [show δ^(p-α)/(1+δ^2)^(p/2)*(δ^α*t^α) =
      (δ^(p-α)*δ^α)*t^α/(1+δ^2)^(p/2) by ring,he]
  have hd : δ^p≠0 := ne_of_gt (Real.rpow_pos_of_pos hδ _)
  have hd1 : (1+δ^2)^(p/2)≠0 := ne_of_gt (Real.rpow_pos_of_pos hD _)
  have hd2 : (1+t^2)^(p/2)≠0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  field_simp [hd,hd1,hd2] <;> simp [α] <;> ring

/-- Strong enough scales for every positive L_i, with only one transition
index under the early/late test. No fixed or uniform upper bound on L_i. -/
def separatedDegree (L : ℕ→ℝ) : ℕ→ℕ
  | 0 => Nat.ceil (4*L 0)+2
  | i+1 => Nat.ceil (4*(separatedDegree L i:ℝ)*(L (i+1)+(i+1:ℕ)+1)+4*L (i+1))+2

lemma separatedDegree_ge_two (L : ℕ→ℝ) (i : ℕ) : 2≤separatedDegree L i := by
  cases i <;> simp [separatedDegree]

lemma separatedDegree_large (L : ℕ→ℝ) (hL : ∀ i,0<L i) (i : ℕ) :
    4*L i≤(separatedDegree L i:ℝ) := by
  cases i with
  | zero =>
      simp only [separatedDegree,Nat.cast_add,Nat.cast_ofNat]
      linarith [Nat.le_ceil (4*L 0)]
  | succ i =>
      simp only [separatedDegree,Nat.cast_add,Nat.cast_ofNat]
      have H := Nat.le_ceil (4*(separatedDegree L i:ℝ)*(L (i+1)+(i+1:ℕ)+1)+4*L (i+1))
      have HH : 0≤L (i+1)+(i+1:ℕ)+1 := by linarith [hL (i+1),show (0:ℝ)≤(i+1:ℕ) by positivity]
      have H' : 0≤4*(separatedDegree L i:ℝ)*(L (i+1)+(i+1:ℕ)+1) := mul_nonneg (by positivity) HH
      norm_num [Nat.cast_succ] at H H' ⊢
      linarith
lemma separatedDegree_step (L : ℕ→ℝ) (hL : ∀ i,0<L i) (i : ℕ) :
    4*(separatedDegree L i:ℝ)*(L (i+1)+(i+1:ℕ)+1)≤(separatedDegree L (i+1):ℝ) := by
  simp only [separatedDegree,Nat.cast_add,Nat.cast_ofNat]
  have H := Nat.le_ceil (4*(separatedDegree L i:ℝ)*(L (i+1)+(i+1:ℕ)+1)+4*L (i+1))
  norm_num [Nat.cast_succ] at H ⊢
  linarith [hL (i+1)]

lemma separatedDegree_mono (L : ℕ→ℝ) (hL : ∀ i,0<L i) : Monotone (separatedDegree L) := by
  apply monotone_nat_of_le_succ
  intro i
  have H := separatedDegree_step L hL i
  have H' : (1:ℝ)≤4*(L (i+1)+(i+1:ℕ)+1) := by linarith [hL (i+1),show (0:ℝ)≤(i+1:ℕ) by positivity]
  exact_mod_cast (le_trans (by nlinarith [mul_nonneg (show (0:ℝ)≤separatedDegree L i by positivity) (sub_nonneg.mpr H')]) H :
    (separatedDegree L i:ℝ)≤(separatedDegree L (i+1):ℝ))

lemma separatedDegree_pair (L : ℕ→ℝ) (hL : ∀ i,0<L i) {i j : ℕ} (hij : i<j) :
    4*(separatedDegree L i:ℝ)*(L j+j+1)≤(separatedDegree L j:ℝ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have hle : (separatedDegree L i:ℝ)≤separatedDegree L k := by exact_mod_cast separatedDegree_mono L hL (by omega : i≤k)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by norm_num)) (by linarith [hL (k+1),show (0:ℝ)≤(k+1:ℕ) by positivity])).trans
    (separatedDegree_step L hL k)

lemma intermediate_unique (L : ℕ→ℝ) (hL : ∀ i,0<L i) {x : ℝ} (hx : 0≤x)
    {i j : ℕ} (hi : 1/4<(separatedDegree L i:ℝ)*x ∧ (separatedDegree L i:ℝ)*x<L i+i+1)
    (hj : 1/4<(separatedDegree L j:ℝ)*x ∧ (separatedDegree L j:ℝ)*x<L j+j+1) : i=j := by
  by_contra! hne
  wlog hh : i<j generalizing i j
  · exact this hj hi (Ne.symm hne) (by omega)
  have H := mul_le_mul_of_nonneg_right (separatedDegree_pair L hL hh) hx
  have hpos : 0<L j+j+1 := by linarith [hL j,show (0:ℝ)≤j by positivity]
  have HH := mul_lt_mul_of_pos_right hi.1 hpos
  nlinarith [hj.2]

lemma low_peak_bound {δ p : ℝ} {N : ℕ} {z : ℂ} {x : ℝ}
    (hδ : 0<δ) (hδ1 : δ≤1) (hp : 2≤p) (hN : 2≤N)
    (hr : ‖z‖=Real.exp (-x)) (hx : 0≤x) (hearly : (N:ℝ)*x≤1/4) :
    (‖radialSharpTau δ p N z‖/(peakMass δ ‖z‖ N)^(p/2))^2≤
      (2*Real.exp (1/2))^p*δ^(2*(p-1)) := by
  let r := ‖z‖
  let A := peakMass δ r N
  have hA : 0<A := by unfold A peakMass; positivity
  have hAlo : Real.exp (-(1/2:ℝ))/2≤A := by
    have H : Real.exp (-(1/2:ℝ))≤r^(2*N) := by
      dsimp [r]; rw [hr,← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast; linarith
    unfold A peakMass
    apply (le_div_iff₀ (by positivity : (0:ℝ)<1+δ^2)).mpr
    nlinarith [mul_nonneg (show 0≤Real.exp (-(1/2:ℝ))/2 by positivity)
      (show 0≤1-δ^2 by nlinarith)]
  have hτ : ‖radialSharpTau δ p N z‖≤δ^(p-1) := by
    unfold radialSharpTau
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),norm_pow]
    have hpow : ‖z‖^(N-1)≤1 := pow_le_one₀ (norm_nonneg _) (by rw [hr]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    refine (mul_le_of_le_one_right (by positivity) hpow).trans ?_
    have hden : 1≤(1+δ^2)^(p/2) := Real.one_le_rpow (by nlinarith [sq_nonneg δ]) (by linarith)
    exact (div_le_self (by positivity) hden).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith [sharpAlpha_le_one (by omega : 1≤N)]))
  have H : ‖radialSharpTau δ p N z‖^2≤(δ^(p-1))^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hτ 2
  change (‖radialSharpTau δ p N z‖/A^(p/2))^2≤_
  rw [div_pow,← Real.rpow_natCast (A^(p/2)) 2,← Real.rpow_mul hA.le,show (p/2)*(2:ℕ)=p by push_cast; ring]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hA _)).mpr
  have hL : 1≤(2*Real.exp (1/2))^p*A^p := by
    rw [← Real.mul_rpow (by positivity) hA.le]
    have hc : 1≤(2*Real.exp (1/2))*A := by
      have hh := mul_le_mul_of_nonneg_left hAlo (show 0≤2*Real.exp (1/2) by positivity)
      rw [Real.exp_neg] at hh
      have hzero : Real.exp (1/2:ℝ)≠0 := ne_of_gt (Real.exp_pos _)
      have heq : (2*Real.exp (1/2:ℝ))*((Real.exp (1/2:ℝ))⁻¹/2)=1 := by field_simp [hzero] <;> ring
      rw [heq] at hh
      exact hh
    exact Real.one_le_rpow hc (by linarith)
  have hpow : (δ^(p-1))^2=δ^(2*(p-1)) := by rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le]; congr 1; push_cast; ring
  rw [hpow] at H
  exact H.trans (by
    have hh := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hδ.le (2*(p-1)))
    nlinarith only [hh])

lemma late_peak_bound {L p x : ℝ} {N i : ℕ} {z : ℂ}
    (hL : 0<L) (hp : 2≤p) (hN : 2≤N) (hr : ‖z‖=Real.exp (-x))
    (hlate : L+i+1≤(N:ℝ)*x) :
    (‖radialSharpTau (Real.exp (-L)) p N z‖/(peakMass (Real.exp (-L)) ‖z‖ N)^(p/2))^2≤
      Real.exp (-((i:ℝ)+1)) := by
  rw [peak_ratio_exact (Real.exp_pos _) (by omega : 1≤N) z]
  let t := ‖z‖^N/Real.exp (-L)
  have ht0 : 0<t := by dsimp [t]; rw [hr]; positivity
  have ht : t≤Real.exp (-((i:ℝ)+1)) := by
    unfold t
    rw [hr,← Real.exp_nat_mul,← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    push_cast; linarith
  have ht1 : t≤1 := ht.trans (Real.exp_le_one_iff.mpr (by linarith [show (0:ℝ)≤(i:ℝ) by positivity]))
  have hden : 1≤(1+t^2)^(p/2) := Real.one_le_rpow (by nlinarith [sq_nonneg t]) (by linarith)
  change (t^(radialSharpAlpha N)/(1+t^2)^(p/2))^2≤_
  calc
    _ ≤ (t^(radialSharpAlpha N))^2 := pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hden) 2
    _ = t^(2*radialSharpAlpha N) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul ht0.le]; congr 1; push_cast; ring
    _ ≤ t := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht0 ht1
        (show (1:ℝ)≤2*radialSharpAlpha N by linarith [sharpAlpha_half hN])
    _ ≤ _ := ht

lemma peak_ratio_le_one {δ p : ℝ} {N : ℕ} (hδ : 0<δ) (hp : 2≤p) (hN : 2≤N) (z : ℂ) :
    (‖radialSharpTau δ p N z‖/(peakMass δ ‖z‖ N)^(p/2))^2≤1 := by
  rw [peak_ratio_exact hδ (by omega : 1≤N) z]
  have hα0 : 0≤radialSharpAlpha N := by unfold radialSharpAlpha; positivity
  have H := sharpness_ratio_le_one (div_nonneg (pow_nonneg (norm_nonneg z) N) hδ.le) hα0
    (show radialSharpAlpha N≤p by linarith [sharpAlpha_le_one (by omega : 1≤N)])
  exact pow_le_one₀ (by positivity) H

lemma exp_tail_le_halfPow (i : ℕ) : Real.exp (-((i:ℝ)+1))≤halfPow (i+1) := by
  have he : Real.exp (-1:ℝ)≤1/2 := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2
      (by linarith [Real.exp_one_gt_d9])
  have hh : -((i:ℝ)+1)=((i+1:ℕ):ℝ)*(-1) := by push_cast; ring
  rw [hh,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_nonneg _) he _

lemma separated_peak_budget (L : ℕ→ℝ) (hL : ∀ i,0<L i) {x : ℝ} (hx : 0≤x)
    (f e : ℕ→ℝ) (hf : ∀ i,0≤f i) (he : ∀ i,0≤e i)
    (hunif : ∀ i,f i≤1)
    (hearly : ∀ i,(separatedDegree L i:ℝ)*x≤1/4 →f i≤e i)
    (hlate : ∀ i,L i+i+1≤(separatedDegree L i:ℝ)*x →f i≤Real.exp (-((i:ℝ)+1)))
    (S : Finset ℕ) : ∑ i∈S,f i≤(∑ i∈S,e i)+2 := by
  classical
  let A := S.filter (fun i=>(separatedDegree L i:ℝ)*x≤1/4)
  let B := (S.filter (fun i=>¬ ((separatedDegree L i:ℝ)*x≤1/4))).filter (fun i=>L i+i+1≤(separatedDegree L i:ℝ)*x)
  let C := (S.filter (fun i=>¬ ((separatedDegree L i:ℝ)*x≤1/4))).filter (fun i=>¬ (L i+i+1≤(separatedDegree L i:ℝ)*x))
  have hA : ∑ i∈A,f i≤∑ i∈S,e i := (sum_le_sum (fun i hi=>hearly i (mem_filter.mp hi).2)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>he i))
  have hB : ∑ i∈B,f i≤1 := by
    refine (sum_le_sum (g:=fun i=>halfPow (i+1)) (fun i hi=>(hlate i (mem_filter.mp hi).2).trans (exp_tail_le_halfPow i))).trans ?_
    have H : Summable (fun i=>halfPow (i+1)) := (summable_nat_add_iff 1).2
      (summable_geometric_of_norm_lt_one (by norm_num) : Summable halfPow)
    have hsum : ∑' i,halfPow (i+1)=1 := by
      simp_rw [halfPow_succ]
      rw [tsum_div_const,show (∑' i,halfPow i)=2 by unfold halfPow; rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num]
      norm_num
    exact (H.sum_le_tsum B (fun i _=>(halfPow_pos _).le)).trans_eq hsum
  have hcard : C.card≤1 := card_le_one.mpr (fun i hi j hj=>intermediate_unique L hL hx
    ⟨lt_of_not_ge (mem_filter.mp (mem_filter.mp hi).1).2,lt_of_not_ge (mem_filter.mp hi).2⟩
    ⟨lt_of_not_ge (mem_filter.mp (mem_filter.mp hj).1).2,lt_of_not_ge (mem_filter.mp hj).2⟩)
  have hC : ∑ i∈C,f i≤1 := (sum_le_sum (g:=fun _=>(1:ℝ)) (fun i _=>hunif i)).trans (by
    simpa using (show (C.card:ℝ)≤1 by exact_mod_cast hcard))
  rw [← sum_filter_add_sum_filter_not S (fun i=>(separatedDegree L i:ℝ)*x≤1/4),
    ← sum_filter_add_sum_filter_not (S.filter (fun i=>¬ ((separatedDegree L i:ℝ)*x≤1/4))) (fun i=>L i+i+1≤(separatedDegree L i:ℝ)*x)]
  change (∑ i∈A,f i)+((∑ i∈B,f i)+∑ i∈C,f i)≤_
  linarith

end
end R427
