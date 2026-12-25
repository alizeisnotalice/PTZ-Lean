import Gilbert.JointLowerBudgetSize
import Gilbert.JointLowerLargeLambda
import Gilbert.SparseEntropy
namespace GS.JointLower
open Set Filter
open scoped Topology BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- For any c'<1 choose a fixed large chi-square threshold on which the
linear tail lower bound c' u is valid. No asymptotic relation to q is used. -/
theorem tail_fraction_eventually {cp:ℝ} (hcp:0<cp) (hcp1:cp<1):
    ∃ A:ℝ,1≤A∧∀ u:ℝ,A≤u→cp*u≤u-1-Real.log u:=by
  let T:ℝ:=2/(1-cp)
  have hT:0<T:=div_pos (by norm_num) (sub_pos.mpr hcp1)
  let A:ℝ:=max 1 (T*max 0 (Real.log T))
  refine ⟨A,le_max_left _ _,?_⟩
  intro u hu
  have hu1:1≤u:=(le_max_left _ _).trans hu
  have hu0:0<u:=by linarith
  have H:=Real.log_le_sub_one_of_pos (div_pos hu0 hT)
  rw [Real.log_div hu0.ne' hT.ne'] at H
  have hprod:T*Real.log T≤u:=(mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le).trans ((le_max_right _ _).trans hu)
  have hlog:Real.log T≤u/T:=(le_div_iff₀ hT).mpr (by rwa [mul_comm])
  have he:u/T=(1-cp)*u/2:=by unfold T;field_simp [sub_ne_zero.mpr hcp1.ne'];ring
  rw [he] at H hlog
  linarith

/-- Actual sparse support cardinality set from the final joint proof. -/
def sparseSizes (k:ℕ) (L0:ℝ) (s0:ℕ):Finset ℕ:=
  (Finset.Icc 2 k).filter (fun s=>s0≤s ∧ L0≤Real.log ((2*(k:ℝ))/(s:ℝ)))

def sparseBudgetTerm (q m n:ℕ) (p:ℝ) (s:ℕ):ℝ:=
  ((m.choose s:ℝ)*2^s)*Real.exp (-(q:ℝ)*(lambda (n:ℝ) p (s:ℝ)-1-Real.log (lambda (n:ℝ) p (s:ℝ)))/2)

/-- Exact word-count entropy uses the oversampled m, not the target k.
A fixed slack in the chi tail absorbs that oversampling and leaves exp(-3s). -/
theorem sparse_budget_term_bound (q k m s:ℕ) (p c cp:ℝ)
    (hq:0<q) (hk:0<k) (hm:1≤(m:ℝ)/(k:ℝ)) (hm2:(m:ℝ)/(k:ℝ)≤2)
    (hs:0<s) (hc:0<c) (hcp:0<cp)
    (hli:0≤Real.log (2*(k:ℝ)/(s:ℝ)))
    (hgap:5≤(cp/c-1)*Real.log (2*(k:ℝ)/(s:ℝ)))
    (hLam:2*(s:ℝ)*Real.log (2*(k:ℝ)/(s:ℝ))/(c*(q:ℝ))≤lambda (2*(k:ℝ)) p (s:ℝ))
    (hTail:cp*lambda (2*(k:ℝ)) p (s:ℝ)≤lambda (2*(k:ℝ)) p (s:ℝ)-1-Real.log (lambda (2*(k:ℝ)) p (s:ℝ))):
    sparseBudgetTerm q m (2*k) p s≤Real.exp (-3*(s:ℝ)):=by
  have hqR:0<(q:ℝ):=Nat.cast_pos.mpr hq
  have hkR:0<(k:ℝ):=Nat.cast_pos.mpr hk
  have hsR:0<(s:ℝ):=Nat.cast_pos.mpr hs
  have hmR:0<(m:ℝ):=by
    have H : (k:ℝ) ≤ (m:ℝ) :=(one_le_div hkR).mp hm
    linarith
  have hmN : 0 < m :=Nat.cast_pos.mp hmR
  let L:=Real.log (2*(k:ℝ)/(s:ℝ))
  let u:=lambda (2*(k:ℝ)) p (s:ℝ)
  have hmLog:Real.log ((m:ℝ)/(k:ℝ))≤1:=by
    have H:=Real.log_le_sub_one_of_pos (div_pos hmR hkR)
    linarith
  have hlogs:Real.log (2*(m:ℝ)/(s:ℝ))=L+Real.log ((m:ℝ)/(k:ℝ)):=by
    unfold L
    rw [←Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hkR.ne',hsR.ne'] <;> ring
  have hLog:Real.log (2*(m:ℝ)/(s:ℝ))≤L+1:=by linarith
  have hL:u*(c*(q:ℝ))≥2*(s:ℝ)*L:=(div_le_iff₀ (mul_pos hc hqR)).mp hLam
  have H1:(cp/c)*((s:ℝ)*L)≤(q:ℝ)*(cp*u)/2:=by
    have H:=mul_le_mul_of_nonneg_left hL (show 0≤cp/(2*c) by positivity)
    convert H using 1 <;> field_simp [hc.ne'] <;> ring
  have H2: (q:ℝ)*(cp*u)/2≤(q:ℝ)*(u-1-Real.log u)/2:=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTail hqR.le) (by norm_num)
  have Hgap:(s:ℝ)*5≤(s:ℝ)*((cp/c-1)*L):=mul_le_mul_of_nonneg_left hgap hsR.le
  have Hcount:(s:ℝ)*(1+Real.log (2*(m:ℝ)/(s:ℝ)))≤(s:ℝ)*(2+L):=
    mul_le_mul_of_nonneg_left (by linarith) hsR.le
  unfold sparseBudgetTerm
  push_cast
  apply (mul_le_mul_of_nonneg_right (Signs.signed_choices_le m s hs hmN) (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (s:ℝ)*(1+Real.log (2*(m:ℝ)/(s:ℝ))) + -(q:ℝ)*(u-1-Real.log u)/2 ≤ _
  nlinarith only [H1,H2,Hgap,Hcount]

theorem exp_neg_three_le_eighth (s:ℕ):Real.exp (-3*(s:ℝ))≤(1/8:ℝ)^s:=by
  have H:2≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
  have H3:8≤Real.exp 3:=by
    have He:Real.exp (3:ℝ)=(Real.exp 1)^3:=by
      rw [show (3:ℝ)=(3:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    rw [He]
    rw [show (8:ℝ)=2^3 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) H 3
  have Hinv:Real.exp (-3)≤1/8:=by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr H3
  rw [show -3*(s:ℝ)=(s:ℝ)*(-3) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Hinv _

theorem finite_positive_geometric_budget (S:Finset ℕ) (h0:0∉S):
    (∑ s∈S,(1/8:ℝ)^s)<1/4:=by
  let r:ℝ:=1/8
  have hr0:0≤r:=by norm_num [r]
  have hr1:r<1:=by norm_num [r]
  have H:∑ s∈insert 0 S,r^s≤∑' s:ℕ,r^s:=
    (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun i _=>pow_nonneg hr0 _)
  rw [tsum_geometric_of_lt_one hr0 hr1,Finset.sum_insert h0,pow_zero] at H
  change (∑ s∈S,r^s)<1/4
  norm_num [r] at H
  linarith
/-- Joint q→∞, a→0^+ sparse receiver budget. There is no assumed relation
between the speed of either limit. All cardinalities in the exact sparse set
are uniformly admissible; the oversampled signed count has total cost <1/4. -/
theorem sparse_budget_eventually {c:ℝ} (hc:0<c) (hc1:c<1):
    ∃ L0:ℝ,1≤L0∧∃ s0:ℕ,2≤s0∧
      ∀ (q:ℕ→ℕ) (a:ℕ→ℝ),Tendsto q atTop atTop→(∀ j,0<a j)→Tendsto a atTop (𝓝 0)→
      ∀ᶠ j in atTop,
        (∀ s∈sparseSizes (targetK (q j) c (a j)) L0 s0,0<s∧
          1≤lambda (2*(targetK (q j) c (a j):ℝ)) (1-a j) (s:ℝ)) ∧
        (∑ s∈sparseSizes (targetK (q j) c (a j)) L0 s0,
          sparseBudgetTerm (q j) (sampleK (q j) (targetK (q j) c (a j)))
            (2*targetK (q j) c (a j)) (1-a j) s)<1/4:=by
  let cp:ℝ:=(1+c)/2
  have hcp:0<cp:=by dsimp [cp];linarith
  have hcp1:cp<1:=by dsimp [cp];linarith
  have hc_cp:c<cp:=by dsimp [cp];linarith
  obtain ⟨A,hA,hTail⟩:=tail_fraction_eventually hcp hcp1
  let delta:ℝ:=cp/c-1
  have hdelta:0<delta:=sub_pos.mpr ((one_lt_div hc).mpr hc_cp)
  let L0:ℝ:=max 1 (5/delta)
  let s0:ℕ:=max 2 ⌈4*A^2⌉₊
  have hL0:1≤L0:=le_max_left _ _
  have hs0:2≤s0:=le_max_left _ _
  have hA0:0<A:=by linarith
  have hLgap:5≤delta*L0:=by
    have H:5/delta≤L0:=le_max_right _ _
    exact (by simpa [mul_comm] using (div_le_iff₀ hdelta).mp H)
  have hSlarge:4*A^2≤(s0:ℝ):=(Nat.le_ceil (4*A^2)).trans
    (by exact_mod_cast (show ⌈4*A^2⌉₊≤s0 from le_max_right _ _))
  refine ⟨L0,hL0,s0,hs0,?_⟩
  intro q a hq ha ha0
  have hbig:=target_superpoly q a hq ha ha0 hc 2 (A^2) (by positivity)
  have ha4:=ha0.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)
  have hq1:=hq.eventually (eventually_ge_atTop (1:ℕ))
  have hpos:=target_eventually_pos q a hq ha ha0 hc
  have htwo:∀ᶠ j in atTop,(sampleK (q j) (targetK (q j) c (a j)):ℝ)/(targetK (q j) c (a j):ℝ)<2:=
    (sampleK_ratio_tendsto q a hq ha ha0 hc).eventually_lt_const (by norm_num)
  filter_upwards [hbig,ha4,hq1,hpos,htwo] with j hjbig hja hjq hjk hjtwo
  let k:ℕ:=targetK (q j) c (a j)
  let n:ℝ:=2*(k:ℝ)
  let m:ℕ:=sampleK (q j) k
  let p:ℝ:=1-a j
  let S:Finset ℕ:=sparseSizes k L0 s0
  have hqN:0<q j:=by omega
  have hqR:0<(q j:ℝ):=Nat.cast_pos.mpr hqN
  have hk:0<k:=hjk
  have hkR:0<(k:ℝ):=Nat.cast_pos.mpr hk
  have hn:1<n:=by
    have H:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
    dsimp [n];linarith
  have hp:3/4≤p:=by dsimp [p];linarith
  have hp1:p<1:=by dsimp [p];linarith [ha j]
  have hN:1≤targetN (q j) c (a j):=by unfold targetN;change 1≤2*k;omega
  have hU:n^(2*(1-p))-1≤c*(1-p)*(q j:ℝ):=by
    have H:=(target_power_bounds (Nat.cast_nonneg (α:=ℝ) (q j)) hc (ha j) (by linarith : 2*a j≤1) hN).2
    simpa only [n,k,p,sub_sub_cancel,targetN,Nat.cast_mul,Nat.cast_ofNat] using H
  have hnlarge:(A*(q j:ℝ))^2≤n:=by
    have H:A^2*(q j:ℝ)^2≤n:=by simpa only [n,k,targetN,Nat.cast_mul,Nat.cast_ofNat] using hjbig
    simpa only [mul_pow] using H
  have hm:1≤(m:ℝ)/(k:ℝ):=(sampleK_ratio_bound hqN hk).1
  have hm2:(m:ℝ)/(k:ℝ)≤2:=hjtwo.le
  have member:∀ s∈S,2≤s∧s≤k∧s0≤s∧L0≤Real.log (n/(s:ℝ)):=by
    intro s hs
    have h:=Finset.mem_filter.mp hs
    exact ⟨(Finset.mem_Icc.mp h.1).1,(Finset.mem_Icc.mp h.1).2,h.2.1,h.2.2⟩
  have large:∀ s∈S,0<s∧A≤lambda n p (s:ℝ):=by
    intro s hs
    obtain ⟨hs2,hsk,hs0',hLs⟩:=member s hs
    have hsN:0<s:=by omega
    have hss:4*A^2≤(s:ℝ):=hSlarge.trans (by exact_mod_cast hs0')
    have hsn:2*(s:ℝ)≤n:=mul_le_mul_of_nonneg_left (by exact_mod_cast hsk) (by norm_num)
    exact ⟨hsN,large_lambda_of_bounds hn hp hp1 hqR hc hc1.le hU hA hss hsn hnlarge⟩
  have hTerm:∀ s∈S,sparseBudgetTerm (q j) m (2*k) p s≤(1/8:ℝ)^s:=by
    intro s hs
    obtain ⟨hs2,hsk,hs0',hLs⟩:=member s hs
    obtain ⟨hsN,hLamA⟩:=large s hs
    have hsR:0<(s:ℝ):=Nat.cast_pos.mpr hsN
    have hsn:(s:ℝ)≤n:=by
      have H:(s:ℝ)≤k:=by exact_mod_cast hsk
      dsimp [n];linarith
    have hGap:5≤(cp/c-1)*Real.log (n/(s:ℝ)):=
      hLgap.trans (mul_le_mul_of_nonneg_left hLs hdelta.le)
    have hLower:=lambda_log_lower hn hp1 hsR hsn hqR hc hU
    have hTail' := hTail _ hLamA
    exact (sparse_budget_term_bound (q j) k m s p c cp hqN hk hm hm2 hsN hc hcp
      (by linarith [hL0,hLs]) hGap hLower hTail').trans (exp_neg_three_le_eighth s)
  have hzero:0∉S:=fun H=>by linarith [(member 0 H).1]
  have hsum:(∑ s∈S,sparseBudgetTerm (q j) m (2*k) p s)<1/4:=
    (Finset.sum_le_sum hTerm).trans_lt (finite_positive_geometric_budget S hzero)
  exact ⟨fun s hs=>⟨(large s hs).1,hA.trans (large s hs).2⟩,hsum⟩
end
end GS.JointLower
