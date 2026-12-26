import R339.ActualDigitSupport
import R339.BoxDim
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma prefixCount_exists (n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):∃a:ℕ,N<n a:=⟨N+1,(Nat.lt_succ_self N).trans_le (hn.id_le _)⟩
def prefixCount (n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):ℕ:=Nat.find (prefixCount_exists n hn N)
lemma prefixCount_spec (n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):N<n (prefixCount n hn N):=Nat.find_spec (prefixCount_exists n hn N)
lemma prefixCount_inside (n:ℕ→ℕ)(hn:StrictMono n)(N a:ℕ)(ha:a<prefixCount n hn N):n a≤N:=by
  apply le_of_not_gt
  intro h
  exact not_lt_of_ge (Nat.find_min' (prefixCount_exists n hn N) h) ha
lemma prefixCount_le {n:ℕ→ℕ}(hn:StrictMono n)(hn0:0<n 0)(N:ℕ):prefixCount n hn N≤N:=by
  have H:∀a, a+1≤n a:=fun a=>by
    have H:=strictMono_add_gap hn 0 a
    simp only [zero_add] at H
    omega
  exact Nat.find_min' (prefixCount_exists n hn N) (by linarith [H N])

lemma prefixCount_activeCount {B:ℕ}{m:ℕ→ℕ}(hm:∀j,1≤ m j)(N:ℕ):
    prefixCount (fun a=>activeLevel B m (a+1)) ((activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)) N=
      activeCount B m N:=by
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let A:=prefixCount n hn N
  have hn0:0<n 0:=by
    unfold n
    exact (id_le_activeLevel hm 1)
  have hA:=prefixCount_le hn hn0 N
  have hEq:(Finset.Icc 1 N).filter (fun a=>activeLevel B m a≤N)=Finset.Icc 1 A:=by
    ext a
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨h.1.1,?_⟩
      by_contra! ha
      have hQ:A≤a-1:=Nat.le_sub_one_of_lt ha
      have H:N<n A:=prefixCount_spec n hn N
      have H2:=hn.monotone hQ
      have he:n (a-1)=activeLevel B m a:=by unfold n;rw [Nat.sub_add_cancel h.1.1]
      rw [he] at H2
      exact (H.trans_le H2).not_le h.2
    · intro h
      have hQ:a-1<A:=(Nat.sub_lt (by omega:0<a) (by norm_num:0<1)).trans_le h.2
      have H:=prefixCount_inside n hn N (a-1) hQ
      have he:n (a-1)=activeLevel B m a:=by unfold n;rw [Nat.sub_add_cancel h.1]
      rw [he] at H
      exact ⟨⟨h.1,h.2.trans hA⟩,H⟩
  change A=activeCount B m N
  unfold activeCount
  rw [hEq,Nat.card_Icc]
  omega

def pathExtend {D A:ℕ}(w:Fin A→Word D):Paths D:=fun a=>if h:a<A then w ⟨a,h⟩ else fun _=>false
def centerFamily {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(A:ℕ):Finset (Param D):=
    Finset.univ.image (fun w:Fin A→Word D=>fun i=>digitPrefix b n (pathExtend w) i A)

lemma centerFamily_card {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(A:ℕ):
    (centerFamily (D:=D) b n A).card≤(2^D)^A:=by
  unfold centerFamily
  refine (Finset.card_image_le).trans_eq ?_
  simp [Fintype.card_fun,Fintype.card_fin]
lemma centerFamily_cover {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):
    digitSupport (D:=D) b n⊆⋃c∈centerFamily b n (prefixCount n hn N),closedBall c ((baseInv b)^N):=by
  rintro x ⟨ω,rfl⟩
  let A:=prefixCount n hn N
  let w:Fin A→Word D:=fun a=>ω a
  let c:Param D:=fun i=>digitPrefix b n (pathExtend w) i A
  have hc:c∈centerFamily b n A:=Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  refine mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hc,?_⟩⟩
  rw [mem_closedBall]
  apply (dist_pi_le_iff (pow_nonneg (baseInv_pos hb).le _)).mpr
  intro i
  have H:=digitPoint_split hb n hn ω i A
  have hEq:∀j<A,ω j i=pathExtend w j i:=fun j hj=>by simp [pathExtend,w,hj]
  change |digitPoint b n ω i-c i|≤(baseInv b)^N
  rw [H,show c i=digitPrefix b n ω i A from (digitPrefix_eq_of_prefix n ω (pathExtend w) i A hEq).symm,
    add_sub_cancel_left,abs_of_pos (digitTail_pos hb n hn ω i A)]
  exact (digitTail_lt_depth hb n hn ω i (prefixCount_spec n hn N)).le

/-- Strong explicit Euclidean finite-dimensional upper-box-zero
criterion: arbitrary sufficiently small radius r, finite genuine
closed balls covering the set, cardinality bounded by r^{-ε}.
Here the sup norm is used; equivalent to the Euclidean metric.
No unspecified covering-number function. -/
def UpperBoxZero {D:ℕ}(S:Set (Param D)):Prop:=
    ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃T:Finset (Param D),(S⊆⋃c∈T,closedBall c r)∧(T.card:ℝ)≤r^(-ε)

lemma exists_power_bracket {q r:ℝ}(hq:0<q)(hq1:q<1)(hr:0<r)(hr1:r<1):
    ∃N:ℕ,q^(N+1)<r∧r≤q^N:=by
  have H:=tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1
  obtain ⟨j,hj⟩:=(H.eventually (Iio_mem_nhds hr)).exists
  have hExists:∃j:ℕ,q^j<r:=⟨j,hj⟩
  let J:=Nat.find hExists
  have hJ:q^J<r:=Nat.find_spec hExists
  have hJ0:0<J:=by
    by_contra! h
    have he:J=0:=by omega
    rw [he,pow_zero] at hJ
    linarith
  obtain ⟨N,hN⟩:=Nat.exists_eq_succ_of_ne_zero hJ0.ne'
  refine ⟨N,by simpa [hN] using hJ,?_⟩
  apply le_of_not_gt
  intro h
  have H:=Nat.find_min' hExists h
  change J≤N at H
  omega

theorem actual_upperBoxZero {D B:ℕ}(hB:2≤B)(m:ℕ→ℕ)(hm:∀j,1≤ m j)
    (hmTop:Tendsto m atTop atTop):
    UpperBoxZero (digitSupport (D:=D) (2^B) (fun a=>activeLevel B m (a+1))):=by
  let b:ℕ:=2^B
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  have hb:4≤b:=by unfold b;exact (show 4=2^2 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) hB)
  let q:=baseInv b
  have hq:0<q:=baseInv_pos hb
  have hq1:q<1:=baseInv_lt_one hb
  have hbr:1<(b:ℝ):=by exact_mod_cast (show 1<b by omega)
  have hlogb:0<Real.log (b:ℝ):=Real.log_pos hbr
  have hbEq:(b:ℝ)=digitBase B:=by unfold b digitBase;norm_cast
  have hFac:(branchingFactor D:ℝ)=(2:ℝ)^D:=by unfold branchingFactor;norm_cast
  intro ε hε
  have hT:=upper_box_dim_tendsto_zero (D:=D) (B:=B) (m:=m) (by omega) hm hmTop
  obtain ⟨N₀,hN₀⟩:=eventually_atTop.mp (hT.eventually (Iio_mem_nhds hε))
  let N₁:=max N₀ 1
  refine ⟨q^N₁,pow_pos hq _,?_⟩
  intro r hr hrr
  have hr1:r<1:=hrr.trans_le (pow_le_one₀ hq.le hq1.le)
  obtain ⟨N,hNlow,hNup⟩:=exists_power_bracket hq hq1 hr hr1
  have hNN:N₁≤N:=by
    by_contra! h
    have H:q^N₁≤q^(N+1):=pow_le_pow_of_le_one hq.le hq1.le (by omega)
    exact not_lt_of_ge H (hNlow.trans hrr)
  let A:=prefixCount n hn (N+1)
  let U:=centerFamily (D:=D) b n A
  refine ⟨U,?_ ,?_⟩
  · intro x hx
    obtain ⟨c,hx'⟩:=mem_iUnion.mp (centerFamily_cover hb n hn (N+1) hx)
    obtain ⟨hcU,hy⟩:=mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hcU,closedBall_subset_closedBall hNlow.le hy⟩⟩
  have hN1:1≤N:=(le_max_right _ _).trans hNN
  have hNpos:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hI:=hN₀ N ((le_max_left _ _).trans hNN)
  have hAE:A=activeCount B m (N+1):=prefixCount_activeCount hm _
  rw [←hbEq,←hAE] at hI
  have hExp:(A:ℝ)*Real.log (branchingFactor D:ℝ)≤ε*((N:ℝ)*Real.log (b:ℝ)):=
    ((div_lt_iff₀ (mul_pos hNpos hlogb)).mp hI).le
  have hLog:Real.log r≤-(N:ℝ)*Real.log (b:ℝ):=by
    have H:=Real.log_le_log hr hNup
    change Real.log r≤Real.log ((baseInv b)^N) at H
    rw [Real.log_pow,baseInv,Real.log_inv,mul_neg] at H
    linarith
  have hExp':(A:ℝ)*Real.log ((2:ℝ)^D)≤-ε*Real.log r:=by
    rw [←hFac]
    nlinarith [mul_le_mul_of_nonneg_left hLog hε.le]
  have hUcard: (U.card:ℝ)≤((2:ℝ)^D)^A:=by exact_mod_cast centerFamily_card (D:=D) b n A
  refine hUcard.trans ?_
  have hBase:0<(2:ℝ)^D:=by positivity
  rw [Real.rpow_def_of_pos hr,←Real.exp_log (pow_pos hBase A),Real.log_pow]
  exact Real.exp_le_exp.mpr (by convert hExp' using 1 <;> ring)

end
end R339.Actual
