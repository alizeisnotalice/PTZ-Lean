import R17.GlobalGridReceiver

namespace R17
open Finset Real Metric MeasureTheory
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)]

def forwardScale (s₀:ℝ) (N k:ℕ):ℝ:=s₀*(2:ℝ)^N/(2:ℝ)^k

lemma forwardScale_pos {s₀:ℝ} (hs:0<s₀) (N k:ℕ):0<forwardScale s₀ N k:=by unfold forwardScale;positivity

lemma forwardScale_half (s₀:ℝ) (N k:ℕ):forwardScale s₀ N (k+1)=forwardScale s₀ N k/2:=by
  unfold forwardScale
  rw [pow_succ]
  ring

lemma forwardScale_physical (s₀:ℝ) {N k:ℕ} (hk:k≤N):
    forwardScale s₀ N k=physicalScale s₀ (N-k):=by
  unfold forwardScale physicalScale
  have H:(2:ℝ)^N=2^(N-k)*2^k:=(congrArg (fun n:ℕ=>(2:ℝ)^n) (Nat.sub_add_cancel hk).symm).trans (pow_add _ _ _)
  rw [H]
  field_simp [(by positivity : (0:ℝ)<2^k).ne']
  ring

def forwardMass (s₀:ℝ) (N:ℕ) (v:X d→X d) (k:ℕ) (q:LatticeIndex d M):ℝ:=
  gridMass (physicalScale s₀ (N-k)) q.1 v

def forwardDirection (e:X d) (s₀:ℝ) (N:ℕ) (v:X d→X d) (k:ℕ) (q:LatticeIndex d M):X d:=
  gridDirection e (physicalScale s₀ (N-k)) q.1 v

/-- Beyond the finite terminal scale use the identity transport,
rather than postulating any fictitious fine cells outside our box.
All actual paths through N have the exact original hat weights. -/
def forwardWeight (s₀:ℝ) (N:ℕ) (k:ℕ) (p q:LatticeIndex d M):ℝ:=
    if k<N then interpolationCoeff (forwardScale s₀ N k) p.1 q.1 else if p=q then 1 else 0

lemma forwardWeight_nonneg (s₀:ℝ) (N k:ℕ) (p q:LatticeIndex d M):
    0≤forwardWeight s₀ N k p q:=by
  unfold forwardWeight
  split_ifs
  · exact interpolationCoeff_nonneg _ _ _
  · norm_num
  · norm_num

lemma forwardWeight_column {s₀:ℝ} (hs:0<s₀) (hM:0<M) (N k:ℕ) (q:LatticeIndex d M):
    (∑p:LatticeIndex d M,forwardWeight s₀ N k p q)=1:=by
  unfold forwardWeight
  by_cases hk:k<N
  · simp_rw [if_pos hk]
    exact interpolationBox_column (forwardScale_pos hs N k) hM q
  · simp [hk,sum_ite_eq']

theorem forwardGrid_vector {v:X d→X d} (hv:Integrable v volume)
    (e:X d) {s₀:ℝ} (hs:0<s₀) (N k:ℕ)
    (hbox:∀y,v y≠0→∀i,|y i|≤s₀*(M:ℝ))
    (p:LatticeIndex d M):
    (∑q,(forwardWeight s₀ N k p q*forwardMass s₀ N v (k+1) q) •
      forwardDirection e s₀ N v (k+1) q)=
      forwardMass s₀ N v k p • forwardDirection e s₀ N v k p:=by
  unfold forwardMass forwardDirection
  simp_rw [mul_smul,gridDirection_vector]
  by_cases hk:k<N
  · simp_rw [forwardWeight,if_pos hk,forwardScale_physical s₀ hk.le]
    have he:N-k=N-(k+1)+1:=by omega
    rw [he]
    exact (actual_gridVector_refine hv hs hbox (N-(k+1)) p).symm
  · have h0:N-k=0:=by omega
    have h1:N-(k+1)=0:=by omega
    simp_rw [forwardWeight,if_neg hk,h0,h1,ite_smul,one_smul,zero_smul]
    rw [sum_ite_eq]
    simp

lemma gridMass_positive_support {v:X d→X d} {s:ℝ} {p:Fin d→ℤ}
    (h:0<gridMass s p v):
    ∃y,v y≠0∧tensorHat s p y≠0:=by
  by_contra H
  have H0:∀y,tensorHat s p y • v y=0:=by
    intro y
    by_cases hy:v y=0
    · rw [hy,smul_zero]
    · have hz:tensorHat s p y=0:=by by_contra hn;exact H ⟨y,hy,hn⟩
      rw [hz,zero_smul]
  unfold gridMass gridVector at h
  simp_rw [H0,integral_zero,norm_zero] at h
  exact lt_irrefl _ h

lemma gridMass_centerBound {v:X d→X d} {s s₀:ℝ} (hs:0<s)
    {B:ℕ} (hbox:∀y,v y≠0→∀i,|y i|≤s₀*(B:ℝ)) {q:Fin d→ℤ}
    (hm:0<gridMass s q v) (i:Fin d):
    |gridCenter s q i|≤s+s₀*(B:ℝ):=by
  obtain ⟨y,hy,hhat⟩:=gridMass_positive_support hm
  have H:=tensorHat_support_coordinate hs hhat i
  have H':|gridCenter s q i-y i|<s:=by rw [abs_sub_comm];exact H
  have Htri:=abs_add_le (gridCenter s q i-y i) (y i)
  rw [sub_add_cancel] at Htri
  exact Htri.trans (add_le_add H'.le (hbox y hy i))

/-- Genuine padding of every positive terminal path. The endpoint
has positive actual vector mass so its hat meets the true input
support. All earlier ancestors and receiver cubes are then safely
inside the finite box by the exact path-centre drop. -/
theorem actualForward_padding {v:X d→X d} {s₀:ℝ} (hs:0<s₀) (N B:ℕ)
    (hbox:∀y,v y≠0→∀i,|y i|≤s₀*(B:ℝ))
    (hM:(B:ℝ)+30*(2:ℝ)^N<M)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (forwardWeight s₀ N) N p≠0)
    (hm:0<forwardMass s₀ N v N (p (Fin.last N))):
    let s:=forwardScale s₀ N
    (∀k≤N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|<s k*(M:ℝ))∧
    (∀k (hk:k≤N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤k,∀i,|x i|<s l*(M:ℝ)):=by
  let s:=forwardScale s₀ N
  have hpos:∀k,0<s k:=forwardScale_pos hs N
  have hhalf:∀k,s (k+1)=s k/2:=forwardScale_half s₀ N
  have hN:s N=s₀:=by change forwardScale s₀ N N=s₀;rw [forwardScale_physical s₀ le_rfl];simp [physicalScale]
  have hsB:∀k,s k≤s₀*(2:ℝ)^N:=fun k=>by
    have H:=halvingScale_mono s hpos hhalf (Nat.zero_le k)
    simpa [s,forwardScale] using H
  have hs0:∀k≤N,s₀≤s k:=fun k hk=>by rw [←hN];exact halvingScale_mono s hpos hhalf hk
  have hM0:0≤(M:ℝ):=Nat.cast_nonneg _
  have hmargin:s₀*(B:ℝ)+30*(s₀*(2:ℝ)^N)<s₀*(M:ℝ):=by
    nlinarith only [mul_lt_mul_of_pos_left hM hs]
  have hp':prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0:=by
    rw [←prefixCoeff_congr_before (forwardWeight s₀ N) _ N
      (fun l hl p q=>by unfold forwardWeight;rw [if_pos hl]) N le_rfl p]
    exact hp
  have hcenter:∀i,|gridCenter (s N) (p (Fin.last N)).1 i|≤s₀+s₀*(B:ℝ):=by
    intro i
    unfold forwardMass at hm
    simp only [Nat.sub_self,physicalScale,pow_zero,mul_one] at hm
    rw [hN]
    exact gridMass_centerBound hs hbox hm i
  have hbase:s₀≤s₀*(2:ℝ)^N:=by
    exact (hs0 0 (Nat.zero_le _)).trans (hsB 0)
  refine ⟨?_,?_⟩
  · intro k hk i
    refine (hcenter i).trans_lt ((show s₀+s₀*(B:ℝ)<s₀*(M:ℝ) by linarith [hbase,hmargin]).trans_le ?_)
    exact mul_le_mul_of_nonneg_right (hs0 k hk) hM0
  · intro k hk x hx l hl i
    have H1:=refinementPath_center_drop s hpos hhalf N p hp' k hk i
    have H2:=abs_add_le (x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i)
      (gridCenter (s k) (p ⟨k,by omega⟩).1 i-gridCenter (s N) (p (Fin.last N)).1 i)
    rw [sub_add_sub_cancel] at H2
    have H3:=abs_add_le (x i-gridCenter (s N) (p (Fin.last N)).1 i)
      (gridCenter (s N) (p (Fin.last N)).1 i)
    rw [sub_add_cancel] at H3
    have H4:|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k:=hx i
    have H5:=hcenter i
    have H6:=hsB k
    have H7:=hpos N
    refine (show |x i|<s₀*(M:ℝ) by
      linarith only [H1,H2,H3,H4,H5,H6,H7,hbase,hmargin,hs]).trans_le ?_
    exact mul_le_mul_of_nonneg_right (hs0 l (hl.trans hk)) hM0

lemma sum_reverse_levels (f:ℕ→ℝ) (N:ℕ):
    (∑k∈range (N+1),f (N-k))=∑k∈range (N+1),f k:=by
  refine sum_bij (fun k _=>N-k) ?_ ?_ ?_ ?_
  · intro k hk
    apply mem_range.mpr
    change N-k<N+1
    omega
  · intro k hk l hl he
    have hk':=mem_range.mp hk
    have hl':=mem_range.mp hl
    change N-k=N-l at he
    omega
  · intro k hk
    have hk':=mem_range.mp hk
    exact ⟨N-k,mem_range.mpr (by omega),by change N-(N-k)=k;omega⟩
  · intro k hk;rfl

end
end R17
