import R339.CSWZUniformRankIncrement
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Complex.ExponentialBounds
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set Filter
open scoped Classical BigOperators ENNReal Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma FinProbability.points_nonempty (P:FinProbability E):P.points.Nonempty:=by
  by_contra! H
  have HM:=P.mass
  rw [Finset.not_nonempty_iff_eq_empty.mp H,Finset.sum_empty] at HM
  norm_num at HM

lemma FinProbability.partitionEntropy_nonneg (P:FinProbability E){I:Type*}(f:E→I):
    0≤partitionEntropy P.points P.weights f:=by
  exact shannon_nonneg _ _ (fun i hi=>pushWeight_nonneg _ _ _ P.nonneg i) ((pushWeight_sum _ _ _).trans P.mass)

lemma FinProbability.partitionEntropy_upper (P:FinProbability E){I:Type*}(f:E→I):
    partitionEntropy P.points P.weights f≤Real.log P.points.card:=by
  refine (shannon_support_bound _ (P.points_nonempty.image _) _ (fun i hi=>pushWeight_nonneg _ _ _ P.nonneg i)
    ((pushWeight_sum _ _ _).trans P.mass)).trans ?_
  exact Real.log_le_log (by exact_mod_cast (P.points_nonempty.image f).card_pos) (by exact_mod_cast Finset.card_image_le)

lemma sum_increment_telescope (H:ℕ→ℝ)(n:ℕ):
    (∑j∈Finset.range n,(H (j+1)-H j))=H n-H 0:=by
  induction n with
  |zero=>simp
  |succ n ih=>rw [Finset.sum_range_succ,ih];ring

lemma dyadic_repeated_normalizer (K:ℕ):
    ((2^(2*K):ℕ):ℝ)*(dyScale K)^2=1:=by
  push_cast
  unfold dyScale
  rw [Nat.mul_comm 2 K,pow_mul,←mul_pow,←mul_pow]
  norm_num

lemma dyadic_rank_scale_eq (L i u q : ℕ) (hq : q ≤ i):
    dyScale u/(dyScale (u+L*q)/dyScale (L*i))=dyScale (L*(i-q)):=by
  have h1:dyScale (u+L*q)=dyScale u*dyScale (L*q):=dyScale_mul .. 
  have he:L*i=L*q+L*(i-q):=by rw [←Nat.mul_add,Nat.add_sub_of_le hq]
  have h2:dyScale (L*i)=dyScale (L*q)*dyScale (L*(i-q)):=by conv_lhs=>rw [he];exact dyScale_mul ..
  rw [h1,h2]
  field_simp [(dyScale_pos u).ne',(dyScale_pos (L*q)).ne',(dyScale_pos (L*(i-q))).ne'] <;> ring

lemma dyadic_fine_ratio (L i:ℕ):
    dyScale (L*i)/((2^L:ℕ):ℝ)=dyScale (L*(i+1)):=by
  rw [Nat.mul_succ,dyScale_mul]
  push_cast
  unfold dyScale
  rw [inv_pow]
  simp only [div_eq_mul_inv,inv_pow]

def rankError (d:ℕ):ℝ:=(d:ℝ)+2+2*Real.log ((2*d+3)^d:ℕ)
def rankCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ):E→Lattice d:=
  orthGridCode b (fun _=>0) (dyScale (L*i))

/-- Actual multiscale repeated-self-convolution entropy. For
every large block length L, one common repetition count k and
initial skip q work on an arbitrary genuine finite input tree
with geometric rank data at its occupied dyadic cells. -/
theorem multiscale_rank_entropy {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(L:ℕ)(hL:2≤L):
    ∃k q:ℕ,0<k∧∀(S:Finset E)(hS:S.Nonempty)(b:OrthonormalBasis (Fin d) ℝ E)(n:ℕ)(r:ℕ→ℕ)
    (hr:∀i<q+n,r i≤d),
    (∀i<q+n,∀z∈S.image (rankCode b L i),∀x∈S.filter (fun y=>rankCode b L i y=z),
      (dyScale L)^d≤pushWeight (uniformSlice S (rankCode b L i) z).points
        (uniformSlice S (rankCode b L i) z).weights (rankCode b L (i+1)) (rankCode b L (i+1) x))→
    (∀i<q+n,∀z∈S.image (rankCode b L i),∀W:Submodule ℝ E,Module.finrank ℝ W<r i→∀c:E,
      ∃x∈S.filter (fun y=>rankCode b L i y=z),∀v∈W,((d:ℝ)+1)*dyScale (L*(i+1))≤‖x-(c+v)‖)→
    (Real.log ((2^L:ℕ):ℝ))*∑j∈Finset.range n,(r (q+j):ℝ)≤
      Real.log (k • S).card+(n:ℝ)*rankError d:=by
  let M:ℕ:=2^L
  have hM:0<M:=by positivity
  have hMlog:Real.log (M:ℝ)=(L:ℝ)*Real.log 2:=by unfold M;push_cast;rw [Real.log_pow]
  have hLog:1≤Real.log (M:ℝ):=by
    rw [hMlog]
    have hL':(2:ℝ)≤L:=by exact_mod_cast hL
    nlinarith [Real.log_two_gt_d9]
  let p:ℝ:=(dyScale L)^(d+2)/d
  have hdR:0<(d:ℝ):=by exact_mod_cast hd0
  have hp:0<p:=by unfold p;exact div_pos (pow_pos (dyScale_pos L) _) hdR
  obtain ⟨u,ρ,hρ,H⟩:=uniform_rank_increment (I:=Lattice d) (J:=Lattice d) hd M hM hLog ((d:ℝ)^2) p (sq_nonneg _) hp
  have hlim:Tendsto dyScale atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨q,hq⟩:=eventually_atTop.mp (hlim.eventually (gt_mem_nhds (div_pos hρ (pow_pos hdR 3))))
  let K:=u+L*q
  let k:ℕ:=2^(2*K)
  have hk:0<k:=by positivity
  have hK:q≤K:=by unfold K;have hLq:=Nat.mul_le_mul_right q (show 1≤L by omega);simp only [one_mul] at hLq;omega
  have h3:(d:ℝ)^3*dyScale K≤ρ:=by
    have HH:dyScale K<ρ/(d:ℝ)^3:=hq K hK
    have H':dyScale K*(d:ℝ)^3<ρ:=(lt_div_iff₀ (pow_pos hdR 3)).mp HH
    linarith
  have hkNorm:(k:ℝ)*(dyScale K)^2=1:=dyadic_repeated_normalizer K
  refine ⟨k,q,hk,?_⟩
  intro S hS b n r hr hMass hMin
  let P:=repeatedProb (uniformProb S hS) k
  let Ent:=fun j:ℕ=>orthGridEntropy P b (fun _=>0) (dyScale (L*j))
  have hLocal:∀j∈Finset.range n,Real.log (M:ℝ)*(r (q+j):ℝ)≤Ent (j+1)-Ent j+rankError d:=by
    intro j hj
    let i:=q+j
    have hi:i<q+n:=by unfold i;exact Nat.add_lt_add_left (Finset.mem_range.mp hj) _
    let t:=dyScale K/dyScale (L*i)
    let D:ℝ:=(d:ℝ)*dyScale (L*i)
    let D':ℝ:=(d:ℝ)*dyScale (L*(i+1))
    let e:=dyScale (L*(i+1))
    have ht:0<t:=div_pos (dyScale_pos _) (dyScale_pos _)
    have he:0<e:=dyScale_pos _
    have hD:0≤D:=mul_nonneg hdR.le (dyScale_pos _).le
    have hD':0≤D':=mul_nonneg hdR.le (dyScale_pos _).le
    have hDB:t*D=(d:ℝ)*dyScale K:=by unfold t D;field_simp [(dyScale_pos (L*i)).ne'];ring
    have heB:t*e=dyScale K*dyScale L:=by unfold t e;rw [Nat.mul_succ,dyScale_mul (L*i) L];field_simp [(dyScale_pos (L*i)).ne'] <;> ring
    have h2B:(k:ℝ)*(t*D)^2≤(d:ℝ)^2:=by rw [hDB];nlinarith [congrArg (fun x:ℝ=>x*(d:ℝ)^2) hkNorm]
    have h3B:(k:ℝ)*(t*D)^3≤ρ:=by
      rw [hDB]
      calc
        _=(k:ℝ)*(dyScale K)^2*((d:ℝ)^3*dyScale K):=by ring
        _≤ρ:=by rw [hkNorm,one_mul];exact h3
    have hTail:(d:ℝ)*p≤(k:ℝ)*(dyScale L)^d*(t*e)^2:=by
      rw [heB]
      unfold p
      apply le_of_eq
      calc
        _=(dyScale L)^(d+2):=by field_simp
        _=(k:ℝ)*(dyScale K)^2*(dyScale L)^(d+2):=by rw [hkNorm,one_mul]
        _=_:=by rw [pow_add];ring
    have HL:=H S hS (rankCode b L i) (rankCode b L (i+1)) k (r i) (hr i hi)
      D D' e ((dyScale L)^d) t hD hD' he.le (pow_nonneg (dyScale_pos L).le _) ht
      (fun x hx y hy h=>orthGrid_same_cell_norm b (fun _=>0) (dyScale_pos _) x y h)
      (fun x hx y hy h=>orthGrid_same_cell_norm b (fun _=>0) (dyScale_pos _) x y h)
      (hMass i hi)
      (fun z hz W hW c=>by
        obtain ⟨x,hx,Hx⟩:=hMin i hi z hz W hW c
        exact ⟨x,hx,fun v hv=>by unfold D' e;convert Hx v hv using 1 <;> ring⟩)
      h2B h3B hTail b (fun _=>0)
    have hOut:dyScale u/t=dyScale (L*j):=by
      unfold t K
      rw [dyadic_rank_scale_eq L i u q (by unfold i;omega)]
      have heq:i-q=j:=by unfold i;omega
      rw [heq]
    rw [hOut] at HL
    have hFineOut:dyScale (L*j)/(M:ℝ)=dyScale (L*(j+1)):=dyadic_fine_ratio L j
    rw [hFineOut] at HL
    have hr':(r i:ℝ)≤d:=by exact_mod_cast hr i hi
    unfold Ent rankError
    change _≤_ at HL
    linarith
  have hSum:=Finset.sum_le_sum hLocal
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.card_range,sum_increment_telescope] at hSum
  have hEn:Ent n≤Real.log (k • S).card:=by
    apply (P.partitionEntropy_upper _).trans_eq
    rw [show P.points=k • S from repeatedProb_points (uniformProb S hS) k]
  have h0:0≤Ent 0:=P.partitionEntropy_nonneg _
  exact by linarith

lemma log_repeated_sumset_le (S:Finset E)(hS:S.Nonempty)(k:ℕ)(σ:ℝ)(L n:ℕ)
    (hDouble:((S+S).card:ℝ)≤Real.exp (σ*(L*n:ℕ)*Real.log 2)*S.card):
    Real.log (k • S).card≤Real.log S.card+(k:ℝ)*σ*(L*n:ℕ)*Real.log 2:=by
  have HC:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have hK:0<((k • S).card:ℝ):=by
    have H: (k • S).Nonempty:=by
      induction k with
      |zero=>simp
      |succ k ih=>rw [succ_nsmul];exact ih.add hS
    exact_mod_cast H.card_pos
  have H:=Finset.pluennecke_ruzsa_inequality_nsmul_add hS S k
  have H':((k • S).card:ℝ)≤(((S+S).card:ℝ)/S.card)^k*S.card:=by
    have Hc:(((k • S).card:ℚ≥0):ℝ)≤(((((S+S).card:ℚ≥0)/S.card)^k*S.card:ℚ≥0):ℝ):=
      (NNRat.cast_strictMono (K:=ℝ)).monotone H
    simpa only [NNRat.cast_natCast,NNRat.cast_div,NNRat.cast_pow,NNRat.cast_mul] using Hc
  have hRat:((S+S).card:ℝ)/S.card≤Real.exp (σ*(L*n:ℕ)*Real.log 2):=(div_le_iff₀ HC).mpr hDouble
  have H'' : ((k • S).card:ℝ)≤(Real.exp (σ*(L*n:ℕ)*Real.log 2))^k*S.card:=
    H'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hRat _) HC.le)
  have Hlog:=Real.log_le_log hK H''
  rw [Real.log_mul (by positivity) HC.ne',Real.log_pow,Real.log_exp] at Hlog
  linarith

end
end R339.CSWZ
