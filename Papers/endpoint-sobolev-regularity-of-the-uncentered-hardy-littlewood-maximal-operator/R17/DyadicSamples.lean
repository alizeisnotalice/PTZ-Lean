import R17.PaddedMeshReceiver
import R17.ActualGridOscillation
import R17.FiniteHistoryRegularity

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Probability averaging of the actual compact input preserves its
global Lipschitz constant. -/
theorem bumpAverage_lipschitz (r:ℝ) {g:X d→ℝ} {K:ℝ≥0}
    (hg:LipschitzWith K g) (hS:HasCompactSupport g):
    LipschitzWith K (bumpAverage r g):=by
  let μ:=bumpLaw d 1
  letI:IsProbabilityMeasure μ:=bumpLaw_probability (by norm_num)
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hg.continuous
  have hI:∀x:X d,Integrable (fun z=>g (x-r • z)) μ:=by
    intro x
    exact (integrable_const B).mono' (hg.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun z=>hB _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |(∫z,g (x-r • z) ∂μ)-(∫z,g (y-r • z) ∂μ)|≤_
  rw [←integral_sub (hI x) (hI y),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have H:=integral_mono ((hI x).sub (hI y)).norm (integrable_const ((K:ℝ)*dist x y))
    (fun z=>by simpa [Real.dist_eq,Real.norm_eq_abs,dist_sub_right] using hg.dist_le_mul (x-r • z) (y-r • z))
  simpa using H

lemma bumpAverage_compact (r:ℝ) {g:X d→ℝ} (hS:HasCompactSupport g):
    HasCompactSupport (bumpAverage r g):=by
  obtain ⟨R,hR⟩:= (Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) (R+|r|))
  intro x hx
  by_contra hbad
  have H:R+|r| < ‖x‖:=by simpa [mem_closedBall,dist_zero_right,not_le] using hbad
  have hz:∀ᵐz ∂bumpLaw d 1,g (x-r • z)=0:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) (by norm_num:(0:ℝ)<1)] with z hz
    by_contra hn
    have hY:‖x-r • z‖≤R:=by simpa using hR (subset_tsupport _ hn)
    have Htri:=norm_add_le (x-r • z) (r • z)
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs] at Htri
    have HZ:‖z‖<1:=by simpa using hz
    linarith [mul_le_mul_of_nonneg_left HZ.le (abs_nonneg r)]
  exact hx (integral_eq_zero_of_ae hz)

/-- Use full dyadic radius bands. This avoids endpoint clipping and is
sufficient for an increasing all-radii BV exhaustion. -/
def dyadicRadius (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):ℝ:=forwardScale s₀ N k/L

def dyadicBand (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):Set ℝ:=
  Set.Icc (dyadicRadius s₀ N L k) (2*dyadicRadius s₀ N L k)

lemma dyadicRadius_pos {s₀ L:ℝ} (hs:0<s₀) (hL:0<L) (N k:ℕ):0<dyadicRadius s₀ N L k:=
  div_pos (forwardScale_pos hs N k) hL

lemma dyadicRadius_half (s₀:ℝ) (N:ℕ) (L:ℝ) (k:ℕ):
    dyadicRadius s₀ N L (k+1)=dyadicRadius s₀ N L k/2:=by
  unfold dyadicRadius
  rw [forwardScale_half]
  ring

lemma dyadicBand_nonempty {s₀ L:ℝ} (hs:0<s₀) (hL:0<L) (N k:ℕ):
    (dyadicBand s₀ N L k).Nonempty:=⟨_,le_rfl,by linarith [dyadicRadius_pos hs hL N k]⟩

lemma dyadicRadius_mono {s₀ L:ℝ} (hs:0<s₀) (hL:0<L) (N:ℕ) {k l:ℕ} (hkl:k≤l):
    dyadicRadius s₀ N L l ≤ dyadicRadius s₀ N L k:=
  halvingScale_mono (dyadicRadius s₀ N L) (dyadicRadius_pos hs hL N) (dyadicRadius_half s₀ N L) hkl

lemma dyadicBand_cover {s₀ L:ℝ} (hs:0<s₀) (hL:0<L) (N:ℕ):
    ∀k:ℕ,⋃j∈(Finset.range (k+1):Set ℕ),dyadicBand s₀ N L j=
      Set.Icc (dyadicRadius s₀ N L k) (2*dyadicRadius s₀ N L 0):=by
  intro k
  induction k with
  | zero=>ext t;simp [dyadicBand]
  | succ k ih=>
    rw [Finset.range_succ,Finset.coe_insert,Set.biUnion_insert,ih]
    let r:=dyadicRadius s₀ N L
    have hp:∀j,0<r j:=dyadicRadius_pos hs hL N
    have hhalf:r (k+1)=r k/2:=dyadicRadius_half s₀ N L k
    have hm:=dyadicRadius_mono hs hL N (Nat.zero_le k)
    ext t
    simp only [dyadicBand,Set.mem_union,Set.mem_Icc]
    change (r (k+1)≤t∧t≤2*r (k+1)) ∨ (r k≤t∧t≤2*r 0) ↔ r (k+1)≤t∧t≤2*r 0
    rw [hhalf]
    constructor
    · rintro (h|h) <;> constructor <;> linarith [hp k,hp 0]
    · intro h
      by_cases hk':t≤r k
      · left;constructor <;> linarith [h.1,h.2,hk']
      · right;constructor <;> linarith [h.1,h.2]

lemma signedBand_mono_radius {g:X d→ℝ} (hg:Continuous g) {α:ℝ} (hα:0≤α)
    {J J':Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (hJ':IsCompact J')
    (hsub:J⊆J') (x:X d):signedBand J α g x ≤ signedBand J' α g x:=by
  obtain ⟨p,hp,h⟩:=band_exists_maximizer g hg hJ hJn hα x
  rw [h]
  exact band_ge_value g hg hJ' α x ⟨hsub hp.1,hp.2⟩

def dyadicG (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  signedBand (dyadicBand s₀ N L k) α g

def dyadicH (s₀:ℝ) (N:ℕ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  bumpAverage (forwardScale s₀ N k) g

def dyadicW (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ):X d→ℝ:=
  signedBand ({2*dyadicRadius s₀ N L k}:Set ℝ) α g

lemma dyadicW_current {s₀ L α:ℝ} (hs:0<s₀) (hL:0<L) (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N k:ℕ) (x:X d):
    dyadicW s₀ N L α g k x ≤ dyadicG s₀ N L α g k x:=by
  apply signedBand_mono_radius hg hα isCompact_singleton (singleton_nonempty _) isCompact_Icc
  intro r hr
  rcases Set.mem_singleton_iff.mp hr with rfl
  exact ⟨by linarith [dyadicRadius_pos hs hL N k],le_rfl⟩

lemma dyadicW_previous {s₀ L α:ℝ} (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N k:ℕ) (x:X d) (hk:0<k)
    (hs:0<s₀) (hL:0<L):
    dyadicW s₀ N L α g k x ≤ dyadicG s₀ N L α g (k-1) x:=by
  apply signedBand_mono_radius hg hα isCompact_singleton (singleton_nonempty _) isCompact_Icc
  intro r hr
  rcases Set.mem_singleton_iff.mp hr with rfl
  have H:=dyadicRadius_half s₀ N L (k-1)
  rw [show k-1+1=k by omega] at H
  exact ⟨by linarith [H],by linarith [H,dyadicRadius_pos hs hL N (k-1)]⟩

/-- True full dyadic band maximum equals the actual signed aperture
supremum over the entire compact radius interval. -/
theorem dyadicG_fullBand {s₀ L α:ℝ} (hs:0<s₀) (hL:0<L) (hα:0≤α)
    {g:X d→ℝ} (hg:Continuous g) (N:ℕ):
    blockMaximum (dyadicG s₀ N L α g) 0 N=
      signedBand (Set.Icc (dyadicRadius s₀ N L N) (2*dyadicRadius s₀ N L 0)) α g:=by
  funext x
  let J:=Set.Icc (dyadicRadius s₀ N L N) (2*dyadicRadius s₀ N L 0)
  have hJn:J.Nonempty:=⟨_,le_rfl,by linarith [dyadicRadius_mono hs hL N (Nat.zero_le N),dyadicRadius_pos hs hL N 0]⟩
  have H:(⋃j∈(Finset.range (N+1):Set ℕ),dyadicBand s₀ N L j)=J:=dyadicBand_cover hs hL N N
  apply le_antisymm
  · obtain ⟨k,hk,h⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (Nat.zero_le N)) (dyadicG s₀ N L α g) x
    change blockMaximum (dyadicG s₀ N L α g) 0 N x=dyadicG s₀ N L α g k x at h
    rw [h]
    apply signedBand_mono_radius hg hα isCompact_Icc (dyadicBand_nonempty hs hL N k) isCompact_Icc
    intro r hr
    change r∈J
    rw [←H]
    exact Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2),hr⟩
  · obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg (J:=J) isCompact_Icc hJn hα x
    have hr:p.1∈J:=hp.1
    rw [←H] at hr
    obtain ⟨k,hk,hr'⟩:=Set.mem_iUnion₂.mp hr
    change signedBand J α g x≤_
    rw [he]
    exact (band_ge_value g hg (J:=dyadicBand s₀ N L k) isCompact_Icc α x ⟨hr',hp.2⟩).trans
      (blockMaximum_ge (dyadicG s₀ N L α g) (i:=0) (k:=N) (j:=k) (Nat.zero_le k) (by have H:=mem_range.mp hk;omega) x)

def finerSample (G H W:ℕ→X d→ℝ) (N k:ℕ) (i:Fin (N+1-k)×Fin 3):X d→ℝ:=
  if i.2=0 then G (k+i.1.val) else if i.2=1 then H (k+i.1.val) else W (k+i.1.val)

def finerDiameter (G H W:ℕ→X d→ℝ) (N k:ℕ):X d→ℝ:=
  finiteSampleDiameter (finerSample G H W N k)

lemma finerDiameter_bound_current (G H W:ℕ→X d→ℝ) (N k:ℕ) (hk:k≤N) (x:X d):
    |G k x-H k x| ≤ finerDiameter G H W N k x ∧ |G k x-W k x| ≤ finerDiameter G H W N k x:=by
  letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
  let i:Fin (N+1-k):=⟨0,by omega⟩
  constructor
  · simpa [finerDiameter,finerSample,i] using sampleDiameter_pair_le (finerSample G H W N k) x (i,0) (i,1)
  · simpa [finerDiameter,finerSample,i] using sampleDiameter_pair_le (finerSample G H W N k) x (i,0) (i,2)

lemma finiteSampleDiameter_integrable {I:Type*} [Fintype I] [Nonempty I] {F:I→X d→ℝ}
    (hm:∀i,Measurable (F i)) (hI:∀i,Integrable (F i) volume):
    Integrable (finiteSampleDiameter F) volume:=by
  have H:Integrable (fun x=>2*∑i,|F i x|) volume:=
    (integrable_finset_sum _ (fun i _=>(hI i).abs)).const_mul 2
  apply H.mono' (sampleDiameter_measurable hm).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  rw [Real.norm_of_nonneg (finiteSampleDiameter_nonneg F x)]
  exact finiteSampleDiameter_le (F:=F) (x:=x) (c:=0) (M:=∑i,|F i x|)
    (fun i=>by simpa only [sub_zero] using single_le_sum (f:=fun j=>|F j x|) (fun j _=>abs_nonneg _) (mem_univ i))

end
end R17
