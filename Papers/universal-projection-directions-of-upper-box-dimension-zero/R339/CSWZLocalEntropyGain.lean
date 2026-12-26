import R339.CSWZActualGridTruncation
import R339.CSWZCommonGridParams
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma active_indices_card {d r:ℕ}(hr:r≤d):
    (Finset.univ.filter (fun i:Fin d=>i.val<r)).card=r:=by
  let e:Fin r↪Fin d:=⟨Fin.castLE hr,Fin.castLE_injective hr⟩
  have he:Finset.univ.filter (fun i:Fin d=>i.val<r)=(Finset.univ:Finset (Fin r)).map e:=by
    ext i
    constructor
    · intro hi
      exact Finset.mem_map.mpr ⟨⟨i.val,(Finset.mem_filter.mp hi).2⟩,Finset.mem_univ _,rfl⟩
    · intro hi
      obtain ⟨j,hj,rfl⟩:=Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

/-- Uniform actual local entropy increment for independent
centered finite summands. The same dyadic coarse scale works
for every covariance configuration obeying a common variance
upper bound and the first r eigenvalues bounded below. Rotated,
translated, and arbitrarily shifted native grid labels are allowed.
This is the quantitative rank-only saturation needed by the
Shmerkin small-sumset inverse argument. -/
theorem array_local_rank_entropy_gain {d:ℕ}(hd:Module.finrank ℝ E=d)(M:ℕ)(hM:0<M)(hLog:1≤Real.log M)
    (V p:ℝ)(hV:0≤V)(hp:0<p):
    ∃u:ℕ,∃ρ:ℝ,0<ρ∧∀l:List (FiniteArrayItem I E),
      (l.map fun A=>A.radius^2).sum≤V→(l.map fun A=>A.radius^3).sum≤ρ→
      ∀r:ℕ,r≤d→(∀i:Fin d,i.val<r→p≤covEigen hd l i)→
      ∀(b:OrthonormalBasis (Fin d) ℝ E)(a a':Fin d→ℝ),
      (r:ℝ)*(Real.log M-1)-2-2*Real.log ((2*d+3)^d:ℕ)≤
        orthGridEntropy (arrayFinite l) b a' (dyScale u/M)-orthGridEntropy (arrayFinite l) b a (dyScale u):=by
  let W:ℝ:=(d:ℝ)*Real.log M+1
  have hW:0<W:=by unfold W;have H:=mul_nonneg (Nat.cast_nonneg d) (show 0≤Real.log M by linarith);linarith
  let T0:ℝ:=1+(d:ℝ)*V*W
  have hT0:0<T0:=by unfold T0;positivity
  have hT1:1≤T0:=by
    unfold T0
    have H:0≤(d:ℝ)*V*W:=by positivity
    linarith
  have hTail:(d:ℝ)*V/T0^2≤1/W:=by
    have H:(d:ℝ)*V*W≤T0^2:=by
      calc
        _≤T0:=by unfold T0;linarith
        _≤_:=by have H':1*T0≤T0*T0:=mul_le_mul_of_nonneg_right hT1 hT0.le;simpa [pow_two] using H'
    apply (div_le_div_iff₀ (by positivity) hW).mpr
    simpa using H
  obtain ⟨u,N,a0,η,hη,ha1,ha2,hb1,hb2,hBudget,hCA,hFA⟩:=common_dyadic_gaussian_grid T0 p hT0 hp M hM
  let h:=dyScale u
  have hh:0<h:=dyScale_pos _
  obtain ⟨ρc,hρc,Hc⟩:=array_grid_entropy_close (I:=I) hd a0 h η hh hη N (fun i _=>hCA i) (show 0<(1/2:ℝ) by norm_num)
  obtain ⟨ρf,hρf,Hf⟩:=array_grid_entropy_close (I:=I) hd a0 (h/M) η (by positivity) hη (N*M) (fun i _=>hFA i) (show 0<(1/2:ℝ) by norm_num)
  refine ⟨u,min ρc ρf,lt_min hρc hρf,?_⟩
  intro l hL2 hL3 r hr hRank b a a'
  let b0:=covBasis hd l
  let v:=covEigen hd l
  let P:=arrayFinite l
  let A:=Finset.univ.filter (fun i:Fin d=>i.val<r)
  have hA:A.card=r:=active_indices_card hr
  have hv:∀i,0≤v i:=covEigen_nonneg hd l
  have hV':∀i,v i≤V:=fun i=>(covEigen_radius_bound hd l i).trans hL2
  have hGauss:arrayGaussian l=gaussianProduct b0 v:=(arrayGaussian_spectral hd l).trans (gaussianFinite_product b0 v hv)
  have hm:=gaussian_gridBox_mass_lower b0 v hv V T0 a0 h hT0 N ha2 hb1 hV'
  have hg:=gaussianGrid_entropy_gain b0 v hv a0 hh (show 0≤T0+4 by positivity) N M hM hLog ha1 hb2 A hp hBudget
    (fun i hi=>hRank i (Finset.mem_filter.mp hi).2)
  let t:ℝ:=(r:ℝ)*(Real.log M-1)
  have ht:0≤t:=mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hLog)
  have htW:t≤W:=by
    have H:(r:ℝ)≤d:=by exact_mod_cast hr
    have H':(r:ℝ)*Real.log M≤(d:ℝ)*Real.log M:=mul_le_mul_of_nonneg_right H (by linarith)
    unfold t W
    nlinarith [show 0≤(r:ℝ) by positivity]
  have hLoss:t-1≤t*(gaussianProduct b0 v).real (rectGridBox b0 a0 h N):=by
    have H:t*((d:ℝ)*V/T0^2)≤1:=by
      calc
        _≤t*(1/W):=mul_le_mul_of_nonneg_left hTail ht
        _≤W*(1/W):=mul_le_mul_of_nonneg_right htW (by positivity)
        _=_:=by field_simp
    have H':t*(1-(d:ℝ)*V/T0^2)≤t*(gaussianProduct b0 v).real (rectGridBox b0 a0 h N):=mul_le_mul_of_nonneg_left hm ht
    nlinarith
  rw [hA] at hg
  have hGain:t-1≤cellEntropy (arrayGaussian l) (rectGridPartition b0 a0 (h:=h/M) (by positivity) (N*M))-
      cellEntropy (arrayGaussian l) (rectGridPartition b0 a0 hh N):=by
    rw [hGauss]
    exact hLoss.trans hg
  have hc:=Hc l (hL3.trans (min_le_left _ _))
  have hf:=Hf l (hL3.trans (min_le_right _ _))
  rw [abs_lt] at hc hf
  have hActual:t-2≤cellEntropy P.law (rectGridPartition b0 a0 (h:=h/M) (by positivity) (N*M))-
      cellEntropy P.law (rectGridPartition b0 a0 hh N):=by
    rw [show P.law=arrayLaw l from arrayFinite_law l]
    exact le_of_lt (by linarith [hc.2,hf.1,hGain])
  have hFull:=hActual.trans (orthGrid_trunc_increment P b0 a0 hh N M hM)
  have hNativeFine:=orthGrid_entropy_oneway P b b0 a' (fun _=>a0) (h:=h/M) (by positivity)
  have hNativeCoarse:=orthGrid_entropy_oneway P b0 b (fun _=>a0) a hh
  change t-2-2*Real.log ((2*d+3)^d:ℕ)≤orthGridEntropy P b a' (h/M)-orthGridEntropy P b a h
  linarith

end
end R339.CSWZ
