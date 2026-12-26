import R339.CSWZBranchReflection
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

/-- In a superlinear block of chord slope approximately k, the
actual endpoint-to-interior tail increment is controlled. -/
lemma superlinear_tail_bound {f:ℝ→ℝ}{s eps a b:ℝ}(hab:a < b)
    (h:branchAlmostSuperlinear f s eps a b):
    (s-eps)*(b-a) ≤ f b-f a∧∀x∈Icc a b,f b-f x ≤ s*(b-x)+2*eps*(b-a):=by
  have hE:=abs_le.mp h.1
  have h1:(s-eps)*(b-a) ≤ f b-f a:=(le_div_iff₀ (sub_pos.mpr hab)).mp (by unfold branchSlope at hE;linarith only [hE.1])
  have h2:f b-f a ≤ (s+eps)*(b-a):=(div_le_iff₀ (sub_pos.mpr hab)).mp (by unfold branchSlope at hE;linarith only [hE.2])
  exact ⟨h1,fun x hx=>by nlinarith only [h2,h.2 x hx]⟩

/-- Actual high-size branching decomposition, with fixed positive
saving in the proportion of critical superlinear blocks. This is a
quantified analytic receiver for the high side of CSWZ II Lemma 3.5,
not a Furstenberg count or a conditional proof of that count. -/
theorem actual_high_branch_decomposition (D:ℝ≥0){k t ξ:ℝ}(hk:0 < k)(hkt:k < t)(htD:t ≤ (D:ℝ))(hξ:0 < ξ):
    let θ:=1-(t-k)/(2*((D:ℝ)-k))
    0 ≤ θ∧θ < 1∧∃e0 τ:ℝ,0 < e0∧0 < τ∧∃J:ℕ,∀n≥J,0 < n∧
      ∀f:ℝ→ℝ,LipschitzWith D f→f 0=0→
        (∀x∈Icc (0:ℝ) (n:ℝ),k*x-e0*(n:ℝ) ≤ f x)→(t-e0)*(n:ℝ) ≤ f n→
        ∃L S:Finset (ℝ×ℝ),S⊆L∧
          (∀p∈L,∃a b:ℕ,a < b∧b ≤ n∧p=((a:ℝ),(b:ℝ)))∧
          (L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
          (∀p∈L,τ*(n:ℝ) ≤ p.2-p.1)∧
          (1-ξ)*(n:ℝ) ≤ (∑p∈L,(p.2-p.1))∧
          (∑p∈S,(p.2-p.1)) ≤ θ*(n:ℝ)∧
          (∀p∈S,(k-ξ)*(p.2-p.1) ≤ f p.2-f p.1∧∀x∈Icc p.1 p.2,f p.2-f x ≤ k*(p.2-x)+ξ*(p.2-p.1))∧
          (∀p∈L\S,branchAlmostLinear f k ξ p.1 p.2):=by
  let Z:= (D:ℝ)-k
  have hZ:0 < Z:=sub_pos.mpr (hkt.trans_le htD)
  let θ:=1-(t-k)/(2*Z)
  have hθ0:0 ≤ θ:=by
    unfold θ
    have H:(t-k)/(2*Z) ≤ 1:=(div_le_iff₀ (by positivity)).mpr (by unfold Z;nlinarith only [htD,hkt])
    linarith
  have hθ1:θ < 1:=by unfold θ;linarith only [div_pos (sub_pos.mpr hkt) (show 0 < 2*Z by positivity)]
  let ζ:=min (k/4) (ξ/4)
  have hζ:0 < ζ:=lt_min (by positivity) (by positivity)
  let s:=k-ζ
  let eps:=ζ/4
  let e0:=min ((t-k)/4) (ζ*ξ/4)
  let ω:=ξ/12
  have hs:s < k:=by unfold s;linarith
  have he:0 < eps:=by unfold eps;positivity
  have he0:0 < e0:=lt_min (by linarith) (by positivity)
  have hω:0 < ω:=by unfold ω;positivity
  have hD:s+eps < (D:ℝ):=by unfold s eps;linarith only [hζ,hkt,htD]
  have hMiss:e0/(k-s)+3*ω ≤ ξ:=by
    have H:e0 ≤ ζ*ξ/4:=min_le_right _ _
    have HE:k-s=ζ:=by unfold s;ring
    rw [HE]
    have H1:e0/ζ ≤ ξ/4:=(div_le_iff₀ hζ).mpr (by nlinarith only [H])
    unfold ω
    linarith only [H1,hξ]
  have hθRatio:((D:ℝ)-t+e0)/((D:ℝ)-s-eps) ≤ θ:=by
    have hDen:Z ≤ (D:ℝ)-s-eps:=by unfold Z s eps;linarith only [hζ]
    have hNum:0 ≤ (D:ℝ)-t+e0:=by linarith only [htD,he0]
    have he1:e0 ≤ (t-k)/4:=min_le_left _ _
    calc
      _ ≤ ((D:ℝ)-t+e0)/Z:=div_le_div_of_nonneg_left hNum hZ hDen
      _ ≤ ((D:ℝ)-t+(t-k)/2)/Z:=div_le_div_of_nonneg_right (by linarith only [he1,hkt]) hZ.le
      _=_:=by unfold θ Z;field_simp;ring
  obtain ⟨τ,hτ,J,hDec⟩:=actual_branch_decomposition_integer D hs he hω (e0:=e0)
  refine ⟨hθ0,hθ1,e0,τ,he0,hτ,J,?_⟩
  intro n hn
  obtain ⟨hn0,hDecN⟩:=hDec n hn
  refine ⟨hn0,?_⟩
  intro f hf hf0 hfLow hfN
  obtain ⟨L,hRep,hDisj,hW,hAlt,hLen⟩:=hDecN f hf hf0 hfLow
  let S:=L.filter fun p=>branchAlmostSuperlinear f s eps p.1 p.2
  have hB:∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ (n:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)<(b:ℝ);exact_mod_cast hab,by change (b:ℝ)≤(n:ℝ);exact_mod_cast hb⟩
  have hnR:0 ≤ (n:ℝ):=Nat.cast_nonneg _
  have hSlen:=high_branch_superlinear_length hf hnR hD hf0 hfN L hB hDisj
  refine ⟨L,S,Finset.filter_subset _ _,hRep,hDisj,hW,?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hMiss]) hnR).trans hLen
  · change (∑p∈S,(p.2-p.1)) ≤ ((D:ℝ)-t+e0)*(n:ℝ)/((D:ℝ)-s-eps) at hSlen
    rw [show ((D:ℝ)-t+e0)*(n:ℝ)/((D:ℝ)-s-eps)=(((D:ℝ)-t+e0)/((D:ℝ)-s-eps))*(n:ℝ) by ring] at hSlen
    exact hSlen.trans (mul_le_mul_of_nonneg_right hθRatio hnR)
  · intro p hp
    have hpS:branchAlmostSuperlinear f s eps p.1 p.2:=(Finset.mem_filter.mp hp).2
    have hP: p.1 < p.2:=(hB p (Finset.mem_filter.mp hp).1).2.1
    obtain ⟨hSize,hTail⟩:=superlinear_tail_bound hP hpS
    have hζξ:ζ ≤ ξ/4:=min_le_right _ _
    have hSlo:k-ξ ≤ s-eps:=by unfold s eps;linarith only [hζξ,hξ]
    refine ⟨(mul_le_mul_of_nonneg_right hSlo (sub_nonneg.mpr hP.le)).trans hSize,?_⟩
    intro x hx
    have H:=hTail x hx
    have H1:s*(p.2-x) ≤ k*(p.2-x):=mul_le_mul_of_nonneg_right hs.le (sub_nonneg.mpr hx.2)
    have H2:2*eps*(p.2-p.1) ≤ ξ*(p.2-p.1):=mul_le_mul_of_nonneg_right (by unfold eps;linarith only [hζξ,hξ]) (sub_nonneg.mpr hP.le)
    linarith only [H,H1,H2]
  · intro p hp
    have hpL:= (Finset.mem_sdiff.mp hp).1
    have hNot:¬branchAlmostSuperlinear f s eps p.1 p.2:=fun H=>(Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpL,H⟩)
    have hLin:=(hAlt p hpL).resolve_right hNot
    have hζξ:ζ ≤ ξ/4:=min_le_right _ _
    refine ⟨by unfold s eps at hLin;linarith only [hLin.1,hζξ,hξ],?_⟩
    intro x hx
    have H:=hLin.2 x hx
    exact H.trans (mul_le_mul_of_nonneg_right (by unfold eps;linarith only [hζξ,hξ]) (sub_nonneg.mpr (hB p hpL).2.1.le))

end
end R339.CSWZ
