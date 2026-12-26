import R339.CSWZBranchReflection
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

lemma branchReflect_width (n:ℝ)(p:ℝ×ℝ):
    (branchReflectCell n p).2-(branchReflectCell n p).1=p.2-p.1:=by
  unfold branchReflectCell;ring

lemma branchReflect_sum_width (n:ℝ)(L:Finset (ℝ×ℝ)):
    (∑p∈L.image (branchReflectCell n),(p.2-p.1))=∑p∈L,(p.2-p.1):=by
  rw [Finset.sum_image (g:=branchReflectCell n) (fun p _ q _ h=> (branchReflectCell_involutive n).injective h)]
  simp only [branchReflect_width]

lemma branchReflect_integer_bounds (n:ℕ){p:ℝ×ℝ}
    (h:∃a b:ℕ,a < b∧ b≤n∧p=((a:ℝ),(b:ℝ))):
    ∃a b:ℕ,a < b∧b≤n∧branchReflectCell (n:ℝ) p=((a:ℝ),(b:ℝ)):=by
  obtain ⟨a,b,hab,hbn,rfl⟩:=h
  refine ⟨n-b,n-a,by omega,Nat.sub_le _ _,?_⟩
  unfold branchReflectCell
  rw [Nat.cast_sub hbn,Nat.cast_sub (hab.le.trans hbn)]

/-- Sparse-size branching decomposition for actual monotone Lipschitz
functions with a near critical global terminal bound. Reflection is
performed before the integer decomposition, then undone exactly.
The designated superlinear-after-reflection intervals have original
chord slope at least k, but their total length is no more than t/k
times the full depth. Other intervals have nearly linear profile
and slope at most k+ξ. -/
theorem actual_sparse_branch_decomposition (D:ℝ≥0){k t ξ:ℝ}
    (ht:0 < t)(htk:t < k)(hkD:k < (D:ℝ))(hξ:0 < ξ):
    ∃e0 τ:ℝ,0 < e0∧0 < τ∧∃J:ℕ,∀n≥J,0 < n∧
      ∀f:ℝ→ℝ,Monotone f→LipschitzWith D f→f 0=0→
        (∀x∈Icc (0:ℝ) (n:ℝ),f n-f x ≤ k*((n:ℝ)-x)+e0*(n:ℝ))→
        f n ≤ t*(n:ℝ)→
        ∃L S:Finset (ℝ×ℝ),S⊆L∧
          (∀p∈L,∃a b:ℕ,a < b∧b ≤ n∧p=((a:ℝ),(b:ℝ)))∧
          (L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
          (∀p∈L,τ*(n:ℝ) ≤ p.2-p.1)∧
          (1-ξ)*(n:ℝ) ≤ (∑p∈L,(p.2-p.1))∧
          (∑p∈S,(p.2-p.1)) ≤ (t/k)*(n:ℝ)∧
          (∀p∈S,k ≤ branchSlope f p.1 p.2∧∀x∈Icc p.1 p.2,
            f p.2-f x ≤ k*(p.2-x)+ξ*(p.2-p.1))∧
          (∀p∈L\S,0 ≤ branchSlope f p.1 p.2∧branchSlope f p.1 p.2 ≤ k+ξ∧
            ∀x∈Icc p.1 p.2,|f x-f p.1-branchSlope f p.1 p.2*(x-p.1)| ≤ ξ*(p.2-p.1)):=by
  have hk:0 < k:=ht.trans htk
  let ζ:=min (((D:ℝ)-k)/4) (ξ/4)
  have hζ:0 < ζ:=lt_min (by linarith) (by positivity)
  have hζξ:ζ≤ξ/4:=min_le_right _ _
  let s:=(D:ℝ)-k-ζ
  let eps:=ζ/4
  let e0:=ζ*ξ/4
  let ω:=ξ/12
  have hs:s < (D:ℝ)-k:=by unfold s;linarith only [hζ]
  have he:0 < eps:=by unfold eps;positivity
  have he0:0 < e0:=by unfold e0;positivity
  have hω:0 < ω:=by unfold ω;positivity
  have hMiss:e0/((D:ℝ)-k-s)+3*ω ≤ ξ:=by
    rw [show (D:ℝ)-k-s=ζ by unfold s;ring]
    have H:e0/ζ=ξ/4:=by unfold e0;field_simp [hζ.ne'];ring
    unfold ω
    linarith only [H,hξ]
  obtain ⟨τ,hτ,J,hDec⟩:=actual_branch_decomposition_integer D hs he hω (e0:=e0)
  refine ⟨e0,τ,he0,hτ,J,?_⟩
  intro n hn
  obtain ⟨hn0,hDecN⟩:=hDec n hn
  refine ⟨hn0,?_⟩
  intro f hm hf hf0 hfTail hfN
  let g:=branchReflect (D:ℝ) (n:ℝ) f
  obtain ⟨hgM,hg,hg0⟩:=branchReflect_actual hf hm (n:ℝ)
  obtain ⟨L0,hRep0,hDisj0,hW0,hAlt0,hLen0⟩:=hDecN g hg hg0 (branchReflect_lower hfTail)
  let S0:=L0.filter fun p=>branchAlmostSuperlinear g s eps p.1 p.2
  let L:=L0.image (branchReflectCell (n:ℝ))
  let S:=S0.image (branchReflectCell (n:ℝ))
  have hS:S⊆L:=Finset.image_subset_image (Finset.filter_subset _ _)
  have hRep:∀p∈L,∃a b:ℕ,a < b∧b≤n∧p=((a:ℝ),(b:ℝ)):=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact branchReflect_integer_bounds n (hRep0 q hq)
  have hB:∀p∈L,0 ≤ p.1∧p.1<p.2∧p.2≤(n:ℝ):=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep p hp
    exact ⟨by positivity,by change (a:ℝ)<(b:ℝ);exact_mod_cast hab,by change (b:ℝ)≤(n:ℝ);exact_mod_cast hb⟩
  have hB0:∀p∈L0,p.1<p.2:=by
    intro p hp
    obtain ⟨a,b,hab,hb,rfl⟩:=hRep0 p hp
    change (a:ℝ)<(b:ℝ);exact_mod_cast hab
  have hDisj:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=branchReflect_pairwise n L0 hDisj0
  have hW:∀p∈L,τ*(n:ℝ) ≤ p.2-p.1:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    rw [branchReflect_width]
    exact hW0 q hq
  have hLen:(1-ξ)*(n:ℝ) ≤ ∑p∈L,(p.2-p.1):=by
    unfold L
    rw [branchReflect_sum_width]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hMiss]) (Nat.cast_nonneg n)).trans hLen0
  have hLarge:∀p∈S,k ≤ branchSlope f p.1 p.2∧∀x∈Icc p.1 p.2,
      f p.2-f x ≤ k*(p.2-x)+ξ*(p.2-p.1):=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hqL,hqS⟩:=Finset.mem_filter.mp hq
    have hQ:branchAlmostSuperlinear (branchReflect (D:ℝ) (n:ℝ) f) ((D:ℝ)-(k+ζ)) eps q.1 q.2:=by
      rw [show (D:ℝ)-(k+ζ)=s by unfold s;ring]
      exact hqS
    obtain ⟨hSl,hTa⟩:=branchReflect_superlinear_tail (hB0 q hqL) hQ
    change k ≤ branchSlope f ((n:ℝ)-q.2) ((n:ℝ)-q.1)∧∀x∈Icc ((n:ℝ)-q.2) ((n:ℝ)-q.1),
      f ((n:ℝ)-q.1)-f x ≤ k*((n:ℝ)-q.1-x)+ξ*((n:ℝ)-q.1-((n:ℝ)-q.2))
    refine ⟨by have H:=(abs_le.mp hSl).1;unfold eps at H;linarith only [H,hζ],?_⟩
    intro x hx
    have H:=hTa x hx
    have H1:((n:ℝ)-q.1-x) ≤ q.2-q.1:=by linarith only [hx.1]
    have H2:ζ*((n:ℝ)-q.1-x) ≤ ζ*(q.2-q.1):=mul_le_mul_of_nonneg_left H1 hζ.le
    have H3:(ζ+eps)*(q.2-q.1) ≤ ξ*(q.2-q.1):=
      mul_le_mul_of_nonneg_right (by unfold eps;linarith only [hζξ,hξ]) (sub_nonneg.mpr (hB0 q hqL).le)
    nlinarith only [H,H2,H3]
  refine ⟨L,S,hS,hRep,hDisj,hW,hLen,
    sparse_branch_large_slope_length hf.continuous hm (Nat.cast_nonneg n) hk hf0 hfN L S hS hB hDisj (fun p hp=>(hLarge p hp).1), hLarge,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (Finset.mem_sdiff.mp hp).1
  have hqN:¬branchAlmostSuperlinear g s eps q.1 q.2:=fun H=>(Finset.mem_sdiff.mp hp).2 (Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,H⟩,rfl⟩)
  have hqLin:branchAlmostLinear (branchReflect (D:ℝ) (n:ℝ) f) s eps q.1 q.2:=(hAlt0 q hq).resolve_right hqN
  obtain ⟨hSlope,hLin⟩:=branchReflect_linear_tail (hB0 q hq) hqLin
  change 0 ≤ branchSlope f ((n:ℝ)-q.2) ((n:ℝ)-q.1)∧branchSlope f ((n:ℝ)-q.2) ((n:ℝ)-q.1)≤k+ξ∧_
  refine ⟨?_,by unfold s eps at hSlope;linarith only [hSlope,hζξ,hξ],?_⟩
  · unfold branchSlope
    exact div_nonneg (sub_nonneg.mpr (hm (by linarith only [hB0 q hq]))) (by linarith only [hB0 q hq])
  · intro x hx
    change x∈Icc ((n:ℝ)-q.2) ((n:ℝ)-q.1) at hx
    have H:=hLin x hx
    rw [branchReflect_width]
    exact H.trans (mul_le_mul_of_nonneg_right (by unfold eps;linarith only [hζξ,hξ]) (sub_nonneg.mpr (hB0 q hq).le))

end
end R339.CSWZ
