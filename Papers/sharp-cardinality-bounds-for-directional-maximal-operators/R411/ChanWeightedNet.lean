import R411.ChanWeightedSample
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

lemma chanWeightCopies_exists {H:Type} [Fintype H] [Nonempty H] (w:H→ℝ) (hw:∀ h,0 < w h) :
    ∃ (T:ℝ) (m:H→ℕ),0 < T ∧ (∀ h,T*w h ≤ m h) ∧ (∀ h,(m h:ℝ)≤2*T*w h) ∧ (∀ h,0 < m h) := by
  obtain ⟨h,hh,hmin⟩ := (Finset.univ : Finset H).exists_min_image w Finset.univ_nonempty
  let T:ℝ := (w h)⁻¹
  let m (g:H) := ⌈T*w g⌉₊
  have hT:0 < T:=inv_pos.mpr (hw h)
  have hT1 (g:H):1 ≤ T*w g := by
    dsimp [T]
    rw [←div_eq_inv_mul,le_div_iff₀ (hw h),one_mul]
    exact hmin g (Finset.mem_univ g)
  refine ⟨T,m,hT,fun g=>Nat.le_ceil _,?_,?_⟩
  · intro g
    have H := Nat.ceil_lt_add_one (mul_nonneg hT.le (hw g).le)
    dsimp [m]
    linarith [hT1 g]
  · intro g
    have H : 0 < (m g:ℝ) := (zero_lt_one.trans_le (hT1 g)).trans_le (Nat.le_ceil _)
    exact_mod_cast H

theorem chanWeighted_net_vertex {d k N m:ℕ} {H:Type} [Fintype H] [Nonempty H]
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w:H→ℝ) (hw:∀ h,0 < w h)
    (r:ℝ) (hr:0 < r) (hdN:d≤N) (hN:4*r≤N) (hm:(m:ℝ)≤(N:ℝ)/(4*r)) (hmN:m≤N)
    (hGrowth:8*chanPatternCap (d+1) k N≤2^m) :
    ∃ x:Fin N→H,
      (∀ z:Fin k→DVec (d+1), 2*(∑ h,w h)/r ≤
          ∑ h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z,w h →
        ∃ i,x i∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z)
      ∧ chanSampleVertexWeight a c C x ≤
         2*(2*(N:ℝ)/(∑ h,w h))^d*chanVertexWeight a c C w := by
  classical
  obtain ⟨T,kcopy,hT,hlo,hhi,hpos⟩:=chanWeightCopies_exists w hw
  let K:=Σ h:H,Fin (kcopy h)
  letI : Nonempty K := ⟨⟨Classical.choice (inferInstance : Nonempty H),
      ⟨0,hpos _⟩⟩⟩
  let a' : K→DVec d:=a ∘ Sigma.fst
  let c' : K→ℝ:=c ∘ Sigma.fst
  let W:=∑ h,w h
  let M:ℝ:=Fintype.card K
  have hW:0 < W := Finset.sum_pos (fun h _=>hw h) Finset.univ_nonempty
  have hM:0 < M := by dsimp[M];positivity
  have hcard:M=∑ h,(kcopy h:ℝ) := by
    dsimp[M,K]
    rw [Fintype.card_sigma,Nat.cast_sum]
    simp
  have hML:T*W≤M := by
    rw [hcard,Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _=>hlo h)
  have hMH:M≤2*T*W := by
    rw [hcard,Finset.mul_sum]
    exact Finset.sum_le_sum (fun h _=>hhi h)
  obtain ⟨y,hy,hyV⟩:=chanUniform_net_vertex (k:=k) a' c' C r hr hdN hN hm hmN hGrowth
  let x:Fin N→H:=Sigma.fst ∘ y
  refine ⟨x,?_,?_⟩
  · intro z hz
    let af (h:H):=actualChartFrequency (c h) (a h)
    have hC : ((chanSimplexSignCross (fun g:K=>actualChartFrequency (c' g) (a' g)) z).card:ℝ) =
        ∑ h∈chanSimplexSignCross af z,(kcopy h:ℝ) := by
      change ((chanSimplexSignCross (af ∘ (Sigma.fst : K→H)) z).card:ℝ)=_
      rw [chanCopy_crossCount,Nat.cast_sum]
    have hMass : T*(2*W/r) ≤ ∑ h∈chanSimplexSignCross af z,(kcopy h:ℝ) := by
      refine (mul_le_mul_of_nonneg_left hz hT.le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun h _=>hlo h)
    have hHeavy:M/r≤((chanSimplexSignCross (fun g:K=>actualChartFrequency (c' g) (a' g)) z).card:ℝ) := by
      rw [hC]
      exact (div_le_div_of_nonneg_right hMH hr.le).trans ((show 2*T*W/r=T*(2*W/r) by ring).le.trans hMass)
    obtain ⟨i,hi⟩ := hy z hHeavy
    exact ⟨i,by simpa [x,a',c',chanSimplexSignCross] using hi⟩
  · have hSample : chanSampleVertexWeight a' c' C y=chanSampleVertexWeight a c C x := by rfl
    rw [hSample] at hyV
    have hVcopy : chanVertexWeight a' c' C (fun _=>1) =
        chanVertexWeight a c C (fun h=>(kcopy h:ℝ)) := by exact chanVertexWeight_copies a c C kcopy
    rw [hVcopy] at hyV
    have hV : chanVertexWeight a c C (fun h=>(kcopy h:ℝ)) ≤
        (2*T)^d*chanVertexWeight a c C w := by
      refine (chanVertexWeight_mono a c C _ (fun h=>2*T*w h) (fun _=>by positivity) hhi).trans_eq ?_
      exact chanVertexWeight_scale a c C w (2*T)
    let V:=chanVertexWeight a c C w
    have hV0:0≤V := chanVertexWeight_nonneg a c C w (fun h=>(hw h).le)
    refine hyV.trans ?_
    change 2*((N:ℝ)/M)^d*chanVertexWeight a c C (fun h=>kcopy h)≤2*(2*(N:ℝ)/W)^d*V
    calc
      _≤2*((N:ℝ)/M)^d*((2*T)^d*V) := mul_le_mul_of_nonneg_left hV (by positivity)
      _=2*((N:ℝ)/M*(2*T))^d*V := by rw [mul_pow];ring
      _≤_ := by
        apply mul_le_mul_of_nonneg_right _ hV0
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply pow_le_pow_left₀ (by positivity)
        rw [div_mul_eq_mul_div,div_le_div_iff₀ hM hW]
        nlinarith [mul_le_mul_of_nonneg_left hML (show 0≤(2:ℝ)*N by positivity)]

end
end R411
