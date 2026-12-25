import R411.ChanCutParameters
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

/-- A sample of affordable arrangement complexity such that every simplex
not crossed by sampled hyperplanes has controlled true weight. The
boundary cost is separated from the local interior-vertex cost. -/
theorem chanLocalWeightedNet {d b m k:ℕ} {H:Type} [Fintype H] [Nonempty H]
    (hd:2  ≤  d) (hb:0 < b) (hm:d  ≤  m)
    (hGrowth:∀ N  ≤  b,8*chanPatternCap (d+1) k N  ≤  2^m)
    (K:ℝ) (hK:0 < K) (hKb:K  ≤  (b:ℝ)/4)
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w:H→ℝ) (hw:∀ h,0 < w h) :
    ∃ (N:ℕ) (x:Fin N→H),
      K*(chanSampleVertexWeight a c C x+((N:ℝ)+1)^(d-1)) ≤ (b:ℝ)/4 ∧
      ∀ z:Fin k→DVec (d+1),
        (∀ i,x i∉chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z) →
        (∑ h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z,w h) ≤ 
        16*(m:ℝ)*(chanVertexCoeff d b K*(chanVertexWeight a c C w)^((d:ℝ)⁻¹)+
          chanBoundaryCoeff d b K*(∑ h,w h)) := by
  classical
  let W:=∑ h,w h
  let X:=chanVertexWeight a c C w
  let V:=chanVertexCoeff d b K*X^((d:ℝ)⁻¹)+chanBoundaryCoeff d b K*W
  have hW:0 < W := Finset.sum_pos (fun h _=>hw h) Finset.univ_nonempty
  have hX:0 ≤ X := chanVertexWeight_nonneg a c C w (fun h=>(hw h).le)
  obtain ⟨N,hN,hAffordable,hInv⟩:=chanSampleCutCost_choose hd hb hK hW hX hKb
  have hm0:0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hV:0 ≤ V := (by positivity : 0 ≤ W/((N:ℝ)+1)).trans hInv
  by_cases hNm:m  ≤  N
  · have hN0:0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    let r:ℝ:=(N:ℝ)/(4*(m:ℝ))
    have hr:0 < r:=by dsimp[r];positivity
    have hrN:4*r ≤ N := by
      dsimp[r]
      rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < (4:ℝ)*(m:ℝ))]
      have hm1:1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith only [mul_le_mul_of_nonneg_left hm1 hN0.le]
    have hrm:(m:ℝ) ≤ (N:ℝ)/(4*r) := by
      rw [le_div_iff₀ (by positivity : 0 < 4*r)]
      dsimp[r]
      have hE : 4*((N:ℝ)/(4*(m:ℝ))) = (N:ℝ)/(m:ℝ) := by field_simp <;> ring
      rw [hE,mul_comm,div_mul_cancel₀ _ hm0.ne']
    obtain ⟨x,hNet,hVertex⟩:=chanWeighted_net_vertex (k:=k) a c C w hw r hr
      (hm.trans hNm) hrN hrm hNm (hGrowth _ hN)
    refine ⟨N,x,?_,?_⟩
    · refine (mul_le_mul_of_nonneg_left (add_le_add_right hVertex _) hK.le).trans ?_
      exact hAffordable
    · intro z hz
      have hMass : (∑ h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z,w h)<2*W/r := by
        apply lt_of_not_ge
        intro h
        obtain ⟨i,hi⟩:=hNet z h
        exact hz i hi
      refine hMass.le.trans ?_
      have hU : (N:ℝ)+1 ≤ 2*N := by
        have HH:1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
        linarith
      have H : W/(N:ℝ) ≤ 2*(W/((N:ℝ)+1)) := by
        rw [←mul_div_assoc,div_le_div_iff₀ hN0 (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left hU hW.le]
      have hrEq:2*W/r=8*(m:ℝ)*(W/(N:ℝ)) := by
        dsimp[r]
        field_simp
        ring
      rw [hrEq]
      exact (mul_le_mul_of_nonneg_left (H.trans (mul_le_mul_of_nonneg_left hInv (by norm_num))) (by positivity)).trans_eq (by ring)
  · refine ⟨0,Fin.elim0,?_,?_⟩
    · have H : chanSampleVertexWeight a c C (Fin.elim0 : Fin 0→H)=0 := by
        unfold chanSampleVertexWeight
        have hEmpty:IsEmpty (Fin d ↪ Fin 0) := by
          constructor;intro e;exact Fin.elim0 (e ⟨0,by omega⟩)
        letI := hEmpty
        simp
      simpa [H] using hKb
    · intro z hz
      have H : (∑ h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z,w h) ≤ W :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun h _ _=>(hw h).le)
      refine H.trans ?_
      have hM:((N:ℝ)+1) ≤ m := by exact_mod_cast (show N+1 ≤ m by omega)
      have hW' : W ≤ (m:ℝ)*(W/((N:ℝ)+1)) := by
        rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_right hM hW.le]
      exact (hW'.trans (mul_le_mul_of_nonneg_left hInv hm0.le)).trans (by nlinarith [mul_nonneg hm0.le hV])

end
end R411
