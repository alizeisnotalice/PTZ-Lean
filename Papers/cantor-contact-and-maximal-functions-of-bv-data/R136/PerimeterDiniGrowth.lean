import R136.PerimeterIsoperimetric
import Mathlib.Analysis.Calculus.Deriv.Slope
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma bvSobolevExponent_inv {d:ℕ} (hd:2≤d):
    1/bvSobolevExponent d=((d:ℝ)-1)/d:=by
  rw [bvSobolevExponent_eq hd]
  have hd1: (1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
  have hd0: (d:ℝ)≠0:=by linarith
  have hd2: (d:ℝ)-1≠0:=by linarith
  field_simp [hd0,hd2]

/-- Dini-barrier integration: a positive continuous volume function with
right short-increment lower growth m^{(d-1)/d} ≤ C Δm/h grows at least
like the dth power of radius. The proof uses polynomial barriers and
the ordinary differentiability of that barrier, avoiding an assumed
absolute-continuity fundamental theorem. -/
theorem perimeter_dini_barrier {d:ℕ} (hd:2≤d) {C:ℝ} (hC:0<C)
    (m:ℝ→ℝ) {a b:ℝ} (hab:a≤b)
    (hm:ContinuousOn m (Icc a b)) (hP:∀ t∈Icc a b,0 < m t)
    (hGrow:∀ t∈Ico a b,∃ ε:ℝ,0<ε ∧ ∀ h : ℝ, 0 < h → h < ε →
      (m t)^(((d:ℝ)-1)/d)≤C*(m (t+h)-m t)/h):
    ((b-a)/(2*(d:ℝ)*C))^d ≤ m b:=by
  classical
  let K:ℝ:=2*(d:ℝ)*C
  have hK:0<K:=mul_pos (mul_pos (by norm_num) (by exact_mod_cast (show 0<d by omega))) hC
  let P:=fun t:ℝ=>((t-a)/K)^d
  have hPC:Continuous P:=by unfold P;fun_prop
  let S:=Icc a b∩{t|P t ≤ m t}
  have hS:IsClosed S:=isClosed_Icc.isClosed_le hPC.continuousOn hm
  have hSc:IsCompact S:=isCompact_Icc.of_isClosed_subset hS inter_subset_left
  have hA:a∈S:=by
    refine ⟨⟨le_rfl,hab⟩,?_⟩
    change ((a-a)/K)^d≤ m a
    rw [_root_.sub_self,zero_div,zero_pow (show d≠0 by omega)]
    exact (hP a ⟨le_rfl,hab⟩).le
  obtain ⟨t,ht,hGreat⟩:=hSc.exists_isGreatest ⟨a,hA⟩
  have htB:t≤b:=ht.1.2
  suffices t=b by subst t;exact ht.2
  by_contra htne
  have htb:t<b:=lt_of_le_of_ne htB htne
  have htA:a≤t:=ht.1.1
  have hCont:ContinuousWithinAt (fun s=>m s-P s) (Icc a b) t:=
    (hm t ht.1).sub hPC.continuousAt.continuousWithinAt
  by_cases hStrict:P t < m t
  · have hNear:=hCont.tendsto.eventually (Ioi_mem_nhds (sub_pos.mpr hStrict))
    rw [eventually_nhdsWithin_iff] at hNear
    obtain ⟨ε,hε,hE⟩:=Metric.mem_nhds_iff.mp hNear
    let s:=t+min ε (b-t)/2
    have hs:t<s:=lt_add_of_pos_right _ (div_pos (lt_min hε (sub_pos.mpr htb)) (by norm_num))
    have hsB:s≤b:=by unfold s;linarith [min_le_right ε (b-t)]
    have hsA:a≤s:=htA.trans hs.le
    have hN:s∈ball t ε:=by
      rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.le)]
      unfold s
      linarith [min_le_left ε (b-t)]
    have hS':s∈S:=⟨⟨hsA,hsB⟩,(sub_nonneg.mp (hE hN ⟨hsA,hsB⟩).le)⟩
    exact hs.not_le (hGreat hS')
  · have hEq:P t=m t:=le_antisymm ht.2 (le_of_not_gt hStrict)
    have hta:a<t:=by
      by_contra! hnon
      have he:t=a:=le_antisymm hnon htA
      rw [he] at hEq
      change ((a-a)/K)^d=m a at hEq
      rw [_root_.sub_self,zero_div,zero_pow (show d≠0 by omega)] at hEq
      exact (hP a ⟨le_rfl,hab⟩).ne' hEq.symm
    let F:ℝ:=((t-a)/K)^(d-1)
    have hF:0<F:=pow_pos (div_pos (sub_pos.mpr hta) hK) _
    have hq:((m t)^(((d:ℝ)-1)/d))=F:=by
      rw [←hEq]
      change (((t-a)/K)^d)^(((d:ℝ)-1)/d)=((t-a)/K)^(d-1)
      rw [←Real.rpow_natCast_mul (div_nonneg (sub_nonneg.mpr htA) hK.le)]
      have hd0:(d:ℝ)≠0:=by positivity
      rw [show (d:ℝ)*(((d:ℝ)-1)/d)=((d:ℝ)-1) by field_simp [hd0],
        show (d:ℝ)-1=((d-1:ℕ):ℝ) by rw [Nat.cast_sub (show 1≤d by omega)];norm_num,Real.rpow_natCast]
    have hDer:HasDerivAt P (F/(2*C)) t:=by
      have H:=((hasDerivAt_id t).sub_const a |>.div_const K).pow d
      convert H using 1
      unfold F K
      simp only [id_eq]
      field_simp [(show (d:ℝ)≠0 by positivity),hC.ne']
      ring
    have hDT:=hDer.tendsto_slope_zero_right
    have hL:F/(2*C)<F/C:=by
      have hF':0<F/C:=div_pos hF hC
      rw [show F/(2*C)=F/C/2 by ring]
      linarith
    obtain ⟨δ,hδ,hSlope⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp (hDT.eventually (Iio_mem_nhds hL))
    obtain ⟨ε,hε,hG⟩:=hGrow t ⟨htA,htb⟩
    let h:=min δ (min ε (b-t))/2
    have hpos:0<h:=by unfold h;exact div_pos (lt_min hδ (lt_min hε (sub_pos.mpr htb))) (by norm_num)
    have hdlt:h<δ:=by unfold h;linarith [min_le_left δ (min ε (b-t)),show 0<δ from hδ]
    have helt:h<ε:=by unfold h;linarith [min_le_right δ (min ε (b-t)),min_le_left ε (b-t)]
    have hbnd:t+h≤b:=by unfold h;linarith [min_le_right δ (min ε (b-t)),min_le_right ε (b-t)]
    have hG':=hG h hpos helt
    rw [hq] at hG'
    have hP':(P (t+h)-P t)/h<F/C:=by
      have H:=hSlope ⟨hpos,hdlt⟩
      change h⁻¹ • (P (t+h)-P t)<F/C at H
      simpa only [smul_eq_mul,←div_eq_mul_inv,mul_comm] using H
    have hP'':P (t+h)-P t<F/C*h:=(div_lt_iff₀ hpos).mp hP'
    have hG'':F*h≤C*(m (t+h)-m t):=(le_div_iff₀ hpos).mp hG'
    have hG''':F/C*h ≤ m (t+h)-m t:=by
      rw [div_mul_eq_mul_div,div_le_iff₀ hC]
      nlinarith
    have hs:t+h∈S:=⟨⟨htA.trans (le_add_of_nonneg_right hpos.le),hbnd⟩,by change P (t+h) ≤ m (t+h);linarith⟩
    exact (lt_add_of_pos_right t hpos).not_le (hGreat hs)

end
end R136
