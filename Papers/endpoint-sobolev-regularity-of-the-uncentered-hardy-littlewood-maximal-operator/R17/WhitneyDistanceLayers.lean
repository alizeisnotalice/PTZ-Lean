import R17.CubeCompactCover
import R17.TailAnnuliGeometry
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}[Nonempty (Fin d)]

def whitneyRadius (R:ℝ)(m:ℕ):ℝ:=R/(2:ℝ)^m
def whitneyLayer (O K:Set (X d))(R:ℝ)(m:ℕ):Set (X d):=
  K∩{x|whitneyRadius R m/2≤ infDist x Oᶜ ∧ infDist x Oᶜ ≤ whitneyRadius R m}
def whitneyOuterLayer (O:Set (X d))(c:X d)(R:ℝ)(m:ℕ):Set (X d):=
  openCube c (3*R)∩{x|whitneyRadius R m/4< infDist x Oᶜ∧infDist x Oᶜ < 2*whitneyRadius R m}

lemma whitneyRadius_pos {R:ℝ}(hR:0<R)(m:ℕ):0<whitneyRadius R m:=by unfold whitneyRadius;positivity
lemma whitneyRadius_le {R:ℝ}(hR:0<R)(m:ℕ):whitneyRadius R m≤R:=by
  unfold whitneyRadius
  exact (div_le_iff₀ (by positivity : 0<(2:ℝ)^m)).mpr
    (le_mul_of_one_le_right hR.le (one_le_pow₀ (by norm_num:1≤(2:ℝ))))
lemma whitneyRadius_half (R:ℝ)(m:ℕ):whitneyRadius R (m+1)=whitneyRadius R m/2:=by
  unfold whitneyRadius
  rw [pow_succ,div_mul_eq_div_div]

lemma whitneyLayer_compact {O K:Set (X d)}(hK:IsCompact K)(R:ℝ)(m:ℕ):IsCompact (whitneyLayer O K R m):=
  hK.inter_right ((isClosed_le continuous_const (continuous_infDist_pt _)).inter (isClosed_le (continuous_infDist_pt _) continuous_const))
lemma whitneyOuterLayer_open (O:Set (X d))(c:X d)(R:ℝ)(m:ℕ):IsOpen (whitneyOuterLayer O c R m):=
  (openCube_isOpen c (3*R)).inter
    ((isOpen_lt continuous_const (continuous_infDist_pt _)).inter (isOpen_lt (continuous_infDist_pt _) continuous_const))

/-- Closed distance layers cover every point of the open set with
positive distance to its complement and distance at most R. -/
lemma whitneyLayer_covers (O K:Set (X d)){R:ℝ}(hR:0<R):
    K∩{x|0< infDist x Oᶜ∧infDist x Oᶜ ≤ R}⊆⋃m:ℕ,whitneyLayer O K R m:=by
  intro x hx
  let D:=infDist x Oᶜ
  have hDp:0<D:=hx.2.1
  have hDR:D≤R:=hx.2.2
  have hT:Tendsto (whitneyRadius R) atTop (𝓝 0):=by
    unfold whitneyRadius
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ)))).const_mul R
  have hEx:∃m:ℕ,whitneyRadius R m<D:=(hT.eventually (Iio_mem_nhds hDp)).exists
  let k:=Nat.find hEx
  have hk:whitneyRadius R k<D:=Nat.find_spec hEx
  have hkpos:0<k:=by
    by_contra hn
    have hz:k=0:=by omega
    rw [hz,whitneyRadius,pow_zero,div_one] at hk
    linarith
  let m:=k-1
  have hm:m<k:=by unfold m;omega
  have H:D≤whitneyRadius R m:=le_of_not_gt (Nat.find_min hEx hm)
  have he:whitneyRadius R k=whitneyRadius R m/2:=by
    rw [show k=m+1 by unfold m;omega,whitneyRadius_half]
  exact mem_iUnion.mpr ⟨m,hx.1,(he ▸ hk.le),H⟩

/-- Genuine buffer geometry: triples of mesh cubes meeting a distance
layer remain well inside O and the original triple cube. -/
lemma whitney_layer_buffer (O:Set (X d))(c:X d){R:ℝ}(hR:0<R)(m:ℕ):
    cthickening (whitneyRadius R m/8) (whitneyLayer O (closedCube c R) R m)⊆whitneyOuterLayer O c R m:=by
  let s:=whitneyRadius R m
  have hs:0<s:=whitneyRadius_pos hR m
  have hsR:s≤R:=whitneyRadius_le hR m
  intro x hx
  have hNear:x∈thickening (s/4) (whitneyLayer O (closedCube c R) R m):=
    cthickening_subset_thickening' (by positivity:0<s/4) (by linarith:s/8<s/4) _ hx
  obtain ⟨y,hy,hd⟩:=mem_thickening_iff.mp hNear
  have h1:=infDist_le_infDist_add_dist (x:=x) (y:=y) (s:=Oᶜ)
  have h2:=infDist_le_infDist_add_dist (x:=y) (y:=x) (s:=Oᶜ)
  rw [dist_comm y x] at h2
  have hd1:s/2≤ infDist y Oᶜ:=hy.2.1
  have hd2:infDist y Oᶜ ≤ s:=hy.2.2
  change x∈openCube c (3*R) ∧ s/4< infDist x Oᶜ∧infDist x Oᶜ < 2*s
  refine ⟨?_,by linarith,by linarith⟩
  intro i
  have hd':‖x-y‖<s/4:=by simpa only [dist_eq_norm] using hd
  have hn:|x i-y i|≤‖x-y‖:=by simpa only [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) i
  have H:=abs_add_le (x i-y i) (y i-c i)
  rw [show x i-y i+(y i-c i)=x i-c i by ring] at H
  linarith [hy.1 i]

lemma whitney_outer_subset (O:Set (X d))(c:X d){R:ℝ}(hR:0<R)(m:ℕ):
    whitneyOuterLayer O c R m⊆O∩openCube c (3*R):=by
  intro x hx
  refine ⟨?_,hx.1⟩
  by_contra hn
  have he:infDist x Oᶜ=0:=infDist_zero_of_mem hn
  have H:0<whitneyRadius R m/4:=by have:=whitneyRadius_pos hR m;positivity
  linarith [hx.2.1]

lemma whitney_overlap_order {O:Set (X d)}{c:X d}{R:ℝ}(hR:0<R){m n:ℕ}{x:X d}
    (hm:x∈whitneyOuterLayer O c R m)(hn:x∈whitneyOuterLayer O c R n):n < m+3:=by
  by_contra h
  push_neg at h
  have H:whitneyRadius R n≤whitneyRadius R (m+3):=by
    unfold whitneyRadius
    exact div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) h)
  have he:whitneyRadius R (m+3)=whitneyRadius R m/8:=by
    unfold whitneyRadius
    rw [pow_add,div_mul_eq_div_div]
    norm_num
  rw [he] at H
  linarith [hm.2.1,hn.2.2]

/-- At each point at most three outer distance layers can overlap.
All the enlarged layers lie in the open exceptional set intersected
with the original triple cube. -/
theorem whitney_outer_measure_sum (μ:Measure (X d))(O:Set (X d))(c:X d){R:ℝ}(hR:0<R)(hO:IsOpen O):
    ∑'m:ℕ,μ (whitneyOuterLayer O c R m)≤(3:ℝ≥0∞)*μ (O∩openCube c (3*R)):=by
  let f:=fun m:ℕ=>(whitneyOuterLayer O c R m).indicator (fun _=>(1:ℝ≥0∞))
  have hM(m:ℕ):Measurable (f m):=measurable_const.indicator (whitneyOuterLayer_open O c R m).measurableSet
  have he(m:ℕ):μ (whitneyOuterLayer O c R m)=∫⁻x,f m x ∂μ:=by
    unfold f
    rw [lintegral_indicator (whitneyOuterLayer_open _ _ _ _).measurableSet,setLIntegral_const,one_mul]
  simp_rw [he]
  rw [←lintegral_tsum (fun m=>(hM m).aemeasurable)]
  let O':=O∩openCube c (3*R)
  have hO':MeasurableSet O':=hO.measurableSet.inter (openCube_measurable _ _)
  calc
    _≤∫⁻ x,O'.indicator (fun _=>(3:ℝ≥0∞)) x ∂μ:=by
      apply lintegral_mono
      intro x
      change (∑'m:ℕ,f m x)≤_
      by_cases hE:∃m:ℕ,x∈whitneyOuterLayer O c R m
      · let m:=Nat.find hE
        have hm:=Nat.find_spec hE
        have hxO:x∈O':=whitney_outer_subset O c hR m hm
        rw [indicator_of_mem hxO]
        have hS:∀n:ℕ,n∉Finset.Ico m (m+3)→f n x=0:=by
          intro n hn
          apply indicator_of_notMem
          intro h
          apply hn
          apply Finset.mem_Ico.mpr
          exact ⟨Nat.find_min' hE h,whitney_overlap_order hR hm h⟩
        rw [tsum_eq_sum hS]
        have H:(∑n∈Finset.Ico m (m+3),f n x)≤∑n∈Finset.Ico m (m+3),(1:ℝ≥0∞):=by
          apply Finset.sum_le_sum
          intro n hn
          unfold f
          by_cases h:x∈whitneyOuterLayer O c R n <;>simp [h]
        exact H.trans_eq (by simp)
      · have H:∀m:ℕ,f m x=0:=fun m=>indicator_of_notMem (fun h=>hE ⟨m,h⟩) _
        simp [H]
    _=_:=by rw [lintegral_indicator hO',setLIntegral_const]

end
end R17
