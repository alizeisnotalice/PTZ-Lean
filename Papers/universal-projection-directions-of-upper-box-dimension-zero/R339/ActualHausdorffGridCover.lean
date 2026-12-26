import R339.ActualSelectedGeometry
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def baseScale (B j:ℕ):ℝ:=dyScale (B*j)
lemma baseScale_pos (B j:ℕ):0<baseScale B j:=dyScale_pos _
lemma baseScale_eq_pow (B j:ℕ):baseScale B j=(dyScale B)^j:=by unfold baseScale dyScale;rw [pow_mul]
lemma baseScale_lt_one {B:ℕ}(hB:0<B):dyScale B<1:=pow_lt_one₀ (by norm_num) (by norm_num) hB.ne'
lemma baseScale_tendsto_zero {B:ℕ}(hB:0<B):Tendsto (baseScale B) atTop (nhds 0):=by
  convert tendsto_pow_atTop_nhds_zero_of_lt_one (dyScale_pos B).le (baseScale_lt_one hB) using 1
  funext j;exact baseScale_eq_pow B j

lemma exists_small_diameter_cover {d:ℕ}(E:Set (Param d))(u:NNReal)
    (hdim:dimH E<(u:ℝ≥0∞)){r e:ℝ≥0∞}(hr:0<r)(he:0<e):
    ∃S:ℕ→Set (Param d),E⊆⋃n,S n∧(∀n,EMetric.diam (S n)≤ r)∧
      (∑'n,(⨆_:(S n).Nonempty,(EMetric.diam (S n))^(u:ℝ)))<e:=by
  have h:=hausdorffMeasure_of_dimH_lt hdim
  rw [Measure.hausdorffMeasure_apply] at h
  have H:(⨅ (S:ℕ→Set (Param d)) (_:E⊆⋃n,S n) (_:∀n,EMetric.diam (S n)≤ r),
      ∑'n,⨆_:(S n).Nonempty,(EMetric.diam (S n))^(u:ℝ))<e:=by
    apply lt_of_le_of_lt _ he
    rw [←h]
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  simp only [iInf_lt_iff,exists_prop] at H
  obtain ⟨S,hS,hD,hCost⟩:=H
  exact ⟨S,hS,hD,hCost⟩

lemma small_set_grid_cover {d:ℕ}{δ:ℝ}(hδ:0<δ)(S:Set (Param d))(hD:EMetric.diam S≤ ENNReal.ofReal δ):
    ∃F:Finset (Lattice d),S⊆gridUnion δ F∧F.card≤ 5^d:=by
  by_cases h:S.Nonempty
  · obtain ⟨x,hx⟩:=h
    let F:=gridNeighbors 2 (gridIndex δ x)
    refine ⟨F,?_ ,?_⟩
    · intro y hy
      have hDist:dist y x≤δ:=by
        have hd:edist y x≤ ENNReal.ofReal δ:=(EMetric.edist_le_diam_of_mem hy hx).trans hD
        rw [edist_dist] at hd
        exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hd
      have hN:gridIndex δ y∈F:=gridNeighbors_mem (by exact gridIndex_near hδ y x 1 (by simpa using hDist))
      exact mem_iUnion.mpr ⟨gridIndex δ y,mem_iUnion.mpr ⟨hN,(gridCell_iff hδ y _).mpr rfl⟩⟩
    · unfold F
      rw [gridNeighbors_card (by norm_num)]
      change 5^d≤5^d
      exact le_rfl
  · refine ⟨∅,?_,by simp⟩
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact empty_subset _

lemma choose_scale_for_diameter {B J:ℕ}(hB:0<B){D:ℝ}(hD:0<D)(hJ:D≤ baseScale B J):
    ∃j≥J,D≤ baseScale B j∧baseScale B j<D/(dyScale B):=by
  by_cases he:D=1
  · have hJ0:J=0:=by
      by_contra! h
      have hlt:baseScale B J<1:=by rw [baseScale_eq_pow];exact pow_lt_one₀ (dyScale_pos B).le (baseScale_lt_one hB) (by omega)
      exact hlt.not_le (he ▸ hJ)
    refine ⟨0,by omega,?_ ,?_⟩
    · simp [baseScale,dyScale,he]
    · simp [baseScale,dyScale,he,one_div]
      exact one_lt_pow₀ (by norm_num) hB.ne'
  · have h1:baseScale B J≤1:=by rw [baseScale_eq_pow];exact pow_le_one₀ (dyScale_pos B).le (baseScale_lt_one hB).le
    have hD1:D<1:=lt_of_le_of_ne (hJ.trans h1) he
    obtain ⟨j,hlo,hup⟩:=exists_power_bracket (dyScale_pos B) (baseScale_lt_one hB) hD hD1
    have hj:J≤j:=by
      apply le_of_not_gt
      intro h
      have H:baseScale B J≤(dyScale B)^(j+1):=by rw [baseScale_eq_pow];exact pow_le_pow_of_le_one (dyScale_pos B).le (baseScale_lt_one hB).le h
      exact hlo.not_le (hJ.trans H)
    refine ⟨j,hj,by simpa only [baseScale_eq_pow] using hup,?_⟩
    rw [baseScale_eq_pow]
    apply (lt_div_iff₀ (dyScale_pos B)).mpr
    simpa only [pow_succ] using hlo

lemma small_cover_with_cost {d B J:ℕ}(hB:0<B)(u:NNReal)(hu:0<(u:ℝ))
    (S:Set (Param d))(hS:EMetric.diam S≤ ENNReal.ofReal (baseScale B J))
    (e:ℝ)(he:0<e):
    ∃j≥J,∃F:Finset (Lattice d),S⊆gridUnion (baseScale B j) F∧
      (F.card:ℝ≥0∞)*(ENNReal.ofReal (baseScale B j))^(u:ℝ)≤
      (5:ℝ≥0∞)^d*((ENNReal.ofReal ((dyScale B)⁻¹))^(u:ℝ))*
        (⨆_ : S.Nonempty,(EMetric.diam S)^(u:ℝ)) + ENNReal.ofReal e:=by
  by_cases hN:S.Nonempty
  · let D:ℝ:= (EMetric.diam S).toReal
    have hTop:EMetric.diam S≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
    have hDE:ENNReal.ofReal D=EMetric.diam S:=ENNReal.ofReal_toReal hTop
    have hD:J=J:=rfl
    by_cases h0:0<D
    · have hDJ:D≤ baseScale B J:=by
        have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
        rwa [ENNReal.toReal_ofReal (baseScale_pos B J).le] at H
      obtain ⟨j,hj,hjD,hjU⟩:=choose_scale_for_diameter hB h0 hDJ
      have hD':EMetric.diam S≤ ENNReal.ofReal (baseScale B j):=by rw [←hDE];exact ENNReal.ofReal_le_ofReal hjD
      obtain ⟨F,hF,hCard⟩:=small_set_grid_cover (baseScale_pos B j) S hD'
      refine ⟨j,hj,F,hF,?_⟩
      have H:ENNReal.ofReal (baseScale B j)≤ ENNReal.ofReal (dyScale B)⁻¹*EMetric.diam S:=by
        rw [←hDE,←ENNReal.ofReal_mul (inv_nonneg.mpr (dyScale_pos B).le)]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm,←div_eq_mul_inv]
        exact hjU.le
      have hInf:(⨆_ : S.Nonempty,(EMetric.diam S)^(u:ℝ))=(EMetric.diam S)^(u:ℝ):=by simp [hN]
      rw [hInf]
      refine (mul_le_mul' (show (F.card:ℝ≥0∞)≤(5:ℝ≥0∞)^d by exact_mod_cast hCard) (ENNReal.rpow_le_rpow H hu.le)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hu.le,←mul_assoc]
      exact le_self_add
    · have hZero:EMetric.diam S=0:=by
        have H:D=0:=le_antisymm (le_of_not_gt h0) ENNReal.toReal_nonneg
        rw [←hDE,H,ENNReal.ofReal_zero]
      have hT:Tendsto (fun j=>5^d*(baseScale B j)^(u:ℝ)) atTop (nhds 0):=by
        have H:ContinuousAt (fun x:ℝ=>x^(u:ℝ)) 0:=Real.continuousAt_rpow_const _ _ (Or.inr hu.le)
        have hF:=H.tendsto.comp (baseScale_tendsto_zero hB)
        rw [Real.zero_rpow hu.ne'] at hF
        simpa only [mul_zero] using hF.const_mul ((5:ℝ)^d)
      obtain ⟨j,hj,heJ⟩:∃j≥J,(5:ℝ)^d*(baseScale B j)^(u:ℝ)<e:=
        ((eventually_ge_atTop J).and (hT.eventually (Iio_mem_nhds he))).exists
      have hD':EMetric.diam S≤ ENNReal.ofReal (baseScale B j):=by rw [hZero];exact zero_le _
      obtain ⟨F,hF,hCard⟩:=small_set_grid_cover (baseScale_pos B j) S hD'
      refine ⟨j,hj,F,hF,?_⟩
      have H: (F.card:ℝ≥0∞)*(ENNReal.ofReal (baseScale B j))^(u:ℝ)≤ ENNReal.ofReal ((5:ℝ)^d*(baseScale B j)^(u:ℝ)):=by
        rw [ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_nonneg (baseScale_pos B j).le hu.le,
          ENNReal.ofReal_pow (by norm_num),show ENNReal.ofReal (5:ℝ)=5 by norm_num]
        exact mul_le_mul_right' (by exact_mod_cast hCard) _
      exact H.trans ((ENNReal.ofReal_le_ofReal heJ.le).trans le_add_self)
  · refine ⟨J,le_rfl,∅,?_,?_⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hN];exact empty_subset _
    · simp
end
end R339.Actual
