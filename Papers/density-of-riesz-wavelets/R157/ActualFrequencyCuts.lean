import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import R157.ActualDoubleTileFull
import R157.ReceiverFoundations
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}{D:DilationData d}
def editFrequency (T:TileData D)(f:X (d+1)→ℂ):X (d+1)→ℂ:=
  (deletedFrequency T)ᶜ.indicator f
lemma editFrequency_measurable (T:TileData D){f:X (d+1)→ℂ}(hf:Measurable f):
    Measurable (editFrequency T f):=hf.indicator (deletedFrequency_measurable T).compl
lemma editFrequency_zero (T:TileData D)(f:X (d+1)→ℂ){x:X (d+1)}(hx:x∈deletedFrequency T):
    editFrequency T f x=0:=Set.indicator_of_notMem (s:=(deletedFrequency T)ᶜ) (fun h=>h hx) _
lemma editFrequency_low_zero (T:TileData D)(f:X (d+1)→ℂ){x:X (d+1)}(hx:x∈lowTile T):
    editFrequency T f x=0:=
  editFrequency_zero T f (Or.inr (Set.mem_image_of_mem _ hx))
lemma editFrequency_negative_zero (T:TileData D)(f:X (d+1)→ℂ)(q:ℕ){w:X (d+1)}(hw:w∈waveletTile T):
    editFrequency T f ((D.B⁻¹^(q+1)) w)=0:=
  editFrequency_zero T f (Or.inl (Set.mem_iUnion.mpr ⟨q,Set.mem_image_of_mem _ hw⟩))
lemma editFrequency_bounded (T:TileData D){f:X (d+1)→ℂ}{M:ℝ}(hM:0≤M)(hf:∀x,‖f x‖≤M):
    ∀x,‖editFrequency T f x‖≤M:=by
  intro x
  by_cases h:x∈deletedFrequency T
  · simpa [editFrequency_zero T f h] using hM
  · rw [editFrequency,Set.indicator_of_mem (show x∈(deletedFrequency T)ᶜ from h)];exact hf x
lemma editFrequency_supported (T:TileData D){f:X (d+1)→ℂ}{K:Set (X (d+1))}
    (hK:∀x∉K,f x=0):∀x∉K,editFrequency T f x=0:=by
  intro x hx
  by_cases h:x∈deletedFrequency T
  · exact editFrequency_zero T f h
  · rw [editFrequency,Set.indicator_of_mem h,hK x hx]

/-- After the actual deletion, all permitted frequencies are strictly
positive powers of L, and their residues avoid the low-tile receiver. -/
theorem actual_cut_support (T:TileData D){f:X (d+1)→ℂ}{K:Set (X (d+1))}
    (hK:∀x∉K,f x=0)(hEsc:∀j:ℕ,Disjoint ((D.B^j) '' highTile T) K)
    {x:X (d+1)}(hx:x∈goodFreq D.B)(hfx:editFrequency T f x≠0):
    ∃l:ℕ,0<l∧x∈(D.B^l) '' lowTile T ∧ residue x∉residue '' lowTile T:=by
  have hX:x∈K:=by by_contra H;exact hfx (editFrequency_supported T hK x H)
  have hCut:x∉deletedFrequency T:=fun H=>hfx (editFrequency_zero T f H)
  have hRes:residue x∉residue '' lowTile T:=fun H=>hCut (Or.inr H)
  obtain ⟨j,hj,_⟩:=actual_waveletTile_unique_dilate T hx
  let w:=(D.B^(-j)) x
  have hw:w∈waveletTile T:=hj
  have hEq:(D.B^j) w=x:=by unfold w;rw [←aut_mul_apply,←zpow_add,add_neg_cancel,zpow_zero];rfl
  cases j with
  |ofNat j =>
    have hJ:(D.B^j) w=x:=by simpa only [Int.ofNat_eq_natCast,zpow_natCast] using hEq
    rcases hw with hL|hU
    · have hjp:0<j:=by
        by_contra! H
        have h0:j=0:=by omega
        have hwx:w=x:=by rw [h0,pow_zero] at hJ;exact hJ
        exact hfx (editFrequency_low_zero T f (hwx ▸ hL))
      exact ⟨j,hjp,⟨w,hL,hJ⟩,hRes⟩
    · exact False.elim (Set.disjoint_left.mp (hEsc j) ⟨w,hU,hJ⟩ hX)
  |negSucc q=>
    have hJ:(D.B⁻¹^(q+1)) w=x:=by
      have he:Int.negSucc q=-(↑(q+1):ℤ):=by omega
      rw [he,zpow_neg,zpow_natCast,←inv_pow] at hEq
      exact hEq
    exact False.elim (hfx (hJ ▸ editFrequency_negative_zero T f q hw))

/-- For a compact bounded target, the positive levels remaining after
the cut lie in a single finite initial range, independent of x. -/
lemma actual_cut_finite_levels (T:TileData D){K:Set (X (d+1))}{R:ℝ}
    (hR:0<R)(hK:∀x∈K,‖x‖≤R):
    ∃N:ℕ,∀l:ℕ,N<l→Disjoint ((D.B^l) '' lowTile T) K:=by
  obtain ⟨p,hp⟩:=large_shell_avoids D hR
  refine ⟨T.r+p,?_⟩
  intro l hl
  apply Set.disjoint_left.mpr
  rintro x ⟨y,hy,rfl⟩ hx
  obtain ⟨w,hw,rfl⟩:=lowTile_shell T hy
  have H:(D.B^l) ((D.B⁻¹^T.r) w)=(D.B^(l-T.r)) w:=by
    rw [←aut_mul_apply]
    have H:D.B^l=D.B^(l-T.r)*D.B^T.r:=by rw [←pow_add];congr 1;omega
    rw [H,inv_pow,mul_assoc,mul_inv_cancel,mul_one]
  rw [H] at hx
  exact Set.disjoint_left.mp (hp (l-T.r) (by omega))
    (Set.mem_image_of_mem _ hw.2) (by simpa [Metric.mem_closedBall,dist_zero_right] using hK _ hx)
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}

/-- Actual periodic pullback inequality from finite integer-cell
cover. This holds for arbitrary nonnegative integrands, not merely
indicator counting. -/
theorem periodic_integral_bound {K:Set (X d)} {R:ℝ}{n:ℕ}
    (hK:∀x∈K,‖x‖≤R)(hn:R+1≤n)(g:X d→ℝ≥0∞):
    (∫⁻ x in K,g (residue x))≤(latticeBox d n).card*(∫⁻ x in closedCube d,g x):=by
  let U:=fun k:ZVec d=>(fun x:X d=>x+latticeVec k) '' closedCube d
  have hSub:K⊆⋃k∈latticeBox d n,U k:=by
    intro x hx
    have hidx:=residue_index_bounded hn (hK x hx)
    refine Set.mem_iUnion.mpr ⟨residueIndex x,Set.mem_iUnion.mpr ⟨hidx,residue x,residue_mem_cube x,?_⟩⟩
    unfold residue
    abel
  have hM:∀k:ZVec d,MeasurableSet (U k):=fun k=>(translate_measurableEmbedding _).measurableSet_image.mpr (closedCube_measurable _)
  have hDisj:Set.PairwiseDisjoint (↑(latticeBox d n)) U:=by
    intro k hk l hl hkl
    apply Set.disjoint_left.mpr
    rintro x ⟨v,hv,hve⟩ ⟨w,hw,hwe⟩
    have he:v=w:=by
      have E:=congrArg residue (hve.trans hwe.symm)
      simpa only [residue_period,residue_eq_of_bounds hv,residue_eq_of_bounds hw] using E
    have hL:latticeVec k=latticeVec l:=add_left_cancel (he ▸ hve.trans hwe.symm)
    exact hkl (latticeVec_injective hL)
  have hRow:∀k:ZVec d,(∫⁻ x in U k,g (residue x))=∫⁻ x in closedCube d,g x:=by
    intro k
    let f:X d→X d:=fun x=>x+latticeVec k
    have hf:MeasurePreserving f (volume:Measure (X d)) volume:=measurePreserving_add_right _ _
    have hEmb:=translate_measurableEmbedding (latticeVec k)
    have hMap:Measure.map f (volume.restrict (closedCube d))=volume.restrict (U k):=by
      apply Measure.ext
      intro s hs
      rw [hEmb.map_apply,Measure.restrict_apply (hEmb.measurable hs),Measure.restrict_apply hs]
      have he:f ⁻¹' s∩closedCube d=f ⁻¹' (s∩U k):=by
        rw [Set.preimage_inter,show U k=f '' closedCube d from rfl,hEmb.injective.preimage_image]
      rw [he,hf.measure_preimage (hs.inter (hM k)).nullMeasurableSet]
    rw [←hMap,hEmb.lintegral_map]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (closedCube_measurable d)] with x hx
    change g (residue (x+latticeVec k))=g x
    rw [residue_period,residue_eq_of_bounds hx]
  calc
    _≤∫⁻ x in (⋃k∈latticeBox d n,U k),g (residue x):=lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
    _=∑k∈latticeBox d n,(∫⁻ x in U k,g (residue x)):=lintegral_biUnion_finset hDisj (fun k hk=>hM k) _
    _=_:=by simp only [hRow,Finset.sum_const,nsmul_eq_mul]
end
end R157
namespace R157
open Set Filter MeasureTheory Metric Real
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}{D:DilationData d}

lemma bounded_compact_memLp {f:X (d+1)→ℂ}{K:Set (X (d+1))}{M:ℝ}
    (hf:Measurable f)(hK:IsCompact K)(hSupp:∀x∉K,f x=0)(hM:0≤M)(hB:∀x,‖f x‖≤M):
    MemLp f 2 volume:=by
  have hMeK:=hK.measurableSet
  have H:(fun x=>‖f x‖)=K.indicator (fun x=>‖f x‖):=by
    funext x
    by_cases hx:x∈K
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,hSupp x hx,norm_zero]
  have hBound:∀x,‖f x‖≤K.indicator (fun _=>M) x:=by
    intro x
    by_cases hx:x∈K
    · simpa [Set.indicator_of_mem hx] using hB x
    · rw [Set.indicator_of_notMem hx,hSupp x hx,norm_zero]
  have hL:MemLp (K.indicator (fun _=>(M:ℝ))) 2 volume:=
    memLp_indicator_const 2 hMeK.nullMeasurableSet M (Or.inr hK.measure_lt_top.ne)
  exact hL.mono' hf.aestronglyMeasurable (Eventually.of_forall hBound)
def waveletReference (T:TileData D):X (d+1)→ℂ:=(waveletTile T).indicator (fun _=>1)
lemma waveletReference_memLp (T:TileData D):MemLp (waveletReference T) 2 volume:=
  memLp_indicator_const 2 (waveletTile_measurable T).nullMeasurableSet (1:ℂ) (Or.inr (by rw [tile_mass_one];exact ENNReal.one_ne_top))
def waveletReferenceL2 (T:TileData D):FreqL2 (d+1):=(waveletReference_memLp T).toLp _
lemma waveletReferenceL2_norm (T:TileData D):‖waveletReferenceL2 T‖=1:=by
  have hm:Measurable (waveletReference T):=measurable_const.indicator (waveletTile_measurable T)
  have he:(fun x=>ENNReal.ofReal (‖waveletReference T x‖^2))=
      (waveletTile T).indicator (fun _=>1):=by
    funext x
    by_cases hx:x∈waveletTile T <;> simp [waveletReference,hx]
  have h1:eLpNorm (waveletReference T) 2 volume^2=1:=by
    rw [L2_seminorm_eq_square_integral hm.aestronglyMeasurable,he,
      lintegral_indicator_const (waveletTile_measurable T),one_mul,tile_mass_one]
  rw [waveletReferenceL2,Lp.norm_def,eLpNorm_congr_ae (waveletReference_memLp T).coeFn_toLp]
  have hFinite: eLpNorm (waveletReference T) 2 volume≠⊤:=(waveletReference_memLp T).ne
  have hReal:=congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_pow,ENNReal.toReal_one] at hReal
  nlinarith [ENNReal.toReal_nonneg (a:=eLpNorm (waveletReference T) 2 volume)]

lemma editFrequency_memLp (T:TileData D){f:X (d+1)→ℂ}(hf:MemLp f 2 volume):
    MemLp (editFrequency T f) 2 volume:=hf.indicator (deletedFrequency_measurable T).compl.nullMeasurableSet
lemma editFrequency_error (T:TileData D){f:X (d+1)→ℂ}(hf:Measurable f)
    {K:Set (X (d+1))}{M:ℝ}(hM:0≤M)(hB:∀x,‖f x‖≤M)(hK:∀x∉K,f x=0)(hMeK:MeasurableSet K):
    eLpNorm (fun x=>f x-editFrequency T f x) 2 volume^2≤ENNReal.ofReal (M^2)*volume (K∩deletedFrequency T):=by
  have hMe:Measurable (fun x=>f x-editFrequency T f x):=hf.sub (editFrequency_measurable T hf)
  rw [L2_seminorm_eq_square_integral hMe.aestronglyMeasurable]
  have hLe:∀x,ENNReal.ofReal (‖f x-editFrequency T f x‖^2)≤(K∩deletedFrequency T).indicator (fun _=>ENNReal.ofReal (M^2)) x:=by
    intro x
    by_cases hx:x∈K∩deletedFrequency T
    · rw [Set.indicator_of_mem hx,editFrequency_zero T f hx.2,sub_zero]
      exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hM).2 (hB x))
    · rw [Set.indicator_of_notMem hx]
      have he:f x=editFrequency T f x:=by
        by_cases h:x∈K
        · have hd:x∉deletedFrequency T:=fun H=>hx ⟨h,H⟩
          rw [editFrequency,Set.indicator_of_mem hd]
        · rw [hK x h,editFrequency_supported T hK x h]
      rw [he,sub_self,norm_zero,zero_pow (by norm_num),ENNReal.ofReal_zero]
  refine (lintegral_mono hLe).trans ?_
  rw [lintegral_indicator_const (hMeK.inter (deletedFrequency_measurable T))]
lemma editFrequencyL2_error (T:TileData D){f:X (d+1)→ℂ}(hfMe:Measurable f)(hf:MemLp f 2 volume)
    {K:Set (X (d+1))}{M η:ℝ}(hM:0≤M)(hB:∀x,‖f x‖≤M)(hK:∀x∉K,f x=0)
    (hMeK:MeasurableSet K)(hη:0<η)(hCost:volume (K∩deletedFrequency T)<ENNReal.ofReal η):
    ‖hf.toLp f-(editFrequency_memLp T hf).toLp (editFrequency T f)‖≤M*Real.sqrt η:=by
  have h:=editFrequency_error T hfMe hM hB hK hMeK
  have hMem:MemLp (fun x=>f x-editFrequency T f x) 2 volume:=hf.sub (editFrequency_memLp T hf)
  have H:eLpNorm (fun x=>f x-editFrequency T f x) 2 volume^2≤ENNReal.ofReal (M^2*η):=
    h.trans (by rw [ENNReal.ofReal_mul (sq_nonneg M)];exact mul_le_mul_right hCost.le _)
  have hR:=ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) hη.le)] at hR
  have he:hf.toLp f-(editFrequency_memLp T hf).toLp (editFrequency T f)=hMem.toLp (fun x=>f x-editFrequency T f x):=by
    apply Lp.ext
    exact ((Lp.coeFn_sub _ _).trans (hf.coeFn_toLp.sub (editFrequency_memLp T hf).coeFn_toLp)).trans hMem.coeFn_toLp.symm
  rw [he,Lp.norm_def,eLpNorm_congr_ae hMem.coeFn_toLp]
  apply le_of_sq_le_sq _ (mul_nonneg hM (Real.sqrt_nonneg _))
  rw [mul_pow,Real.sq_sqrt hη.le]
  exact hR
end
end R157
namespace R157
open Set Filter MeasureTheory Metric Real
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}

def truncAnnulus (d n:ℕ):Set (X (d+1)):={x | ((n:ℝ)+1)⁻¹≤‖x‖∧‖x‖≤(n:ℝ)+1}
def boundedFreqTrunc (f:X (d+1)→ℂ)(n:ℕ):X (d+1)→ℂ:=
  (truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}).indicator f
lemma truncAnnulus_compact (d n:ℕ):IsCompact (truncAnnulus d n):=by
  apply (isCompact_closedBall (0:X (d+1)) ((n:ℝ)+1)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · intro x hx;simpa [Metric.mem_closedBall,dist_zero_right] using hx.2
lemma boundedFreqTrunc_measurable {f:X (d+1)→ℂ}(hf:Measurable f)(n:ℕ):Measurable (boundedFreqTrunc f n):=
  hf.indicator ((truncAnnulus_compact d n).measurableSet.inter (measurableSet_le hf.norm measurable_const))
lemma boundedFreqTrunc_memLp {f:X (d+1)→ℂ}(hf:Measurable f)(hfL:MemLp f 2 volume)(n:ℕ):
    MemLp (boundedFreqTrunc f n) 2 volume:=hfL.indicator ((truncAnnulus_compact d n).measurableSet.inter (measurableSet_le hf.norm measurable_const)).nullMeasurableSet
lemma boundedFreqTrunc_bound (f:X (d+1)→ℂ)(n:ℕ)(x:X (d+1)):
    ‖boundedFreqTrunc f n x‖≤(n:ℝ)+1:=by
  by_cases h:x∈truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}
  · rw [boundedFreqTrunc,Set.indicator_of_mem h];exact h.2
  · rw [boundedFreqTrunc,Set.indicator_of_notMem h,norm_zero];positivity
lemma boundedFreqTrunc_support (f:X (d+1)→ℂ)(n:ℕ){x:X (d+1)}(hx:x∉truncAnnulus d n):
    boundedFreqTrunc f n x=0:=Set.indicator_of_notMem (s:=truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}) (fun h=>hx h.1) _
lemma boundedFreqTrunc_eventual (f:X (d+1)→ℂ){x:X (d+1)}(hx:x≠0):
    ∀ᶠn:ℕ in atTop,boundedFreqTrunc f n x=f x:=by
  have hN:0<‖x‖:=norm_pos_iff.mpr hx
  obtain ⟨k,hk⟩:=exists_nat_ge (max (max ‖x‖ ‖f x‖) (‖x‖⁻¹))
  filter_upwards [eventually_ge_atTop k] with n hn
  have hkn:(k:ℝ)≤n:=by exact_mod_cast hn
  have hB1:‖x‖≤(n:ℝ)+1:=by linarith [le_max_left ‖x‖ ‖f x‖,le_max_left (max ‖x‖ ‖f x‖) ‖x‖⁻¹]
  have hB2:‖f x‖≤(n:ℝ)+1:=by linarith [le_max_right ‖x‖ ‖f x‖,le_max_left (max ‖x‖ ‖f x‖) ‖x‖⁻¹]
  have hB3:‖x‖⁻¹≤(n:ℝ)+1:=by linarith [le_max_right (max ‖x‖ ‖f x‖) ‖x‖⁻¹]
  have hLo:((n:ℝ)+1)⁻¹≤‖x‖:=by
    rw [←inv_inv ‖x‖]
    exact (inv_le_inv₀ (by positivity) (inv_pos.mpr hN)).2 hB3
  exact Set.indicator_of_mem (s:=truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}) ⟨⟨hLo,hB1⟩,hB2⟩ _
lemma boundedFreqTrunc_error_tendsto {f:X (d+1)→ℂ}(hf:Measurable f)(hfL:MemLp f 2 volume):
    Tendsto (fun n=>eLpNorm (fun x=>f x-boundedFreqTrunc f n x) 2 volume) atTop (𝓝 0):=by
  let F:=fun n x=>ENNReal.ofReal (‖f x-boundedFreqTrunc f n x‖^2)
  let G:=fun x=>ENNReal.ofReal (‖f x‖^2)
  have hF:∀n,Measurable (F n):=fun n=>((hf.sub (boundedFreqTrunc_measurable hf n)).norm.pow_const 2).ennreal_ofReal
  have hB:∀n,F n≤ᵐ[volume] G:=by
    intro n
    filter_upwards [] with x
    by_cases hx:x∈truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}
    · simp [F,G,boundedFreqTrunc,Set.indicator_of_mem hx]
    · simp [F,G,boundedFreqTrunc,Set.indicator_of_notMem hx]
  have hG:∫⁻ x,G x≠⊤:=by
    unfold G
    rw [←L2_seminorm_eq_square_integral hf.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hfL.ne
  have hAe:∀ᵐ x:X (d+1) ∂volume,x≠0:=by rw [ae_iff];simp
  have hLim:∀ᵐ x:X (d+1) ∂volume,Tendsto (fun n=>F n x) atTop (𝓝 0):=by
    filter_upwards [hAe] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [boundedFreqTrunc_eventual f hx] with n hn
    simp [F,hn]
  have hD:=tendsto_lintegral_of_dominated_convergence G hF hB hG hLim
  simp only [lintegral_zero] at hD
  have hEq:∀n,∫⁻ x,F n x=(eLpNorm (fun x=>f x-boundedFreqTrunc f n x) 2 volume)^2:=
    fun n=>(L2_seminorm_eq_square_integral (hf.sub (boundedFreqTrunc_measurable hf n)).aestronglyMeasurable).symm
  simp_rw [hEq] at hD
  -- square root in ENNReal, including the actual finite L² seminorm
  have H:= (ENNReal.continuous_rpow_const (y:=1/2)).continuousAt.tendsto.comp hD
  have hX:∀x:ℝ≥0∞,(x^(2:ℕ))^(1/2:ℝ)=x:=by
    intro x
    rw [←ENNReal.rpow_natCast_mul]
    norm_num
  simpa only [Function.comp_def,hX,ENNReal.zero_rpow_of_pos (by norm_num:0<(1/2:ℝ))] using H
end
end R157
namespace R157
open Set Filter Real MeasureTheory Matrix
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}

lemma continuousEquiv_mul_clm (A B:Aut d):
    (A*B).toContinuousLinearMap=A.toContinuousLinearMap ∘L B.toContinuousLinearMap:=rfl
def adjointAut (A:Aut d):Aut d:=
  ContinuousLinearEquiv.equivOfInverse' A.toContinuousLinearMap.adjoint A⁻¹.toContinuousLinearMap.adjoint
    (by rw [←ContinuousLinearMap.adjoint_comp,←continuousEquiv_mul_clm,inv_mul_cancel];simp [ContinuousLinearMap.adjoint_id,ContinuousLinearMap.one_def])
    (by rw [←ContinuousLinearMap.adjoint_comp,←continuousEquiv_mul_clm,mul_inv_cancel];simp [ContinuousLinearMap.adjoint_id,ContinuousLinearMap.one_def])
lemma adjointAut_clm (A:Aut d):(adjointAut A).toContinuousLinearMap=A.toContinuousLinearMap.adjoint:=rfl
lemma adjointAut_inv_clm (A:Aut d):(adjointAut A)⁻¹.toContinuousLinearMap=A⁻¹.toContinuousLinearMap.adjoint:=rfl
lemma adjointAut_mul (A B:Aut d):adjointAut (A*B)=adjointAut B*adjointAut A:=by
  apply ContinuousLinearEquiv.coe_injective
  rw [adjointAut_clm,continuousEquiv_mul_clm,ContinuousLinearMap.adjoint_comp,continuousEquiv_mul_clm,adjointAut_clm,adjointAut_clm]
lemma adjointAut_pow (A:Aut d)(n:ℕ):adjointAut (A^n)=(adjointAut A)^n:=by
  induction n with
  |zero=>apply ContinuousLinearEquiv.coe_injective;simp [adjointAut_clm,ContinuousLinearMap.adjoint_one]
  |succ n ih=>rw [pow_succ,adjointAut_mul,ih,pow_succ']
lemma adjointAut_inv (A:Aut d):adjointAut A⁻¹=(adjointAut A)⁻¹:=by
  apply ContinuousLinearEquiv.coe_injective
  exact rfl
lemma adjointAut_zpow (A:Aut d)(j:ℤ):adjointAut (A^j)=(adjointAut A)^j:=by
  cases j with
  |ofNat n=>simpa only [Int.ofNat_eq_natCast,zpow_natCast] using adjointAut_pow A n
  |negSucc n=>
    have h:Int.negSucc n=-(↑(n+1):ℤ):=by omega
    rw [h,_root_.zpow_neg,zpow_natCast,adjointAut_inv,adjointAut_pow,_root_.zpow_neg,zpow_natCast]
lemma adjointAut_detAbs (A:Aut d):detAbs (adjointAut A)=detAbs A:=by
  unfold detAbs
  have he:(adjointAut A).toLinearEquiv.toLinearMap=A.toLinearEquiv.toLinearMap.adjoint:=by
    change (adjointAut A).toContinuousLinearMap.toLinearMap=A.toContinuousLinearMap.toLinearMap.adjoint
    rw [adjointAut_clm,ContinuousLinearMap.adjoint_toLinearMap]
  rw [he,←LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
    LinearMap.toMatrix_adjoint,Matrix.det_conjTranspose,star_trivial,
    LinearMap.det_toMatrix]
lemma actual_adjoint_pairing (A:Aut d)(x y:X d):
    inner ℝ (A x) y=inner ℝ x (adjointAut A y):=
  (ContinuousLinearMap.adjoint_inner_right A.toContinuousLinearMap x y).symm
lemma actual_adjoint_inverse_pairing (A:Aut d)(j:ℤ)(x y:X d):
    inner ℝ ((A^j) x) (((adjointAut A)^(-j)) y)=inner ℝ x y:=by
  rw [actual_adjoint_pairing,adjointAut_zpow,←aut_mul_apply,←_root_.zpow_add,add_neg_cancel,zpow_zero]
  rfl

/-- Given the exact source expansive spatial matrix, its actual
transpose/adjoint admits the same finite contracting power. -/
theorem spatial_expansive_adjoint_data (A:Aut (d+1))(hA:Expansive A):
    ∃D:DilationData d,D.B=adjointAut A:=by
  obtain ⟨n,hn,hc⟩:=expansive_contracting_power A hA
  have hN:‖(A⁻¹^n).toContinuousLinearMap‖≤1/2:=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x=>by simpa [div_eq_mul_inv,mul_comm] using hc x)
  refine ⟨⟨adjointAut A,n,hn,?_⟩,rfl⟩
  intro x
  have hNorm:‖((adjointAut A)⁻¹^n).toContinuousLinearMap‖≤1/2:=by
    rw [←adjointAut_inv,←adjointAut_pow,adjointAut_clm]
    simpa using hN
  exact (((adjointAut A)⁻¹^n).toContinuousLinearMap.le_opNorm x).trans
    (by simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hNorm (norm_nonneg x))
end
end R157
namespace R157
open Set Filter Real MeasureTheory FourierTransform UnitAddTorus
open scoped ENNReal Topology BigOperators RealInnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}

lemma map_volume_aut (A:Aut (d+1)):Measure.map A volume=ENNReal.ofReal ((detAbs A)⁻¹)•volume:=by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply A.continuous.measurable hs,Measure.smul_apply,smul_eq_mul]
  have he:A ⁻¹' s= (A⁻¹:Aut (d+1)) '' s:=by ext x;exact ⟨fun h=>⟨A x,h,by rw [←aut_mul_apply,inv_mul_cancel];rfl⟩,fun ⟨y,hy,he⟩=>by change A x∈s;rw [←he,←aut_mul_apply,mul_inv_cancel];exact hy⟩
  rw [he,dilation_image_measure,detAbs_inv]

lemma fourier_linear_change (A:Aut (d+1))(f:X (d+1)→ℂ)(hf:Measurable f)(ξ:X (d+1)):
    𝓕 (f ∘ A) ξ=((detAbs A)⁻¹:ℂ)*𝓕 f ((adjointAut A)⁻¹ ξ):=by
  rw [Real.fourier_eq',Real.fourier_eq']
  let G:X (d+1)→ℂ:=fun y=>Complex.exp ((↑(-2*π*inner ℝ y ((adjointAut A)⁻¹ ξ)))*Complex.I)*f y
  have hG:Measurable G:=by unfold G;fun_prop
  have he:∀x:X (d+1),inner ℝ x ξ=inner ℝ (A x) ((adjointAut A)⁻¹ ξ):=by
    intro x
    rw [actual_adjoint_pairing,←aut_mul_apply,mul_inv_cancel];rfl
  have hEq:(fun x:X (d+1)=>Complex.exp ((↑(-2*π*inner ℝ x ξ))*Complex.I)•(f ∘ A) x)=G ∘ A:=by
    funext x
    simp only [G,Function.comp_apply,smul_eq_mul,he]
  rw [hEq]
  change (∫ x,G (A x))=_
  rw [←(aut_measurableEmbedding A).integral_map,map_volume_aut,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr (detAbs_pos _)).le]
  simp only [G,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]

lemma fourier_lattice_translate (f:X (d+1)→ℂ)(k:ZVec (d+1))(ξ:X (d+1)):
    𝓕 (fun x=>f (x+latticeVec k)) ξ= mFourier k (torusReduction ξ)*𝓕 f ξ:=by
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ (X (d+1))) (f ∘ fun x=>x+latticeVec k) ξ=_
  rw [VectorFourier.fourierIntegral_comp_add_right]
  simp only [smul_eq_mul,Circle.smul_def,Real.fourierChar_apply]
  congr 1
  have he:inner ℝ (latticeVec k) ξ=∑i:Fin (d+1),(k i:ℝ)*ξ i:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct];simp [dotProduct,latticeVec_apply,mul_comm]
  have hChar:=latticeChar_exp (-k) ξ
  unfold latticeChar at hChar
  rw [neg_neg] at hChar
  rw [hChar]
  change Complex.exp ((↑(2*π*inner ℝ (latticeVec k) ξ):ℂ)*Complex.I)=_
  rw [he]
  congr 1
  push_cast
  simp only [Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
  ring
end
end R157
namespace R157
open Set Filter MeasureTheory Real FourierTransform UnitAddTorus
open scoped ENNReal Topology BigOperators ComplexConjugate FourierTransform
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}

def normalizedWeight (A:Aut (d+1)) : X (d+1)→ℝ:=fun _=>Real.sqrt (detAbs A)
lemma normalizedWeight_pos (A:Aut (d+1))(x:X (d+1)):0<normalizedWeight A x:=Real.sqrt_pos.2 (detAbs_pos _)
lemma normalized_measure (A:Aut (d+1)):
    weightMeasure volume (normalizedWeight A)=ENNReal.ofReal (detAbs A)•volume:=by
  unfold weightMeasure squaredDensity normalizedWeight
  simp only [Real.sq_sqrt (detAbs_pos A).le]
  exact withDensity_const _
lemma aut_scaled_measure_preserving (A:Aut (d+1)):
    MeasurePreserving A (weightMeasure volume (normalizedWeight A)) volume:=by
  refine ⟨A.continuous.measurable,?_⟩
  rw [normalized_measure,Measure.map_smul,map_volume_aut,smul_smul,←ENNReal.ofReal_mul (detAbs_pos A).le,mul_inv_cancel₀ (detAbs_pos A).ne',ENNReal.ofReal_one,one_smul]
  exact A.continuous.measurable.aemeasurable

def normalizedLinearAct (A:Aut (d+1)):FreqL2 (d+1)≃ₗᵢ[ℂ]FreqL2 (d+1):=
  (measureEmbedding_L2_equiv (aut_measurableEmbedding A) (aut_scaled_measure_preserving A)).trans
    (weightedL2Equiv volume (normalizedWeight A) measurable_const (normalizedWeight_pos A))
lemma normalizedLinearAct_ae (A:Aut (d+1))(f:FreqL2 (d+1)):
    normalizedLinearAct A f=ᵐ[volume] fun x=>(Real.sqrt (detAbs A):ℂ)*f (A x):=by
  let g:=measureEmbedding_L2_equiv (aut_measurableEmbedding A) (aut_scaled_measure_preserving A) f
  have hG:=measureEmbedding_L2_equiv_apply (aut_measurableEmbedding A) (aut_scaled_measure_preserving A) f
  have hW:weightedL2Equiv volume (normalizedWeight A) measurable_const (normalizedWeight_pos A) g=ᵐ[volume] fun x=>(normalizedWeight A x:ℂ)*g x:=
    (weighted_L2_mem volume (normalizedWeight A) measurable_const (normalizedWeight_pos A) g).coeFn_toLp
  have hG':g=ᵐ[volume] fun x=>f (A x):=(weightMeasure_to_base volume (normalizedWeight A) measurable_const (normalizedWeight_pos A)).ae_le hG
  exact hW.trans (hG'.mono (fun x hx=>by change (normalizedWeight A x:ℂ)*g x=(Real.sqrt (detAbs A):ℂ)*f (A x);rw [hx];rfl))

def translateAct (k:ZVec (d+1)):FreqL2 (d+1)≃ₗᵢ[ℂ]FreqL2 (d+1):=
  measureEmbedding_L2_equiv (translate_measurableEmbedding (latticeVec k)) (measurePreserving_add_right volume (latticeVec k))
lemma translateAct_ae (k:ZVec (d+1))(f:FreqL2 (d+1)):
    translateAct k f=ᵐ[volume] fun x=>f (x+latticeVec k):=measureEmbedding_L2_equiv_apply _ _ _

lemma unitPhase_memLp {u:X (d+1)→ℂ}(hu:Measurable u)(hN:∀x,‖u x‖=1)(f:FreqL2 (d+1)):
    MemLp (fun x=>u x*f x) 2 volume:=by
  have hM:=hu.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  rw [memLp_iff]
  have he:eLpNorm (fun x=>u x*f x) 2 volume=eLpNorm f 2 volume:=by
    apply eLpNorm_congr_eNorm_ae hM (Lp.aestronglyMeasurable f)
    filter_upwards [] with x
    change ‖u x*f x‖ₑ=‖f x‖ₑ
    rw [eNorm_mul,←ofReal_norm,hN,ENNReal.ofReal_one,one_mul]
  rw [he]
  exact Lp.eLpNorm_lt_top f

def unitPhaseAct {u:X (d+1)→ℂ}(hu:Measurable u)(hN:∀x,‖u x‖=1):
    FreqL2 (d+1)→ₗᵢ[ℂ]FreqL2 (d+1) where
  toFun f:=(unitPhase_memLp hu hN f).toLp _
  map_add' := by
    intro f g;apply Lp.ext
    filter_upwards [(unitPhase_memLp hu hN (f+g)).coeFn_toLp,
      (unitPhase_memLp hu hN f).coeFn_toLp,(unitPhase_memLp hu hN g).coeFn_toLp,
      Lp.coeFn_add f g,Lp.coeFn_add ((unitPhase_memLp hu hN f).toLp _) ((unitPhase_memLp hu hN g).toLp _)] with x h1 h2 h3 h4 h5
    rw [h1,h4,h5]
    change u x*(f x+g x)=((unitPhase_memLp hu hN f).toLp _) x+((unitPhase_memLp hu hN g).toLp _) x
    rw [h2,h3,mul_add]
  map_smul' := by
    intro c f;apply Lp.ext
    filter_upwards [(unitPhase_memLp hu hN (c•f)).coeFn_toLp,(unitPhase_memLp hu hN f).coeFn_toLp,
      Lp.coeFn_smul c f,Lp.coeFn_smul c ((unitPhase_memLp hu hN f).toLp _)] with x h1 h2 h3 h4
    rw [RingHom.id_apply,h1,h3,h4]
    change u x*(c*f x)=c*((unitPhase_memLp hu hN f).toLp _) x
    rw [h2];ring
  norm_map' := by
    intro f
    change ‖(unitPhase_memLp hu hN f).toLp _‖=‖f‖
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (unitPhase_memLp hu hN f).coeFn_toLp]
    congr 1
    apply eLpNorm_congr_eNorm_ae (hu.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) (Lp.aestronglyMeasurable f)
    filter_upwards [] with x
    change ‖u x*f x‖ₑ=‖f x‖ₑ
    rw [eNorm_mul,←ofReal_norm,hN,ENNReal.ofReal_one,one_mul]
lemma unitPhaseAct_ae {u:X (d+1)→ℂ}(hu:Measurable u)(hN:∀x,‖u x‖=1)(f:FreqL2 (d+1)):
    unitPhaseAct hu hN f=ᵐ[volume] (fun x=>u x*f x):=(unitPhase_memLp hu hN f).coeFn_toLp

def actualSpatialAffine (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1)):FreqL2 (d+1)≃ₗᵢ[ℂ]FreqL2 (d+1):=
  (translateAct k).trans (normalizedLinearAct (A^j))
lemma actualSpatialAffine_ae (A:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:FreqL2 (d+1)):
    actualSpatialAffine A j k f=ᵐ[volume] (fun x=>(Real.sqrt ((detAbs A)^j):ℂ)*f ((A^j) x+latticeVec k)):=by
  rw [actualSpatialAffine]
  have h:=normalizedLinearAct_ae (A^j) (translateAct k f)
  have hT:= (dilation_quasi (A^j)).ae_eq (translateAct_ae k f)
  exact h.trans (hT.mono (fun x hx=>by
    simp only [Function.comp_apply] at hx
    change (Real.sqrt (detAbs (A^j)):ℂ)*translateAct k f ((A^j) x)=_
    change _=(Real.sqrt ((detAbs A)^j):ℂ)*f ((A^j) x+latticeVec k)
    rw [detAbs_zpow,hx]))
end
end R157