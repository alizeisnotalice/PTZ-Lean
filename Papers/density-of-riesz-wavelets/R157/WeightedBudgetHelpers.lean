import R157.ActualRieszDensity
import R157.WeightedFrequencyApprox
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 1100000
variable {d:ℕ}

lemma positive_inverse_nat_limit:Tendsto (fun k:ℕ=>((k:ℝ)+1)⁻¹) atTop (𝓝 0):=by
  have H:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using H.comp (tendsto_add_atTop_nat 1)
lemma positive_inverse_nat_ofReal_limit:Tendsto (fun k:ℕ=>ENNReal.ofReal (((k:ℝ)+1)⁻¹)) atTop (𝓝 0):=by
  simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp positive_inverse_nat_limit

lemma bounded_compact_memL2 {f:X (d+1)→ℂ}(hf:Measurable f)
    {K:Set (X (d+1))}(hK:IsCompact K){M:ℝ}(hM:0≤M)
    (hB:∀x,‖f x‖≤M)(hSupp:∀x∉K,f x=0):MemLp f 2 volume:=
  bounded_compact_memLp hf hK hSupp hM hB

lemma tileVolume_weighted_finite {D:DilationData d}(T:TileData D)
    (w:X (d+1)→ℝ≥0∞)
    (hW:∀K:Set (X (d+1)),IsCompact K→(volume.withDensity w) K<⊤):
    (volume.withDensity w) (waveletTile T)<⊤:=by
  obtain ⟨a,b,ha,hB⟩:=waveletTile_bounds T
  refine (measure_mono (show waveletTile T⊆Metric.closedBall 0 b from ?_)).trans_lt
    (hW _ (isCompact_closedBall _ _))
  intro x hx
  simpa [Metric.mem_closedBall,dist_zero_right] using (hB x hx).2

/-- Joint finite weighted deletion: choose one actual tile with
arbitrarily small lost weighted norms. The tile depends only on a
single compact truncation, not on individual choices of weight. -/
theorem actual_weighted_tile_budget {ι:Type*}(I:Finset ι)(D:DilationData d)
    (f:X (d+1)→ℂ)(hf:Measurable f){K:Set (X (d+1))}(hK:IsCompact K)
    {M:ℝ}(hM:0<M)(hKbound:∀x∈K,‖x‖≤M)(hB:∀x,‖f x‖≤M)(hS:∀x∉K,f x=0)
    (p:ι→ℝ)(w:ι→X (d+1)→ℝ≥0∞)
    (hp:∀i∈I,0<p i)(hW:∀i∈I,(volume.withDensity (w i)) K<⊤)
    {e:ℝ≥0∞}(he:0<e):
    ∃T:TileData D,(∀j:ℕ,Disjoint ((D.B^j) '' highTile T) K)∧
      ∀i∈I,eLpNorm (fun x=>f x-editFrequency T f x) (ENNReal.ofReal (p i)) (volume.withDensity (w i))<e:=by
  have hTiles:∀k:ℕ,∃T:TileData D,
      (∀j:ℕ,Disjoint ((D.B^j) '' highTile T) K)∧volume (K∩deletedFrequency T)<
        ENNReal.ofReal (((k:ℝ)+1)⁻¹):=fun k=>actual_small_cut_double_tile D K hM hKbound (by positivity)
  choose T hData using hTiles
  have hVol:Tendsto (fun k=>volume (K∩deletedFrequency (T k))) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds positive_inverse_nat_ofReal_limit
      (fun _=>zero_le) (fun k=>(hData k).2.le)
  have hE:∀ᶠk:ℕ in atTop,∀i∈I,
      eLpNorm (fun x=>f x-editFrequency (T k) f x) (ENNReal.ofReal (p i)) (volume.withDensity (w i))<e:=by
    rw [Filter.eventually_all_finset]
    intro i hi
    exact (weighted_edit_error_tendsto T (w i) hK.measurableSet (hW i hi).ne
      hf hM.le (hp i hi) hB hS hVol).eventually (gt_mem_nhds he)
  obtain ⟨k,hk⟩:=hE.exists
  exact ⟨T k,(hData k).1,hk⟩

/-- After the common tile has been chosen, choose one positive
δ making every weighted reference contribution small. -/
theorem actual_weighted_reference_budget {ι:Type*}(I:Finset ι){D:DilationData d}(T:TileData D)
    (p:ι→ℝ)(w:ι→X (d+1)→ℝ≥0∞)(hp:∀i∈I,0<p i)
    (hW:∀i∈I,∀K:Set (X (d+1)),IsCompact K→(volume.withDensity (w i)) K<⊤)
    {e:ℝ≥0∞}(he:0<e):
    ∃δ:ℝ,0<δ∧∀i∈I,eLpNorm (fun x=>(δ:ℂ)*waveletReference T x)
      (ENNReal.ofReal (p i)) (volume.withDensity (w i))<e:=by
  have hSmall:∀ᶠ l:ℕ in atTop,∀i∈I,
      eLpNorm (fun x=>((((l:ℝ)+1)⁻¹:ℝ):ℂ)*waveletReference T x)
        (ENNReal.ofReal (p i)) (volume.withDensity (w i))<e:=by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hp':0<p i:=hp i hi
    let B:=eLpNorm (waveletReference T) (ENNReal.ofReal (p i)) (volume.withDensity (w i))
    have hBfin:B≠⊤:=by
      unfold B
      rw [waveletReference,eLpNorm_indicator_const (waveletTile_measurable T).nullMeasurableSet
        (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top]
      simp only [eNorm_one,one_mul]
      exact (ENNReal.rpow_lt_top_of_nonneg (by positivity) (tileVolume_weighted_finite T (w i) (hW i hi)).ne).ne
    have hProd:Tendsto (fun l:ℕ=>ENNReal.ofReal (((l:ℝ)+1)⁻¹)*B) atTop (𝓝 0):=by
      simpa using ENNReal.Tendsto.mul_const positive_inverse_nat_ofReal_limit (Or.inr hBfin)
    filter_upwards [hProd.eventually (gt_mem_nhds he)] with l hl
    change eLpNorm (((((l:ℝ)+1)⁻¹:ℝ):ℂ)•waveletReference T) _ _<e
    rw [eLpNorm_const_smul]
    rw [←ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (by positivity:0≤((l:ℝ)+1)⁻¹)]
    exact hl
  obtain ⟨l,hl⟩:=hSmall.exists
  exact ⟨((l:ℝ)+1)⁻¹,by positivity,hl⟩

/-- The actual norm triangle assembly in a single weighted Lᵖ. -/
lemma weighted_three_error {μ:Measure (X (d+1))}{p:ℝ≥0∞}(hp:1≤p)
    (f f0 h ψ:X (d+1)→ℂ)(δ:ℝ){ε:ℝ}(hε:0<ε)
    (hTr:eLpNorm (fun x=>f x-f0 x) p μ<ENNReal.ofReal (ε/3))
    (hEd:eLpNorm (fun x=>f0 x-h x) p μ<ENNReal.ofReal (ε/3))
    (hRef:eLpNorm (fun x=>(δ:ℂ)*ψ x) p μ<ENNReal.ofReal (ε/3)):
    eLpNorm (fun x=>h x+(δ:ℂ)*ψ x-f x) p μ<ENNReal.ofReal ε:=by
  let e:=ENNReal.ofReal (ε/3)
  have hFn:(fun x=>h x+(δ:ℂ)*ψ x-f x)=
      (fun x=>(δ:ℂ)*ψ x)+(-(fun x=>f0 x-h x)+(-(fun x=>f x-f0 x))):=by
    funext x
    simp only [Pi.add_apply,Pi.neg_apply]
    ring
  rw [hFn]
  refine (eLpNorm_add_le hp).trans_lt ?_
  refine (add_le_add_right (eLpNorm_add_le hp) _).trans_lt ?_
  rw [eLpNorm_neg,eLpNorm_neg]
  have hThree:e+(e+e)=ENNReal.ofReal ε:=by
    unfold e
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [←hThree]
  exact ENNReal.add_lt_add hRef (ENNReal.add_lt_add hEd hTr)
end
end R157
