import Caloric.ActualUnitSurvivorDensity

/-! Literal survivor intensity bound from full-past unit injection.
All label location laws are measurable probability kernels; actual
path survival and source timing are integrated before estimating. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset Metric

def totalUnitSurvivorDensity {k:ℕ}(a:ℝ)(opened:Set ℝ)(κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(y:Spatial 1):ℝ≥0∞ :=
  ∑e,unitInjectionDensity a opened (κ e) hΩ y

def literalDelayEnvelope (L:ℝ)(C:Set (Spatial 1))(y:Spatial 1)(D:ℝ):ℝ≥0∞:=
  if 0<D then if D≤1 then ENNReal.ofReal (4*D^(-1/2:ℝ)) else
    ENNReal.ofReal (2^42*L^2*(1+infDist y C)^(3/4:ℝ)*D^(-19/16:ℝ)) else 0

lemma literalDelayEnvelope_measurable (L:ℝ)(C:Set (Spatial 1))(y:Spatial 1):Measurable (literalDelayEnvelope L C y) := by
  unfold literalDelayEnvelope
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (ENNReal.measurable_ofReal.comp (by fun_prop)) (ENNReal.measurable_ofReal.comp (by fun_prop))) measurable_const

lemma literalDelayEnvelope_integral_bound {L:ℝ}(hL:1≤L)(C:Set (Spatial 1))(y:Spatial 1):
    (∫⁻D in Ioi (0:ℝ),literalDelayEnvelope L C y D)≤ENNReal.ofReal (2^48*L^2*(1+infDist y C)^(3/4:ℝ)) := by
  let A:ℝ:=2^42*L^2*(1+infDist y C)^(3/4:ℝ)
  have hδ:0≤ infDist y C:=infDist_nonneg
  have hA:0≤A:=by unfold A;positivity
  have he:Set.Ioi (0:ℝ)=Set.Ioc 0 1∪Set.Ioi 1:=by
    ext D
    simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioc]
    constructor
    · intro h; rcases le_or_gt D 1 with h1|h1
      · exact Or.inl ⟨h,h1⟩
      · exact Or.inr h1
    · rintro (h|h)
      · exact h.1
      · exact zero_lt_one.trans h
  have hDis:Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := by
    rw [Set.disjoint_left];intro z hz h; exact not_lt_of_ge hz.2 h
  rw [he,lintegral_union measurableSet_Ioi hDis]
  have hE:(∫⁻D in Ioc (0:ℝ) 1,literalDelayEnvelope L C y D)=8 := by
    have hEq:(literalDelayEnvelope L C y)=ᵐ[volume.restrict (Ioc (0:ℝ) 1)]
        (fun D=>ENNReal.ofReal (4:ℝ)*ENNReal.ofReal (D^(-1/2:ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with D hD
      unfold literalDelayEnvelope
      rw [if_pos hD.1,if_pos hD.2,ENNReal.ofReal_mul (by norm_num)]
    have hm : Measurable (fun D:ℝ=>ENNReal.ofReal (D^(-1/2:ℝ))) := by fun_prop
    rw [lintegral_congr_ae hEq,lintegral_const_mul _ hm,actual_unit_early_power_lintegral]
    norm_num
  have hL8:(∫⁻D in Ioi (1:ℝ),literalDelayEnvelope L C y D)=ENNReal.ofReal A*(16/3) := by
    have hEq:(literalDelayEnvelope L C y)=ᵐ[volume.restrict (Ioi (1:ℝ))]
        (fun D=>ENNReal.ofReal A*ENNReal.ofReal (D^(-19/16:ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with D hD
      unfold literalDelayEnvelope
      rw [if_pos (zero_lt_one.trans hD),if_neg (not_le_of_gt hD),←ENNReal.ofReal_mul hA]
    have hm : Measurable (fun D:ℝ=>ENNReal.ofReal (D^(-19/16:ℝ))) := by fun_prop
    rw [lintegral_congr_ae hEq,lintegral_const_mul _ hm,actual_unit_late_power_lintegral]
  rw [hE,hL8,show (8:ℝ≥0∞)=ENNReal.ofReal (8:ℝ) by norm_num,show (16/3:ℝ≥0∞)=ENNReal.ofReal (16/3:ℝ) by norm_num [ENNReal.ofReal_div_of_pos],
    ←ENNReal.ofReal_mul hA,←ENNReal.ofReal_add (by norm_num) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold A
  let b:ℝ:=L^2*(1+infDist y C)^(3/4:ℝ)
  have hb:1≤b := by
    unfold b
    exact one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_rpow (by linarith [hδ]) (by norm_num))
  have hA':(2^42*L^2*(1+infDist y C)^(3/4:ℝ))=2^42*b:=by unfold b;ring
  rw [hA',show 2^48*L^2*(1+infDist y C)^(3/4:ℝ)=2^48*b by unfold b;ring]
  nlinarith

lemma literalDelayEnvelope_past_translate (a L:ℝ)(C:Set (Spatial 1))(y:Spatial 1):
    (∫⁻s in Iio a,literalDelayEnvelope L C y (a-s)∂volume)=
      ∫⁻D in Ioi (0:ℝ),literalDelayEnvelope L C y D∂volume := by
  let F (s:ℝ):=a-s
  have hP:MeasurePreserving F volume volume := by
    have h:=(measurePreserving_add_left (volume:Measure ℝ) a).comp (Measure.measurePreserving_neg (volume:Measure ℝ))
    convert h using 1
    funext s
    simp [F,sub_eq_add_neg]
  have he:F⁻¹' Ioi (0:ℝ)=Iio a:=by ext s;unfold F;simp <;> linarith
  calc
    _=∫⁻D,literalDelayEnvelope L C y D∂Measure.map F (volume.restrict (Iio a)) :=
      (lintegral_map (literalDelayEnvelope_measurable L C y) hP.measurable).symm
    _=_:=by rw [←he,←Measure.restrict_map hP.measurable measurableSet_Ioi,hP.map_eq]

/-- The actual whole-past source row density (u_a), not a separate
survivor model. It has the precise source constant 2^48. -/
theorem actual_total_unit_survivor_bound {k K N:ℕ}(hk:0<k)(hK:16≤K){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)
    (hSepρ:2*ρ≤(1/2:ℝ)^18){A:ℝ≥0}(hA:1≤A)
    (u:ℕ→ℤ→ℝ)(hSep:∀j<N,∀i l,i<l→26*(A:ℝ)*anchorRad (2*K) j≤u j l-u j i)
    (a:ℝ)(opened:Set ℝ)(hOpen:MeasurableSet opened)(κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))
    [∀e,IsMarkovKernel (κ e)](hSupp:∀e s,∀ᵐx∂κ e s,x∈actualSpatialGroup ρ e):
    let C:=actualRescaledCantor ρ k
    let hC:IsCompact C:=actualRescaledCantor_compact hρ (by norm_num at hSmall;linarith)
    let Ω:=(compactAbsorbingTarget C (2*K) A u (some N))ᶜ
    let hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) A u (some N)).isOpen_compl
    ∀ᵐy∂volume,totalUnitSurvivorDensity a opened κ hΩ y≤ENNReal.ofReal
      (2^48*(√(A:ℝ))^2*(1+infDist y C)^(3/4:ℝ)) := by
  dsimp
  let C:=actualRescaledCantor ρ k
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hC:IsCompact C:=actualRescaledCantor_compact hρ hρ1
  have hCn:C.Nonempty := by
    obtain ⟨x,hx⟩:=actualSpatialGroup_nonempty (k:=k) ρ (fun _=>false)
    exact ⟨x,mem_iUnion.mpr ⟨_,hx⟩⟩
  let Ω:=(compactAbsorbingTarget C (2*K) A u (some N))ᶜ
  have hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) A u (some N)).isOpen_compl
  let L:=√(A:ℝ)
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤A from by exact_mod_cast hA)
  have hAE(e:Fin k→ Bool):unitInjectionDensity a opened (κ e) hΩ≤ᵐ[volume]
      unitInjectionEnvelope a L C opened (κ e) :=
    actual_unitInjection_density_envelope hK hA u hSep hC hCn a opened hOpen (κ e)
      (fun s=>(hSupp e s).mono (fun x hx=>mem_iUnion.mpr ⟨e,hx⟩))
  filter_upwards [ae_all_iff.mpr hAE] with y hy
  unfold totalUnitSurvivorDensity
  apply (sum_le_sum (fun e _=>hy e)).trans
  unfold unitInjectionEnvelope unitInjectionInput
  have hF(e:Fin k→ Bool):Measurable (fun p:UnitInputState=>literalSurvivorMajorant L C (a-p.1) p.2 y) :=
    (literalSurvivorMajorant_measurable L C).comp ((measurable_const.sub measurable_fst).prodMk (measurable_snd.prodMk measurable_const))
  simp_rw [Measure.lintegral_compProd (hF (fun _=>false))]
  rw [←lintegral_finsetSum]
  have hB:∀ᵐs∂volume.restrict (Iio a∩opened),
      (∑e,∫⁻x,literalSurvivorMajorant L C (a-s) x y∂κ e s)≤literalDelayEnvelope L C y (a-s) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iio.inter hOpen)] with s hs
    have hD:0<a-s:=sub_pos.2 hs.1
    unfold literalDelayEnvelope
    rw [if_pos hD]
    exact actual_survivor_mixture_at_delay hk hρ hSmall hSepρ (fun e=>κ e s) (fun e=>hSupp e s) L hL y hD
  apply (lintegral_mono_ae hB).trans
  apply (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl).trans
  rw [literalDelayEnvelope_past_translate]
  exact literalDelayEnvelope_integral_bound hL C y
  all_goals intro e he;exact (hF e).lintegral_kernel_prod_right'

end Caloric.Actual
