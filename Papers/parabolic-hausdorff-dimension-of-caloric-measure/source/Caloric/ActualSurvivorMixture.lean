import Caloric.ActualKilledTransition
import Caloric.ActualSpatialGaussianLarge
import Caloric.ActualSpatialGaussianSmall
import Caloric.ActualCantorNull
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Actual arbitrary location probability mixtures in compact Cantor
groups. Maxima are taken at a fixed endpoint and duration only; no
unproved measurable selection across time is used. The exact elapsed
power integrals supply the genuine incoming-unit survivor bounds. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

lemma cantorPiece_compact {k:ℕ}{b ρ:ℝ}(hρ:0≤ρ)(hρ1:ρ<1)(e:Fin k→Bool) : IsCompact (cantorPiece b ρ e) := by
  unfold cantorPiece
  have hClosed:IsClosed {u:BinaryStream|∀i:Fin k,u i=e i} := by
    have he:{u:BinaryStream|∀i:Fin k,u i=e i}=⋂i:Fin k,{u:BinaryStream|u i=e i}:=by ext u;simp
    rw [he]
    exact isClosed_iInter fun i=>isClosed_eq (continuous_apply (i:ℕ)) continuous_const
  exact hClosed.isCompact.image (cantorValue_continuous b hρ hρ1)

lemma cantorPiece_nonempty {k:ℕ}{b ρ:ℝ}(e:Fin k→Bool): (cantorPiece b ρ e).Nonempty := by
  let u:BinaryStream:=fun i=>if h:i<k then e ⟨i,h⟩ else false
  refine ⟨cantorValue b ρ u,u,?_ ,rfl⟩
  intro i
  simp [u,i.isLt]

lemma rescaledCantorPiece_compact {k:ℕ}{b ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(e:Fin k→Bool) :
    IsCompact (rescaledCantorPiece b ρ e) := by
  unfold rescaledCantorPiece
  exact (cantorPiece_compact hρ.le hρ1 e).image (continuous_id.div_const _)

lemma rescaledCantorPiece_nonempty {k:ℕ}{b ρ:ℝ}(e:Fin k→Bool) :
    (rescaledCantorPiece b ρ e).Nonempty := by
  unfold rescaledCantorPiece
  exact (cantorPiece_nonempty e).image _

def actualSpatialGroup {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):Set (Spatial 1) :=
  (fun x:ℝ=>(lineSpaceTime x).1) '' rescaledCantorPiece ((1/2:ℝ)^18) ρ e

def actualRescaledCantor (ρ:ℝ)(k:ℕ):Set (Spatial 1):=⋃e:Fin k→Bool,actualSpatialGroup ρ e

lemma actualSpatialGroup_compact {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1)(e:Fin k→Bool):
    IsCompact (actualSpatialGroup ρ e):= by
  apply (rescaledCantorPiece_compact hρ hρ1 e).image
  change Continuous (fun t:ℝ=>spatialOneScalarEquiv.symm t)
  exact spatialOneScalarEquiv.symm.continuous

lemma actualSpatialGroup_nonempty {k:ℕ}(ρ:ℝ)(e:Fin k→Bool): (actualSpatialGroup ρ e).Nonempty :=
  (rescaledCantorPiece_nonempty e).image _

lemma actualSpatialGroup_coordinate {k:ℕ}{ρ:ℝ}(e:Fin k→Bool){x:Spatial 1}:
    x∈actualSpatialGroup ρ e↔x 0∈rescaledCantorPiece ((1/2:ℝ)^18) ρ e := by
  constructor
  · rintro ⟨y,hy,rfl⟩;simpa [lineSpaceTime_coord] using hy
  · intro hx
    refine ⟨x 0,hx,?_⟩
    exact spatial_one_coord_injective (lineSpaceTime_coord (x 0))

lemma actualRescaledCantor_compact {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):
    IsCompact (actualRescaledCantor ρ k) := by
  unfold actualRescaledCantor
  exact isCompact_iUnion fun e=>actualSpatialGroup_compact hρ hρ1 e

lemma actualRescaledCantor_null {k:ℕ}(hk:0<k){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8):
    (volume:Measure (Spatial 1)) (actualRescaledCantor ρ k)=0 := by
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hGroup(e:Fin k→Bool):volume (actualSpatialGroup ρ e)=0 := by
    have hC:MeasurableSet (rescaledCantorPiece ((1/2:ℝ)^18) ρ e):=
      (rescaledCantorPiece_compact hρ hρ1 e).isClosed.measurableSet
    have he:spatialOneScalarEquiv⁻¹' rescaledCantorPiece ((1/2:ℝ)^18) ρ e=actualSpatialGroup ρ e:=by
      ext x;exact (actualSpatialGroup_coordinate e).symm
    rw [←he,←Measure.map_apply spatialOneScalarEquiv.continuous.measurable hC,spatialOneScalarEquiv_preserving.map_eq]
    exact actual_rescaled_piece_volume_zero hρ hSmall hk e
  unfold actualRescaledCantor
  exact measure_iUnion_null hGroup

/-- General actual probability-location mixture at fixed time and
endpoint. Finite group counting for every choice of points controls
the sum of integrals against arbitrary supported probabilities. -/
theorem actual_supported_probability_mixture_bound {E X:Type*}[Fintype E][TopologicalSpace X][MeasurableSpace X]
    (U:E→Set X)(hU:∀e,IsCompact (U e))(hUn:∀e,(U e).Nonempty)
    (μ:E→Measure X)[∀e,IsProbabilityMeasure (μ e)]
    (hSupp:∀e,∀ᵐx∂μ e,x∈U e)(F:X→ℝ)(hF:Continuous F)(hF0:∀x,0≤F x)
    (B:ℝ)(hBound:∀x:E→X,(∀e,x e∈U e)→(∑e,F (x e))≤B):
    (∑ e,∫⁻x,ENNReal.ofReal (F x)∂μ e)≤ENNReal.ofReal B := by
  classical
  have hMax (e:E):∃x∈U e,∀y∈U e,F y≤F x := (hU e).exists_isMaxOn (hUn e) hF.continuousOn
  choose x hx hm using hMax
  calc
    _≤∑e,ENNReal.ofReal (F (x e)) := by
      apply sum_le_sum
      intro e he
      calc
        _≤∫⁻_,ENNReal.ofReal (F (x e))∂μ e :=lintegral_mono_ae ((hSupp e).mono fun y hy=>ENNReal.ofReal_le_ofReal (hm e y hy))
        _=_:=by simp
    _≤_:=by rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>hF0 _)];exact ENNReal.ofReal_le_ofReal (hBound x hx)

lemma actual_unit_early_power_lintegral :
    (∫⁻D in Ioc (0:ℝ) 1,ENNReal.ofReal (D^(-1/2:ℝ)))=2 := by
  have hI : IntegrableOn (fun D:ℝ=>D^(-1/2:ℝ)) (Ioc 0 1) :=
    ((intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=1) (by norm_num : (-1:ℝ)< -1/2))).1
  have h0:0≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun D:ℝ=>D^(-1/2:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with D hD
    exact rpow_nonneg hD.1.le _
  rw [←ofReal_integral_eq_lintegral_ofReal hI h0,←intervalIntegral.integral_of_le (by norm_num),
    integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -1/2))]
  norm_num [Real.zero_rpow]

lemma actual_unit_late_power_lintegral :
    (∫⁻D in Ioi (1:ℝ),ENNReal.ofReal (D^(-19/16:ℝ)))=16/3 := by
  have hI:IntegrableOn (fun D:ℝ=>D^(-19/16:ℝ)) (Ioi 1):=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have h0:0≤ᵐ[volume.restrict (Ioi (1:ℝ))] (fun D:ℝ=>D^(-19/16:ℝ)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with D hD
    exact rpow_nonneg (le_trans (by norm_num : (0:ℝ)≤1) hD.le) _
  rw [←ofReal_integral_eq_lintegral_ofReal hI h0,integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
  norm_num [ENNReal.ofReal_div_of_pos]

end Caloric.Actual
