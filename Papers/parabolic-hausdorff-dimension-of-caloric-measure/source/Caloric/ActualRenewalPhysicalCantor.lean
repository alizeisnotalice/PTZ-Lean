import Caloric.ActualRenewalNormalizedLabelKernel
import Caloric.ActualCantorLabelGeometry

/-! The original physical Cantor carrier and its literal digit
prefix groups coincide with the rescaled analytic Lemma7 carrier
and labels under the actual youngest-window spatial scaling.
The primary ActualCantorLabel dependency must first be verified
in its own lane. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 950000

def renewalPhysicalCantor (ρ:ℝ):Set (Spatial 1):=
  renewalScalarPoint '' absorbingCantor ((1/2:ℝ)^18) ρ

def renewalPhysicalCantorGroup {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):Set (Spatial 1):=
  renewalScalarPoint '' cantorPiece ((1/2:ℝ)^18) ρ e

theorem renewalScalarPoint_coordinate (x:ℝ):(renewalScalarPoint x) 0=x:=rfl

theorem renewalScalarPoint_coord_inverse (x:Spatial 1):renewalScalarPoint (x 0)=x:=by
  ext i
  fin_cases i
  rfl

theorem renewalScalarPoint_image_coord (A:Set ℝ)(x:Spatial 1):
    x∈renewalScalarPoint '' A↔x 0∈A:=by
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨x 0,hx,renewalScalarPoint_coord_inverse x⟩

theorem renewalPhysicalCantor_compact {ρ:ℝ}(hρ:0≤ρ)(hρ1:ρ<1):
    IsCompact (renewalPhysicalCantor ρ):=
  (absorbingCantor_compact _ hρ hρ1).image renewalScalarPoint_continuous

theorem renewalPhysicalCantor_nonempty (ρ:ℝ):(renewalPhysicalCantor ρ).Nonempty:=
  (absorbingCantor_nonempty _ _).image _

theorem renewalPhysicalCantorGroup_compact {k:ℕ}{ρ:ℝ}(hρ:0≤ρ)(hρ1:ρ<1)(e:Fin k→Bool):
    IsCompact (renewalPhysicalCantorGroup ρ e):=
  (cantorPiece_compact hρ hρ1 e).image renewalScalarPoint_continuous

theorem renewalPhysicalCantorGroup_nonempty {k:ℕ}(ρ:ℝ)(e:Fin k→Bool):
    (renewalPhysicalCantorGroup ρ e).Nonempty:=
  (cantorPiece_nonempty e).image _

theorem renewalPhysicalCantor_partition {k:ℕ}(ρ:ℝ):
    renewalPhysicalCantor ρ=⋃e:Fin k→Bool,renewalPhysicalCantorGroup ρ e:=by
  ext x
  unfold renewalPhysicalCantor renewalPhysicalCantorGroup
  rw [renewalScalarPoint_image_coord,mem_iUnion]
  simp_rw [renewalScalarPoint_image_coord]
  unfold absorbingCantor cantorPiece
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨fun i=>u i,⟨u,fun i=>rfl,hu⟩⟩
  · rintro ⟨e,u,_,hu⟩
    exact ⟨u,hu⟩

/-- The true physical group normalized by d with sqrt(d)=λ_k
is exactly the analytic rescaled group with the original
prefix label, including endpoints. -/
theorem renewalNormalizedCarrier_group_eq {k:ℕ}{ρ:ℝ}(hρ:0<ρ)
    {d:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^(k-1))(e:Fin k→Bool):
    renewalNormalizedCarrier d (renewalPhysicalCantorGroup ρ e)=actualSpatialGroup ρ e:=by
  let ell:ℝ:=ρ^(k-1)
  have hell:0<ell:=pow_pos hρ _
  ext x
  rw [actualSpatialGroup_coordinate e]
  change √(d:ℝ)•x∈renewalScalarPoint '' cantorPiece ((1/2:ℝ)^18) ρ e↔
    x 0∈rescaledCantorPiece ((1/2:ℝ)^18) ρ e
  rw [renewalScalarPoint_image_coord]
  change √(d:ℝ)*x 0∈cantorPiece ((1/2:ℝ)^18) ρ e↔_
  rw [hd]
  change ell*x 0∈cantorPiece ((1/2:ℝ)^18) ρ e↔_
  unfold rescaledCantorPiece
  constructor
  · intro h
    exact ⟨ell*x 0,h,by change (ell*x 0)/ell=x 0;field_simp [hell.ne']⟩
  · rintro ⟨y,hy,he⟩
    have he':y=ell*x 0:=by change y/ell=x 0 at he;field_simp [hell.ne'] at he;nlinarith
    rwa [←he']

/-- The original carrier remains the same at every level; only
its normalized coordinates and finite group partition change. -/
theorem renewalNormalizedCarrier_cantor_eq {k:ℕ}{ρ:ℝ}(hρ:0<ρ)
    {d:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^(k-1)):
    renewalNormalizedCarrier d (renewalPhysicalCantor ρ)=actualRescaledCantor ρ k:=by
  rw [renewalPhysicalCantor_partition (k:=k)]
  unfold actualRescaledCantor
  ext x
  change √(d:ℝ)•x∈(⋃e:Fin k→Bool,renewalPhysicalCantorGroup ρ e)↔_
  rw [mem_iUnion,mem_iUnion]
  apply exists_congr
  intro e
  change x∈renewalNormalizedCarrier d (renewalPhysicalCantorGroup ρ e)↔x∈actualSpatialGroup ρ e
  rw [renewalNormalizedCarrier_group_eq hρ hd e]

theorem renewalPhysicalCantorGroup_pairwise_disjoint {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^(k-1)):
    Pairwise (Disjoint on renewalPhysicalCantorGroup (k:=k) ρ):=by
  have hD:0<d:=by
    by_contra! hn
    have he:d=0:=le_antisymm hn bot_le
    rw [he,NNReal.coe_zero,sqrt_zero] at hd
    exact (pow_pos hρ (k-1)).ne' hd.symm
  intro e f hef
  rw [Function.onFun,Set.disjoint_left]
  intro x hx hy
  let y:Spatial 1:=(Real.sqrt (d:ℝ))⁻¹•x
  have hS:Real.sqrt (d:ℝ)≠0:=ne_of_gt (sqrt_pos.2 hD)
  have he:√(d:ℝ)•y=x:=by unfold y;rw [smul_smul,mul_inv_cancel₀ hS,one_smul]
  have hX:y∈actualSpatialGroup ρ e:=by
    rw [←renewalNormalizedCarrier_group_eq hρ hd e]
    change √(d:ℝ)•y∈renewalPhysicalCantorGroup ρ e
    rwa [he]
  have hY:y∈actualSpatialGroup ρ f:=by
    rw [←renewalNormalizedCarrier_group_eq hρ hd f]
    change √(d:ℝ)•y∈renewalPhysicalCantorGroup ρ f
    rwa [he]
  exact Set.disjoint_left.mp (actualSpatialGroup_pairwise_disjoint hρ hρ3 hef) hX hY

def renewalPhysicalCantorLabel {k:ℕ}(ρ:ℝ)(d:ℝ≥0)(x:ℝ):Fin k→Bool:=
  actualSpatialLabel ρ ((√(d:ℝ))⁻¹•renewalScalarPoint x)

theorem renewalPhysicalCantorLabel_measurable {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)(d:ℝ≥0):
    Measurable (renewalPhysicalCantorLabel (k:=k) ρ d):=
  (actualSpatialLabel_measurable hρ hρ3).comp
    ((continuous_id.const_smul ((√(d:ℝ))⁻¹)).measurable.comp renewalScalarPoint_continuous.measurable)

theorem renewalPhysicalCantorLabel_eq {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    {d:ℝ≥0}(hd:Real.sqrt (d:ℝ)=ρ^(k-1))(e:Fin k→Bool){x:ℝ}
    (hx:renewalScalarPoint x∈renewalPhysicalCantorGroup ρ e):
    renewalPhysicalCantorLabel ρ d x=e:=by
  have hS:√(d:ℝ)≠0:=by rw [hd];exact (pow_pos hρ _).ne'
  apply actualSpatialLabel_eq hρ hρ3
  rw [←renewalNormalizedCarrier_group_eq hρ hd e]
  change √(d:ℝ)•((√(d:ℝ))⁻¹•renewalScalarPoint x)∈renewalPhysicalCantorGroup ρ e
  rwa [smul_smul,mul_inv_cancel₀ hS,one_smul]

/-- Actual source physical time scale is ρ^(2(k-1)), where
the source's exponent M yields B=2^(2M), not B=2M. -/
theorem renewalSourceYoungestSqrt (M n:ℕ):
    Real.sqrt (renewalYoungestLength (2^(2*M)) 1 n:ℝ)=((2:ℝ)⁻¹^M)^n:=by
  rw [renewalYoungestLength_coe (by positivity) (by norm_num :0<(1:ℝ≥0)) n]
  unfold renewalListScale anchorRad
  push_cast
  rw [one_mul]
  have hBase:((2:ℝ)^(2*M))⁻¹=((2:ℝ)⁻¹)^(2*M):=(inv_pow _ _).symm
  have he:(((2:ℝ)^(2*M))⁻¹)^n=((((2:ℝ)⁻¹)^M)^n)^2:=by
    rw [hBase,←pow_mul,←pow_mul,←pow_mul]
    congr 1
    ring
  rw [he,sqrt_sq (by positivity)]

end Caloric.Actual
