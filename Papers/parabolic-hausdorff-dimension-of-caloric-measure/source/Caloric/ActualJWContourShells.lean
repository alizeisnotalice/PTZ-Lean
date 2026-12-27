import Caloric.ActualJWContourChart
import Caloric.ActualJWContourSelection
/-! Actual stopped disk/other-disks decomposition in the physical
complex plane. True finite annulus separation gives the far
distance ≥2ℓ≥4r, true stopped linear growth controls every shell,
and the fixed common shell count N+2 is sufficient for all active
disks in the original mesh. No assumed measure transport.
Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman JWGridSquare
namespace JWStoppingState
variable {N k:ℕ}{O A:Finset (JWGridSquare N)}

def contourCarrier (C:JWStoppingState N k O A)(b:ℂ):Set ℂ:=
  contourChart N b '' C.actualObstacle

def contourLaw (C:JWStoppingState N k O A)(b:ℂ):Measure ℂ:=
  Measure.map (contourChart N b) C.actualStateLaw

def contourCenter (b:ℂ)(P:JWGridSquare N):ℂ:=contourChart N b P.center
def contourRadius (C:JWStoppingState N k O A)(P:JWGridSquare N):ℝ:=
  physicalMesh N*C.radius P

def contourDisk (C:JWStoppingState N k O A)(b:ℂ)(P:JWGridSquare N):Set ℂ:=
  closedBall (contourCenter b P) (C.contourRadius P)

def contourOthers (C:JWStoppingState N k O A)(b:ℂ)(P:JWGridSquare N):Set ℂ:=
  ⋃Q∈C.active.erase P,C.contourDisk b Q

theorem contourDisk_eq_image (C:JWStoppingState N k O A)(b:ℂ)(P:JWGridSquare N):
    C.contourDisk b P=contourChart N b '' P.actualDisk (C.radius P):=
  (contourChart_disk N b P (C.radius P)).symm

theorem contourCarrier_eq (C:JWStoppingState N k O A)(b:ℂ):
    C.contourCarrier b=⋃P∈C.active,C.contourDisk b P:=by
  unfold contourCarrier
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hPa,hxP⟩:=Set.mem_iUnion.mp hP
    exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
      ⟨hPa,by rw [C.contourDisk_eq_image];exact mem_image_of_mem _ hxP⟩⟩
  · intro hz
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hz
    obtain ⟨hPa,hzP⟩:=Set.mem_iUnion.mp hP
    rw [C.contourDisk_eq_image] at hzP
    obtain ⟨x,hx,rfl⟩:=hzP
    exact mem_image_of_mem _ (C.active_actualDisk_subset hPa hx)

theorem contourCarrier_compact (C:JWStoppingState N k O A)(b:ℂ):
    IsCompact (C.contourCarrier b):=C.actualObstacle_compact.image (contourChart N b).continuous

theorem contourOthers_compact (C:JWStoppingState N k O A)(b:ℂ)(P:JWGridSquare N):
    IsCompact (C.contourOthers b P):=
  (C.active.erase P).finite_toSet.isCompact_biUnion (fun Q _=>isCompact_closedBall _ _)

theorem contourDisk_subset (C:JWStoppingState N k O A)(b:ℂ)
    {P:JWGridSquare N}(hP:P∈C.active):
    C.contourDisk b P⊆C.contourCarrier b:=by
  rw [C.contourCarrier_eq b]
  exact fun z hz=>Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨hP,hz⟩⟩

theorem contourOthers_subset (C:JWStoppingState N k O A)(b:ℂ)(P:JWGridSquare N):
    C.contourOthers b P⊆C.contourCarrier b:=by
  intro z hz
  obtain ⟨Q,hQ⟩:=Set.mem_iUnion.mp hz
  obtain ⟨hQa,hzQ⟩:=Set.mem_iUnion.mp hQ
  exact C.contourDisk_subset b (Finset.mem_erase.mp hQa).2 hzQ

theorem contourCarrier_partition (C:JWStoppingState N k O A)(b:ℂ)
    {P:JWGridSquare N}(hP:P∈C.active):
    C.contourCarrier b=C.contourDisk b P∪C.contourOthers b P:=by
  apply le_antisymm
  · rw [C.contourCarrier_eq b]
    intro z hz
    obtain ⟨Q,hQ⟩:=Set.mem_iUnion.mp hz
    obtain ⟨hQa,hzQ⟩:=Set.mem_iUnion.mp hQ
    by_cases he:Q=P
    · subst Q;exact Or.inl hzQ
    · exact Or.inr (Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨he,hQa⟩,hzQ⟩⟩)
  · exact union_subset (C.contourDisk_subset b hP) (C.contourOthers_subset b P)

theorem contourRadius_bounds (C:JWStoppingState N k O A)
    {P:JWGridSquare N}(hP:P∈C.active):
    0<C.contourRadius P∧C.contourRadius P<P.side/2:=by
  refine ⟨mul_pos (physicalMesh_pos N) (C.positive_radius P hP),?_⟩
  unfold contourRadius side
  have h:=mul_lt_mul_of_pos_left (C.small_radius P hP) (physicalMesh_pos N)
  nlinarith

theorem contourDisks_disjoint (C:JWStoppingState N k O A)(b:ℂ)
    {P Q:JWGridSquare N}(hP:P∈C.active)(hQ:Q∈C.active)(hne:P≠Q):
    Disjoint (C.contourDisk b P) (C.contourDisk b Q):=by
  rw [C.contourDisk_eq_image,C.contourDisk_eq_image]
  apply Set.disjoint_image_of_injective (contourChart N b).injective
  exact ((C.annuli P hP Q hQ hne).mono_left
    ((actualDisk_subset_cell (C.small_radius P hP)).trans (cell_subset_expanded P k))).mono_right
    (actualDisk_subset_cell (C.small_radius Q hQ))

theorem contourDisk_Others_disjoint (C:JWStoppingState N k O A)(b:ℂ)
    {P:JWGridSquare N}(hP:P∈C.active):
    Disjoint (C.contourDisk b P) (C.contourOthers b P):=by
  apply Set.disjoint_left.mpr
  intro z hz hzJ
  obtain ⟨Q,hQ⟩:=Set.mem_iUnion.mp hzJ
  obtain ⟨hQa,hzQ⟩:=Set.mem_iUnion.mp hQ
  obtain ⟨hne,hQ'⟩:=Finset.mem_erase.mp hQa
  exact Set.disjoint_left.mp (C.contourDisks_disjoint b hP hQ' hne.symm) hz hzQ

theorem contourOthers_far (C:JWStoppingState N k O A)(b:ℂ)
    {P:JWGridSquare N}(hP:P∈C.active)(hk:2≤k):
    ∀z∈C.contourOthers b P,2*P.side≤dist z (contourCenter b P):=by
  intro z hzJ
  obtain ⟨Q,hQ⟩:=Set.mem_iUnion.mp hzJ
  obtain ⟨hQa,hzQ⟩:=Set.mem_iUnion.mp hQ
  obtain ⟨hne,hQ'⟩:=Finset.mem_erase.mp hQa
  rw [C.contourDisk_eq_image] at hzQ
  obtain ⟨x,hx,rfl⟩:=hzQ
  have hOut:x∉P.expanded k:=fun hxP=>Set.disjoint_left.mp
    (C.annuli P hP Q hQ' hne.symm) hxP (actualDisk_subset_cell (C.small_radius Q hQ') hx)
  have hh:=P.outside_expanded_physical_far k hOut
  change _≤dist (contourChart N b x) (contourChart N b P.center)
  rw [contourChart_apply,contourChart_apply,dist_sub_right,diskCoordinate.isometry.dist_eq]
  have hkr:(2:ℝ)≤(k:ℝ):=by exact_mod_cast hk
  have hkk:(2:ℝ)≤(k:ℝ)+1/2:=by linarith
  exact (mul_le_mul_of_nonneg_right hkk P.side_pos.le).trans hh

theorem center_mem_cell (P:JWGridSquare N):P.center∈P.cell:=by
  intro i
  have h:0<(P.unitSide:ℝ):=by exact_mod_cast P.unitSide_pos
  simp [cell,expanded,JWGridSquare.center]
  push_cast
  constructor <;> nlinarith

theorem contourLaw_measure_disk (C:JWStoppingState N k O A)(b:ℂ)
    {P:JWGridSquare N}(hP:P∈C.active):
    C.contourLaw b (C.contourDisk b P)=C.actualStateLaw P.cell:=by
  rw [C.contourDisk_eq_image,contourLaw,contourChart_measure_image N b _
    (P.actualDisk_isCompact _).measurableSet]
  exact (C.actualStateLaw_disk_mass hP).symm

theorem contourLaw_growth
    (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty){M:ℝ}(hM:1≤M)
    (hGrowth:∀P∈C.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
      C.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))
    {P:JWGridSquare N}(hP:P∈C.active){t:ℝ}(ht:P.side≤t):
    (C.contourLaw b).real (ball (contourCenter b P) t)≤18*M*t:=by
  letI:=C.actualStateLaw_probability hNe
  have hm:=physicalMesh_pos N
  have hT:(P.unitSide:ℝ)≤t/physicalMesh N:=(le_div_iff₀ hm).mpr (by simpa [side] using ht)
  have h:=hGrowth P hP P.center (center_mem_cell P) (t/physicalMesh N) hT
  unfold contourLaw contourCenter Measure.real
  rw [Measure.map_apply (contourChart N b).continuous.measurable measurableSet_ball,
    contourChart_ball_preimage]
  rw [div_mul_cancel₀ _ hm.ne'] at h
  have hPos:0≤18*M*t:=mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (P.side_pos.le.trans ht)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal hPos)

theorem stopped_shell_count_lower {P:JWGridSquare N}:
    (4:ℝ)≤(2:ℝ)^(N+2)*(2*P.side):=by
  have hI:1≤(P.unitSide:ℝ):=by exact_mod_cast (show (1:ℤ)≤P.unitSide by have:=P.unitSide_pos;omega)
  have h:=physicalMesh_mul_top N
  unfold side
  calc
    4≤8*(P.unitSide:ℝ):=by linarith
    _=(physicalMesh N*(2:ℝ)^N)*(8*(P.unitSide:ℝ)):=by rw [h,one_mul]
    _=(2:ℝ)^(N+2)*(2*((P.unitSide:ℝ)*physicalMesh N)):=by rw [pow_add];norm_num <;> ring

theorem contourLaw_shell_data
    (C:JWStoppingState N k O A)(b:ℂ)
    (hNe:C.active.Nonempty){M:ℝ}(hM:1≤M)(hk:2≤k)
    (hGrowth:∀P∈C.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
      C.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))
    (hBound:C.contourCarrier b⊆closedBall (0:ℂ) (1/2:ℝ))
    {P:JWGridSquare N}(hP:P∈C.active):
    let μ:=C.contourLaw b
    let K:=C.contourDisk b P
    let J:=C.contourOthers b P
    let c:=contourCenter b P
    let r:=C.contourRadius P
    let D:=2*P.side
    let L:=N+2
    (IsCompact K∧IsCompact J∧Disjoint K J)∧
    (0<r∧4*r≤D)∧
    (∀z∈K,‖z-c‖≤r)∧
    (μ K).toReal≤18*M*P.side∧
    (∀z∈J,D≤dist z c∧dist z c<(2:ℝ)^L*D)∧
    (∀j<L,(μ.restrict J).real (ball c ((2:ℝ)^(j+1)*D))≤
      (18*M)*((2:ℝ)^(j+1)*D)):=by
  let μ:=C.contourLaw b
  let K:=C.contourDisk b P
  let J:=C.contourOthers b P
  let c:=contourCenter b P
  let r:=C.contourRadius P
  let D:=2*P.side
  let L:=N+2
  have hr:=C.contourRadius_bounds hP
  have hD:0<D:=mul_pos (by norm_num) P.side_pos
  have hMμ:IsProbabilityMeasure μ:=by
    letI:=C.actualStateLaw_probability hNe
    exact (Measure.isProbabilityMeasure_map_iff
      (contourChart N b).continuous.measurable.aemeasurable).mpr inferInstance
  letI:=hMμ
  have hK:K=closedBall c r:=rfl
  have hc:c∈K:=by rw [hK];exact mem_closedBall_self hr.1.le
  have hcBound:‖c‖≤1/2:=by
    simpa [mem_closedBall,dist_zero_right] using hBound (C.contourDisk_subset b hP hc)
  refine ⟨⟨isCompact_closedBall _ _,C.contourOthers_compact b P,C.contourDisk_Others_disjoint b hP⟩,
    ⟨hr.1,by linarith [hr.2]⟩,?_,?_,?_,?_⟩
  · intro z hz
    simpa [dist_eq_norm] using mem_closedBall.mp hz
  · have hSub:K⊆ball c P.side:=closedBall_subset_ball (by linarith [P.side_pos,hr.2])
    have hMono:=ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hSub)
    exact hMono.trans (C.contourLaw_growth b hNe hM hGrowth hP le_rfl)
  · intro z hz
    refine ⟨C.contourOthers_far b hP hk z hz,?_⟩
    have hZ:‖z‖≤1/2:=by
      simpa [mem_closedBall,dist_zero_right] using hBound (C.contourOthers_subset b P hz)
    have hDist:dist z c≤1:=by rw [dist_eq_norm];linarith [norm_sub_le z c]
    exact hDist.trans_lt ((by norm_num: (1:ℝ)<4).trans_le (stopped_shell_count_lower (P:=P)))
  · intro j hj
    let t:ℝ:=(2:ℝ)^(j+1)*D
    have ht:P.side≤t:=by
      have hPow:1≤(2:ℝ)^(j+1):=one_le_pow₀ (by norm_num)
      have hh:=mul_le_mul_of_nonneg_right hPow hD.le
      dsimp [D,t] at hh ⊢
      nlinarith [P.side_pos]
    have hMono:((μ.restrict J).real (ball c t))≤μ.real (ball c t):=
      ENNReal.toReal_mono (measure_ne_top μ _) ((Measure.le_iff.mp
        (Measure.restrict_le_self:μ.restrict J≤μ)) _ measurableSet_ball)
    exact hMono.trans (C.contourLaw_growth b hNe hM hGrowth hP ht)

end JWStoppingState
#print axioms JWStoppingState.contourCarrier_partition
#print axioms JWStoppingState.contourDisks_disjoint
#print axioms JWStoppingState.contourLaw_measure_disk
#print axioms JWStoppingState.contourLaw_growth
#print axioms JWStoppingState.contourLaw_shell_data
end Caloric.Actual
