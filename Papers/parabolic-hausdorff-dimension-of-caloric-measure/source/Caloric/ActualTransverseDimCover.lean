import Caloric.ActualGeometricCoverDimension
import Caloric.ActualCoordinateGaugeLift
import Caloric.ActualListSourceScale

/-! True bounded Euclidean transverse grid cover at the same
dyadic geometric radii as the bad plane. The transverse grid adds
exactly n to the Hausdorff dimension upper bound. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1600000

def actualBoundedTransverse (n N:ℕ):Set (Spatial n):={x|∀j,|x j|≤N}

def sourceGridDenom (M k:ℕ):ℕ:=(2^M)^k

abbrev actualTransverseGridIndex (n N M k:ℕ):Type:=
  Fin n→Fin ((2*N+1)*sourceGridDenom M k)

def actualTransverseGridPoint {n N M k:ℕ}(e:actualTransverseGridIndex n N M k):Spatial n:=
  WithLp.toLp 2 (fun j=>((e j).val:ℝ)/(sourceGridDenom M k:ℝ)-N)

theorem sourceGridDenom_inv (M k:ℕ):
    ((sourceGridDenom M k:ℕ):ℝ)⁻¹=(contractRho M)^k:=by
  unfold sourceGridDenom contractRho
  push_cast
  simp [inv_pow]

theorem actual_transverse_grid_cover (n N M k:ℕ):
    actualBoundedTransverse n N⊆
      ⋃e:actualTransverseGridIndex n N M k,
        ball (actualTransverseGridPoint e) ((n+1:ℝ)*(contractRho M)^k):=by
  intro x hx
  let D:=sourceGridDenom M k
  have hD:0<D:=by unfold D sourceGridDenom;positivity
  let jval(i:Fin n):ℕ:=⌊(x i+N)*(D:ℝ)⌋₊
  have h0(i:Fin n):0≤(x i+N)*(D:ℝ):=
    mul_nonneg (by linarith [(abs_le.mp (hx i)).1]) (by positivity)
  have hJ(i:Fin n):jval i<(2*N+1)*D:=by
    have hJ':(jval i:ℝ)≤(x i+N)*(D:ℝ):=Nat.floor_le (h0 i)
    have hP:(jval i:ℝ)≤(2*(N:ℝ))*(D:ℝ):=hJ'.trans
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hx i)).2]) (by positivity))
    have hR:(jval i:ℝ)<(2*(N:ℝ)+1)*(D:ℝ):=by linarith [show 0<(D:ℝ) by positivity]
    exact_mod_cast hR
  let e:actualTransverseGridIndex n N M k:=fun i=>⟨jval i,hJ i⟩
  let y:=actualTransverseGridPoint e
  have hCoord(i:Fin n):|x i-y i|≤(contractRho M)^k:=by
    have hL:=Nat.floor_le (h0 i)
    have hU:=Nat.lt_floor_add_one ((x i+N)*(D:ℝ))
    have hD':0<(D:ℝ):=by positivity
    change |x i-((jval i:ℝ)/(D:ℝ)-(N:ℝ))|≤_
    rw [←sourceGridDenom_inv]
    change _≤(D:ℝ)⁻¹
    have hL':0≤x i-(jval i:ℝ)/(D:ℝ)+N:=by
      have h:=(div_le_iff₀ hD').2 hL
      linarith
    rw [show x i-((jval i:ℝ)/(D:ℝ)-N)=x i-(jval i:ℝ)/(D:ℝ)+N by ring,
      abs_of_nonneg hL']
    apply le_of_lt
    rw [←one_div]
    apply (lt_div_iff₀ hD').2
    field_simp [hD'.ne']
    change (x i+N)*(D:ℝ)<(jval i:ℝ)+1 at hU
    nlinarith only [hU]
  have hρ:0<contractRho M:=by unfold contractRho;positivity
  have hNorm:‖x-y‖^2≤(n:ℝ)*((contractRho M)^k)^2:=by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs]
    calc
      _≤∑i:Fin n,((contractRho M)^k)^2:=Finset.sum_le_sum fun i _=>by
        gcongr
        exact hCoord i
      _=_:=by simp
  refine mem_iUnion.2 ⟨e,?_⟩
  change dist x y<(n+1:ℝ)*(contractRho M)^k
  rw [dist_eq_norm]
  have hP:=pow_pos hρ k
  have hn2:(n:ℝ)<((n:ℝ)+1)^2:=by nlinarith [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  by_contra! hh
  have hH:((n+1:ℝ)*(contractRho M)^k)^2≤‖x-y‖^2:=by gcongr
  have hStrict:(n:ℝ)*((contractRho M)^k)^2<((n:ℝ)+1)^2*((contractRho M)^k)^2:=
    mul_lt_mul_of_pos_right hn2 (sq_pos_of_pos hP)
  nlinarith

theorem actual_transverse_grid_card (n N M k:ℕ):
    (Fintype.card (actualTransverseGridIndex n N M k):ℝ)=
      ((2*N+1:ℕ):ℝ)^n*((2:ℝ)^(M*n))^k:=by
  unfold actualTransverseGridIndex sourceGridDenom
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  rw [mul_pow]
  congr 1
  simp only [←pow_mul]
  congr 1
  ring

theorem actualCoordinateMerge_lipschitz {n:ℕ}(i:Fin (n+1)):
    LipschitzWith 2 (actualCoordinateMerge i):=by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [parabolic_dist]
  have hN:‖(actualCoordinateMerge i z).1-(actualCoordinateMerge i w).1‖^2=
      |z.1.1 0-w.1.1 0|^2+‖z.2-w.2‖^2:=by
    rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,i.sum_univ_succAbove]
    simp [actualCoordinateMerge,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,Real.norm_eq_abs]
  have hP:|z.1.1 0-w.1.1 0|≤dist z w:=by
    rw [Prod.dist_eq,parabolic_dist]
    exact (PiLp.norm_apply_le (z.1.1-w.1.1) 0).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hF:‖z.2-w.2‖≤dist z w:=by rw [Prod.dist_eq,dist_eq_norm z.2 w.2];exact le_max_right _ _
  apply max_le
  · have hP2:|z.1.1 0-w.1.1 0|^2≤(dist z w)^2:=by gcongr
    have hF2:‖z.2-w.2‖^2≤(dist z w)^2:=by gcongr
    change _≤2*dist z w
    by_contra! hh
    have hSq:(2*dist z w)^2<‖(actualCoordinateMerge i z).1-(actualCoordinateMerge i w).1‖^2:=by gcongr
    nlinarith [sq_nonneg (dist z w)]
  · change √|timeValue z.1.2-timeValue w.1.2|≤2*dist z w
    have h:√|timeValue z.1.2-timeValue w.1.2|≤dist z w:=by
      rw [Prod.dist_eq,parabolic_dist]
      exact (le_max_right _ _).trans (le_max_left _ _)
    linarith [dist_nonneg (x:=z) (y:=w)]

end Caloric.Actual
