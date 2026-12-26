import R339.CSWZFurstGridGeometry
import R339.CSWZTreeDescendantUniform
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual anisotropic graph-chart change of variables: the tangential
coordinates are unchanged; only the output graph offset is expanded. -/
def slabletMap {k m:ℕ}(Δ:ℝ)(θ0:Param (k*m))(b0:Param k)(p:Param (k+m)):Param (k+m):=
  Fin.addCases (fun i=>Δ⁻¹*(coordinateProjection θ0 p i-b0 i)) (fun j=>p (Fin.natAdd k j))

lemma slabletMap_left {k m:ℕ}(Δ:ℝ)(θ0:Param (k*m))(b0:Param k)(p:Param (k+m))(i:Fin k):
    slabletMap Δ θ0 b0 p (Fin.castAdd m i)=Δ⁻¹*(coordinateProjection θ0 p i-b0 i):=by simp [slabletMap]
lemma slabletMap_right {k m:ℕ}(Δ:ℝ)(θ0:Param (k*m))(b0:Param k)(p:Param (k+m))(j:Fin m):
    slabletMap Δ θ0 b0 p (Fin.natAdd k j)=p (Fin.natAdd k j):=by simp [slabletMap]

/-- Exact induced affine map on slope/intercept parameters, source
CSWZ II §3.8, expressed in our plus graph-offset convention. -/
theorem slabletProjection_exact {k m:ℕ}(Δ:ℝ)(θ θ0:Param (k*m))(b0:Param k)(p:Param (k+m)):
    coordinateProjection (Δ⁻¹ • (θ-θ0)) (slabletMap Δ θ0 b0 p)
      = Δ⁻¹ • (coordinateProjection θ p-b0):=by
  funext i
  unfold coordinateProjection
  rw [slabletMap_left]
  simp only [slabletMap_right,coordinateProjection,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,paramEntry]
  have H:(∑j:Fin m,Δ⁻¹*(θ (finProdFinEquiv (i,j))-θ0 (finProdFinEquiv (i,j)))*p (Fin.natAdd k j))=
      Δ⁻¹*((∑j:Fin m,θ (finProdFinEquiv (i,j))*p (Fin.natAdd k j))-
        (∑j:Fin m,θ0 (finProdFinEquiv (i,j))*p (Fin.natAdd k j))):=by
    rw [mul_sub,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  -- Normalize the slope multiplication only inside the sum.
  rw [H]
  ring

lemma slabletMap_injective {k m:ℕ}{Δ:ℝ}(hΔ:0<Δ)(θ:Param (k*m))(b:Param k):
    Function.Injective (slabletMap Δ θ b):=by
  intro p q he
  have hRight:∀j:Fin m,p (Fin.natAdd k j)=q (Fin.natAdd k j):=by
    intro j
    simpa only [slabletMap_right] using congrFun he (Fin.natAdd k j)
  funext i
  refine Fin.addCases (fun a=>?_) (fun a=>hRight a) i
  have H:=congrFun he (Fin.castAdd m a)
  rw [slabletMap_left,slabletMap_left] at H
  have H':coordinateProjection θ p a-b a=coordinateProjection θ q a-b a:=(mul_left_cancel₀ (inv_ne_zero hΔ.ne')) H
  unfold coordinateProjection at H'
  simp_rw [hRight] at H'
  linarith only [H']

/-- Exact fine lattice translation and magnification. Both scale and
cell labels are actual integers, not an approximate overlap model. -/
def slabletGridShift {d:ℕ}(j n:ℕ)(g u:Lattice d):Lattice d:=
  fun i=>g i-(2:ℤ)^(j-n)*u i

lemma gridCenter_slabletShift {d j n:ℕ}(hn:n≤j)(g u:Lattice d):
    gridCenter (dyScale (j-n)) (slabletGridShift j n g u)=
      (dyScale n)⁻¹ • (gridCenter (dyScale j) g-gridCenter (dyScale n) u):=by
  have hΔ:=dyScale_pos n
  have hScale:dyScale j=dyScale n*dyScale (j-n):=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
  have hK:(2:ℝ)^(j-n)*dyScale (j-n)=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  funext i
  unfold slabletGridShift gridCenter
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  push_cast
  rw [hScale,show ((g i:ℝ)-(2:ℝ)^(j-n)*(u i:ℝ))*dyScale (j-n)=(g i:ℝ)*dyScale (j-n)-(u i:ℝ)*((2:ℝ)^(j-n)*dyScale (j-n)) by ring,hK,mul_one]
  field_simp [hΔ.ne']
  ring

lemma gridIndex_slabletShift {d j n:ℕ}(hn:n≤j)(x:Param d)(u:Lattice d):
    gridIndex (dyScale (j-n)) ((dyScale n)⁻¹ • (x-gridCenter (dyScale n) u))=
      slabletGridShift j n (gridIndex (dyScale j) x) u:=by
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos (j-n)
  have hδ:=dyScale_pos j
  have hScale:dyScale j=dyScale n*dyScale (j-n):=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
  have hK:(2:ℝ)^(j-n)*dyScale (j-n)=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  funext i
  unfold gridIndex slabletGridShift gridCenter
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  have hI:((u i:ℝ)/dyScale (j-n))=(2:ℝ)^(j-n)*(u i:ℝ):=by
    apply (div_eq_iff hs.ne').mpr
    rw [show (2:ℝ)^(j-n)*(u i:ℝ)*dyScale (j-n)=(u i:ℝ)*((2:ℝ)^(j-n)*dyScale (j-n)) by ring,hK,mul_one]
  have hEq:(dyScale n)⁻¹*(x i-(u i:ℝ)*dyScale n)/dyScale (j-n)=x i/dyScale j-((2:ℤ)^(j-n)*u i:ℤ):=by
    calc
      _=x i/(dyScale n*dyScale (j-n))-(u i:ℝ)/dyScale (j-n):=by field_simp [hΔ.ne',hs.ne'];ring
      _=_:=by rw [←hScale,hI];push_cast;rfl
  rw [hEq]
  exact Int.floor_sub_intCast _ _

/-- Every original fine incident affine-cell label transforms
exactly under the physical slablet coordinate map, with no added
neighbor multiplicity. -/
theorem slablet_affine_code_exact {k m j n:ℕ}(hn:n≤j)
    (p:Param (k+m))(g:Lattice (k*m))(F:AffineGridCode k m):
    affinePairCode (j-n) (slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) p)
      (slabletGridShift j n g F.1)=
    (slabletGridShift j n g F.1,slabletGridShift j n (affinePairCode j p g).2 F.2):=by
  apply Prod.ext
  · rfl
  · change gridIndex (dyScale (j-n)) (coordinateProjection (gridCenter (dyScale (j-n)) (slabletGridShift j n g F.1))
      (slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) p))=_
    rw [gridCenter_slabletShift hn,slabletProjection_exact,gridIndex_slabletShift hn]
    rfl

def coarseAffineForPair {k m:ℕ}(j n:ℕ)(z:Param (k+m)×Lattice (k*m)):AffineGridCode k m:=
  affineCodeParent j n (affinePairCode j z.1 z.2)

def slabletLocalPoint {k m:ℕ}(j n:ℕ)(z:Param (k+m)×Lattice (k*m)):Param (k+m):=
  let F:=coarseAffineForPair j n z
  slabletMap (dyScale n) (gridCenter (dyScale n) F.1) (gridCenter (dyScale n) F.2) z.1

/-- The level-zero label is the full slab. Positive levels use actual
dyadic cells of the anisotropically transformed original points. -/
def slabletTreeCode {k m:ℕ}(j n h:ℕ)(z:Param (k+m)×Lattice (k*m)):AffineGridCode k m×Lattice (k+m):=
  (coarseAffineForPair j n z,if h=0 then 0 else gridIndex (dyScale h) (slabletLocalPoint j n z))

lemma slabletTreeCode_nested {k m:ℕ}(j n:ℕ):
    NestedMaps (fun h=>slabletTreeCode (k:=k) (m:=m) j n h):=by
  intro h h' hh' z z' he
  have hF:coarseAffineForPair j n z=coarseAffineForPair j n z' :=congrArg (fun p:AffineGridCode k m×Lattice (k+m)=>p.1) he
  apply Prod.ext hF
  by_cases hh:h=0
  · simp [slabletTreeCode,hh]
  · have hh0:h'≠0:=by omega
    have hD:=congrArg Prod.snd he
    change (if h'=0 then 0 else gridIndex (dyScale h') (slabletLocalPoint j n z))=
      (if h'=0 then 0 else gridIndex (dyScale h') (slabletLocalPoint j n z')) at hD
    simp only [if_neg hh0] at hD
    change (if h=0 then 0 else gridIndex (dyScale h) (slabletLocalPoint j n z))=
      (if h=0 then 0 else gridIndex (dyScale h) (slabletLocalPoint j n z'))
    simp only [if_neg hh]
    apply gridCenter_injective (dyScale_pos h)
    change snap (dyScale h) (slabletLocalPoint j n z)=snap (dyScale h) (slabletLocalPoint j n z')
    rw [←snap_nested hh' (slabletLocalPoint j n z),←snap_nested hh' (slabletLocalPoint j n z')]
    have Hfine:snap (dyScale h') (slabletLocalPoint j n z)=snap (dyScale h') (slabletLocalPoint j n z'):=congrArg (gridCenter _) hD
    rw [Hfine]

end
end R339.CSWZ
