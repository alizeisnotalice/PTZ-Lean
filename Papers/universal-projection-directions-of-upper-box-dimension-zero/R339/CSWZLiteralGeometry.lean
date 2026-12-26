import R339.ExternalCSWZInput
import Mathlib.Analysis.InnerProductSpace.PiL2
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

-- Euclidean distance in the original slope coordinates, rather than
-- the sup metric used by R339's internal cube refinement arguments.
def euclideanDist {D:ℕ}(x y:Param D):ℝ:=Real.sqrt (∑i:Fin D,(x i-y i)^2)
lemma euclideanDist_nonneg {D:ℕ}(x y:Param D):0≤euclideanDist x y:=Real.sqrt_nonneg _
lemma euclideanDist_eq {D:ℕ}(x y:Param D):
    euclideanDist x y=dist ((WithLp.equiv 2 (Param D)).symm x : EuclideanSpace ℝ (Fin D)) ((WithLp.equiv 2 (Param D)).symm y):=by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanDist,Real.dist_eq,sq_abs]
lemma dist_le_euclideanDist {D:ℕ}(x y:Param D):dist x y≤euclideanDist x y:=by
  apply (dist_pi_le_iff (euclideanDist_nonneg x y)).mpr
  intro i
  rw [Real.dist_eq]
  have H:(x i-y i)^2≤∑j:Fin D,(x j-y j)^2:=Finset.single_le_sum (f:=fun j:Fin D=>(x j-y j)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  unfold euclideanDist
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt H
lemma euclideanDist_le_mul_dist {D:ℕ}(x y:Param D):euclideanDist x y≤((D:ℝ)+1)*dist x y:=by
  unfold euclideanDist
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  calc
    _≤∑i:Fin D,(dist x y)^2:=Finset.sum_le_sum fun i _=>by
      have H:=dist_le_pi_dist x y i
      rw [Real.dist_eq] at H
      exact sq_le_sq.mpr (H.trans_eq (abs_of_nonneg dist_nonneg).symm)
    _=(D:ℝ)*(dist x y)^2:=by simp
    _≤(((D:ℝ)+1)*dist x y)^2:=by
      have h0:0≤(D:ℝ):=by positivity
      nlinarith [mul_nonneg h0 (sq_nonneg (dist x y)),sq_nonneg ((D:ℝ)*dist x y)]

/-- Literal rank-one model normal x⊗y, with actual matrix coordinates. -/
def modelNormal {k m:ℕ}(x:Param k)(y:Param m):Param (k*m):=
  fun h=>x (finProdFinEquiv.symm h).1*y (finProdFinEquiv.symm h).2
lemma modelNormal_ne_zero {k m:ℕ}{x:Param k}{y:Param m}(hx:x≠0)(hy:y≠0):modelNormal x y≠0:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hx
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hy
  intro h
  have H:=congrFun h (finProdFinEquiv (i,j))
  simp [modelNormal] at H
  exact H.elim hi hj

def normalL1 {D:ℕ}(v:Param D):ℝ:=∑i,|v i|
lemma normalL1_pos {D:ℕ}{v:Param D}(hv:v≠0):0<normalL1 v:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hv
  exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (fun j _=>abs_nonneg (v j)) (Finset.mem_univ i))
def normalizedNormal {D:ℕ}(v:Param D):Param D:=fun i=>v i/normalL1 v
lemma normalizedNormal_unit {D:ℕ}{v:Param D}(hv:v≠0):unitL1 (normalizedNormal v):=by
  unfold unitL1 normalizedNormal
  simp_rw [abs_div,abs_of_pos (normalL1_pos hv)]
  rw [←Finset.sum_div]
  exact div_self (normalL1_pos hv).ne'
lemma normalizedNormal_dot {D:ℕ}(v y:Param D):scalarDot (normalizedNormal v) y=scalarDot v y/normalL1 v:=by
  unfold scalarDot normalizedNormal
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma dot_le_dist {D:ℕ}(v x y:Param D)(hv:unitL1 v):|scalarDot v x-scalarDot v y|≤dist x y:=by
  rw [←scalarDot_sub]
  unfold scalarDot
  calc
    _≤∑i,|v i*((x-y) i)|:=Finset.abs_sum_le_sum_abs _ _
    _=∑i,|v i| *|x i-y i|:=by simp [abs_mul]
    _≤∑i,|v i| *dist x y:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist x y i) (abs_nonneg _)
    _=dist x y:=by rw [←Finset.sum_mul,hv,one_mul]

/-- Literal Euclidean open tube around a real rank-one model
hyperplane, expressed by its actual point witness. Exact equivalence
to dist-to-H < width follows from the metric infimum. -/
def EuclideanModelTube {k m:ℕ}(a:Param k)(b:Param m)(u w:ℝ)(θ:Param (k*m)):Prop:=
  ∃p:Param (k*m),scalarDot (modelNormal a b) p=u∧euclideanDist θ p<w

def LiteralSingular {k m:ℕ}(Θ:Set (Param (k*m)))(x:Param (k*m))(r β:ℝ):Prop:=
  ∃a:Param k,∃b:Param m,∃u:ℝ,a≠0∧b≠0∧∀y∈Θ,euclideanDist y x<r→EuclideanModelTube a b u (β*r) y

theorem literalSingular_imp_actual {k m:ℕ}{Θ:Set (Param (k*m))}{x:Param (k*m)}{r β γ:ℝ}
    (hr:0<r)(hβ:β≤γ)(h:LiteralSingular Θ x r β):actualSingular Θ x r γ:=by
  obtain ⟨a,b,u,ha,hb,h⟩:=h
  let v:=modelNormal a b
  have hv:v≠0:=modelNormal_ne_zero ha hb
  let n:=normalizedNormal v
  have hn:unitL1 n:=normalizedNormal_unit hv
  refine ⟨n,u/normalL1 v,hn,?_⟩
  intro y hy hDist
  have hEu:euclideanDist y x<r:= (euclideanDist_le_mul_dist y x).trans_lt (by
    have H:0<((k*m:ℕ):ℝ)+1:=by positivity
    have H' := (lt_div_iff₀ H).mp hDist
    linarith)
  obtain ⟨p,hp,hTube⟩:=h y hy hEu
  have hDot:scalarDot n p=u/normalL1 v:=by rw [normalizedNormal_dot]; exact congrArg (fun z:ℝ=>z/normalL1 v) hp
  rw [←hDot]
  exact (dot_le_dist n y p hn).trans ((dist_le_euclideanDist y p).trans (hTube.le.trans (mul_le_mul_of_nonneg_right hβ hr.le)))

def literalSingularScales {k m:ℕ}(Θ:Set (Param (k*m)))(x:Param (k*m))(j:ℕ)(β:ℝ):Finset ℕ:=
  (Finset.range (j+1)).filter fun i=>LiteralSingular Θ x (dyScale i) β
lemma literalSingularScales_subset {k m:ℕ}(Θ:Set (Param (k*m)))(x:Param (k*m))(j:ℕ){β γ:ℝ}(hβ:β≤γ):
    literalSingularScales Θ x j β⊆singularScales Θ x j γ:=by
  intro i hi
  obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,literalSingular_imp_actual (dyScale_pos i) hβ hS⟩

def LiteralSpread {k m:ℕ}(B N:ℕ)(F:Finset (Fin (k*m)→ℕ))(β C:ℝ):Prop:=
  ∀T⊆F,∀ℓ:ℕ,(∀x∈cellUnion (2^B) N T,ℓ≤(literalSingularScales (cellUnion (2^B) N T) x (B*N) β).card)→
    (T.card:ℝ)≤C*(2:ℝ)^(-β*(ℓ:ℝ))*(F.card:ℝ)

theorem discreteSpread_literal {B N k m:ℕ}{F:Finset (Fin (k*m)→ℕ)}(hF:F.Nonempty)
    {γ β C:ℝ}(hγ:γ≥β)(hC:0≤C)(h:DiscreteSpread B N F γ C):LiteralSpread B N F β C:=by
  intro T hT ℓ hSing
  have hSing':∀x∈cellUnion (2^B) N T,ℓ≤(singularScales (cellUnion (2^B) N T) x (B*N) γ).card:=
    fun x hx=>(hSing x hx).trans (Finset.card_le_card (literalSingularScales_subset _ _ _ hγ))
  have hBound: (T.card:ℝ)≤C*(2:ℝ)^(-γ*(ℓ:ℝ))*(F.card:ℝ):=
    (div_le_iff₀ (by exact_mod_cast hF.card_pos:0<(F.card:ℝ))).mp (h T hT ℓ hSing')
  exact hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (Nat.cast_nonneg ℓ)])) hC) (Nat.cast_nonneg _))
end
end R339.CSWZ
