import Caloric.ActualContactJacobian
import Mathlib.Analysis.Calculus.MeanValue

/-! The literal normalized-time-shift uniqueness remark after Lemma 3.
The data on zero-spatial-Hessian jets is the genuine derivative
of the proposed shifted time coordinate.  A block determinant
identity first extracts the two directional constraints, then a
change of variables and the Fréchet mean-value theorem prove uniqueness.
Source-only until independently elaborated in the sole heat lane. -/

noncomputable section
open scoped Topology InnerProductSpace BigOperators
namespace Caloric.Actual
open Set Filter Real Matrix ContinuousLinearMap

abbrev ValueSlope (n : ℕ) := ℝ × Spatial n

def contactShiftJetMatrix {n : ℕ}
    (a u : ℝ) (p h : Spatial n) (D : ValueSlope n →L[ℝ] ℝ) :
    Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ)
    (fun i _ => -a⁻¹*h i)
    (fun _ j => D (p j,0))
    (fun _ _ => 1 + D (u,h))

theorem actual_contactShiftJet_det {n : ℕ}
    {a : ℝ} (ha : a ≠ 0) (u : ℝ) (p h : Spatial n)
    (D : ValueSlope n →L[ℝ] ℝ) :
    (contactShiftJetMatrix a u p h D).det =
      1+u*D (1,0)+D (⟪p,h⟫_ℝ/a,h) := by
  let b : Matrix (Fin n) (Fin 1) ℝ := fun i _ => -a⁻¹*h i
  let P : Matrix (Fin 1) (Fin n) ℝ := fun _ j => D (p j,0)
  let c : ℝ := 1+u*D (1,0)+D (⟪p,h⟫_ℝ/a,h)
  have hReal (x : ℝ) : D (x,0)=x*D (1,0) := by
    have he : ((x,0):ValueSlope n)=x • ((1,0):ValueSlope n) := by simp
    calc
      D (x,0)=D (x • ((1,0):ValueSlope n)):=congrArg D he
      _=_:=by simp only [map_smul,smul_eq_mul]
  have hSplit (x : ℝ) (k : Spatial n) :
      D (x,k)=D (x,0)+D (0,k) := by
    rw [←map_add]
    congr 1
    simp
  have hDot : (∑ j, p j*h j)=⟪p,h⟫_ℝ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
  have hb (i j : Fin 1) : (P*b) i j=-(⟪p,h⟫_ℝ/a)*D (1,0) := by
    rw [Matrix.mul_apply]
    change (∑ k, D (p k,0)*(-a⁻¹*h k)) = _
    calc
      _ = (∑ k, (p k*D (1,0))*(-a⁻¹*h k)) :=
        Finset.sum_congr rfl (fun k _ => by rw [hReal (p k)])
      _ = ∑ k, (-(a⁻¹)*D (1,0))*(p k*h k) :=
        Finset.sum_congr rfl (fun _ _=>by ring)
      _ = _ := by
        rw [←Finset.mul_sum,hDot]
        ring
  have h4 : (Matrix.of (fun (_ _ : Fin 1) => 1+D (u,h))) =
        P*b+Matrix.diagonal (fun _=>c) := by
    ext i j
    have he : i=j := Subsingleton.elim _ _
    subst j
    change 1+D (u,h)=((P*b+Matrix.diagonal (fun _=>c)) : Matrix (Fin 1) (Fin 1) ℝ) i i
    rw [Matrix.add_apply,Matrix.diagonal_apply_eq,hb,hSplit u h,
      hReal u]
    unfold c
    rw [hSplit (⟪p,h⟫_ℝ/a) h,hReal (⟪p,h⟫_ℝ/a)]
    ring
  have hBlock : contactShiftJetMatrix a u p h D =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) b
        (P*(1 : Matrix (Fin n) (Fin n) ℝ)) (P*b+Matrix.diagonal (fun _=>c)) := by
    rw [Matrix.mul_one,←h4]
    rfl
  rw [hBlock,Caloric.contact_block_jacobian]
  simp [c]

/-- The arbitrary time-shift map built from the actual C² graph. -/
def alteredContactMap {n : ℕ} (a : ℝ) (B : ValueSlope n→ℝ)
    (v : OrdinaryST n→ℝ) (z : OrdinaryST n) : OrdinaryST n :=
  (z.1-a⁻¹ • spatialGradient v z,z.2+B (v z,spatialGradient v z))

theorem alteredContact_actual_zeroH_matrix {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (a : ℝ) (B : ValueSlope n→ℝ) (z : OrdinaryST n)
    (hB : DifferentiableAt ℝ B (v z,spatialGradient v z))
    (hH : spatialHessian v z=0) :
    LinearMap.toMatrix (stBasis n) (stBasis n)
      (fderiv ℝ (alteredContactMap a B v) z).toLinearMap =
        contactShiftJetMatrix a (timeDerivative v z)
          (spatialGradient v z) (mixedGradient v z)
          (fderiv ℝ B (v z,spatialGradient v z)) := by
  have hV := (hv.differentiable (by norm_num) z).hasFDerivAt
  have hG := ((smooth_spatialGradient hv).differentiable (by norm_num) z).hasFDerivAt
  let D := fderiv ℝ B (v z,spatialGradient v z)
  let U := contactSpatialDerivative v a z
  let V := (ContinuousLinearMap.snd ℝ (Spatial n) ℝ)+
    D.comp ((fderiv ℝ v z).prod (fullGradientDerivative v z))
  have hMap : HasFDerivAt (alteredContactMap a B v) (U.prod V) z := by
    have hX := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).sub (hG.const_smul a⁻¹)
    have hY := (hasFDerivAt_snd (𝕜:=ℝ) (p:=z)).add (hB.hasFDerivAt.comp z (hV.prodMk hG))
    exact hX.prodMk hY
  have hGX (e : Spatial n) : fullGradientDerivative v z (spaceIn n e)=0 := by
    change spatialHessian v z e=0
    rw [hH]
    rfl
  have hGY : fullGradientDerivative v z (timeIn n 1)=mixedGradient v z := rfl
  have hVX (j : Fin n) : fderiv ℝ v z (spaceIn n (spaceBasis n j))=spatialGradient v z j := by
    rw [fderiv_spaceTime_split (hv.differentiable (by norm_num) z)]
    simp [spaceBasis,EuclideanSpace.inner_single_right]
  have hVY : fderiv ℝ v z (timeIn n 1)=timeDerivative v z := rfl
  rw [hMap.fderiv]
  ext i j
  cases i <;> cases j
  · simp only [LinearMap.toMatrix_apply,stBasis,Module.Basis.prod_apply,
      Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply,
      Module.Basis.prod_repr_inl,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply,Matrix.fromBlocks_apply₁₁]
    rw [spatialBasis_coord]
    rename_i i j
    change ((spaceBasis n j)-a⁻¹ • fullGradientDerivative v z (spaceIn n (spaceBasis n j))) i =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j
    rw [hGX]
    simp [Matrix.one_apply,spaceBasis,EuclideanSpace.basisFun_apply,PiLp.single_apply,eq_comm]
  · simp only [LinearMap.toMatrix_apply,stBasis,Module.Basis.prod_apply,
      Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,Module.Basis.singleton_apply,
      Module.Basis.prod_repr_inl,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply,Matrix.fromBlocks_apply₁₂]
    rw [spatialBasis_coord]
    rename_i i j
    change ((0:Spatial n)-a⁻¹ • fullGradientDerivative v z (timeIn n 1)) i =
      -a⁻¹ * mixedGradient v z i
    rw [hGY]
    simp
  · simp only [LinearMap.toMatrix_apply,stBasis,Module.Basis.prod_apply,
      Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply,
      Module.Basis.prod_repr_inr,Module.Basis.singleton_repr,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply,Matrix.fromBlocks_apply₂₁]
    rename_i i j
    change 0+D (fderiv ℝ v z (spaceIn n (spaceBasis n j)),
      fullGradientDerivative v z (spaceIn n (spaceBasis n j))) = D (spatialGradient v z j,0)
    rw [hVX,hGX,zero_add]
  · simp only [LinearMap.toMatrix_apply,stBasis,Module.Basis.prod_apply,
      Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,Module.Basis.singleton_apply,
      Module.Basis.prod_repr_inr,Module.Basis.singleton_repr,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply,Matrix.fromBlocks_apply₂₂]
    change 1+D (fderiv ℝ v z (timeIn n 1),
      fullGradientDerivative v z (timeIn n 1)) =
        1+D (timeDerivative v z,mixedGradient v z)
    rw [hVY,hGY]

theorem actual_alteredContact_zeroH_det {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) {a : ℝ} (ha : a≠0) (B : ValueSlope n→ℝ) (z : OrdinaryST n)
    (hB : DifferentiableAt ℝ B (v z,spatialGradient v z))
    (hH : spatialHessian v z=0) :
    LinearMap.det (fderiv ℝ (alteredContactMap a B v) z).toLinearMap =
      1+timeDerivative v z * fderiv ℝ B (v z,spatialGradient v z) (1,0)+
        fderiv ℝ B (v z,spatialGradient v z)
          (⟪spatialGradient v z,mixedGradient v z⟫_ℝ/a,mixedGradient v z) := by
  rw [←LinearMap.det_toMatrix (stBasis n),
    alteredContact_actual_zeroH_matrix hv a B z hB hH,
    actual_contactShiftJet_det ha]

theorem normalized_time_shift_constraints {n : ℕ} {a : ℝ}
    (ha : a ≠ 0) (p : Spatial n) (D : ValueSlope n →L[ℝ] ℝ)
    (hDet : ∀ u : ℝ, ∀ h : Spatial n,
      (contactShiftJetMatrix a u p h D).det=1+u/a) :
    D (1,0)=1/a ∧ ∀ h : Spatial n,D (⟪p,h⟫_ℝ/a,h)=0 := by
  constructor
  · have he := hDet 1 0
    rw [actual_contactShiftJet_det ha] at he
    have hZ:D (0,0)=0:=map_zero D
    simp only [one_mul,inner_zero_right,zero_div,hZ,add_zero] at he
    linarith
  · intro h
    have he := hDet 0 h
    rw [actual_contactShiftJet_det ha] at he
    simpa using he

def contactShiftPositive {n : ℕ} (a : ℝ) : Set (ValueSlope n) :=
  {r | 0 < r.1-‖r.2‖^2/(2*a)}

def contactShiftChart {n : ℕ} (a : ℝ) (r : ValueSlope n) : ValueSlope n :=
  (r.1+‖r.2‖^2/(2*a),r.2)

def contactShiftChartD {n : ℕ} (a : ℝ) (p : Spatial n) :
    ValueSlope n →L[ℝ] ValueSlope n :=
  ((ContinuousLinearMap.fst ℝ ℝ (Spatial n))+
    a⁻¹ • ((innerSL ℝ p).comp (ContinuousLinearMap.snd ℝ ℝ (Spatial n)))).prod
      (ContinuousLinearMap.snd ℝ ℝ (Spatial n))

theorem contactShiftChartD_apply {n : ℕ} (a : ℝ) (p : Spatial n) (q : ValueSlope n) :
    contactShiftChartD a p q=(q.1+⟪p,q.2⟫_ℝ/a,q.2) := by
  change (q.1 + a⁻¹ * ⟪p,q.2⟫_ℝ,q.2)=(q.1+⟪p,q.2⟫_ℝ/a,q.2)
  congr 1
  ring

theorem contactShiftChart_hasFDerivAt {n : ℕ} {a : ℝ}
    (ha : a ≠ 0) (r : ValueSlope n) :
    HasFDerivAt (contactShiftChart a) (contactShiftChartD a r.2) r := by
  have h1 := hasFDerivAt_fst (𝕜:=ℝ) (p:=r)
  have h2 := hasFDerivAt_snd (𝕜:=ℝ) (p:=r)
  convert (h1.add (h2.norm_sq.const_mul ((2*a)⁻¹))).prodMk h2 using 1
  · ext q <;> simp [contactShiftChart,div_eq_mul_inv,mul_comm]
  · apply ContinuousLinearMap.ext
    intro q
    rw [contactShiftChartD_apply]
    apply Prod.ext
    · simp only [ContinuousLinearMap.prod_apply,add_apply,smul_apply,
        ContinuousLinearMap.comp_apply,innerSL_apply_apply]
      change q.1+⟪r.2,q.2⟫_ℝ/a = q.1+(2*a)⁻¹ • (2 • ⟪r.2,q.2⟫_ℝ)
      simp only [smul_eq_mul,two_smul]
      field_simp [ha]
      all_goals ring
    · rfl

theorem contactShiftChart_mem {n : ℕ} (a : ℝ) (r : ValueSlope n) :
    contactShiftChart a r ∈ contactShiftPositive a ↔ 0<r.1 := by
  change 0<r.1+‖r.2‖^2/(2*a)-‖r.2‖^2/(2*a) ↔ _
  rw [add_sub_cancel_right]

theorem normalized_contact_time_shift_unique {n : ℕ} {a : ℝ} (ha : 0<a)
    (B : ValueSlope n→ℝ)
    (hB : ∀ r∈contactShiftPositive a, DifferentiableAt ℝ B r)
    (hZero : B (0,0)=0)
    (hCont : ContinuousWithinAt B (contactShiftPositive a) (0,0))
    (hDet : ∀ r∈contactShiftPositive a,∀ u : ℝ,∀ h : Spatial n,
      (contactShiftJetMatrix a u r.2 h (fderiv ℝ B r)).det = 1+u/a) :
    ∀ r∈contactShiftPositive a,B r=(r.1-‖r.2‖^2/(2*a))/a := by
  let S : Set (ValueSlope n) := Ioi 0 ×ˢ (univ : Set (Spatial n))
  let F : ValueSlope n → ℝ := fun r=>B (contactShiftChart a r)-r.1/a
  have hsConv : Convex ℝ S := (convex_Ioi (0:ℝ)).prod convex_univ
  have hsOpen : IsOpen S := isOpen_Ioi.prod isOpen_univ
  have hf : ∀ r∈S, HasFDerivAt F (0:ValueSlope n→L[ℝ] ℝ) r := by
    intro r hr
    have hr0 : 0<r.1 := hr.1
    have hM := (contactShiftChart_mem a r).2 hr0
    have hC := contactShiftChart_hasFDerivAt ha.ne' r
    have hDB := (hB _ hM).hasFDerivAt
    obtain ⟨hc1,hch⟩ := normalized_time_shift_constraints ha.ne' r.2
      (fderiv ℝ B (contactShiftChart a r)) (hDet _ hM)
    have hDf := (hDB.comp r hC).sub
      ((hasFDerivAt_fst (𝕜:=ℝ) (p:=r)).const_mul a⁻¹)
    convert hDf using 1
    · funext x
      simp [F,div_eq_mul_inv,mul_comm]
    · apply ContinuousLinearMap.ext
      intro q
      simp only [ContinuousLinearMap.zero_apply,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,contactShiftChartD_apply]
      let D := fderiv ℝ B (contactShiftChart a r)
      have hSplit : (q.1+⟪r.2,q.2⟫_ℝ/a,q.2) =
          q.1 • ((1,0):ValueSlope n)+(⟪r.2,q.2⟫_ℝ/a,q.2) := by simp
      change 0=D (q.1+⟪r.2,q.2⟫_ℝ/a,q.2)-a⁻¹*q.1
      rw [hSplit,map_add,map_smul,hc1,hch]
      ring
  have hDiff : DifferentiableOn ℝ F S := fun r hr=>(hf r hr).differentiableAt.differentiableWithinAt
  have hDeriv : ∀r∈S, fderivWithin ℝ F S r=0 := by
    intro r hr
    rw [fderivWithin_of_isOpen hsOpen hr,(hf r hr).fderiv]
  let y (k:ℕ) : ValueSlope n := (1/((k:ℝ)+1),0)
  have hy (k:ℕ) : y k∈S := ⟨by change 0<(1:ℝ)/((k:ℝ)+1); positivity,mem_univ _⟩
  have hyLim : Tendsto y atTop (𝓝 (0,0)) := by
    have h := tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
    exact (by simpa [y,one_div] using h.prodMk_nhds tendsto_const_nhds)
  have hChartEq (k:ℕ) : contactShiftChart a (y k)=y k := by
    simp [contactShiftChart,y]
  have hyWithin : Tendsto y atTop (𝓝[contactShiftPositive a] (0,0)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hyLim
    exact Eventually.of_forall (fun k=>by rw [←hChartEq k];exact (contactShiftChart_mem a _).2 (hy k).1)
  have hFLim : Tendsto (fun k=>F (y k)) atTop (𝓝 0) := by
    have hb := hCont.tendsto.comp hyWithin
    rw [hZero] at hb
    have hW : Tendsto (fun k=>(y k).1/a) atTop (𝓝 0) := by
      simpa using ((continuous_fst.continuousAt.tendsto.comp hyLim).div_const a)
    have he := hb.sub hW
    simpa [F,hChartEq] using he
  intro r hr
  let w : ValueSlope n := (r.1-‖r.2‖^2/(2*a),r.2)
  have hw : w∈S := ⟨hr,mem_univ _⟩
  have heq (k:ℕ) : F (y k)=F w :=
    hsConv.is_const_of_fderivWithin_eq_zero hDiff hDeriv (hy k) hw
  have hConst : Tendsto (fun k=>F (y k)) atTop (𝓝 (F w)) := by
    simpa only [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>F w) atTop (𝓝 (F w)))
  have hz : F w=0 := tendsto_nhds_unique hConst hFLim
  have hChartW : contactShiftChart a w=r := by
    unfold contactShiftChart w
    simp
  simp only [F,hChartW,w] at hz
  linarith

/-- Every zero-Hessian jet used above is realized by a genuine
polynomial graph, with arbitrary value, spatial slope, time slope
and mixed spatial/time gradient. -/
def zeroHJetGraph {n:ℕ}(r u:ℝ)(p h:Spatial n)(z:OrdinaryST n):ℝ:=
  r+u*z.2+⟪p+z.2 • h,z.1⟫_ℝ

theorem zeroHJetGraph_smooth {n:ℕ}(r u:ℝ)(p h:Spatial n):
    ContDiff ℝ 2 (zeroHJetGraph r u p h):=by
  have hEq : zeroHJetGraph r u p h = fun z=>r+u*z.2+
    (innerSL ℝ p) z.1+z.2*((innerSL ℝ h) z.1) := by
    funext z
    rw [zeroHJetGraph,inner_add_left,real_inner_smul_left]
    simp only [innerSL_apply_apply]
    ring
  rw [hEq]
  fun_prop

theorem zeroHJetGraph_spatialGradient {n:ℕ}(r u:ℝ)(p h:Spatial n)(z:OrdinaryST n):
    spatialGradient (zeroHJetGraph r u p h) z=p+z.2 • h:=by
  unfold spatialGradient
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  exact ((innerSL ℝ (p+z.2 • h)).hasFDerivAt (x:=z.1)).const_add (r+u*z.2)

theorem zeroHJetGraph_fullGradientDerivative {n:ℕ}(r u:ℝ)(p h:Spatial n)(z:OrdinaryST n):
    fullGradientDerivative (zeroHJetGraph r u p h) z=
      (ContinuousLinearMap.snd ℝ (Spatial n) ℝ).smulRight h:=by
  unfold fullGradientDerivative
  have hFun : spatialGradient (zeroHJetGraph r u p h) =
    (fun z=>p+z.2 • h) := funext (zeroHJetGraph_spatialGradient r u p h)
  rw [hFun]
  have hd:=((hasFDerivAt_snd (𝕜:=ℝ) (p:=z)).smul_const h).const_add p
  exact hd.fderiv

theorem zeroHJetGraph_Hessian {n:ℕ}(r u:ℝ)(p h:Spatial n)(z:OrdinaryST n):
    spatialHessian (zeroHJetGraph r u p h) z=0:=by
  unfold spatialHessian
  rw [zeroHJetGraph_fullGradientDerivative]
  ext e
  simp

theorem zeroHJetGraph_mixed {n:ℕ}(r u:ℝ)(p h:Spatial n)(z:OrdinaryST n):
    mixedGradient (zeroHJetGraph r u p h) z=h:=by
  unfold mixedGradient
  rw [zeroHJetGraph_fullGradientDerivative]
  simp

theorem zeroHJetGraph_time {n:ℕ}(r u:ℝ)(p h:Spatial n):
    timeDerivative (zeroHJetGraph r u p h) (0,0)=u:=by
  rw [timeDerivative_eq_deriv ((zeroHJetGraph_smooth r u p h).differentiable (by norm_num) _)]
  have hEq:(fun t:ℝ=>zeroHJetGraph r u p h (0,t))=(fun t=>r+u*t):=by
    funext t
    simp [zeroHJetGraph]
  rw [hEq]
  simpa using (((hasDerivAt_id (0:ℝ)).const_mul u).const_add r).deriv

/-- The same uniqueness implication with no abstract jet matrix
prescription in the premise: the actual Fréchet determinant is
prescribed on every smooth zero-spatial-Hessian graph. -/
theorem normalized_contact_time_shift_actual_unique {n:ℕ}{a:ℝ}(ha:0<a)
    (B:ValueSlope n→ℝ)
    (hB:∀r∈contactShiftPositive a,DifferentiableAt ℝ B r)
    (hZero:B (0,0)=0)
    (hCont:ContinuousWithinAt B (contactShiftPositive a) (0,0))
    (hDet:∀ (v:OrdinaryST n→ℝ),ContDiff ℝ 2 v→∀z:OrdinaryST n,
      (v z,spatialGradient v z)∈contactShiftPositive a→spatialHessian v z=0→
      LinearMap.det (fderiv ℝ (alteredContactMap a B v) z).toLinearMap=
        1+timeDerivative v z/a):
    ∀r∈contactShiftPositive a,B r=(r.1-‖r.2‖^2/(2*a))/a:=by
  apply normalized_contact_time_shift_unique ha B hB hZero hCont
  intro r hr u h
  let g:=zeroHJetGraph r.1 u r.2 h
  have hg : ContDiff ℝ 2 g :=zeroHJetGraph_smooth r.1 u r.2 h
  have hV:g (0,0)=r.1:=by simp [g,zeroHJetGraph]
  have hP:spatialGradient g (0,0)=r.2:=by simp [g,zeroHJetGraph_spatialGradient]
  have hJ:spatialHessian g (0,0)=0:=zeroHJetGraph_Hessian _ _ _ _ _
  have hH:mixedGradient g (0,0)=h:=zeroHJetGraph_mixed _ _ _ _ _
  have hT:timeDerivative g (0,0)=u:=zeroHJetGraph_time _ _ _ _
  have hR:(g (0,0),spatialGradient g (0,0))∈contactShiftPositive a:=by
    rw [hV,hP]
    exact hr
  have hF:=hDet g hg (0,0) hR hJ
  rw [←LinearMap.det_toMatrix (stBasis n),
    alteredContact_actual_zeroH_matrix hg a B (0,0) (hB _ hR) hJ] at hF
  rw [hV,hP,hH,hT] at hF
  simpa using hF

end Caloric.Actual
