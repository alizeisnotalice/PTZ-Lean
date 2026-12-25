import R411.ActualLineL2Receiver
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2900000

/-- Actual smooth compact radial-profile cutoff (unit plateau). -/
structure ActualSmoothCompactLowCutoff extends ActualLowCutoff where
  smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) χ
  compact : HasCompactSupport χ
  even : ∀ t,χ (-t)=χ t

theorem actualSmoothCompactLowCutoff_exists : Nonempty ActualSmoothCompactLowCutoff := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let χ (t : ℝ) := Complex.ofReal (b t)
  refine ⟨⟨⟨χ,Complex.continuous_ofReal.measurable.comp b.continuous.measurable,?_,?_⟩,?_,?_,?_⟩⟩
  · intro t
    rw [show χ t=Complex.ofReal (b t) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
    exact b.le_one
  · intro t ht ht0
    unfold χ
    rw [b.one_of_mem_closedBall (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht0]; exact ht)]
    norm_num
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff
  · exact b.hasCompactSupport.comp_left Complex.ofReal_zero
  · intro t
    change Complex.ofReal (b (-t)) = Complex.ofReal (b t)
    rw [b.neg]

/-- Actual lower-dimensional positive line L² bound at a cardinality
budget M and constant L. Used only as the known inductive input. -/
def ActualPositiveLineBound (n : ℕ) (M L : ℝ) : Prop :=
  ∀ {Q : Type} [Fintype Q],(Fintype.card Q:ℝ)≤M→
    ∀ (v : Q→DVec n),(∀ a,v a≠0)→∀ u : ActualL2 n,
      actualOutputLp 2 (actualLabelLineMax v u)≤ENNReal.ofReal L*ENNReal.ofReal ‖u‖

/-- Exact external planar all-scale positive estimate used by the paper
(Katz). Its proof is NOT claimed by this proposition definition. -/
def ActualKatzPlanarBound : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ M : ℝ,1≤M→ActualPositiveLineBound 2 M (C*Real.log (2+M))

/-- Precisely scoped external DPP/facet-switch local estimate needed in
the paper. The comparison points lie in a fixed bounded union of actual
linear hyperplanes in the ambient lifted chart; δ is the actual clipped
distance to the comparison point. The lower-dimensional true positive
line L² bound is the inductive input. This assertion is NOT proved here. -/
def ActualFacetSwitchLocalTheorem (d F : ℕ) (P : ActualPositiveBandlimitedKernel)
    (χ : ActualSmoothCompactLowCutoff) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (M L : ℝ),1≤M→0≤L→(Fintype.card Q:ℝ)≤M→
    ActualPositiveLineBound d M L→
    ∀ (y z : Q→DVec d) (δ : Q→ℝ) (normal : Fin F→DVec (d+1)),
    (∀ a j,|y a j|≤2)→(∀ a,δ a=min 1 ‖y a-z a‖)→
    (∀ j,normal j≠0)→
    (∀ a,∃ j : Fin F,inner ℝ (normal j) (actualChartDirection (z a))=0)→
    ∀ u : ActualL2 (d+1),
    actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothLowSymbol P χ.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)) u))≤
      ENNReal.ofReal (C*L)*ENNReal.ofReal ‖u‖

/-- Pure additional facet geometry over the same synchronous tree data.
Neither the target inequality nor any analytic estimate is a field. -/
structure ActualSmoothTreeGeometry (d b bcap S B F : ℕ) (Ccross q : ℝ) (Q : Type) [Fintype Q] (y : Q→DVec d) where
  D : ActualMikhlinTreeData d b bcap S B Ccross q Q y
  δ : Q→ℕ→ℝ
  s : Q→ℕ→ℝ
  w : ∀ j,D.I (j+1)→DVec d
  z : Q→ℕ→DVec d
  normal : ∀ j,D.I (j+1)→Fin F→DVec (d+1)
  hδ0 : ∀ (a : Q) (j : ℕ),0≤δ a j
  hδ1 : ∀ (a : Q) (j : ℕ),δ a j≤1
  hδs : ∀ (a : Q) (j : ℕ),δ a j≤s a j
  hball : ∀ (a : Q) (j : ℕ),D.leaf (j+1) (D.path a (j+1))=false→
    Metric.ball (y a) (s a j)⊆interior (D.C (j+1) (D.path a (j+1)))
  hy : ∀ (a : Q) (j : ℕ),D.leaf (j+1) (D.path a (j+1))=false→
    y a∈closure (interior (D.C (j+1) (D.path a (j+1))))
  hw : ∀ j i,D.leaf (j+1) i=false→w j i∈closure (interior (D.C (j+1) i))
  hdist : ∀ (a : Q) (j : ℕ),δ a j=min 1 ‖y a-z a j‖
  hnormal : ∀ j i l,normal j i l≠0
  hfacet : ∀ (a : Q) (j : ℕ),D.leaf (j+1) (D.path a (j+1))=false→
    ∃ l : Fin F,inner ℝ (normal j (D.path a (j+1)) l) (actualChartDirection (z a j))=0

/-- Exact external uniform configuration-density receiver for the
Chan tree, bounded simplex triangulation and clipped facet geometry.
All fields are elementary finite geometric data and true global
crossing counts; this proposition remains external. -/
def ActualSmoothGeometricDensity (d : ℕ) : Prop :=
  ∃ (b bcap S B F : ℕ) (Ccross : ℝ),2≤b ∧ 0<bcap ∧ 0<Ccross ∧
    ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ y : Q→DVec d,(∀ a j,|y a j|≤1)→
      y∈closure {z : Q→DVec d|(∀ a j,|z a j|≤2) ∧
        Nonempty (ActualSmoothTreeGeometry d b bcap S B F Ccross q Q z)}

lemma actualSmoothChartUpper_of_geom_facets_inductive {d : ℕ} (hd : 2≤d)
    (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff)
    (hGeom : ActualSmoothGeometricDensity d)
    (hDPP : ∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (A : ℝ) (hA : 0<A)
    (hLower : ∀ M : ℝ,1≤M→ActualPositiveLineBound d M (A*M^(γ d/2))) :
    ActualSmoothKindChartUpper P d := by
  obtain ⟨b,bcap,S,B,F,Ccross,hb,hcap,hC,hGeom'⟩ := hGeom
  obtain ⟨Cfacet,hCf,hFacet⟩ := hDPP F
  obtain ⟨G,Csingle,hG,hCs,hT⟩ := actualSmooth_chart_sharp_given_geometry_facets (S:=S) (B:=B) hd hb hcap hC P χ.toActualLowCutoff
  let C := G*max (Cfacet*A) (Real.sqrt (B:ℝ)*Csingle)
  have hC' : 0<C := mul_pos hG ((mul_pos hCf hA).trans_le (le_max_left _ _))
  apply actualSmoothKindChartUpper_of_dense P d C hC'
  intro Q instQ q hq hc
  refine ⟨{z : Q→DVec d|(∀ a j,|z a j|≤2) ∧ Nonempty (ActualSmoothTreeGeometry d b bcap S B F Ccross q Q z)},hGeom' q hq hc,?_⟩
  intro y hy h u
  have T := Classical.choice hy.2
  let D := T.D
  have hLoc (j : ℕ) (hj : j≤D.J) (i : D.I (j+1)) (hLeaf : D.leaf (j+1) i=false) (w : ActualL2 (d+1)) :
      actualOutputLp 2 (actualFamilyMax (fun p : {a : Q //D.path a (j+1)=i}×PositiveRational=>
          actualFourierMultiplier (actualSmoothLowSymbol P χ.toActualLowCutoff (y p.1.val) (p.2.val:ℝ) (T.δ p.1.val j)) w))≤
          ENNReal.ofReal ((Cfacet*A)*(2*q/(b:ℝ)^j)^(γ d/2))*ENNReal.ofReal ‖w‖ := by
    let M := 2*q/(b:ℝ)^j
    have hM : 1≤M := by
      unfold M
      rw [one_le_div (by positivity)]
      have HH := pow_le_pow_right₀ (show 1≤(b:ℝ) by exact_mod_cast (show 1≤b by omega)) hj
      linarith [D.hJ]
    have hFac (a : {a : Q //D.path a (j+1)=i}) :
        ∃ l : Fin F,inner ℝ (T.normal j i l) (actualChartDirection (T.z a.val j))=0 := by
      have ha : T.D.path a.val (j+1)=i := a.property
      have H := T.hfacet a.val j (by change T.D.leaf (j+1) (T.D.path a.val (j+1))=false; rw [ha]; exact hLeaf)
      rw [ha] at H
      exact H
    have H := hFacet M (A*M^(γ d/2)) hM (by positivity) (D.hCard j hj i hLeaf) (hLower M hM)
      (fun a=>y a.val) (fun a=>T.z a.val j) (fun a=>T.δ a.val j) (T.normal j i)
      (fun a=>hy.1 a.val) (fun a=>T.hdist a.val j) (T.hnormal j i) hFac w
    convert H using 2
    rw [mul_assoc]
  exact hT q hq y hy.1 D T.δ T.s T.w T.hδ0 T.hδ1 T.hδs T.hball T.hy T.hw (Cfacet*A) (by positivity) hLoc h u

/-- Base-to-all-dimensions sharp line induction of the original paper,
conditional precisely on the named external Katz, actual geometric, and
facet-switch inputs. Every analytic step beyond those inputs uses the
actual physical/symbol receivers already proved. -/
theorem actualSmoothChartUpper_all_dimensions (P : ActualPositiveBandlimitedKernel)
    (χ : ActualSmoothCompactLowCutoff) (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hDPP : ∀ d : ℕ,2≤d→∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ) :
    ∀ d : ℕ,2≤d→ActualSmoothKindChartUpper P d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d IH =>
    intro hd
    have hγ : 0<γ d/2 := by linarith [(tree_exponents_order hd).1]
    by_cases h2 : d=2
    · subst d
      obtain ⟨C,hC,hK⟩ := hKatz
      obtain ⟨A,hA,hAbs⟩ := log_two_add_le_const_rpow hγ
      refine actualSmoothChartUpper_of_geom_facets_inductive hd P χ (hGeom _ hd) (hDPP _ hd) (C*A) (by positivity) ?_
      intro M hM Q instQ hc v hv u
      refine (hK M hM hc v hv u).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
      calc
        _ ≤ C*(A*M^(γ 2/2)) := mul_le_mul_of_nonneg_left (hAbs M hM) hC.le
        _ = _ := by ring
    · obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d≠0 by omega)
      have he : 2≤e := by omega
      have hC_e := IH e (by omega) he
      obtain ⟨C,hC,hL⟩ := actualLineLabel_L2_from_smooth_global P (actualSmoothKind_global_from_chart P hC_e)
      refine actualSmoothChartUpper_of_geom_facets_inductive hd P χ (hGeom _ hd) (hDPP _ hd) C hC ?_
      intro M hM Q instQ hc v hv u
      refine (hL M hM hc v hv u).1.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
      have H := Real.rpow_le_rpow_of_exponent_le hM (an_le_γ_half hd)
      exact mul_le_mul_of_nonneg_left H hC.le

/-- The exact original p=2 line bounds from the three explicitly named
external inputs, with all geometric/analytic reductions now proved.
No unconditional claim is made for these still-unformalized inputs. -/
theorem paper_line_L2_upper_from_external_theorems (P : ActualPositiveBandlimitedKernel)
    (χ : ActualSmoothCompactLowCutoff) (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hDPP : ∀ d : ℕ,2≤d→∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ) :
    PaperLineL2Upper :=
  paper_line_L2_upper_from_chart P (actualSmoothChartUpper_all_dimensions P χ hKatz hGeom hDPP)

end
end R411
