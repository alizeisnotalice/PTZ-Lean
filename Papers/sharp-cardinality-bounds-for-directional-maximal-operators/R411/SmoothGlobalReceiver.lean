import R411.CountableSmoothLimits
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma exists_positiveRat_tendsto (r : ℝ) (hr : 0<r) :
    ∃ z : ℕ→PositiveRational,Tendsto (fun j=>((z j).val:ℝ)) atTop (nhds r) := by
  have H : r∈closure (Set.range (fun q : PositiveRational=>(q.val:ℝ))) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hδ : 0 < min ε (r/2) := lt_min hε (half_pos hr)
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt r hδ
    have hq0 : 0<q := by
      have hh := hq.trans_le (min_le_right _ _)
      rw [Real.dist_eq] at hh
      have hl := (abs_lt.mp hh).1
      have hu := (abs_lt.mp hh).2
      exact_mod_cast (show 0<(q:ℝ) by linarith)
    refine ⟨(q:ℝ),⟨⟨q,hq0⟩,rfl⟩,?_⟩
    exact hq.trans_le (min_le_left _ _)
  obtain ⟨z,hz,hconv⟩ := mem_closure_iff_seq_limit.mp H
  choose q hq using hz
  exact ⟨q,hconv.congr (fun j=>(hq j).symm)⟩

/-- The chart inequality for the actual positive and smooth-Hilbert family,
with arbitrary repeated labels and their same common rational radii.
The previously proved joint hierarchy is its chart receiver. -/
def ActualSmoothKindChartUpper (P : ActualPositiveBandlimitedKernel) (d : ℕ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ (y : Q→DVec d),(∀ a j,|y a j|≤1)→∀ (h : Bool) (u : ActualL2 (d+1)),
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol h P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
        ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖

/-- Exact arbitrary positive real reparameterization of the countable
labelled chart family from its one common all-rational-radius estimate,
proved by genuine strong Fourier parameter limits. -/
theorem actualSmoothKind_arbitrary_radii_from_rat {n : ℕ} {Q : Type*} [Countable Q]
    (P : ActualPositiveBandlimitedKernel) (h : Bool) (v : Q→DVec n) (hv : ∀ a,v a≠0)
    (u : ActualL2 n) (r : Q×PositiveRational→ℝ) (hr : ∀ p,0<r p)
    (K : ℝ≥0∞) (hK : actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)) u))≤K) :
    actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
      actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (r p)) u))≤K := by
  have H (p : Q×PositiveRational) := exists_positiveRat_tendsto (r p) (hr p)
  choose z hz using H
  let F (j : ℕ) (p : Q×PositiveRational) : ActualL2 n :=
    actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) ((z p j).val:ℝ)) u
  let F₀ (p : Q×PositiveRational) : ActualL2 n :=
    actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (r p)) u
  have hconv (p : Q×PositiveRational) : Tendsto (fun j=>F j p) atTop (nhds (F₀ p)) :=
    actualSmoothKind_tendsto h P (fun _=>v p.1) (v p.1) (hv p.1)
      tendsto_const_nhds (fun j=>((z p j).val:ℝ)) (r p) (hz p) u
  have hB (j : ℕ) : actualOutputLp 2 (actualFamilyMax (F j))≤K := by
    refine (actualOutputLp_two_mono (fun x=>?_)).trans hK
    unfold actualFamilyMax
    apply iSup_le
    intro p
    exact le_iSup (fun b : Q×PositiveRational=>‖actualFourierMultiplier (actualSmoothKindSymbol h P (v b.1) (b.2.val:ℝ)) u x‖ₑ)
      (p.1,z p j)
  exact actualCountableFamily_bound_closed F F₀ hconv K hB

/-- True countable-family generic-point removal in the smooth and smooth-
Hilbert chart. As in the Mikhlin case, no analytic estimate at perturbed
points is assumed beyond the uniform generic receiver. -/
theorem actualSmoothKindChartUpper_of_dense (P : ActualPositiveBandlimitedKernel) (d : ℕ)
    (C : ℝ) (hC : 0<C)
    (h : ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
      ∃ U : Set (Q→DVec d),
      (∀ y : Q→DVec d,(∀ a j,|y a j|≤1)→y∈closure U) ∧
      ∀ y∈U,∀ h : Bool,∀ u : ActualL2 (d+1),
        actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
          actualFourierMultiplier (actualSmoothKindSymbol h P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u))≤
          ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖) :
    ActualSmoothKindChartUpper P d := by
  refine ⟨C,hC,?_⟩
  intro Q instQ q hq hc y hy k u
  obtain ⟨U,hU,hB⟩ := h q hq hc
  obtain ⟨z,hz,hconv⟩ := mem_closure_iff_seq_limit.mp (hU y hy)
  have hDir : Continuous (actualChartDirection : DVec d→DVec (d+1)) := by
    unfold actualChartDirection
    apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · exact continuous_const
    · exact (continuous_apply j).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous
  exact actualCountableFamily_bound_closed
    (fun j (p : Q×PositiveRational)=>actualFourierMultiplier (actualSmoothKindSymbol k P (actualChartDirection (z j p.1)) (p.2.val:ℝ)) u)
    (fun p=>actualFourierMultiplier (actualSmoothKindSymbol k P (actualChartDirection (y p.1)) (p.2.val:ℝ)) u)
    (fun p=>actualSmoothKind_tendsto k P (fun j=>actualChartDirection (z j p.1)) (actualChartDirection (y p.1))
      (actualChartDirection_nonzero _) ((hDir.tendsto _).comp (((continuous_apply p.1).tendsto y).comp hconv))
      (fun _=>p.2.val) (p.2.val:ℝ) tendsto_const_nhds u)
    _ (fun j=>hB (z j) (hz j) k u)

/-- Exact scaling of the smooth-family symbols when the direction scale
is negative: the positive average is unchanged and the Hilbert branch
only acquires the factor -1. -/
lemma actualSmoothKind_scale_symbol {n : ℕ} (P : ActualPositiveBandlimitedKernel)
    (h : Bool) (v : DVec n) (c r : ℝ) (hc : c≠0) (ξ : DVec n) :
    (actualSmoothKindSymbol h P (c•v) r).m ξ=
      (if h=true ∧ c<0 then (-1:ℂ) else 1)*(actualSmoothKindSymbol h P v (|c| *r)).m ξ := by
  have hPhi : (actualSmoothSymbol P (c•v) r).m ξ=(actualSmoothSymbol P v (|c| *r)).m ξ := by
    change actualSmoothPhi P (r*inner ℝ ξ (c•v))=actualSmoothPhi P ((|c| *r)*inner ℝ ξ v)
    rw [real_inner_smul_right]
    rcases lt_or_gt_of_ne hc with hneg|hpos
    · rw [abs_of_neg hneg,show r*(c*inner ℝ ξ v)=-((-c*r)*inner ℝ ξ v) by ring,actualSmoothPhi_even]
    · rw [abs_of_pos hpos]; congr 1; ring
  cases h
  · simpa [actualSmoothKindSymbol] using hPhi
  have hSign : (actualHilbertSymbol (c•v)).m ξ=
      (if c<0 then (-1:ℂ) else 1)*(actualHilbertSymbol v).m ξ := by
    change actualSign1D (inner ℝ ξ (c•v))=(if c<0 then (-1:ℂ) else 1)*actualSign1D (inner ℝ ξ v)
    rw [real_inner_smul_right]
    rcases lt_or_gt_of_ne hc with hneg|hpos
    · rw [if_pos hneg]
      rcases lt_trichotomy (inner ℝ ξ v) 0 with hh|hh|hh
      · rw [actualSign1D_pos (mul_pos_of_neg_of_neg hneg hh),actualSign1D_neg hh]; ring
      · simp [hh,actualSign1D]
      · rw [actualSign1D_neg (mul_neg_of_neg_of_pos hneg hh),actualSign1D_pos hh]; ring
    · rw [if_neg hpos.not_lt,actualSign1D_pos_scale c _ hpos,one_mul]
  change _*_=(if true=true ∧ c<0 then (-1:ℂ) else 1)*(_*_)
  rw [hPhi,hSign]
  simp only [true_and,eq_self]
  ring


lemma actualFourierMultiplier_scalarSymbol {n : ℕ} (m₁ m₂ : ActualSymbol n) (c : ℂ)
    (h : ∀ ξ,m₁.m ξ=c*m₂.m ξ) (u : ActualL2 n) :
    actualFourierMultiplier m₁ u=c•actualFourierMultiplier m₂ u := by
  apply (actualFourierL2 n).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae m₁ u,
    actualFourierMultiplier_freq_ae m₂ u,
    Lp.coeFn_smul c (actualFourierL2 n (actualFourierMultiplier m₂ u))] with ξ h1 h2 h3
  rw [h1,h3,Pi.smul_apply,h2,h ξ,smul_eq_mul,mul_assoc]

def ActualSmoothKindGlobalUpper (P : ActualPositiveBandlimitedKernel) (d : ℕ) : Prop :=
  ∃ C : ℝ,0<C ∧ ∀ {Q : Type} [Fintype Q] (q : ℝ),1≤q→(Fintype.card Q:ℝ)≤q→
    ∀ (v : Q→DVec (d+1)),(∀ a,v a≠0)→∀ (h : Bool) (u : ActualL2 (d+1)),
      actualOutputLp 2 (actualFamilyMax (fun p : Q×PositiveRational=>
        actualFourierMultiplier (actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)) u))≤
      ENNReal.ofReal (C*q^(an (d+1)))*ENNReal.ofReal ‖u‖

/-- Arbitrary physical directions, any nonzero real scales, and all
rational radius parameters are recovered from the normalized-chart
receiver with the true √n group cost. The sign change of the Hilbert
factor under negative scaling is explicitly handled in L². -/
theorem actualSmoothKind_global_from_chart {d : ℕ} (P : ActualPositiveBandlimitedKernel)
    (hChart : ActualSmoothKindChartUpper P d) : ActualSmoothKindGlobalUpper P d := by
  obtain ⟨C,hC,hBound⟩ := hChart
  refine ⟨Real.sqrt ((d+1:ℕ):ℝ)*C,by positivity,?_⟩
  intro Q instQ q hq hc v hv h u
  have H (a : Q) := actualChartNormalize_exists (v a) (hv a)
  choose group c hc₀ y hy heq using H
  let K := C*q^(an (d+1))
  have hK : 0≤K := by positivity
  let m (p : Q×PositiveRational) := actualSmoothKindSymbol h P (v p.1) (p.2.val:ℝ)
  have hLocal (i : Fin (d+1)) (w : ActualL2 (d+1)) :
      actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (m p.val) w x‖ₑ)≤
        ENNReal.ofReal K*ENNReal.ofReal ‖w‖ := by
    let Q' := {a : Q //group a=i}
    let T (p : Q'×PositiveRational) :=
      actualSmoothKindSymbol h P (actualChartDirection (y p.1.val)) (|c p.1.val| *(p.2.val:ℝ))
    have hcNat : Fintype.card Q'≤Fintype.card Q := Fintype.card_subtype_le _
    have hc' : (Fintype.card Q':ℝ)≤q := (show (Fintype.card Q':ℝ)≤Fintype.card Q by exact_mod_cast hcNat).trans hc
    have hT (z : ActualL2 (d+1)) :
      actualOutputLp 2 (actualFamilyMax (fun p=>actualFourierMultiplier (T p) z))≤ENNReal.ofReal K*ENNReal.ofReal ‖z‖ :=
      actualSmoothKind_arbitrary_radii_from_rat P h (fun a : Q'=>actualChartDirection (y a.val))
        (fun a=>actualChartDirection_nonzero _) z (fun p=>|c p.1.val| *(p.2.val:ℝ))
        (fun p=>mul_pos (abs_pos.mpr (hc₀ p.1.val)) (by exact_mod_cast p.2.property)) _
        (hBound q hq hc' (fun a=>y a.val) (fun a=>hy a.val) h z)
    let U (p : Q'×PositiveRational) := actualPulledSymbol (actualChartSwap i) (T p)
    have hU := actual_symbol_family_coordinate_bound_L2 (actualChartSwap i) T K hK hT w
    let f (p : {p : Q×PositiveRational //group p.1=i}) : Q'×PositiveRational := (⟨p.val.1,p.property⟩,p.val.2)
    let sg (a : Q) : ℂ := if h=true ∧ c a<0 then -1 else 1
    have hSym (p : {p : Q×PositiveRational //group p.1=i}) :
      ∀ ξ,(m p.val).m ξ=sg p.val.1*(U (f p)).m ξ := by
      intro ξ
      have hv' : actualChartSwap i (v p.val.1)=c p.val.1•actualChartDirection (y p.val.1) := by
        simpa only [p.property] using heq p.val.1
      have hInner : inner ℝ ξ (v p.val.1)=inner ℝ (actualChartSwap i ξ)
          (c p.val.1•actualChartDirection (y p.val.1)) := by
        rw [← hv',actualChartSwap_inner]
      have H₀ : (actualSmoothKindSymbol h P (v p.val.1) (p.val.2.val:ℝ)).m ξ=
          (actualSmoothKindSymbol h P (c p.val.1•actualChartDirection (y p.val.1)) (p.val.2.val:ℝ)).m (actualChartSwap i ξ) := by
        cases h
        · change actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ ξ (v p.val.1))=
            actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ (actualChartSwap i ξ) (c p.val.1•actualChartDirection (y p.val.1)))
          rw [hInner]
        · change actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ ξ (v p.val.1))*actualSign1D (inner ℝ ξ (v p.val.1))=
            actualSmoothPhi P ((p.val.2.val:ℝ)*inner ℝ (actualChartSwap i ξ) (c p.val.1•actualChartDirection (y p.val.1)))*
              actualSign1D (inner ℝ (actualChartSwap i ξ) (c p.val.1•actualChartDirection (y p.val.1)))
          rw [hInner]
      -- The equality H₀ contains no sign factor; it is a pure coordinate change.
      unfold m U T f sg
      rw [H₀]
      exact actualSmoothKind_scale_symbol P h (actualChartDirection (y p.val.1)) (c p.val.1) (p.val.2.val:ℝ)
        (hc₀ p.val.1) (actualChartSwap i ξ)
    have hMul (p : {p : Q×PositiveRational //group p.1=i}) :
        actualFourierMultiplier (m p.val) w=sg p.val.1•actualFourierMultiplier (U (f p)) w :=
      actualFourierMultiplier_scalarSymbol _ _ _ (hSym p) w
    have hNorm (p : {p : Q×PositiveRational //group p.1=i}) :
        ∀ᵐ x : DVec (d+1) ∂volume,‖actualFourierMultiplier (m p.val) w x‖ₑ=
          ‖actualFourierMultiplier (U (f p)) w x‖ₑ := by
      rw [hMul]
      filter_upwards [Lp.coeFn_smul (sg p.val.1) (actualFourierMultiplier (U (f p)) w)] with x hx
      rw [hx,Pi.smul_apply,smul_eq_mul,enorm_mul]
      have hsg : ‖sg p.val.1‖ₑ=1 := by unfold sg; split_ifs <;> simp
      rw [hsg,one_mul]
    have hmax : (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (m p.val) w x‖ₑ)=ᵐ[volume]
        (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (U (f p)) w x‖ₑ) := by
      filter_upwards [ae_all_iff.mpr hNorm] with x hx
      simp_rw [hx]
    have hmax' : actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (m p.val) w x‖ₑ)=
        actualOutputLp 2 (fun x=>⨆ p : {p : Q×PositiveRational //group p.1=i},‖actualFourierMultiplier (U (f p)) w x‖ₑ) := by
      unfold actualOutputLp
      congr 1
      apply lintegral_congr_ae
      exact hmax.mono (fun x hx=>congrArg (fun y : ℝ≥0∞=>y^(2:ℝ)) hx)
    rw [hmax']
    refine (actualOutputLp_two_mono (fun x=>?_)).trans hU
    apply iSup_le
    intro p
    exact le_iSup (fun p : Q'×PositiveRational=>‖actualFourierMultiplier (U p) w x‖ₑ) (f p)
  have H := actualCountableFamily_union_L2 (fun p : Q×PositiveRational=>group p.1) m K hK hLocal u
  convert H using 2
  rw [Fintype.card_fin]
  unfold K
  congr 1
  ring

end
end R411
