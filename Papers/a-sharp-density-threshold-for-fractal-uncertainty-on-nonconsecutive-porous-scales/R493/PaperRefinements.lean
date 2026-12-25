import R493.PartialExact
import R493.ScaledMass
import R493.BFWeightedReceiver
namespace R493
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2800000

lemma weightedMass_pos {d : ℕ} (X : Set (DVec d)) {t : ℝ} (ht : 0 < t)
    (f : ActualL2 d) (hf : f ≠ 0) : 0 < weightedMass X t f := by
  have hn := weightedMass_nonneg X ht f
  by_contra! h
  have he : weightedMass X t f=0 := le_antisymm h hn
  have hzero := (integral_eq_zero_iff_of_nonneg (weightedDensity_nonneg X ht f)
    (weightedDensity_integrable X ht f)).mp he
  apply hf
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hzero] with x hx
  have H : distanceWeight X t x*‖f x‖^2=0 := hx
  have hs : ‖f x‖^2=0 := (mul_eq_zero.mp H).resolve_left (distanceWeight_pos X ht x).ne'
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f x)])

def physicalCellUnion {d : ℕ} (t : ℝ) (G : Set (LatticeIndex d)) : Set (DVec d) :=
  (fun x=>t•x) '' cellUnion G

lemma physicalCellUnion_measurable {d : ℕ} (t : ℝ) (ht : 0 < t) (G : Set (LatticeIndex d)) :
    MeasurableSet (physicalCellUnion t G) := by
  change MeasurableSet ((dilationChange t ht.ne') '' cellUnion G)
  exact (dilationChange t ht.ne').toHomeomorph.measurableEmbedding.measurableSet_image.mpr (cellUnion_measurable G)

lemma normalizedCellUnion_preimage {d : ℕ} (t : ℝ) (ht : 0 < t) (G : Set (LatticeIndex d)) :
    (dilationChange t ht.ne')⁻¹' physicalCellUnion t G=cellUnion G := by
  change (dilationChange t ht.ne')⁻¹' ((dilationChange t ht.ne') '' cellUnion G)=_
  exact Set.preimage_image_eq _ (dilationChange t ht.ne').injective

lemma normalizedHoles {d : ℕ} (t r : ℝ) (ht : 0 < t) (hr : 0 < r)
    (X : Set (DVec d)) (hX : X.Nonempty) (G : Set (LatticeIndex d)) (z : LatticeIndex d→DVec d)
    (h : ∀ k ∈ G,
      Metric.ball (t•z k) (2*r*t) ⊆ Metric.ball (t•latticePoint k) (t/4) ∧
        Disjoint (Metric.ball (t•z k) (2*r*t)) X) :
    (∀ k ∈ G,Metric.ball (z k) r⊆latticeCell k) ∧
      holeUnion G z r⊆farFrom ((dilationChange t ht.ne')⁻¹' X) r 1 := by
  let A := dilationChange (d:=d) t ht.ne'
  let Z := A⁻¹' X
  have hZ : Z.Nonempty := by
    obtain ⟨x,hx⟩ := hX
    exact ⟨A.symm x,by change A (A.symm x) ∈ X; rwa [A.apply_symm_apply]⟩
  have h1 : ∀ k ∈ G,Metric.ball (z k) (2*r)⊆Metric.ball (latticePoint k) (1/4) := by
    intro k hk w hw
    have hmem : t•w∈Metric.ball (t•z k) (2*r*t) := by
      rw [Metric.mem_ball,dilation_distance t ht]
      rw [Metric.mem_ball] at hw
      nlinarith
    have hout := (h k hk).1 hmem
    rw [Metric.mem_ball,dilation_distance t ht] at hout
    rw [Metric.mem_ball]
    exact (mul_lt_mul_left ht).mp (by linarith)
  have h2 : ∀ k ∈ G,Disjoint (Metric.ball (z k) (2*r)) Z := by
    intro k hk
    apply Set.disjoint_left.mpr
    intro w hw hW
    have hmem : t•w∈Metric.ball (t•z k) (2*r*t) := by
      rw [Metric.mem_ball,dilation_distance t ht]
      rw [Metric.mem_ball] at hw
      nlinarith
    exact Set.disjoint_left.mp (h k hk).2 hmem hW
  refine ⟨fun k hk=>(Metric.ball_subset_ball (by linarith)).trans ((h1 k hk).trans (latticeCell_ball_inside k)),?_⟩
  intro w hw
  obtain ⟨k,hk,hw⟩ := Set.mem_iUnion₂.mp hw
  change w∈farFrom Z r 1
  have H := innerHole_far Z (z k) r 1 hr.le (by norm_num) hZ
  rw [mul_one,mul_one] at H
  exact H (h2 k hk) hw

lemma physicalPartialMass_bound {d : ℕ} (X : Set (DVec d)) (t : ℝ) (ht : 0 < t)
    (G : Set (LatticeIndex d)) (f : ActualL2 d) :
    0 ≤ (∫ x in physicalCellUnion t G,weightedDensity X t f x) ∧
      (∫ x in physicalCellUnion t G,weightedDensity X t f x)≤weightedMass X t f := by
  refine ⟨setIntegral_nonneg (physicalCellUnion_measurable t ht G)
    (fun x _=>weightedDensity_nonneg X ht f x),?_⟩
  exact setIntegral_le_integral (weightedDensity_integrable X ht f)
    (Eventually.of_forall (weightedDensity_nonneg X ht f))

/-- Literal normalized partial-hole contraction. The numerator uses actual
physical selected cell union; the same original fixed f is used. -/
theorem paper_partial_physical (d : ℕ) (hd : 1 ≤ d) (ν : ℝ)
    (hν : 0 < ν) (hν' : ν < 1/4) :
    ∃ C Cstar delta : ℝ,0 < C ∧ 1 ≤ Cstar ∧ 0 < delta ∧ delta < 1/16 ∧
      ∀ J : ℕ,0 < J → chainRadius (1+Real.sqrt d) (1+delta/2) J ≤ ν/4 →
      ∀ ε : ℝ,0 < ε→ε < 1→∃ m : ℕ,0 < m ∧
      ∀ (i : ℕ) (X Y : Set (DVec d)),X.Nonempty→∀ (u : ℕ→ℕ),m≤u 0 →
      (∀ j,j+1<J→u j+m≤u (j+1)) →
      (∀ j<J,LinePorous Y ν ((2:ℝ)^(i+u j))) →
      ∀ (f : ActualL2 d),FreqSupport f Y → f≠0 →
      ∀ (G : Set (LatticeIndex d)) (z : LatticeIndex d→DVec d),
      let t := dyadicLength i
      let r := ν/4
      (∀ k∈G,Metric.ball (t•z k) (2*r*t)⊆Metric.ball (t•latticePoint k) (t/4) ∧
          Disjoint (Metric.ball (t•z k) (2*r*t)) X) →
      let E := actualChainCost (1+Real.sqrt d) (1+delta/2) u J
      let M := weightedMass X t f
      let θ := (∫ x in physicalCellUnion t G,weightedDensity X t f x)/M
      0 ≤ θ ∧ θ ≤ 1 ∧
      weightedMass X (t/2) f ≤
       (1-(r/(1+2*r))*Cstar⁻¹^2*Real.exp (-2*C*E)*(max 0 (Real.sqrt θ-Cstar*ε))^2)*M := by
  obtain ⟨C,Cs,δ,hC,hCs,hδ,hδ',Hp⟩ := exact_weighted_partial d hd ν (ν/4) hν hν' (by positivity)
  refine ⟨C,Cs,δ,hC,hCs,hδ,hδ',?_⟩
  intro J hJ hrJ ε he he'
  obtain ⟨m,hm,Hpart⟩ := Hp J hJ hrJ ε he he'
  refine ⟨m,hm,?_⟩
  intro i X Y hX u hu0 hsep hPor f hf hne G z
  dsimp only
  intro hholes
  let t := dyadicLength i
  let r := ν/4
  let ht := dyadicLength_pos i
  let A := dilationChange (d:=d) t ht.ne'
  let Z := A⁻¹' X
  let S := (fun x:DVec d=>t•x) '' Y
  let g := actualPullback A f
  let E := actualChainCost (1+Real.sqrt d) (1+δ/2) u J
  let P := Real.exp (C*E)
  let M := weightedMass X t f
  let D := ∫ x in physicalCellUnion t G,weightedDensity X t f x
  let V := ∫ x in farFrom X r t,weightedDensity X t f x
  let θ := D/M
  have hM : 0 < M := weightedMass_pos X ht f hne
  have hD := physicalPartialMass_bound X t ht G f
  change 0≤D ∧ D≤M at hD
  have hV : 0≤V := setIntegral_nonneg (farFrom_measurable X r t) (fun x _=>weightedDensity_nonneg X ht f x)
  have hP : 0<P := Real.exp_pos _
  have hCs' : 0<Cs := by linarith
  have hSP : ∀ j<J,LinePorous S ν ((2:ℝ)^(u j)) := by
    intro j hj
    have H := scaleLinePorous t ht (hPor j hj)
    change LinePorous S ν (t*(2:ℝ)^(i+u j)) at H
    rwa [dyadicFrequency i (i+u j) (by omega),Nat.add_sub_cancel_left] at H
  have hge := normalizedHoles t r ht (by dsimp [r]; positivity) X hX G z hholes
  have hgl := Hpart Z S u hu0 hsep hSP g (dilation_freqSupport t ht f Y hf) G z hge.1
  have hh : Real.sqrt (∫ x in cellUnion G,weightedDensity Z 1 g x) ≤
      Cs*P*Real.sqrt (∫ x in holeUnion G z r,weightedDensity Z 1 g x)+Cs*ε*Real.sqrt (weightedMass Z 1 g) := hgl.1
  have hunion : (∫ x in holeUnion G z r,weightedDensity Z 1 g x) ≤ ∫ x in farFrom Z r 1,weightedDensity Z 1 g x := setIntegral_mono_set (weightedDensity_integrable Z (by norm_num : 0 < (1:ℝ)) g).restrict
    (Eventually.of_forall (weightedDensity_nonneg Z (by norm_num : 0 < (1:ℝ)) g))
    (Eventually.of_forall (fun x hx=>hge.2 hx))
  have hh' := hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hunion)
    (mul_nonneg hCs'.le hP.le)) _)
  have hDscale := scaled_setMass t ht X (physicalCellUnion t G) hX
    (physicalCellUnion_measurable t ht G) f
  change (∫ x in A⁻¹' physicalCellUnion t G,weightedDensity Z 1 g x)=actualJacobianFactor A*D at hDscale
  have heq : A⁻¹' physicalCellUnion t G=cellUnion G := normalizedCellUnion_preimage t ht G
  rw [heq] at hDscale
  have hMscale : weightedMass Z 1 g=actualJacobianFactor A*M := scaled_totalMass t ht X hX f
  have hVscale : (∫ x in farFrom Z r 1,weightedDensity Z 1 g x)=actualJacobianFactor A*V := scaled_farMass t r ht X hX f
  rw [hDscale,hMscale,hVscale,Real.sqrt_mul (actualJacobianFactor_pos A).le,
    Real.sqrt_mul (actualJacobianFactor_pos A).le,Real.sqrt_mul (actualJacobianFactor_pos A).le] at hh'
  have hhphys : Real.sqrt D≤Cs*P*Real.sqrt V+Cs*ε*Real.sqrt M := by
    apply (mul_le_mul_left (Real.sqrt_pos.mpr (actualJacobianFactor_pos A))).mp
    convert hh' using 1 <;> ring
  have hθ0 : 0≤θ := div_nonneg hD.1 hM.le
  have hθ1 : θ≤1 := (div_le_one hM).mpr hD.2
  have hDθ : D=M*θ := by dsimp [θ]; field_simp
  rw [hDθ,Real.sqrt_mul hM.le] at hhphys
  have hmax : Real.sqrt M*(max 0 (Real.sqrt θ-Cs*ε))≤Cs*P*Real.sqrt V := by
    rw [mul_max_of_nonneg _ _ (Real.sqrt_nonneg M),mul_zero,mul_sub]
    exact max_le (by positivity) (by linarith)
  have hsq := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg M) (le_max_left _ _)) (by positivity)).mpr hmax
  rw [mul_pow,Real.sq_sqrt hM.le,mul_pow,mul_pow,Real.sq_sqrt hV] at hsq
  have hcost : M*(max 0 (Real.sqrt θ-Cs*ε))^2/(Cs^2*P^2)≤V := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiff := weightedMass_difference X ht (show 0≤r by dsimp [r]; positivity) f
  have hfrac : 0≤r/(1+2*r) := by dsimp [r]; positivity
  have hineq := (mul_le_mul_of_nonneg_left hcost hfrac).trans hdiff
  have hExp : Real.exp (-2*C*E)=(P^2)⁻¹ := by
    unfold P
    rw [←Real.exp_nat_mul,←Real.exp_neg]
    congr 1
    push_cast
    ring
  change 0≤θ ∧ θ≤1 ∧ weightedMass X (t/2) f≤(1-r/(1+2*r)*Cs⁻¹^2*Real.exp (-2*C*E)*(max 0 (Real.sqrt θ-Cs*ε))^2)*M
  refine ⟨hθ0,hθ1,?_⟩
  rw [hExp]
  have H : r/(1+2*r)*(M*(max 0 (Real.sqrt θ-Cs*ε))^2/(Cs^2*P^2)) =
    r/(1+2*r)*Cs⁻¹^2*(P^2)⁻¹*(max 0 (Real.sqrt θ-Cs*ε))^2*M := by
    field_simp [hCs'.ne',hP.ne']
    ring
  rw [H] at hineq
  linarith

/-- Literal last sentence of Proposition partial. -/
theorem paper_partial_uniform_factor (θ θ0 Cs ε : ℝ) (hθ0:0<θ0)
    (hle:θ0≤θ) (hCs:0<Cs) (he:ε≤Real.sqrt θ0/(2*Cs)) :
    θ0/4≤(max 0 (Real.sqrt θ-Cs*ε))^2 := by
  have H:=Real.sqrt_le_sqrt hle
  have Hcost:= (le_div_iff₀ (show 0<2*Cs by positivity)).mp he
  have hmax : Real.sqrt θ0/2 ≤ max 0 (Real.sqrt θ-Cs*ε) := (show Real.sqrt θ0/2≤Real.sqrt θ-Cs*ε by nlinarith).trans (le_max_right _ _)
  have hs:0≤Real.sqrt θ0/2:=by positivity
  have hh: (Real.sqrt θ0/2)^2≤(max 0 (Real.sqrt θ-Cs*ε))^2 := (sq_le_sq₀ hs (le_max_left _ _)).mpr hmax
  rwa [div_pow,Real.sq_sqrt hθ0.le,show (2:ℝ)^2=4 by norm_num] at hh

end
end R493
