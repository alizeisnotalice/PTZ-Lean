import R493.WeightedAssembly
import R493.MassSquare
import R493.ScaledMass
import R493.MainDensityReceiver
import R493.ChainReceiver
namespace R493
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal Classical FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2800000

lemma chainCost_le_window (r0 lam : ℝ) (u : ℕ→ℕ) (J L : ℕ)
    (hr : 0 ≤ r0) (hlam : 1 < lam) (hu : ∀ i < J,u i ≤ L) :
    actualChainCost r0 lam u J≤(J:ℝ)*r0*(2:ℝ)^L := by
  unfold actualChainCost chainPrefix
  calc
    _ ≤ ∑ _i ∈ Finset.range J,r0*(2:ℝ)^L := by
      apply Finset.sum_le_sum
      intro i hi
      unfold chainScale
      apply mul_le_mul
      · unfold chainRadius
        have hp : 1 ≤ lam^(i+1) := one_le_pow₀ hlam.le
        exact div_le_self hr hp
      · exact pow_le_pow_right₀ (by norm_num) (hu i (Finset.mem_range.mp hi))
      · positivity
      · exact hr
    _ = _ := by simp; ring

/-- All real physical holes and any nonconsecutive admissible frequency
offsets: the weighted lower mass is derived from BF only. -/
theorem normalized_capture_from_BF (d : ℕ) (ν c C H delta : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hC : 0 < C) (hH : 0 < H) (hδ : 0 < delta)
    (hBF : BFLocalEstimate d ν c C H delta) :
    ∃ J m : ℕ,0 < J ∧ 0 < m ∧ ∃ Cstar : ℝ,1 ≤ Cstar ∧
    ∀ (L : ℕ) (X S : Set (DVec d)) (hX : X.Nonempty) (u : ℕ→ℕ),
      BallPorous X ν (1/2) → m ≤ u 0 →
      (∀ j,j+1 < J→u j+m ≤ u (j+1)) →
      (∀ j < J,u j ≤ L) → (∀ j < J,LinePorous S ν ((2:ℝ)^(u j))) →
      ∀ g : ActualL2 d,FreqSupport g S →
        weightedMass X 1 g/(4*Cstar^2*(Real.exp (C*((J:ℝ)*(1+Real.sqrt d)*(2:ℝ)^L)))^2) ≤
        ∫ x in farFrom X (ν/4) 1,weightedDensity X 1 g x := by
  obtain ⟨φ,hφsupp,hφlo⟩ := cutoff_exists d
  obtain ⟨Cb,hCb,hOverlap⟩ := weightedLattice_bound φ
  let Cstar := Real.sqrt ((1+Real.sqrt (d:ℝ)/2)*Cb)
  have hCstar : 1 ≤ Cstar := by
    apply (Real.le_sqrt (by norm_num : 0 ≤ (1:ℝ)) (by positivity)).2
    have hs := Real.sqrt_nonneg (d:ℝ)
    nlinarith
  have hCstarPos : 0 < Cstar := by linarith
  let ε := 1/(2*Cstar)
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨J,m,hJ,hm,hchain⟩ := actualChain_from_BF d ν c C H delta (ν/4) ε hν hc hC.le hH hδ (by positivity) he hBF
  refine ⟨J,m,hJ,hm,Cstar,hCstar,?_⟩
  intro L X S hX u hPor hu0 hsep hub hSP g hg
  obtain ⟨z,hz⟩ := allCellHoles hν hX hPor
  let U (k : LatticeIndex d) := Metric.ball (z k) (ν/4)
  let P := Real.exp (C*((J:ℝ)*(1+Real.sqrt (d:ℝ))*(2:ℝ)^L))
  have hP : 0 < P := Real.exp_pos _
  have hpCost := chainCost_le_window (1+Real.sqrt (d:ℝ)) (1+delta/2) u J L (by positivity) (by linarith) hub
  have hpre : Real.exp (C*actualChainCost (1+Real.sqrt d) (1+delta/2) u J) ≤ P :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpCost hC.le)
  have hlocal : ∀ k ∈ (Set.univ : Set (LatticeIndex d)),
      regionNorm (latticeCell k) (boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) g) ≤
      P*regionNorm (U k) (boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) g)+ε*‖boundedMul (schwartzBounded (translateSchwartz (latticePoint k) φ)) g‖ := by
    intro k hk
    let φk := translateSchwartz (latticePoint k) φ
    let gk := boundedMul (schwartzBounded φk) g
    have hband : ∀ ξ, (1:ℝ)<‖ξ‖→𝓕 (⇑φk) ξ=0 := by
      intro ξ hξ
      change 𝓕 (⇑(translateSchwartz (latticePoint k) φ)) ξ=0
      rw [translateSchwartz_fourier,hφsupp ξ hξ,mul_zero]
    have hfreq : FreqSupport gk (bufferedSet S 1) := frequencyLocalization 1 φk hband g hg
    have hCh := hchain S u hu0 hsep hSP gk hfreq (z k)
    have hCell := regionNorm_mono (latticeCell_outerBall k (z k) (hz k).1) gk
    exact hCell.trans (hCh.trans (add_le_add_right (mul_le_mul_of_nonneg_right hpre (Real.sqrt_nonneg _)) _))
  have hwhole := weighted_partial_receiver φ Cb hCb hφlo hOverlap X g Set.univ U
    (fun _=>Metric.isOpen_ball.measurableSet) (fun k=>(hz k).2.1) P ε hP.le he.le hlocal
  dsimp only at hwhole
  have hD : (⋃ k ∈ (Set.univ : Set (LatticeIndex d)),latticeCell k)=Set.univ := by
    simpa using (latticeCell_cover (d:=d))
  have hW : (⋃ k ∈ (Set.univ : Set (LatticeIndex d)),U k) ⊆ farFrom X (ν/4) 1 := by
    intro x hx
    obtain ⟨k,hk,hx'⟩ := Set.mem_iUnion₂.mp hx
    exact (hz k).2.2 hx'
  rw [hD,setIntegral_univ] at hwhole
  change Real.sqrt (weightedMass X 1 g) ≤ Cstar*P*Real.sqrt (∫ x in ⋃ k ∈ (Set.univ : Set (LatticeIndex d)), U k,weightedDensity X 1 g x)+
    Cstar*ε*Real.sqrt (weightedMass X 1 g) at hwhole
  let V := ∫ x in ⋃ k ∈ (Set.univ : Set (LatticeIndex d)), U k,weightedDensity X 1 g x
  have hV : 0 ≤ V := by
    apply setIntegral_nonneg (MeasurableSet.biUnion Set.countable_univ (fun _ _=>Metric.isOpen_ball.measurableSet))
    intro x hx
    exact weightedDensity_nonneg X (by norm_num) g x
  have hMass := massSquare_all V (weightedMass X 1 g) Cstar P hV
    (weightedMass_nonneg X (by norm_num) g) hCstarPos hP hwhole
  have hVfar : V≤∫ x in farFrom X (ν/4) 1,weightedDensity X 1 g x := setIntegral_mono_set (weightedDensity_integrable X (by norm_num) g).restrict
      (Filter.Eventually.of_forall fun x=>weightedDensity_nonneg X (by norm_num : 0 < (1:ℝ)) g x)
      (Eventually.of_forall fun _ hx=>hW hx)
  exact hMass.trans hVfar

/-- The separated actual global frequency scales can be read as a
natural offset clock within each finite window. -/
lemma window_offsets_exists (B : Finset ℕ) (i L m J : ℕ) (hm : 0 < m) (hJ : 0 < J)
    (h : J*m ≤ (laterInWindow B i L).card) :
    ∃ u : ℕ→ℕ,m ≤ u 0 ∧ (∀ j,j+1 < J→u j+m ≤ u (j+1)) ∧
      (∀ j < J,u j ≤ L ∧ i+u j ∈ B) := by
  obtain ⟨v,hLen,hMem,hPair⟩ := separatedChain_window B i L m J hm h
  let u (j : ℕ) := v.getD j 0-i
  have getBound (j : ℕ) (hj : j < J) :
      i+m ≤ v.getD j 0 ∧ v.getD j 0 ≤ i+L ∧ v.getD j 0 ∈ B := by
    have hj' : j < v.length := by omega
    rw [List.getD_eq_getElem _ _ hj']
    have hh := hMem v[j] (List.getElem_mem hj')
    exact ⟨hh.2.1,hh.2.2,hh.1⟩
  refine ⟨u,?_,?_,?_⟩
  · dsimp [u]
    have h0 := getBound 0 hJ
    omega
  · intro j hj
    have hj' : j < v.length := by omega
    have hj'' : j+1 < v.length := by omega
    have hp := List.pairwise_iff_getElem.mp hPair j (j+1) hj' hj'' (by omega)
    have hlow := getBound j (by omega)
    have hlow2 := getBound (j+1) hj
    dsimp [u]
    have hp' : v.getD j 0+m≤v.getD (j+1) 0 := by
      rw [List.getD_eq_getElem _ _ hj',List.getD_eq_getElem _ _ hj'']
      exact hp
    omega
  · intro j hj
    have hh := getBound j hj
    dsimp [u]
    refine ⟨by omega,?_⟩
    rw [Nat.add_sub_of_le (show i ≤ v.getD j 0 by omega)]
    exact hh.2.2

/-- The sole external input remaining is the actual single-scale BF estimate.
No other weighted, geometric, Fourier, or combinatorial estimate assumed. -/
theorem allWindowCapture_from_BF (d : ℕ) (ν c C H delta : ℝ)
    (hν : 0 < ν) (hc : 0 < c) (hC : 0 < C) (hH : 0 < H) (hδ : 0 < delta)
    (hBF : BFLocalEstimate d ν c C H delta) :
    ∃ K : ℕ,0 < K ∧ ∀ L : ℕ,0 < L→∃ q : ℝ,0 < q ∧ q < 1 ∧ ActualWindowCapture d ν K L q := by
  obtain ⟨J,m,hJ,hm,Cstar,hCstar,hCap⟩ := normalized_capture_from_BF d ν c C H delta hν hc hC hH hδ hBF
  let K := J*m
  let r := ν/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hcs : 0 < Cstar := by linarith
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro L hL
  let P := Real.exp (C*((J:ℝ)*(1+Real.sqrt (d:ℝ))*(2:ℝ)^L))
  have hP : 0 < P := Real.exp_pos _
  have hP1 : 1 ≤ P := Real.one_le_exp (by positivity)
  let κ := (r/(1+2*r))/(4*Cstar^2*P^2)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ1 : κ < 1 := by
    dsimp [κ]
    have h0 : 0 < 1+2*r := by positivity
    have hfrac : r/(1+2*r)<1 := (div_lt_iff₀ h0).2 (by linarith)
    have hden : 1 ≤ 4*Cstar^2*P^2 := by
      have h1 : 1 ≤ Cstar^2 := by nlinarith
      have h2 : 1 ≤ P^2 := by nlinarith
      have h3 := mul_le_mul h1 h2 (by norm_num : 0 ≤ (1:ℝ)) (sq_nonneg Cstar)
      nlinarith
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  refine ⟨1-κ,by linarith,by linarith,?_⟩
  intro N X Y A B hGood hX hY hne f hf i hi
  have hiA : i ∈ A := (Finset.mem_filter.mp hi).1
  have hiCnt : J*m≤(laterInWindow B i L).card := (Finset.mem_filter.mp hi).2
  obtain ⟨u,hu0,hsep,hub⟩ := window_offsets_exists B i L m J hm hJ hiCnt
  let t := dyadicLength i
  have ht : 0 < t := dyadicLength_pos i
  let D := dilationChange (d:=d) t ht.ne'
  let Z := D⁻¹' X
  let S := (fun x : DVec d=>t•x) '' Y
  let g := actualPullback D f
  have hZ : Z.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨D.symm x,by change D (D.symm x  ) ∈ X; rwa [D.apply_symm_apply]⟩
  have hZPor : BallPorous Z ν (1/2) := by
    have hPor := hGood.2.2.1 i hiA
    rw [dyadicPhysical] at hPor
    have hScaled := scaleBallPorous t⁻¹ (inv_pos.mpr ht) hPor
    change BallPorous ((dilationChange t ht.ne')⁻¹' X) ν (1/2)
    rw [dilation_image_preimage t ht X]
    have heq : t⁻¹*(dyadicLength i/2)=1/2 := by
      change t⁻¹*(t/2)=1/2
      calc
        t⁻¹*(t/2)=(t⁻¹*t)/2 := by ring
        _ = 1/2 := by rw [inv_mul_cancel₀ ht.ne']
    rwa [heq] at hScaled
  have hSP : ∀ j<J,LinePorous S ν ((2:ℝ)^(u j)) := by
    intro j hj
    have hPor := hGood.2.2.2 (i+u j) (hub j hj).2
    have hScaled := scaleLinePorous t ht hPor
    change LinePorous S ν (t*(2:ℝ)^(i+u j)) at hScaled
    change LinePorous S ν ((2:ℝ)^(u j))
    have heq : t*(2:ℝ)^(i+u j)=(2:ℝ)^(u j) := by
      unfold t dyadicLength
      rw [pow_add,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
    rwa [heq] at hScaled
  have hg : FreqSupport g S := dilation_freqSupport t ht f Y hf
  have hNorm := hCap L Z S hZ u hZPor hu0 hsep (fun j hj=>(hub j hj).1) hSP g hg
  change weightedMass Z 1 g/(4*Cstar^2*P^2) ≤ ∫ x in farFrom Z r 1,weightedDensity Z 1 g x at hNorm
  have htotal := scaled_totalMass t ht X hne f
  have hfar := scaled_farMass t r ht X hne f
  change weightedMass Z 1 g=actualJacobianFactor D*weightedMass X t f at htotal
  change (∫ x in farFrom Z r 1,weightedDensity Z 1 g x)=
    actualJacobianFactor D*(∫ x in farFrom X r t,weightedDensity X t f x) at hfar
  rw [htotal,hfar,mul_div_assoc] at hNorm
  have hmass := (mul_le_mul_left (actualJacobianFactor_pos D)).mp hNorm
  have hdiff := weightedMass_difference X ht hr.le f
  have hmul := mul_le_mul_of_nonneg_left hmass (show 0 ≤ r/(1+2*r) by positivity)
  have hkc : κ*weightedMass X t f ≤ weightedMass X t f-weightedMass X (t/2) f := by
    have heq : κ*weightedMass X t f=(r/(1+2*r))*(weightedMass X t f/(4*Cstar^2*P^2)) := by
      dsimp [κ]; ring
    rw [heq]
    exact hmul.trans hdiff
  rw [dyadicLength_step]
  change weightedMass X (t/2) f ≤ (1-κ)*weightedMass X t f
  linarith

/-- Paper's exact upper statement proved from BF Lemma 2.1 alone.
The remaining theorem is explicitly a premise; no claim of unconditional proof. -/
theorem paper_R493_upper_from_BF
    (hBF : ∀ d : ℕ,1 ≤ d→∀ ν : ℝ,0 < ν→ν < 1/4→
      ∃ c C H delta : ℝ,0 < c ∧ 0 < C ∧ 0 < H ∧ 0 < delta ∧ delta < 1/16 ∧ BFLocalEstimate d ν c C H delta) :
    PaperR493Upper := by
  apply paper_R493_upper_from_window
  intro d hd ν hν hν'
  obtain ⟨c,C,H,delta,hc,hC,hH,hδ,_,h⟩ := hBF d hd ν hν hν'
  exact allWindowCapture_from_BF d ν c C H delta hν hc hC hH hδ h

end
end R493
