import R493.PaperRefinements
import R493.GreedyOptimal
namespace R493
open MeasureTheory Set Filter Metric Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2800000

def feasibleGreedy (A B : Finset ℕ) (J m : ℕ) : Finset ℕ :=
  A.filter (fun i=>(greedyList B m J i).isSome)

def greedyCost (B : Finset ℕ) (J m : ℕ) (r0 lam : ℝ) (i : ℕ) : ℝ :=
  listedCost r0 lam i ((greedyList B m J i).getD [])

lemma greedyCost_nonneg (B : Finset ℕ) (J m : ℕ) (r0 lam : ℝ) (hr : 0≤r0) (hl : 0<lam) (i : ℕ) :
    0 ≤ greedyCost B J m r0 lam i := by
  unfold greedyCost listedCost actualChainCost chainPrefix chainScale chainRadius
  positivity

lemma greedy_offsets (B : Finset ℕ) (i J m : ℕ) (hJ : 0<J) (v : List ℕ)
    (hv : greedyList B m J i=some v) :
    m≤listOffsets i v 0 ∧
      (∀ j,j+1<J→listOffsets i v j+m≤listOffsets i v (j+1)) ∧
      (∀ j<J,i+listOffsets i v j∈B) := by
  obtain ⟨hLen,hMem,hPair⟩ := greedyList_valid B m J i v hv
  have getBound (j : ℕ) (hj : j<J) : i+m≤v.getD j 0 ∧ v.getD j 0∈B := by
    have hj' : j < v.length := by omega
    rw [List.getD_eq_getElem _ _ hj']
    exact (hMem v[j] (List.getElem_mem hj')).symm
  refine ⟨?_,?_,?_⟩
  · unfold listOffsets
    have H:=getBound 0 hJ
    omega
  · intro j hj
    have hj' : j<v.length := by omega
    have hj'' : j+1<v.length := by omega
    have hpair := List.pairwise_iff_getElem.mp hPair j (j+1) hj' hj'' (by omega)
    have hPair' : v.getD j 0+m≤v.getD (j+1) 0 := by
      rw [List.getD_eq_getElem _ _ hj',List.getD_eq_getElem _ _ hj'']
      exact hpair
    have H1:=getBound j (by omega)
    have H2:=getBound (j+1) hj
    unfold listOffsets
    omega
  · intro j hj
    have H:=getBound j hj
    unfold listOffsets
    rw [Nat.add_sub_of_le (by omega)]
    exact H.2

theorem greedy_exact_minimum (B : Finset ℕ) (i J m : ℕ) (r0 lam : ℝ)
    (hr : 0≤r0) (hl : 0<lam) (v : List ℕ)
    (hLen:v.length=J) (hMem:∀ j∈v,j∈B ∧ i+m≤j) (hSep:v.Pairwise (fun a b=>a+m≤b)) :
    greedyCost B J m r0 lam i ≤ listedCost r0 lam i v := by
  obtain ⟨w,hw,_,_,hrel⟩:=greedyList_dominates B m i v hMem hSep
  rw [hLen] at hw
  unfold greedyCost
  rw [hw]
  exact listCost_mono r0 lam hr hl i w v hrel

lemma physicalCells_all {d : ℕ} (t : ℝ) (ht : 0<t) : physicalCellUnion (d:=d) t univ=univ := by
  have H : cellUnion (d:=d) univ=univ := by simpa [cellUnion] using (latticeCell_cover (d:=d))
  rw [physicalCellUnion,H]
  change (dilationChange t ht.ne') '' univ=univ
  rw [Set.image_univ]
  exact Set.range_eq_univ.mpr (dilationChange t ht.ne').surjective

lemma physical_all_holes {d : ℕ} (t ν : ℝ) (ht : 0<t) (hν : 0<ν) (X : Set (DVec d))
    (hp : BallPorous X ν (t/2)) :
    ∃ z : LatticeIndex d→DVec d,∀ k,
      Metric.ball (t•z k) (2*(ν/4)*t)⊆Metric.ball (t•latticePoint k) (t/4) ∧
      Disjoint (Metric.ball (t•z k) (2*(ν/4)*t)) X := by
  have H : ∀ k : LatticeIndex d,∃ w,
      Metric.ball w (ν*(t/2))⊆Metric.ball (t•latticePoint k) ((t/2)/2) ∧
      Disjoint (Metric.ball w (ν*(t/2))) X:=fun k=>hp (t•latticePoint k)
  choose w hw using H
  let A:=dilationChange (d:=d) t ht.ne'
  refine ⟨fun k=>A.symm (w k),?_⟩
  intro k
  have h1 : t•A.symm (w k)=w k:=A.apply_symm_apply _
  rw [h1,show 2*(ν/4)*t=ν*(t/2) by ring,show t/4=(t/2)/2 by ring]
  exact hw k

theorem finite_variable_survival (M γ : ℕ→ℝ) (H : Finset ℕ) (N : ℕ)
    (hH:H⊆Finset.range N) (hγ:∀ i∈H,0≤γ i)
    (hg:∀ i∈H,M (i+1)≤γ i*M i)
    (hm:∀ i<N,M (i+1)≤M i) :
    M N≤(∏ i∈H,γ i)*M 0 := by
  induction N generalizing H with
  | zero=>
    have H0:H=∅:=by simpa using hH
    simp [H0]
  | succ n ih=>
    let G:=H.erase n
    have hG:G⊆Finset.range n:=by
      intro i hi
      obtain ⟨hne,hiH⟩:=Finset.mem_erase.mp hi
      have hin:=Finset.mem_range.mp (hH hiH)
      exact Finset.mem_range.mpr (by omega)
    have hv := ih G hG (fun i hi=>hγ i (Finset.mem_erase.mp hi).2)
      (fun i hi=>hg i (Finset.mem_erase.mp hi).2) (fun i hi=>hm i (by omega))
    by_cases hn:n∈H
    · calc
        M (n+1)≤γ n*M n:=hg n hn
        _≤γ n*((∏ i∈G,γ i)*M 0):=mul_le_mul_of_nonneg_left hv (hγ n hn)
        _=(∏ i∈H,γ i)*M 0:=by
          rw [←mul_assoc]
          congr 1
          exact Finset.mul_prod_erase _ _ hn
    · have hEq:G=H:=Finset.erase_eq_of_not_mem hn
      exact (hm n (by omega)).trans (by rwa [hEq] at hv)

lemma survival_half_prod (γ : ℕ→ℝ) (H : Finset ℕ) (hγ:∀ i∈H,0≤γ i):
    Real.sqrt (∏ i∈H,γ i)=∏ i∈H,Real.sqrt (γ i) := by
  induction H using Finset.induction_on with
  | empty=>simp
  | @insert i H hi ih=>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Real.sqrt_mul (hγ i (Finset.mem_insert_self _ _)),ih]
    exact fun j hj=>hγ j (Finset.mem_insert_of_mem hj)

theorem paper_survival (d : ℕ) (hd : 1≤d) (ν : ℝ) (hν:0<ν) (hν':ν<1/4) :
    ∃ C Cstar delta : ℝ,0<C ∧ 1≤Cstar ∧ 0<delta ∧ delta<1/16 ∧
      ∀ J : ℕ, 0 < J → chainRadius (1+Real.sqrt d) (1+delta/2) J ≤ ν/4 →
      ∃ m : ℕ, 0 < m ∧
      ∀ (N : ℕ) (X Y : Set (DVec d)) (A B : Finset ℕ),
        MeasurableSet X → GoodScales ν N X Y A B →
        ∀ f : ActualL2 d,FreqSupport f Y →
        let H := feasibleGreedy A B J m
        let E := greedyCost B J m (1+Real.sqrt d) (1+delta/2)
        let r := ν/4
        let κ := r/(1+2*r)/(4*Cstar^2)
        regionNorm X f ≤ (∏ i∈H,Real.sqrt (1-κ*Real.exp (-2*C*E i)))*‖f‖ ∧
        (∏ i∈H,Real.sqrt (1-κ*Real.exp (-2*C*E i))) ≤
          Real.exp (-(κ/2)*(∑ i∈H,Real.exp (-2*C*E i))) := by
  obtain ⟨C,Cs,δ,hC,hCs,hδ,hδ',Hp⟩ := paper_partial_physical d hd ν hν hν'
  have hCs' : 0<Cs:=by linarith
  refine ⟨C,Cs,δ,hC,hCs,hδ,hδ',?_⟩
  intro J hJ hrJ
  let ε:=1/(2*Cs)
  have hε:0<ε:=by dsimp [ε]; positivity
  have hε1:ε<1:=by dsimp [ε]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  obtain ⟨m,hm,Hpartial⟩ := Hp J hJ hrJ ε hε hε1
  refine ⟨m,hm,?_⟩
  intro N X Y A B hX hgood f hf
  dsimp only
  let H:=feasibleGreedy A B J m
  let E:=greedyCost B J m (1+Real.sqrt d) (1+δ/2)
  let r:=ν/4
  let κ:=r/(1+2*r)/(4*Cs^2)
  let γ (i:ℕ):=1-κ*Real.exp (-2*C*E i)
  have hr:0<r:=by dsimp [r]; positivity
  have hκ:0<κ:=by dsimp [κ];positivity
  have hκ1:κ<1:=by
    dsimp [κ]
    have H1:r/(1+2*r)<1:=(div_lt_iff₀ (by positivity)).mpr (by linarith)
    have H2:1≤4*Cs^2:=by nlinarith
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hEn:∀ i,0≤E i:=fun i=>greedyCost_nonneg B J m _ _ (by positivity) (by positivity) i
  have hγ:∀ i,0<γ i:=by
    intro i
    have he:Real.exp (-2*C*E i)≤1:=Real.exp_le_one_iff.mpr (by nlinarith [hEn i])
    have hp:κ*Real.exp (-2*C*E i)≤κ:=mul_le_of_le_one_right hκ.le he
    dsimp [γ]
    linarith
  have hExp : (∏ i∈H,Real.sqrt (γ i)) ≤ Real.exp (-(κ/2)*(∑ i∈H,Real.exp (-2*C*E i))) := by
    calc
      _ ≤ ∏ i∈H,Real.exp (-(κ/2)*Real.exp (-2*C*E i)):=by
        apply Finset.prod_le_prod (fun i _=>Real.sqrt_nonneg _)
        intro i hi
        have H1:=Real.add_one_le_exp (-(κ*Real.exp (-2*C*E i)))
        have H2:γ i≤Real.exp (-(κ*Real.exp (-2*C*E i))) := by dsimp [γ]; linarith
        apply Real.sqrt_le_iff.mpr
        refine ⟨Real.exp_nonneg _,?_⟩
        rw [←Real.exp_nat_mul]
        convert H2 using 2 <;> ring
      _ = _ := by rw [←Real.exp_sum,Finset.mul_sum]
  refine ⟨?_,hExp⟩
  by_cases hne:X.Nonempty
  · by_cases hfn:f=0
    · subst f
      have H0:regionNorm X (0:ActualL2 d)=0:=by
        unfold regionNorm regionEnergy
        have H:=Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure (DVec d)))
        have hzero : (fun x:DVec d=>‖(0:ActualL2 d) x‖ₑ^2)=ᵐ[volume.restrict X] (fun _=>0) := by
          filter_upwards [ae_restrict_of_ae H] with x hx
          change (0:ActualL2 d) x=0 at hx
          simp [hx]
        rw [lintegral_congr_ae hzero]
        simp
      simp [H0]
    · let M (i:ℕ):=weightedMass X (dyadicLength i) f
      have hH:H⊆Finset.range N:=fun i hi=>hgood.1 (Finset.mem_filter.mp hi).1
      have hmStep:∀ i<N,M (i+1)≤M i:=by
        intro i _
        unfold M
        apply weightedMass_mono X (dyadicLength_pos (i+1))
        rw [dyadicLength_step]
        linarith [dyadicLength_pos i]
      have hgStep:∀ i∈H,M (i+1)≤γ i*M i:=by
        intro i hi
        have hiA: i∈A := (Finset.mem_filter.mp hi).1
        have hOpt:(greedyList B m J i).isSome := (Finset.mem_filter.mp hi).2
        obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp hOpt
        let u:=listOffsets i v
        have hu:=greedy_offsets B i J m hJ v hv
        have hLen: v.length=J := (greedyList_valid B m J i v hv).1
        have hE:E i=actualChainCost (1+Real.sqrt d) (1+δ/2) u J := by
          unfold E greedyCost listedCost u
          rw [hv]
          simp [hLen]
        have hY:∀ j<J,LinePorous Y ν ((2:ℝ)^(i+u j)):=fun j hj=>hgood.2.2.2 _ (hu.2.2 j hj)
        let t:=dyadicLength i
        have ht:=dyadicLength_pos i
        have hPor:=hgood.2.2.1 i hiA
        rw [dyadicPhysical] at hPor
        obtain ⟨z,hz⟩:=physical_all_holes t ν ht hν X hPor
        have hp:=Hpartial i X Y hne u hu.1 hu.2.1 hY f hf hfn univ z (fun k _=>hz k)
        dsimp only at hp
        have hM:=weightedMass_pos X ht f hfn
        have hCells:=physicalCells_all (d:=d) t ht
        have hp' := hp.2.2
        change weightedMass X (t/2) f≤(1-r/(1+2*r)*Cs⁻¹^2*Real.exp (-2*C*actualChainCost (1+Real.sqrt d) (1+δ/2) u J)*
            (max 0 (Real.sqrt ((∫ x in physicalCellUnion t univ,weightedDensity X t f x)/weightedMass X t f)-Cs*ε))^2)*weightedMass X t f at hp'
        rw [hCells,setIntegral_univ,←weightedMass,div_self hM.ne',Real.sqrt_one,←hE] at hp'
        have hεeq:Cs*ε=1/2:=by dsimp [ε];field_simp <;> ring
        rw [hεeq,show max 0 (1-(1/2:ℝ))=1/2 by norm_num] at hp'
        have heq:r/(1+2*r)*Cs⁻¹^2*Real.exp (-2*C*E i)*(1/2)^2=κ*Real.exp (-2*C*E i):=by
          unfold κ
          field_simp [hCs'.ne',show 1+2*r≠0 by positivity]
          <;> ring
        rw [heq] at hp'
        change weightedMass X (dyadicLength (i+1)) f≤_
        rw [dyadicLength_step]
        exact hp' 
      have hbound := finite_variable_survival M γ H N hH (fun i _=>(hγ i).le) hgStep hmStep
      have hreg:=regionNorm_sq_le_weightedMass hX (dyadicLength_pos N) f
      have hM0:=weightedMass_le_normSq X (dyadicLength_pos 0) f
      have hprod:0≤∏ i∈H,γ i:=Finset.prod_nonneg (fun i _=>(hγ i).le)
      have hsq : (regionNorm X f)^2≤(∏ i∈H,γ i)*‖f‖^2 := hreg.trans (hbound.trans (mul_le_mul_of_nonneg_left hM0 hprod))
      have hp:=Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (show 0≤regionNorm X f from Real.sqrt_nonneg _),Real.sqrt_mul hprod,Real.sqrt_sq (norm_nonneg _),
        survival_half_prod γ H (fun i _=>(hγ i).le)] at hp
      exact hp
  · have H0:X=∅:=Set.not_nonempty_iff_eq_empty.mp hne
    rw [H0]
    unfold regionNorm regionEnergy
    simp only [Measure.restrict_empty,lintegral_zero_measure,ENNReal.toReal_zero,Real.sqrt_zero]
    exact mul_nonneg (Finset.prod_nonneg (fun i _=>Real.sqrt_nonneg _)) (norm_nonneg _)
end
end R493
