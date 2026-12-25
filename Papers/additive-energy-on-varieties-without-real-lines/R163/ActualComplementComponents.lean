import R163.ActualCriticalPoints
import R163.ActualPowerZeroBound

/-! True connected components bound for complements of actual real
polynomial zero sets. The coercive perturbation gives a finite power system
of critical points with an elementary dimension bound. -/
namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

def polynomialComplement {n:ℕ} (P:MvPolynomial (Fin n) ℝ) : Set (RealCoords n) :=
    {x|MvPolynomial.eval x P≠0}

theorem polynomialComplement_open {n:ℕ} (P:MvPolynomial (Fin n) ℝ) : IsOpen (polynomialComplement P) :=
  isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const

theorem closure_component_inter_open {X:Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {U:Set X} (hU:IsOpen U) {x y:X} (hy:y∈U) (h:y∈closure (connectedComponentIn U x)) :
    y∈connectedComponentIn U x := by
  have hcy:IsOpen (connectedComponentIn U y):=hU.connectedComponentIn
  obtain ⟨z,hzy,hzx⟩:=mem_closure_iff.mp h (connectedComponentIn U y) hcy (mem_connectedComponentIn hy)
  rw [connectedComponentIn_eq hzx,←connectedComponentIn_eq hzy]
  exact mem_connectedComponentIn hy

/-- A positive superlevel of a coercive receiver contains an interior
local maximum in every component that it meets. -/
theorem component_positive_local_max {n:ℕ}
    (U:Set (RealCoords n)) (hU:IsOpen U)
    (f:RealCoords n→ℝ) (hf:Continuous f)
    (hpos:∀ x,0<f x→x∈U) (hcoerc:∃ R:ℝ,∀ x,R<‖x‖→f x≤0)
    {x:RealCoords n} (hx:0<f x) :
    ∃ y∈connectedComponentIn U x,0<f y ∧ IsLocalMax f y := by
  let C:=connectedComponentIn U x
  let H:={z|f x≤f z}
  have hHc:IsClosed H:=isClosed_le continuous_const hf
  obtain ⟨R,hR⟩:=hcoerc
  have hHb:Bornology.IsBounded H:=(Metric.isBounded_closedBall (x:=(0:RealCoords n)) (r:=R)).subset (by
    intro y hy
    change f x≤f y at hy
    change dist y 0≤R
    rw [dist_zero_right]
    by_contra! hn
    exact not_lt_of_ge (hR y hn) (hx.trans_le hy))
  have hH:IsCompact H:=Metric.isCompact_iff_isClosed_bounded.mpr ⟨hHc,hHb⟩
  have hK:IsCompact (H∩closure C):=hH.inter_right isClosed_closure
  have hxK:x∈H∩closure C:=⟨(show f x≤f x from le_rfl),subset_closure (mem_connectedComponentIn (hpos x hx))⟩
  obtain ⟨y,hy,hymax⟩:=hK.exists_isMaxOn ⟨x,hxK⟩ hf.continuousOn
  have hfy:0<f y:=hx.trans_le hy.1
  have hyC:y∈C:=closure_component_inter_open hU (hpos y hfy) hy.2
  refine ⟨y,hyC,hfy,?_⟩
  apply IsMaxOn.isLocalMax (s:=C) _ ((hU.connectedComponentIn (x:=x)).mem_nhds hyC)
  intro z hz
  by_cases h:f x≤f z
  · exact hymax ⟨h,subset_closure hz⟩
  · exact (le_of_lt (lt_of_not_ge h)).trans hy.1

def coercivePoly {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (ε:ℝ) : MvPolynomial (Fin n) ℝ :=
  P^2 - MvPolynomial.C ε * (1 + ∑ i:Fin n,MvPolynomial.X i^(2*P.totalDegree+2))

theorem coercivePoly_eval {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (ε:ℝ) (x:RealCoords n) :
    MvPolynomial.eval x (coercivePoly P ε)=
      (MvPolynomial.eval x P)^2 - ε*(1+∑ i:Fin n,x i^(2*P.totalDegree+2)) := by
  simp [coercivePoly]

theorem even_sum_nonneg {n:ℕ} (x:RealCoords n) (D:ℕ) :
    0≤∑ i:Fin n,x i^(2*D+2) := by
  apply Finset.sum_nonneg
  intro i _
  rw [show 2*D+2=(D+1)*2 by ring,pow_mul]
  exact sq_nonneg _

theorem coercivePoly_pos_subset {n:ℕ} (P:MvPolynomial (Fin n) ℝ)
    {ε:ℝ} (hε:0<ε) (x:RealCoords n) (hx:0<MvPolynomial.eval x (coercivePoly P ε)) :
    x∈polynomialComplement P := by
  intro hn
  rw [coercivePoly_eval,hn,zero_pow (by decide:2≠0),zero_sub] at hx
  have h:=even_sum_nonneg x P.totalDegree
  have hh:0≤ε*(1+∑ i:Fin n,x i^(2*P.totalDegree+2)):=mul_nonneg hε.le (by linarith)
  linarith

theorem coercivePoly_coercive {n:ℕ} [Nonempty (Fin n)] (P:MvPolynomial (Fin n) ℝ)
    {ε:ℝ} (hε:0<ε) :
    ∃ R:ℝ,∀ x:RealCoords n,R<‖x‖→MvPolynomial.eval x (coercivePoly P ε)≤0 := by
  let C:=∑ m∈P.support,|MvPolynomial.coeff m P|
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  let D:=P.totalDegree
  refine ⟨1+C^2/ε,?_⟩
  intro x hx
  have h1:1<‖x‖:=lt_of_le_of_lt (by have h:=div_nonneg (sq_nonneg C) hε.le; linarith) hx
  have hn:0<‖x‖:=by linarith
  have he0:=eval_growth P x
  rw [max_eq_right h1.le] at he0
  have he1:(MvPolynomial.eval x P)^2≤C^2*‖x‖^(2*D):=by
    have h:=pow_le_pow_left₀ (abs_nonneg _) he0 2
    change |MvPolynomial.eval x P|^2≤(C*‖x‖^D)^2 at h
    rwa [sq_abs,mul_pow,←pow_mul,mul_comm D 2] at h
  obtain ⟨i,hi,hm⟩:=Finset.exists_mem_eq_sup (Finset.univ:Finset (Fin n)) Finset.univ_nonempty (fun j=>‖x j‖₊)
  have heq:‖x‖=|x i|:=by
    rw [Pi.norm_def,hm]
    exact Real.norm_eq_abs _
  have he2:‖x‖^(2*D+2)≤∑ j:Fin n,x j^(2*D+2):=by
    have h:=Finset.single_le_sum (f:=fun j:Fin n=>x j^(2*D+2)) (fun j _=>by change 0≤x j^(2*D+2); rw [show 2*D+2=(D+1)*2 by ring,pow_mul];exact sq_nonneg _) (Finset.mem_univ i)
    have heven : |x i|^(2*D+2)=x i^(2*D+2) := by
      rw [show 2*D+2=(D+1)*2 by ring,pow_mul,pow_mul,←abs_pow,sq_abs]
    rw [heq,heven]
    exact h
  have hratio:C^2≤ε*‖x‖^2:=by
    have hh:C^2/ε<‖x‖:=by linarith
    have hh':C^2<‖x‖*ε:=(div_lt_iff₀ hε).mp hh
    nlinarith [mul_nonneg hε.le (mul_nonneg hn.le (sub_nonneg.mpr h1.le))]
  have hfinal:C^2*‖x‖^(2*D)≤ε*(∑ j:Fin n,x j^(2*D+2)):=by
    calc
      _≤ε*‖x‖^2*‖x‖^(2*D):=mul_le_mul_of_nonneg_right hratio (pow_nonneg hn.le _)
      _=ε*‖x‖^(2*D+2):=by rw [mul_assoc,←pow_add,add_comm 2]
      _≤_:=mul_le_mul_of_nonneg_left he2 hε.le
  rw [coercivePoly_eval]
  change (MvPolynomial.eval x P)^2-ε*(1+∑ j:Fin n,x j^(2*D+2))≤0
  linarith [he1.trans hfinal]


theorem coercive_critical_receiver {n:ℕ} (P:MvPolynomial (Fin n) ℝ)
    {ε:ℝ} (hε:0<ε) :
    ∃ Q:Fin n → CoordRing n,(∀ i,(Q i).totalDegree<2*P.totalDegree+1) ∧
      ∀ x:RealCoords n,IsLocalMax (fun y=>MvPolynomial.eval y (coercivePoly P ε)) x→
        ∀ i,(realEmbed x i)^(2*P.totalDegree+1)=MvPolynomial.eval (realEmbed x) (Q i) := by
  let D:=P.totalDegree
  let K:=2*D+2
  let A:ℝ:=ε*K
  have hA:0<A:=mul_pos hε (by dsimp [K]; positivity)
  let Q':Fin n→MvPolynomial (Fin n) ℝ:=fun i=>MvPolynomial.C A⁻¹ * pderiv i (P^2)
  let Q:Fin n → CoordRing n:=fun i=>MvPolynomial.map Complex.ofRealHom (Q' i)
  refine ⟨Q,?_,?_⟩
  · intro i
    have h1 : (Q i).totalDegree≤(Q' i).totalDegree:=Finset.sup_mono (support_map_subset _ _)
    have h2 : (Q' i).totalDegree≤(pderiv i (P^2)).totalDegree:=(totalDegree_mul _ _).trans (by simp)
    have h3 := (pderiv_totalDegree_le (P^2) i).trans (totalDegree_pow P 2)
    change (pderiv i (P^2)).totalDegree≤2*D at h3
    omega
  · intro x hx i
    have h:=localMax_P_partial_zero (coercivePoly P ε) x hx i
    have hpow : pderiv i (∑ j:Fin n,(MvPolynomial.X j:MvPolynomial (Fin n) ℝ)^K)=
        (K:MvPolynomial (Fin n) ℝ)*MvPolynomial.X i^(K-1) := by
      rw [map_sum]
      rw [Finset.sum_eq_single i]
      · rw [pderiv_pow,pderiv_X_self,mul_one]
      · intro j hj hji
        rw [pderiv_pow,pderiv_X_of_ne hji,mul_zero]
      · simp
    change MvPolynomial.eval x (pderiv i (P^2-MvPolynomial.C ε*(1+∑ j:Fin n,MvPolynomial.X j^K)))=0 at h
    simp only [map_sub,pderiv_C_mul,map_add,pderiv_one,zero_add,hpow] at h
    simp only [map_sub,map_mul,MvPolynomial.eval_C,map_natCast,map_pow,MvPolynomial.eval_X] at h
    have hreal : x i^(2*D+1)=MvPolynomial.eval x (Q' i) := by
      simp only [Q',map_mul,MvPolynomial.eval_C]
      have he:K-1=2*D+1:=by dsimp [K]
      rw [he] at h
      apply (eq_inv_mul_iff_mul_eq₀ hA.ne').mpr
      dsimp only [A]
      linarith only [h]
    change (Complex.ofReal (x i))^(2*D+1)=MvPolynomial.eval (realEmbed x) (Q i)
    rw [←Complex.ofReal_pow]
    rw [hreal]
    rw [show Q i=MvPolynomial.map Complex.ofRealHom (Q' i) from rfl,MvPolynomial.eval_map]
    have h:=MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x (Q' i)
    change Complex.ofReal (MvPolynomial.eval x (Q' i))=MvPolynomial.eval₂ (Complex.ofRealHom.comp (RingHom.id ℝ)) (realEmbed x) (Q' i) at h
    simpa only [RingHom.comp_id] using h

theorem finite_component_families_bound {n:ℕ} [Nonempty (Fin n)]
    (P:MvPolynomial (Fin n) ℝ) (T:Finset (Set (RealCoords n)))
    (hT:∀ C∈T,C∈componentsOf (polynomialComplement P)) :
    T.card≤(2*P.totalDegree+1)^n := by
  classical
  by_cases he:T.Nonempty
  · let U:=polynomialComplement P
    have hU:IsOpen U:=polynomialComplement_open P
    have hchoose : ∀ C:T,∃ x∈U,connectedComponentIn U x=C.val := by
      intro C
      exact hT C.val C.property
    choose x hx hxC using hchoose
    let D:=P.totalDegree
    let A:RealCoords n→ℝ:=fun z=>1+∑ i:Fin n,z i^(2*D+2)
    have hA:∀ z,0<A z := fun z=>by
      dsimp [A]
      linarith [even_sum_nonneg z D]
    let ratio:T→ℝ:=fun C=>(MvPolynomial.eval (x C) P)^2/A (x C)
    have hratio:∀ C,0<ratio C:=by
      intro C
      apply div_pos _ (hA _)
      exact sq_pos_of_ne_zero (hx C)
    haveI : Nonempty T:=⟨⟨he.choose,he.choose_spec⟩⟩
    obtain ⟨C0,h0,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset T) ratio Finset.univ_nonempty
    let ε:=ratio C0/2
    have hε:0<ε:=half_pos (hratio _)
    have heval:∀ C,0<MvPolynomial.eval (x C) (coercivePoly P ε):=by
      intro C
      rw [coercivePoly_eval]
      have hh:ε<ratio C:=(half_lt_self (hratio _)).trans_le (hmin C (Finset.mem_univ C))
      have hh':ε*A (x C)<(MvPolynomial.eval (x C) P)^2:=(lt_div_iff₀ (hA _)).mp hh
      exact sub_pos.mpr hh'
    obtain ⟨Q,hQ,hcrit⟩:=coercive_critical_receiver P hε
    have hmax:∀ C:T,∃ y∈connectedComponentIn U (x C),0<MvPolynomial.eval y (coercivePoly P ε) ∧
        IsLocalMax (fun z=>MvPolynomial.eval z (coercivePoly P ε)) y:=fun C=>
      component_positive_local_max U hU _ (MvPolynomial.continuous_eval _)
        (coercivePoly_pos_subset P hε) (coercivePoly_coercive P hε) (heval C)
    choose y hy hypos hym using fun C=>hmax C
    let z:T → ComplexCoords n:=fun C=>realEmbed (y C)
    have hz:Function.Injective z:=by
      intro C C' hzz
      have heq:=realEmbed_injective hzz
      apply Subtype.ext
      rw [←hxC C,←hxC C',connectedComponentIn_eq (hy C),connectedComponentIn_eq (hy C'),heq]
    let Z:Finset (ComplexCoords n):=Finset.univ.image z
    have hZ:Z.card≤(2*D+1)^n:=power_system_finite_bound (by omega) Q hQ Z (by
      intro w hw i
      obtain ⟨C,_,rfl⟩:=Finset.mem_image.mp hw
      exact hcrit (y C) (hym C) i)
    rw [Finset.card_image_of_injective _ hz,Finset.card_univ,Fintype.card_coe] at hZ
    exact hZ
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
    exact Nat.zero_le _

theorem actual_complement_component_bound {n:ℕ} (P:MvPolynomial (Fin n) ℝ) :
    (componentsOf (polynomialComplement P)).Finite ∧
      (componentsOf (polynomialComplement P)).ncard≤(2*P.totalDegree+1)^n := by
  classical
  cases n with
  | zero =>
    let U:=polynomialComplement P
    have hsub:componentsOf U⊆{U}:=by
      rintro C ⟨x,hx,rfl⟩
      exact mem_singleton_iff.mpr ((Set.Subsingleton.isPreconnected ((Set.subsingleton_of_subsingleton : U.Subsingleton))).connectedComponentIn hx)
    have hfin: (componentsOf U).Finite:=(finite_singleton U).subset hsub
    exact ⟨hfin,by simpa using Set.ncard_le_ncard hsub (finite_singleton U)⟩
  | succ n =>
    let C:=componentsOf (polynomialComplement P)
    haveI : Nonempty (Fin (n+1)):=⟨0⟩
    have hfin:C.Finite:=by
      by_contra hn
      have hn' : C.Infinite := hn
      obtain ⟨T,hTC,hTf,hcard⟩:=Set.Infinite.exists_subset_ncard_eq hn' ((2*P.totalDegree+1)^(n+1)+1)
      have H:=finite_component_families_bound P hTf.toFinset (fun x hx=>hTC (hTf.mem_toFinset.mp hx))
      rw [←Set.ncard_eq_toFinset_card _ hTf,hcard] at H
      omega
    exact ⟨hfin,by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      exact finite_component_families_bound P hfin.toFinset (fun x hx=>hfin.mem_toFinset.mp hx)⟩

end
end R163.Actual
