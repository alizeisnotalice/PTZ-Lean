import R163.ActualProjectionElimination

/-! A genuine elementary uniform finite-complex-zero-set bound obtained by
successive monic elimination, preserving all finite fibers. It is weaker
than the sharp multivariable Bezout bound, but every constant is proved. -/
namespace R163.Actual
open Set Polynomial MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem aeval_linear_totalDegree {n s:ℕ} (u:Fin s → CoordRing n) (hu:∀ i,(u i).totalDegree≤1)
    (P:CoordRing s) : (MvPolynomial.aeval u P).totalDegree≤P.totalDegree := by
  let F:CoordRing s→ₐ[ℂ] CoordRing n:=MvPolynomial.aeval u
  change (F P).totalDegree≤_
  have he : F P=∑ m∈P.support,F (MvPolynomial.monomial m (MvPolynomial.coeff m P)) := by
    rw [←map_sum,P.support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.aeval_X,MvPolynomial.aeval_C,algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finset_prod _ _).trans
  have hsum:∑ i:Fin s,(u i^m i).totalDegree≤∑ i,m i :=
    Finset.sum_le_sum (fun i _=>(totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hu i)))
  apply hsum.trans
  have He:m.sum (fun _ e=>e)=∑ i,m i := Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←He]
  exact le_totalDegree hm
  exact fun _=>pow_zero _

theorem linearSubst_totalDegree {n:ℕ} (c:RealCoords (n+1)) (P:CoordRing (n+1)) :
    (linearSubst c P).totalDegree≤P.totalDegree := by
  unfold linearSubst
  apply aeval_linear_totalDegree
  intro i
  cases i using Fin.cases
  · simp only [Fin.cases_zero]
    exact (totalDegree_mul _ _).trans (by simp)
  · simp only [Fin.cases_succ]
    apply (totalDegree_add _ _).trans
    exact max_le (by simp) ((totalDegree_mul _ _).trans (by simp))

theorem linearElim_weighted_degree {n:ℕ} (c:RealCoords (n+1)) (P:CoordRing (n+1)) :
    WeightedDegreeLE (linearElimHom c P) P.totalDegree := by
  apply weightedDegree_mono (weightedDegree_finSucc (linearSubst c P))
  exact linearSubst_totalDegree c P

theorem weightedDegree_scale {n d:ℕ} {P:Polynomial (CoordRing n)}
    (h:WeightedDegreeLE P d) (a:ℂ) : WeightedDegreeLE (Polynomial.C (MvPolynomial.C a)*P) d := by
  intro i hi
  rw [Polynomial.coeff_C_mul] at hi ⊢
  have hn: P.coeff i≠0 := fun h=>hi (by rw [h,mul_zero])
  have H:=h i hn
  have hdeg: (MvPolynomial.C a*P.coeff i).totalDegree≤(P.coeff i).totalDegree :=
    (totalDegree_mul _ _).trans (by simp)
  omega

theorem polynomial_root_ncard_le {P:Polynomial ℂ} (hP:P≠0) :
    {a:ℂ|P.IsRoot a}.ncard≤P.natDegree := by
  have hset : {a:ℂ|P.IsRoot a}=(P.roots.toFinset:Set ℂ) := by
    ext a; simp [Polynomial.mem_roots hP]
  rw [hset,Set.ncard_coe_Finset]
  exact (Multiset.toFinset_card_le _).trans (by
    have h:=Polynomial.card_roots hP
    rw [degree_eq_natDegree hP] at h
    exact WithBot.coe_le_coe.mp h)

theorem ncard_le_mul_image_of_fibers {X Y:Type*} (T:Set X) (hT:T.Finite) (f:X→Y) (d:ℕ)
    (h:∀ y,(T∩f⁻¹' {y}).ncard≤d) : T.ncard≤(f '' T).ncard*d := by
  let U:Finset Y:=(hT.image f).toFinset
  let A:=fun y:Y=>(hT.subset (Set.inter_subset_left (t:=f⁻¹' {y}))).toFinset
  have he : hT.toFinset=U.biUnion A := by
    ext x
    simp only [Set.Finite.mem_toFinset,Finset.mem_biUnion,U,A,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨f x,⟨x,hx,rfl⟩,hx,rfl⟩
    · rintro ⟨y,hy,hx,he⟩
      exact hx
  rw [Set.ncard_eq_toFinset_card T hT,he,Set.ncard_eq_toFinset_card (f '' T) (hT.image f)]
  change (U.biUnion A).card≤U.card*d
  apply (Finset.card_biUnion_le).trans
  calc
    _≤∑ y∈U,d := Finset.sum_le_sum (fun y hy=>by
      change (hT.subset (Set.inter_subset_left (t:=f⁻¹' {y}))).toFinset.card≤d
      rw [←Set.ncard_eq_toFinset_card _ (hT.subset (Set.inter_subset_left (t:=f⁻¹' {y})))];exact h y)
    _=_ := by simp

def systemZeros {n m:ℕ} (P:Fin m → CoordRing n) : Set (ComplexCoords n) :=
  {x|∀ i,MvPolynomial.eval x (P i)=0}

theorem finite_system_nonzero {n m:ℕ} (P:Fin m → CoordRing (n+1))
    (h:(systemZeros P).Finite) : ∃ i,P i≠0 := by
  by_contra hn
  push_neg at hn
  have he : systemZeros P=univ := by ext x; simp [systemZeros,hn]
  rw [he] at h
  have hinf : (Set.univ:Set (ComplexCoords (n+1))).Infinite :=
    Set.infinite_univ
  exact hinf h

theorem system_projection_direction {n m:ℕ} {P:Fin m → CoordRing (n+1)} (D:ℕ)
    (hP:∀ i,(P i).totalDegree≤D)
    (i:Fin m) (hPi:P i≠0) (hd:0<(P i).totalDegree)
    (c:RealCoords (n+1)) (hc:∀ i,c i≠0)
    (hcTop:MvPolynomial.eval (realEmbed c) (homogeneousComponent (P i).totalDegree (P i))≠0) :
    ∃ (m':ℕ) (Q:Fin m' → CoordRing n),
      (hypersurfaceFiberLine c) '' systemZeros P=systemZeros Q ∧
      (∀ j,(Q j).totalDegree≤D^2) ∧
      (∀ y,(systemZeros P∩(hypersurfaceFiberLine c)⁻¹' {y}).Finite ∧ (systemZeros P∩(hypersurfaceFiberLine c)⁻¹' {y}).ncard≤D) := by
  let d:=(P i).totalDegree
  let L:=hypersurfaceFiberLine c
  let G:=fun j:Fin m=>linearElimHom c (P j)
  let a:=MvPolynomial.eval (realEmbed c) (homogeneousComponent d (P i))
  have ha:a≠0 := hcTop
  have hTtop:=linearElim_top hc hcTop
  let F:=Polynomial.C (MvPolynomial.C a⁻¹)*G i
  have hm:F.Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    change MvPolynomial.C a⁻¹*(linearElimHom c (P i)).leadingCoeff=1
    rw [hTtop.2,←map_mul,inv_mul_cancel₀ ha,map_one]
  have hFd:F.natDegree=d := by
    unfold F G
    rw [Polynomial.natDegree_C_mul (by simp [ha]),hTtop.1]
  have hFw:WeightedDegreeLE F d := weightedDegree_scale (linearElim_weighted_degree c (P i)) a⁻¹
  have hGw:∀ j,WeightedDegreeLE (G j) D := fun j=>weightedDegree_mono (linearElim_weighted_degree c (P j)) (hP j)
  have hFzero : ∀ y:ComplexCoords n,∀ t:ℂ,
      (F.map (MvPolynomial.eval y)).eval t=0 ↔
        ((G i).map (MvPolynomial.eval y)).eval t=0 := by
    intro y t
    simp [F,Polynomial.map_mul,ha]
  let S:Set (CoordRing n):=Set.range (fun t:ℂ=>sylvester d D F (eliminationCombo G t))
  obtain ⟨m',Q,hQ,hQeq⟩:=finite_equations_subfamily S
  refine ⟨m',Q,?_,?_,?_⟩
  · change L '' systemZeros P={x|∀ j,MvPolynomial.eval x (Q j)=0}
    rw [←hQeq]
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      let t:ℂ:=z 0/(c 0:ℂ)
      have hparam := hypersurfaceFiberLine_reconstruct (hc 0) (y:=L z) rfl
      have hGz:∀ j,((G j).map (MvPolynomial.eval (L z))).eval t=0 := by
        intro j
        change ((linearElimHom c (P j)).map (MvPolynomial.eval (L z))).eval t=0
        rw [linearElim_eval_specialized,←hparam]
        exact hz j
      have hSylv:∀ u:ℂ,MvPolynomial.eval (L z) (sylvester d D F (eliminationCombo G u))=0 :=
        (monic_elimination_iff hm hFd hd G hGw (L z)).mp ⟨t,(hFzero _ _).mpr (hGz i),hGz⟩
      intro q hq
      obtain ⟨u,rfl⟩:=hq
      exact hSylv u
    · intro hy
      have hSylv:∀ u:ℂ,MvPolynomial.eval y (sylvester d D F (eliminationCombo G u))=0 :=
        fun u=>hy _ ⟨u,rfl⟩
      obtain ⟨t,ht,hGt⟩:=(monic_elimination_iff hm hFd hd G hGw y).mpr hSylv
      refine ⟨Fin.cons ((c 0:ℂ)*t) (fun j=>y j+(c j.succ:ℂ)*t),?_,hypersurfaceFiberLine_param (hc 0) y t⟩
      intro j
      exact (linearElim_eval_specialized (P j) c y t).symm.trans (hGt j)
  · intro j
    obtain ⟨t,ht⟩:=hQ j
    rw [←ht]
    exact (monic_elimination_degree hFw G hGw t).trans (by have H:=hP i; change d≤D at H; simpa [pow_two] using Nat.mul_le_mul_right D H)
  · intro y
    let F_y:=F.map (MvPolynomial.eval y)
    have hFy:F_y.natDegree=d := (hm.natDegree_map _).trans hFd
    have hn:F_y≠0:=(hm.map _).ne_zero
    let proj:=fun z:ComplexCoords (n+1)=>z 0/(c 0:ℂ)
    let T:=systemZeros P∩L⁻¹' {y}
    let R:={t:ℂ|F_y.IsRoot t}
    have hR:R.Finite:=Polynomial.finite_setOf_isRoot hn
    have hsub:∀ z∈T,proj z∈R := by
      intro z hz
      have hparam:=hypersurfaceFiberLine_reconstruct (hc 0) (y:=y) hz.2
      apply (hFzero y _).mpr
      change ((linearElimHom c (P i)).map (MvPolynomial.eval y)).eval (z 0/(c 0:ℂ))=0
      rw [linearElim_eval_specialized,←hparam]
      exact hz.1 i
    have hinj:InjOn proj T := by
      intro z hz w hw hzw
      change z 0/(c 0:ℂ)=w 0/(c 0:ℂ) at hzw
      rw [hypersurfaceFiberLine_reconstruct (hc 0) (y:=y) hz.2,
        hypersurfaceFiberLine_reconstruct (hc 0) (y:=y) hw.2,hzw]
    have hT:T.Finite:=Set.Finite.of_finite_image (f:=proj) (hR.subset (Set.image_subset_iff.mpr hsub)) hinj
    refine ⟨hT,?_⟩
    exact (Set.ncard_le_ncard_of_injOn proj hsub hinj hR).trans
      ((polynomial_root_ncard_le hn).trans (hFy ▸ hP i))


theorem finite_system_projection {n m:ℕ} {P:Fin m → CoordRing (n+1)} (D:ℕ)
    (hP:∀ i,(P i).totalDegree≤D) (hT:(systemZeros P).Finite)
    (i:Fin m) (hPi:P i≠0) (hd:0<(P i).totalDegree) :
    ∃ (L:ComplexCoords (n+1) →ₗ[ℂ] ComplexCoords n) (m':ℕ) (Q:Fin m' → CoordRing n),
      L '' systemZeros P=systemZeros Q ∧
      (∀ j,(Q j).totalDegree≤D^2) ∧
      (∀ y,(systemZeros P∩L⁻¹' {y}).ncard≤D) := by
  obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hPi
  obtain ⟨m',Q,hproj,hQ,hfiber⟩:=system_projection_direction D hP i hPi hd c hc htop
  exact ⟨hypersurfaceFiberLine c,m',Q,hproj,hQ,fun y=>(hfiber y).2⟩

/-- Coarse explicit finite-system bound. The exponent 2^n−1 arises from
one-dimensional elimination with degree squaring and fiber cardinal D. -/
theorem actual_finite_system_bound (n m D:ℕ) (hD:1≤D) (P:Fin m → CoordRing n)
    (hP:∀ i,(P i).totalDegree≤D) (hT:(systemZeros P).Finite) :
    (systemZeros P).ncard≤D^(2^n-1) := by
  induction n generalizing m D with
  | zero =>
    simp only [pow_zero,Nat.sub_self,pow_zero]
    exact Set.ncard_le_one_iff_subsingleton.mpr (fun _ _ _ _=>Subsingleton.elim _ _)
  | succ n ih =>
    obtain ⟨i,hi⟩:=finite_system_nonzero P hT
    by_cases hzero:(P i).totalDegree=0
    · have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hzero
      let a:ℂ:=MvPolynomial.coeff 0 (P i)
      have ha:P i=MvPolynomial.C a:=he
      have hane:a≠0:=fun h=>hi (by rw [ha,h,map_zero])
      have hempty:systemZeros P=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have h:=hx i
        rw [ha,MvPolynomial.eval_C] at h
        exact hane h
      simp [hempty]
    · obtain ⟨L,m',Q,hL,hQ,hfiber⟩:=finite_system_projection D hP hT i hi (Nat.pos_of_ne_zero hzero)
      have hQfin: (systemZeros Q).Finite:=hL ▸ hT.image L
      have hB:=ih m' (D^2) (Nat.succ_le_of_lt (pow_pos (by omega : 0<D) 2)) Q hQ hQfin
      apply (ncard_le_mul_image_of_fibers _ hT L D hfiber).trans
      rw [hL]
      apply (Nat.mul_le_mul_right D hB).trans
      rw [←pow_mul,←pow_succ]
      have H:0<(2:ℕ)^n := by positivity
      have hexp:2*(2^n-1)+1=2^(n+1)-1 := by rw [pow_succ]; omega
      rw [hexp]

end
end R163.Actual
