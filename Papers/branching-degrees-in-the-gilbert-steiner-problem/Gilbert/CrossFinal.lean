import Gilbert.CrossCuts
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.JointLower
open EqualLadder Signs
set_option maxHeartbeats 2000000

def crossN (q:ℕ):ℕ := Fintype.card (Fin q×Bool)
@[simp] theorem crossN_eq (q:ℕ):crossN q=2*q:=by simp [crossN,mul_comm]

def crossAxial (q:ℕ):Space (q+1):=cat 1 0
def crossDirs {q:ℕ}(E:Fin q→Space q)(p:ℝ):Fin q×Bool→Space (q+1) :=
  fun i=>latitude ((2*(q:ℝ))^(p-1)) (anti E i)

lemma crossAxial_unit (q:ℕ):‖crossAxial q‖=1:=by
  have H:=cat_norm 1 (0:Space q)
  simp only [norm_zero,zero_pow (by decide:(2:ℕ)≠0),one_pow,add_zero] at H
  change ‖cat 1 (0:Space q)‖=1
  nlinarith [norm_nonneg (cat 1 (0:Space q))]

lemma cross_latitude_range {q:ℕ}(hq:3≤q){p:ℝ}(hp:p<1):
    0<(2*(q:ℝ))^(p-1) ∧ (2*(q:ℝ))^(p-1)<1:=by
  have Q:(3:ℝ)≤q:=by exact_mod_cast hq
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)⟩

lemma crossDirs_unit {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E){p:ℝ}(hp:p<1)(i:Fin q×Bool):
    ‖crossDirs E p i‖=1:=by
  obtain ⟨l,r⟩:=cross_latitude_range hq hp
  exact latitude_norm (by nlinarith) (anti_norm E o.norm_eq_one i)

lemma crossDirs_injective {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E){p:ℝ}(hp:p<1):
    Function.Injective (crossDirs E p):=by
  have inj:Function.Injective (anti E):=anti_injective E o.norm_eq_one (μ:=0) le_rfl zero_lt_one
    (by intro i j ne;rw [o.2 ne,abs_zero])
  obtain ⟨l,r⟩:=cross_latitude_range hq hp
  have h:0<1-((2*(q:ℝ))^(p-1))^2:=by nlinarith [mul_pos (sub_pos.mpr r) (show 0<1+(2*(q:ℝ))^(p-1) by linarith)]
  intro i j eq
  exact inj (smul_right_injective _ (Real.sqrt_pos.mpr h).ne' (cat_injective_right _ eq))

lemma crossDirs_sep {q:ℕ}(hq:3≤q)(E:Fin q→Space q){p:ℝ}(hp:p<1)(i:Fin q×Bool):
    crossDirs E p i≠-crossAxial q:=by
  intro eq;have h:=congrArg (fun x:Space (q+1)=>x 0) eq
  change (2*(q:ℝ))^(p-1)= -1 at h
  linarith [(cross_latitude_range hq hp).1]

lemma crossDirs_balance {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(p:ℝ):
    ∑ i,crossDirs E p i=(crossN q:ℝ)^p • crossAxial q:=by
  have Q:(3:ℝ)≤q:=by exact_mod_cast hq
  have np:0<2*(q:ℝ):=by linarith
  change (∑ i,latitude ((2*(q:ℝ))^(p-1)) (anti E i))=_
  rw [latitude_sum,anti_sum_all,smul_zero,Finset.card_univ,show Fintype.card (Fin q×Bool)=crossN q by rfl,crossN_eq]
  rw [crossAxial,cat_smul,mul_one,smul_zero]
  push_cast
  apply congrArg (fun r:ℝ=>cat r (0:Space q))
  have H:=Real.rpow_add np (1:ℝ) (p-1)
  rw [show 1+(p-1)=p by ring,Real.rpow_one] at H
  exact H.symm

lemma crossCuts_iff_endpoint {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:1/2<p)(hp':p<1):
    (∀ I:Finset (Fin q×Bool),‖∑ i∈I,crossDirs E p i‖≤(I.card:ℝ)^p)↔crossEndpoint q p:=by
  let N:=2*(q:ℝ);let b:=N^(p-1)
  have Q: (3:ℝ)≤q:=by exact_mod_cast hq
  have N1:1<N:=by dsimp[N];linarith
  obtain ⟨l,r⟩:=cross_latitude_range hq hp'
  change 0<b at l
  change b<1 at r
  have B:0≤1-b^2:=by nlinarith
  have equivalence (I:Finset (Fin q×Bool)):
      ‖∑ i∈I,crossDirs E p i‖≤(I.card:ℝ)^p ↔
      (1-b^2)*‖∑ i∈I,anti E i‖^2 ≤ fbudget N p I.card:=by
    have h:=latitude_budget (anti E) B I
    change ‖∑ i∈I,crossDirs E p i‖^2=((I.card:ℝ)*b)^2+(1-b^2)*‖∑ i∈I,anti E i‖^2 at h
    have Y:0≤(I.card:ℝ)^p:=Real.rpow_nonneg (Nat.cast_nonneg _) _
    rw [←sq_le_sq₀ (norm_nonneg _) Y, h,←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    push_cast; rw [show p*2=2*p by ring]
    unfold fbudget
    change _ ↔ (1-b^2)*‖∑ i∈I,anti E i‖^2≤(I.card:ℝ)^(2*p)-(I.card:ℝ)^2*b^2
    ring_nf
    constructor <;> intro H <;> linarith
  constructor
  · intro H
    let en:Fin q↪(Fin q×Bool):=⟨fun i=>(i,true),fun i j h=>congrArg Prod.fst h⟩
    let I:=Finset.univ.map en
    have hI:I.card=q:=by simp [I]
    have T:‖∑ i∈I,anti E i‖^2=q:=by
      unfold I
      rw [Finset.sum_map]
      have H0:∑ i:Fin q,anti E (en i)=∑ i:Fin q, (1:ℝ) • E i:=by
        apply Finset.sum_congr rfl;intro i _;simp [en,anti,bit]
      rw [H0,←real_inner_self_eq_norm_sq,o.inner_sum]
      simp
    have h:=(equivalence I).1 (H I)
    rw [hI,T,fbudget] at h
    have P:(q:ℝ)^(2*p)=(q:ℝ)^(2*p-1)*(q:ℝ):=by
      rw [←Real.rpow_add_one (by positivity:(q:ℝ)≠0)];congr 1;ring
    rw [P] at h
    have K:(q:ℝ)*(1+((q:ℝ)-1)*b^2)≤(q:ℝ)*(q:ℝ)^(2*p-1):=by
      change (1-b^2)*(q:ℝ)≤(q:ℝ)^(2*p-1)*(q:ℝ)-(q:ℝ)^2*b^2 at h
      nlinarith
    have K' := le_of_mul_le_mul_left K (show 0<(q:ℝ) by linarith)
    unfold crossEndpoint
    rw [←endpoint_square (by omega:1≤q)]
    change (q:ℝ)^(2*p-1)-1≥((q:ℝ)-1)*b^2
    linarith
  · intro H I
    exact (equivalence I).2 (anti_cut_of_lambda (by omega) E hp hp'
      ((crosspolytope_signed_test_iff (by omega) E o hp hp').2 H) I)


def crossEnumeration (q:ℕ):Fin (crossN q)≃Fin q×Bool := (Fintype.equivFin _).symm

/-- The actual cross-polytope star: free center at zero, source at negative
axial unit vector, with the prescribed latitude embedding of every basis
vector and its negative as separate unit-length, unit-mass sinks. -/
def crossNetwork {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:p<1):Network (q+1) :=
  equalCentralNetwork (by rw [crossN_eq];omega)
    (crossDirs E p ∘ crossEnumeration q) (crossAxial q)
    (fun i=>crossDirs_unit hq E o hp _) ((crossDirs_injective hq E o hp).comp (crossEnumeration q).injective)
    (crossAxial_unit q) (fun i=>crossDirs_sep hq E hp _)

/-- Original Corollary 4.1, in the paper's variable q=d−1. The equivalence is
global optimality of the actual star, not merely positivity of a scalar
or existence of some star with the same number of sinks. -/
theorem crossNetwork_optimal_iff {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:1/2<p)(hp':p<1):
    (crossNetwork hq E o hp').IsOptimal p ↔
      (q:ℝ)^(2*p-1)-1 ≥ ((q:ℝ)-1)*(2*(q:ℝ))^(-2*(1-p)):=by
  have bal:∑ i,(crossDirs E p ∘ crossEnumeration q) i=(crossN q:ℝ)^p • crossAxial q:=by
    simp only [Function.comp_apply,(crossEnumeration q).sum_comp];exact crossDirs_balance hq E p
  have eq := equalCentralNetwork_optimal_iff (by rw [crossN_eq];omega : 0<crossN q)
    (crossDirs E p ∘ crossEnumeration q) (crossAxial q)
    (fun i=>crossDirs_unit hq E o hp' _) ((crossDirs_injective hq E o hp').comp (crossEnumeration q).injective)
    (crossAxial_unit q) (fun i=>crossDirs_sep hq E hp' _) (by linarith) hp' bal
  change (crossNetwork hq E o hp').IsOptimal p ↔ _
  rw [show -2*(1-p)=2*(p-1) by ring]
  change (crossNetwork hq E o hp').IsOptimal p ↔ crossEndpoint q p
  apply eq.trans
  rw [←crossCuts_iff_endpoint hq E o hp hp']
  constructor
  · intro H I
    have K:=H (I.map (crossEnumeration q).symm.toEmbedding)
    rw [Finset.sum_map,Finset.card_map] at K
    simpa [Function.comp_apply] using K
  · intro H I
    have K:=H (I.map (crossEnumeration q).toEmbedding)
    simpa [Finset.sum_map,Function.comp_apply] using K

theorem crossNetwork_degree {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:p<1):
    (crossNetwork hq E o hp).degree 0=2*(q+1)-1 := by
  let G:=crossNetwork hq E o hp
  have n:G.n=crossN q+1:=rfl
  have inc (j:Fin G.n):G.tail j=0 ∨ G.head j=0 :=
    Fin.cases (Or.inr rfl) (fun i=>Or.inl rfl) j
  unfold Network.degree
  change (Finset.univ.filter (fun j:Fin G.n => G.tail j=0 ∨ G.head j=0)).card=_
  rw [Finset.filter_true_of_mem (fun i _=>inc i),Finset.card_univ,Fintype.card_fin,n,crossN_eq]
  omega


theorem crossNetwork_is_star {q:ℕ}(hq:3≤q)(E:Fin q→Space q)(o:Orthonormal ℝ E)
    {p:ℝ}(hp:p<1):
    (crossNetwork hq E o hp).IsSingleSourceStar (-crossAxial q) 0 := by
  let G := crossNetwork hq E o hp
  let e := crossDirs E p ∘ crossEnumeration q
  let u:=crossAxial q
  have unit (i:Fin (crossN q)):‖e i‖=1:=crossDirs_unit hq E o hp _
  have e₀ (i:Fin (crossN q)):e i≠0:=by intro eq;have U:=unit i;rw [eq,norm_zero] at U;norm_num at U
  have sep (i:Fin (crossN q)):e i≠-u:=crossDirs_sep hq E hp _
  have up:-u≠0:=by intro H;have n:=norm_neg u;rw [H,norm_zero,crossAxial_unit] at n;norm_num at n
  have n:G.n=crossN q+1:=rfl
  have k:0<crossN q:=by rw [crossN_eq];omega
  have bound:G.boundary=Network.sinkBoundary (-u) e (fun _=>1):=by
    dsimp only [G,crossNetwork,equalCentralNetwork]
    rw [Network.append_boundary,sourceStar_boundary]
    simpa using sink_move_boundary e (fun _=>1) (-u)
  have source:G.IsOnlySource (-u):=by
    constructor
    · rw [bound,sinkBoundary_eval]
      have mass:(0:ℝ)<crossN q:=Nat.cast_pos.mpr k
      simpa [sep] using mass
    · intro x hx;rw [bound,sinkBoundary_eval,if_neg hx.symm,sub_zero]
      exact Finset.sum_nonneg fun i _=>by split_ifs <;> norm_num
  have branch:G.IsBranch 0:=by
    refine ⟨?_,by rw [show G.degree 0=2*(q+1)-1 from crossNetwork_degree hq E o hp];omega⟩
    rw [bound,sinkBoundary_eval]
    simp [e₀,up]
  refine ⟨source,branch,up,⟨(0:Fin (crossN q+1)),rfl,rfl⟩,?_⟩
  intro j
  exact Fin.cases (Or.inl ⟨rfl,rfl⟩) (fun i=>Or.inr ⟨rfl,sep i⟩) j

#print axioms crossNetwork_optimal_iff
#print axioms crossNetwork_degree
#print axioms crossNetwork_is_star
end GS.JointLower
