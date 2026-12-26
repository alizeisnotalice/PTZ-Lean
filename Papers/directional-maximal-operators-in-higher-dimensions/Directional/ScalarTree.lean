import Directional.ActualTheoremA
namespace Directional
open Set
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1800000

def scalarBand (a b η i:ℝ) (S:Set ℝ):Set ℝ:=
  {u|u∈S ∧ |a*u+b-i| ≤ η}
def ScalarTree (η:ℝ):ℕ→Set ℝ→Prop
  | 0,S =>S.Nonempty
  | n+1,S =>∃ a b:ℝ,ScalarTree η n (scalarBand a b η 0 S) ∧ ScalarTree η n (scalarBand a b η 1 S)

def scalarLift (S:Set ℝ):Set (ℝ×ℝ):=(fun x:ℝ=>((1:ℝ),x)) '' S
def scalarH:Form (ℝ×ℝ):=LinearMap.fst ℝ ℝ ℝ
def scalarL:Form (ℝ×ℝ):=LinearMap.snd ℝ ℝ ℝ

lemma scalarForm_eval (l:Form (ℝ×ℝ)) (u:ℝ):l (1,u)=l (0,1)*u+l (1,0):=by
  have h:(1,u)=u•((0:ℝ),(1:ℝ))+((1:ℝ),(0:ℝ)):=by ext <;> simp
  rw [h,map_add,map_smul,smul_eq_mul,mul_comm]
lemma lift_band (l:Form (ℝ×ℝ)) (η i:ℝ) (S:Set ℝ):
    band scalarH l η i (scalarLift S)=scalarLift (scalarBand (l (0,1)) (l (1,0)) η i S):=by
  ext v;constructor
  · rintro ⟨⟨u,hu,rfl⟩,hH,hl⟩
    refine ⟨u,⟨hu,?_⟩,rfl⟩
    change |l (1,u)/1-i| ≤ η at hl
    rw [div_one,scalarForm_eval] at hl
    exact hl
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,hu.1,rfl⟩,one_ne_zero,?_⟩
    change |l (1,u)/1-i| ≤ η
    rw [div_one,scalarForm_eval]
    exact hu.2

/-- Exact scalar fixed-observation tree is the true affine chart tree
on (1,u), without restricting the numerator from vertex to vertex. -/
theorem scalarTree_iff_projective (η:ℝ) (n:ℕ) (S:Set ℝ):
    ScalarTree η n S↔HasTree scalarH η n (scalarLift S):=by
  induction n generalizing S with
  |zero=>
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(1,u),⟨u,hu,rfl⟩,one_ne_zero⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,_⟩
      exact ⟨u,hu⟩
  |succ n ih=>
    constructor
    · rintro ⟨a,b,ha,hb⟩
      let l:=a•scalarL+b•scalarH
      have h1:l (0,1)=a:=by simp [l,scalarL,scalarH]
      have h0:l (1,0)=b:=by simp [l,scalarL,scalarH]
      refine ⟨l,?_,?_⟩
      · rw [lift_band,h1,h0];exact (ih _).mp ha
      · rw [lift_band,h1,h0];exact (ih _).mp hb
    · rintro ⟨l,ha,hb⟩
      rw [lift_band] at ha hb
      exact ⟨l (0,1),l (1,0),(ih _).mpr ha,(ih _).mpr hb⟩

def scalarWeight (η:ℝ) (S:Set ℝ):ℕ∞:=treeWeight scalarH η (scalarLift S)
theorem scalarWeight_le_iff {η:ℝ} {S:Set ℝ} {k:ℕ}:
    scalarWeight η S ≤ (k:ℕ∞)↔¬ScalarTree η k S:=by
  rw [scalarWeight,treeWeight_le_iff,scalarTree_iff_projective]

theorem scalarWeight_mono {η:ℝ} {S T:Set ℝ} (h:S⊆T):scalarWeight η S ≤ scalarWeight η T:=
  treeWeight_mono (image_mono h)
theorem scalarWeight_union (η:ℝ) (S T:Set ℝ):
    scalarWeight η (S∪T) ≤ scalarWeight η S+scalarWeight η T:=by
  unfold scalarWeight scalarLift
  rw [image_union]
  exact actual_weight_union scalarH η _ _

lemma scalarWeight_empty (η:ℝ):scalarWeight η ∅=0:=by
  apply le_antisymm ?_ (zero_le _)
  exact scalarWeight_le_iff.mpr (fun h=>not_nonempty_empty h)
lemma scalarWeight_singleton {η a:ℝ} (hη:η<1/2):
    scalarWeight η {a} ≤ (1:ℕ∞):=by
  apply scalarWeight_le_iff.mpr
  rintro ⟨A,B,⟨u,hu⟩,⟨v,hv⟩⟩
  have hu':u=a:=hu.1
  have hv':v=a:=hv.1
  have H1:=abs_le.mp hu.2
  have H2:=abs_le.mp hv.2
  rw [hu'] at H1
  rw [hv'] at H2
  linarith [H1.2,H2.1]

lemma scalarWeight_finite {η:ℝ} (hη:η<1/2) {S:Set ℝ} (hS:S.Finite):
    scalarWeight η S ≤ S.encard:=by
  induction S, hS using Set.Finite.induction_on with
  |empty=>simp [scalarWeight_empty]
  |@insert a S ha hf ih=>
    rw [Set.insert_eq,encard_union_eq (by simpa using ha),encard_singleton]
    exact (scalarWeight_union η {a} S).trans (add_le_add (scalarWeight_singleton hη) ih)

lemma scalarWeight_finiteUnion (η:ℝ) (K M:ℕ) (F:Fin M→Set ℝ)
    (hF:∀ i,scalarWeight η (F i) ≤ (K:ℕ∞)):
    scalarWeight η (⋃ i,F i) ≤ ((M*K:ℕ):ℕ∞):=by
  induction M with
  |zero=>simp [scalarWeight_empty]
  |succ M ih=>
    have he:(⋃ i,F i)=F 0∪⋃ i:Fin M,F i.succ:=by
      ext x;constructor
      · rintro hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact Fin.cases (fun h=>Or.inl h) (fun i h=>Or.inr (mem_iUnion.mpr ⟨i,h⟩)) i hi
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨0,hx⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.succ,hi⟩
    rw [he,show (M+1)*K=K+M*K by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm],ENat.coe_add]
    exact (scalarWeight_union η _ _).trans (add_le_add (hF 0) (ih (fun i=>F i.succ) (fun i=>hF i.succ)))

/-- Fixed-observation weight is bounded above by actual adaptive
projective weight. Every scalar leaf lifts disjointly to an
actual eligible source leaf; each affine test lifts as aL+bH. -/
theorem scalarTree_lift {V:Type*} [AddCommGroup V] [Module ℝ V]
    (L H:Form V) (η:ℝ) (n:ℕ) (S:Set V)
    (Q:Set ℝ) (hQ:∀ x∈Q,∃ u∈S,H u≠0∧x=L u/H u)
    (ht:ScalarTree η n Q):HasTree H η n S:=by
  induction n generalizing Q S with
  |zero=>obtain ⟨x,hx⟩:=ht;obtain ⟨u,hu,hne,_⟩:=hQ x hx;exact ⟨u,hu,hne⟩
  |succ n ih=>
    obtain ⟨a,b,hA,hB⟩:=ht
    let l:=a•L+b•H
    have hh (i:ℝ) : ∀ x∈scalarBand a b η i Q,∃ u∈band H l η i S,H u≠0∧x=L u/H u:=by
      intro x hx
      obtain ⟨u,hu,hun,he⟩:=hQ x hx.1
      refine ⟨u,⟨hu,hun,?_⟩,hun,he⟩
      have hl:l u/H u=a*x+b:=by
        simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
        rw [he]
        field_simp [hun] <;> ring
      rw [hl]
      exact hx.2
    exact ⟨l,ih _ _ (hh 0) hA,ih _ _ (hh 1) hB⟩

def fixedWeight {V:Type*} [AddCommGroup V] [Module ℝ V] (η:ℝ) (S:Set V):ℕ∞:=
  ⨆ L:Form V,⨆ H:Form V,scalarWeight η {x|∃ u∈S,H u≠0∧x=L u/H u}

theorem fixedWeight_le_adaptive {V:Type*} [AddCommGroup V] [Module ℝ V] (η:ℝ) (S:Set V):
    fixedWeight η S ≤ adaptiveWeight η S:=by
  by_cases h:adaptiveWeight η S=⊤
  · rw [h];exact le_top
  · obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
    rw [←hk]
    refine iSup_le (fun L=>iSup_le (fun H=>?_))
    apply scalarWeight_le_iff.mpr
    intro ht
    have hh:=scalarTree_lift L H η k S _ (fun _ h=>h) ht
    exact (adaptiveWeight_le_iff.mp hk.ge H) hh

end
end Directional
