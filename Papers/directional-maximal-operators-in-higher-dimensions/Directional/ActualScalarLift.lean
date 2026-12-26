import Directional.ScalarTree
import Directional.ActualBorsukUlam
namespace Directional
open Set Finset
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

def scalarVec (x:ℝ):EVec 2:=EuclideanSpace.single 0 1+x•EuclideanSpace.single 1 1
def scalarVecSet (U:Set ℝ):Set (EVec 2):=scalarVec '' U
def scalarVecH:Form (EVec 2):=coordForm 0
def scalarVecL:Form (EVec 2):=coordForm 1
@[simp] lemma scalarVecH_one (x:ℝ):scalarVecH (scalarVec x)=1:=by
  change scalarVec x 0=1
  simp [scalarVec,EuclideanSpace.single_apply]
@[simp] lemma scalarVecL_eval (x:ℝ):scalarVecL (scalarVec x)=x:=by
  change scalarVec x 1=x
  simp [scalarVec,EuclideanSpace.single_apply]
lemma scalarVec_form (g:Form (EVec 2))(x:ℝ):g (scalarVec x)=
    g (EuclideanSpace.single 1 1)*x+g (EuclideanSpace.single 0 1):=by
  simp [scalarVec,map_add,map_smul,smul_eq_mul]
  ring
lemma scalarVec_injective:Function.Injective scalarVec:=by
  intro a b he
  exact (scalarVecL_eval a).symm.trans ((congrArg scalarVecL he).trans (scalarVecL_eval b))
lemma scalarVec_band (l:Form (EVec 2))(η i:ℝ)(U:Set ℝ):
    band scalarVecH l η i (scalarVecSet U)=
      scalarVecSet (scalarBand (l (EuclideanSpace.single 1 1)) (l (EuclideanSpace.single 0 1)) η i U):=by
  ext v;constructor
  · rintro ⟨⟨x,hx,rfl⟩,_,h⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    rw [scalarVecH_one,div_one,scalarVec_form] at h
    exact h
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,hx.1,rfl⟩,by simp,?_⟩
    rw [scalarVecH_one,div_one,scalarVec_form];exact hx.2

theorem scalarTree_euclidean_iff (η:ℝ)(n:ℕ)(U:Set ℝ):
    ScalarTree η n U↔HasTree scalarVecH η n (scalarVecSet U):=by
  induction n generalizing U with
  |zero=>
    constructor
    · rintro ⟨u,hu⟩;exact ⟨scalarVec u,⟨u,hu,rfl⟩,by simp⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,_⟩;exact ⟨u,hu⟩
  |succ n ih=>
    constructor
    · rintro ⟨a,b,ha,hb⟩
      let l:=a•scalarVecL+b•scalarVecH
      have h0:l (EuclideanSpace.single 0 1)=b:=by
        change a*(EuclideanSpace.single (0:Fin 2) (1:ℝ) 1)+b*(EuclideanSpace.single (0:Fin 2) (1:ℝ) 0)=b
        simp [EuclideanSpace.single_apply]
      have h1:l (EuclideanSpace.single 1 1)=a:=by
        change a*(EuclideanSpace.single (1:Fin 2) (1:ℝ) 1)+b*(EuclideanSpace.single (1:Fin 2) (1:ℝ) 0)=a
        simp [EuclideanSpace.single_apply]
      refine ⟨l,?_ ,?_⟩
      · rw [scalarVec_band,h0,h1];exact (ih _).mp ha
      · rw [scalarVec_band,h0,h1];exact (ih _).mp hb
    · rintro ⟨l,ha,hb⟩
      rw [scalarVec_band] at ha hb
      exact ⟨_,_,(ih _).mpr ha,(ih _).mpr hb⟩

lemma scalarWeight_euclidean_le (η:ℝ)(U:Set ℝ)(k:ℕ):
    scalarWeight η U≤(k:ℕ∞) ↔ treeWeight scalarVecH η (scalarVecSet U)≤(k:ℕ∞):=by
  rw [scalarWeight_le_iff,treeWeight_le_iff,scalarTree_euclidean_iff]
theorem scalarWeight_euclidean (η:ℝ)(U:Set ℝ):
    scalarWeight η U=treeWeight scalarVecH η (scalarVecSet U):=by
  apply le_antisymm
  · by_cases h:treeWeight scalarVecH η (scalarVecSet U)=⊤
    · rw [h];exact le_top
    · obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
      rw [←hk]
      exact (scalarWeight_euclidean_le η U k).mpr hk.ge
  · by_cases h:scalarWeight η U=⊤
    · rw [h];exact le_top
    · obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
      rw [←hk]
      exact (scalarWeight_euclidean_le η U k).mp hk.ge

lemma scalar_two_points_tree {η:ℝ}(hη:0≤η){U:Set ℝ}{x y:ℝ}(hx:x∈U)(hy:y∈U)(hne:x≠y):
    ScalarTree η 1 U:=by
  let a:ℝ:=(y-x)⁻¹
  let b:ℝ:= -a*x
  have h0:a*x+b=0:=by dsimp [b];ring
  have h1:a*y+b=1:=by
    dsimp [a,b]
    rw [show (y-x)⁻¹*y+ -( (y-x)⁻¹)*x=(y-x)⁻¹*(y-x) by ring,
      inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm)]
  exact ⟨a,b,⟨x,hx,by rw [h0,sub_zero,abs_zero];exact hη⟩,
    ⟨y,hy,by rw [h1,sub_self,abs_zero];exact hη⟩⟩
lemma scalarWeight_subsingleton {η:ℝ}(hη:0≤η){U:Set ℝ}(hu:scalarWeight η U≤(1:ℕ∞)):U.Subsingleton:=by
  intro x hx y hy
  by_contra hne
  exact (scalarWeight_le_iff.mp hu) (scalar_two_points_tree hη hx hy hne)

lemma scalarVecSet_span {U:Set ℝ}(hU:¬U.Subsingleton):
    Submodule.span ℝ (scalarVecSet U)=⊤:=by
  unfold Set.Subsingleton at hU
  push_neg at hU
  obtain ⟨x,hx,y,hy,hne⟩:=hU
  let W:=Submodule.span ℝ (scalarVecSet U)
  have hxW:scalarVec x∈W:=Submodule.subset_span ⟨x,hx,rfl⟩
  have hyW:scalarVec y∈W:=Submodule.subset_span ⟨y,hy,rfl⟩
  have hSub:scalarVec y-scalarVec x=(y-x)•EuclideanSpace.single 1 1:=by
    unfold scalarVec
    rw [sub_smul];abel
  have h1:EuclideanSpace.single (1:Fin 2) (1:ℝ)∈W:=by
    have H:=W.smul_mem ((y-x)⁻¹) (W.sub_mem hyW hxW)
    rwa [hSub,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm),one_smul] at H
  have h0:EuclideanSpace.single (0:Fin 2) (1:ℝ)∈W:=by
    have H:=W.sub_mem hxW (W.smul_mem x h1)
    rwa [scalarVec,add_sub_cancel_right] at H
  apply top_unique
  intro u hu
  have he:u=u 0•EuclideanSpace.single 0 1+u 1•EuclideanSpace.single 1 1:=by
    ext i
    fin_cases i <;> simp [EuclideanSpace.single_apply]
  rw [he]
  exact W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)
lemma scalarVec_form_nonconstant {g:Form (EVec 2)}(hg:g≠0)
    (h:g (EuclideanSpace.single 1 1)=0):
    g (EuclideanSpace.single 0 1)≠0:=by
  intro h0
  apply hg
  ext u
  have he:u=u 0•EuclideanSpace.single 0 1+u 1•EuclideanSpace.single 1 1:=by
    ext i;fin_cases i <;> simp [EuclideanSpace.single_apply]
  rw [he,map_add,map_smul,map_smul,h,h0,smul_zero,smul_zero,add_zero]
  rfl
end
end Directional
