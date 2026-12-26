import Directional.AnnularOrder
namespace Directional
open Set Filter
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1800000

/-- Uniform pullback of every new distance annulus into at most six
old annuli, on three pieces. The domain permits deletion of a pole. -/
def AnnularTransport (f:ℝ→ℝ) (D:Set ℝ):Prop:=
  ∀ a:ℝ,∃ (P:Fin 3→Set ℝ) (b:Fin 3→ℝ),D⊆⋃ i,P i ∧
    ∀ (i:Fin 3) (j:ℤ),∃ k:Fin 6→ℤ,
      {x|x∈D ∧ x∈P i ∧ f x∈annulus (b i) j}⊆⋃ r,annulus a (k r)

def transportBound :ℕ→ℕ→ℕ
  | 0,K=>K
  | q+1,K=>K*3+6*transportBound q K

/-- Generic recursively uniform annular-order transfer.
No assumptions on a transformed set's shape beyond the actual
annulus pullback containment. -/
theorem annOrder_transport (f:ℝ→ℝ) (D:Set ℝ) (hT:AnnularTransport f D)
    (q K:ℕ) {S:Set ℝ} (hS:AnnOrder q K S):
    AnnOrder q (transportBound q K) (f '' (S∩D)):=by
  induction q generalizing S with
  |zero=>
    change (f '' (S∩D)).encard ≤ (K:ℕ∞)
    exact (encard_image_le f _).trans ((encard_le_encard inter_subset_left).trans hS)
  |succ q ih=>
    classical
    obtain ⟨P,a,hPS,hP⟩:=hS
    choose R b hR hPull using fun i:Fin K=>hT (a i)
    let C:Fin (K*3)≃Fin K×Fin 3:=finProdFinEquiv.symm
    let Q:Fin (K*3)→Set ℝ:=fun i=>f '' (P (C i).1∩D∩R (C i).1 (C i).2)
    let c:Fin (K*3)→ℝ:=fun i=>b (C i).1 (C i).2
    let L:=transportBound (q+1) K
    let Q':Fin L→Set ℝ:=fun i=>if hi:i.val<K*3 then Q ⟨i.val,hi⟩ else ∅
    let c':Fin L→ℝ:=fun i=>if hi:i.val<K*3 then c ⟨i.val,hi⟩ else 0
    have hL:K*3 ≤ L:=by simp [L,transportBound]
    refine ⟨Q',c',?_,?_⟩
    · rintro y ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hPS hx.1)
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hR i hx.2)
      let m:=C.symm (i,j)
      have hm:C m=(i,j):=C.apply_symm_apply _
      refine mem_iUnion.mpr ⟨⟨m.val,lt_of_lt_of_le m.isLt hL⟩,?_⟩
      simp only [Q',dif_pos m.isLt,Q,hm]
      exact ⟨x,⟨⟨hi,hx.2⟩,hj⟩,rfl⟩
    · intro m j
      by_cases hm:m.val<K*3
      · let i:=C ⟨m.val,hm⟩
        obtain ⟨k,hk⟩:=hPull i.1 i.2 j
        let F:Fin 6→Set ℝ:=fun r=>f '' ((P i.1∩annulus (a i.1) (k r))∩D)
        have hF:∀ r,AnnOrder q (transportBound q K) (F r):=fun r=>ih (hP i.1 (k r))
        have HU:=annOrder_finiteUnion q (transportBound q K) 6 F hF
        have hB:6*transportBound q K ≤ L:=by simp [L,transportBound]
        apply annOrder_monoSet (annOrder_monoBound q hB HU)
        simp only [Q',c',dif_pos hm,Q,c]
        change f '' (P i.1∩D∩R i.1 i.2)∩annulus (b i.1 i.2) j⊆⋃ r,F r
        rintro y ⟨⟨x,hx,rfl⟩,hy⟩
        obtain ⟨r,hr⟩:=mem_iUnion.mp (hk ⟨hx.1.2,hx.2,hy⟩)
        exact mem_iUnion.mpr ⟨r,⟨x,⟨⟨hx.1.1,hr⟩,hx.1.2⟩,rfl⟩⟩
      · simpa [Q',c',hm] using annOrder_empty q L

def affineMap (u v:ℝ) (x:ℝ):ℝ:=u+v*x
lemma affine_annular_transport (u v:ℝ) (hv:v≠0):
    AnnularTransport (affineMap u v) univ:=by
  intro a
  refine ⟨fun _=>univ,fun _=>affineMap u v a,fun x _=>mem_iUnion.mpr ⟨0,mem_univ x⟩,?_⟩
  intro i j
  let r:ℝ:=(2:ℝ)^j/|v|
  have hr:0<r:=div_pos (zpow_pos (by norm_num) _) (abs_pos.mpr hv)
  obtain ⟨k,hk⟩:=annulus_band_six a r hr
  refine ⟨k,fun x hx=>hk ?_⟩
  have H:|affineMap u v x-affineMap u v a|=|v| *|x-a|:=by
    unfold affineMap
    rw [show u+v*x-(u+v*a)=v*(x-a) by ring,abs_mul]
  have h1:=hx.2.2.1
  have h2:=annulus_upper hx.2.2
  rw [H] at h1 h2
  change r ≤ |x-a| ∧ |x-a| ≤ 16*r
  constructor
  · exact (div_le_iff₀ (abs_pos.mpr hv)).mpr (by linarith)
  · have HH:|x-a| ≤ 2*r:=by
      dsimp [r]
      rw [←mul_div_assoc]
      exact (le_div_iff₀ (abs_pos.mpr hv)).mpr (by linarith)

    linarith

end
end Directional
