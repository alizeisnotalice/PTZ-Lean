import Directional.AnnularReciprocal
namespace Directional
open Set Filter
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1600000

lemma transportBound_ge (q K:ℕ):K ≤ transportBound q K:=by
  cases q with
  |zero=>rfl
  |succ q=>simp only [transportBound];omega

def fractionalMap (a b c d x:ℝ):ℝ:=(a+b*x)/(c+d*x)
def fractionalDomain (c d:ℝ):Set ℝ:={x|c+d*x≠0}

lemma annOrder_affine (q K:ℕ) {S:Set ℝ} (hS:AnnOrder q K S) (hK:1 ≤ K)
    (a b:ℝ):AnnOrder q (transportBound q K) (affineMap a b '' S):=by
  by_cases hb:b=0
  · apply annOrder_subsingleton q (hK.trans (transportBound_ge q K))
    rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩
    simp [affineMap,hb]
  · have H:=annOrder_transport (affineMap a b) univ (affine_annular_transport a b hb) q K hS
    simpa using H

theorem annOrder_fractional (q K:ℕ) {S:Set ℝ} (hS:AnnOrder q K S) (hK:1 ≤ K)
    (a b c d:ℝ):
    AnnOrder q (transportBound q (transportBound q K))
      (fractionalMap a b c d '' (S∩fractionalDomain c d)):=by
  by_cases hd:d=0
  · by_cases hc:c=0
    · have he:S∩fractionalDomain c d=∅:=by ext x;simp [fractionalDomain,hc,hd]
      rw [he,image_empty]
      exact annOrder_empty _ _
    · have hf:fractionalMap a b c d=affineMap (a/c) (b/c):=by
        funext x
        unfold fractionalMap affineMap
        rw [hd,zero_mul,add_zero]
        field_simp [hc] <;> ring
      rw [hf]
      apply annOrder_monoBound q (transportBound_ge q (transportBound q K))
      exact annOrder_affine q K (annOrder_monoSet hS inter_subset_left) hK _ _
  · let p:ℝ:= -c/d
    let u:ℝ:=b/d
    let v:ℝ:=(a*d-b*c)/d^2
    have hD:fractionalDomain c d=poleDomain p:=by
      ext x
      change (c+d*x≠0)↔(x≠p)
      unfold p
      constructor
      · intro h he
        apply h
        rw [he]
        field_simp [hd];ring
      · intro h he
        apply h
        apply (eq_div_iff hd).mpr
        linarith
    have hf:∀ x∈fractionalDomain c d,fractionalMap a b c d x=affineMap u v (reciprocalMap p x):=by
      intro x hx
      have hxp:x-p≠0:=sub_ne_zero.mpr ((show x∈poleDomain p by rw [←hD];exact hx))
      have hxd:c+d*x≠0:=hx
      unfold fractionalMap affineMap reciprocalMap
      dsimp [p,u,v] at *
      rw [show x-(-c/d)=(c+d*x)/d by field_simp [hd] <;> ring]
      field_simp [hd,hxd] <;> ring
    have H:=annOrder_transport (reciprocalMap p) (poleDomain p) (reciprocal_annular_transport p) q K hS
    have H':=annOrder_affine q (transportBound q K) H (hK.trans (transportBound_ge q K)) u v
    apply annOrder_monoSet H'
    rintro y ⟨x,hx,rfl⟩
    exact ⟨reciprocalMap p x,⟨x,⟨hx.1,hD ▸ hx.2⟩,rfl⟩,(hf x hx.2).symm⟩

/-- Range of the normalized scalar values, restricted to the actual
nonzero denominator, then passed through any fractional linear map.
Uniform bound independent of the determinant and coefficient scales. -/
theorem annOrder_fractional_range {I:Type*} (q K:ℕ) (t:I→ℝ)
    (ht:AnnOrder q K (range t)) (hK:1 ≤ K) (a b c d:ℝ):
    AnnOrder q (transportBound q (transportBound q K))
      ((fun x=>fractionalMap a b c d (t x)) '' {x|c+d*t x≠0}):=by
  apply annOrder_monoSet (annOrder_fractional q K ht hK a b c d)
  rintro y ⟨x,hx,rfl⟩
  exact ⟨t x,⟨⟨x,rfl⟩,hx⟩,rfl⟩

end
end Directional
