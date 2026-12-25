import R17.PrefixGeometry
import R17.DirectionRowDerivative

namespace R17
open Finset Real Metric Set Filter MeasureTheory
open scoped BigOperators Classical NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {d M:ℕ}

def paddedHat (s:ℝ) (z₀ p:LatticeIndex d M) (x:X d):ℝ:=
    tensorHat s p.1 x+(if p=z₀ then 1-∑q:LatticeIndex d M,tensorHat s q.1 x else 0)

lemma subtype_hats_subpartition (s:ℝ) (x:X d):
    (∑p:LatticeIndex d M,tensorHat s p.1 x)≤1:=by
  change (∑p∈(gridBox d M).attach,tensorHat s p.1 x)≤1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s p x)]
  exact finite_tensorHats_subpartition s _ x

lemma paddedHat_nonneg (s:ℝ) (z₀ p:LatticeIndex d M) (x:X d):
    0≤paddedHat s z₀ p x:=by
  unfold paddedHat
  apply add_nonneg (tensorHat_nonneg _ _ _)
  split_ifs
  · exact sub_nonneg.mpr (subtype_hats_subpartition s x)
  · exact le_rfl

lemma paddedHat_sum (s:ℝ) (z₀:LatticeIndex d M) (x:X d):
    (∑p:LatticeIndex d M,paddedHat s z₀ p x)=1:=by
  unfold paddedHat
  rw [sum_add_distrib,sum_ite_eq']
  simp

lemma subtype_hat_partition {s:ℝ} (hs:0<s) {x:X d} (hx:∀i,|x i|<s*(M:ℝ)):
    (∑p:LatticeIndex d M,tensorHat s p.1 x)=1:=by
  change (∑p∈(gridBox d M).attach,tensorHat s p.1 x)=1
  rw [sum_attach (gridBox d M) (fun p=>tensorHat s p x)]
  exact gridBox_partition_interior hs hx

lemma paddedHat_eq_interior {s:ℝ} (hs:0<s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|<s*(M:ℝ)):
    paddedHat s z₀ p x=tensorHat s p.1 x:=by
  unfold paddedHat
  rw [subtype_hat_partition hs hx,sub_self]
  split_ifs <;> ring

lemma paddedHat_eventually_eq {s:ℝ} (hs:0<s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|<s*(M:ℝ)):
    (paddedHat s z₀ p)=ᶠ[𝓝 x] tensorHat s p.1:=by
  have H:∀i:Fin d,∀ᶠy in 𝓝 x,|y i|<s*(M:ℝ):=by
    intro i
    exact ((EuclideanSpace.proj i).continuous.abs.continuousAt.eventually_lt continuousAt_const (hx i))
  filter_upwards [Filter.eventually_all.mpr H] with y hy
  exact paddedHat_eq_interior hs z₀ p hy

lemma finiteLipschitz_sum {Z:Type*} [Fintype Z] [DecidableEq Z] (f:Z→X d→ℝ)
    (hf:∀z,∃K:ℝ≥0,LipschitzWith K (f z)):
    ∃K:ℝ≥0,LipschitzWith K (fun x=>∑z,f z x):=by
  have H:∀s:Finset Z,∃K:ℝ≥0,LipschitzWith K (fun x=>∑z∈s,f z x):=by
    intro s
    induction s using Finset.induction_on with
    | empty=>
      refine ⟨0,?_⟩
      simp only [sum_empty]
      exact LipschitzWith.const (0:ℝ)
    | insert z s hz ih=>
      obtain ⟨K,hK⟩:=hf z
      obtain ⟨L,hL⟩:=ih
      exact ⟨K+L,by simpa [sum_insert hz] using hK.add hL⟩
  exact H univ

/-- A global extension of the finite hat partition. The artificial
default mass is identically absent on every genuine padded interior,
so local derivatives and weights are the original lattice hats. -/
theorem paddedHat_lipschitz {s:ℝ} (hs:0<s) (z₀ p:LatticeIndex d M):
    ∃K:ℝ≥0,LipschitzWith K (paddedHat s z₀ p):=by
  let L:ℝ≥0:=d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩:ℝ≥0)
  have hL:LipschitzWith L (tensorHat s p.1):=tensorHat_lipschitz hs _
  by_cases h:p=z₀
  · obtain ⟨K,hK⟩:=finiteLipschitz_sum (fun q:LatticeIndex d M=>tensorHat s q.1)
      (fun q=>⟨L,tensorHat_lipschitz hs _⟩)
    have H:LipschitzWith K (fun x=>1-∑q:LatticeIndex d M,tensorHat s q.1 x):=by
      have hC:LipschitzWith 0 (fun _:X d=>(1:ℝ)):=LipschitzWith.const _
      simpa only [zero_add] using hC.sub hK
    refine ⟨L+K,?_⟩
    have he:paddedHat s z₀ p=(fun x=>tensorHat s p.1 x+(1-∑q:LatticeIndex d M,tensorHat s q.1 x)):=by
      funext x;unfold paddedHat;rw [if_pos h]
    rw [he]
    exact hL.add H
  · refine ⟨L,?_⟩
    have he:paddedHat s z₀ p=tensorHat s p.1:=by funext x;unfold paddedHat;rw [if_neg h,add_zero]
    rw [he]
    exact hL

lemma paddedHat_differentiable_ae {s:ℝ} (hs:0<s) (z₀:LatticeIndex d M):
    ∀ᵐx ∂(volume:Measure (X d)),∀p,DifferentiableAt ℝ (paddedHat s z₀ p) x:=by
  apply ae_all_iff.mpr
  intro p
  obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ p
  exact hK.ae_differentiableAt

lemma paddedHat_derivative_interior {s:ℝ} (hs:0<s) (z₀ p:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|<s*(M:ℝ)):
    ‖fderiv ℝ (paddedHat s z₀ p) x‖≤(d:ℝ)/s:=by
  rw [(paddedHat_eventually_eq hs z₀ p hx).fderiv_eq]
  have H:=norm_fderiv_le_of_lipschitz ℝ (tensorHat_lipschitz hs p.1) (x₀:=x)
  simpa [div_eq_mul_inv] using H

/-- The actual active finite hats retain the uniform 2^d count after
passing to the finite lattice-index subtype. -/
theorem subtype_active_hats_card (s:ℝ) (x:X d):
    ((univ:Finset (LatticeIndex d M)).filter (fun p=>tensorHat s p.1 x≠0)).card≤2^d:=by
  let F:Finset (LatticeIndex d M):=univ.filter (fun p=>tensorHat s p.1 x≠0)
  have H:F.card=(F.map ⟨Subtype.val,Subtype.val_injective⟩).card:=(card_map _).symm
  rw [H]
  refine (card_le_card (show F.map ⟨Subtype.val,Subtype.val_injective⟩⊆(gridBox d M).filter (fun p=>tensorHat s p x≠0) from ?_)).trans
    (finite_active_hats_card s _ x)
  intro p hp
  obtain ⟨q,hq,rfl⟩:=mem_map.mp hp
  exact mem_filter.mpr ⟨q.2,(mem_filter.mp hq).2⟩

lemma paddedHat_active_card_interior {s:ℝ} (hs:0<s) (z₀:LatticeIndex d M) {x:X d}
    (hx:∀i,|x i|<s*(M:ℝ)):
    ((univ:Finset (LatticeIndex d M)).filter (fun p=>paddedHat s z₀ p x≠0)).card≤2^d:=by
  simp_rw [paddedHat_eq_interior hs z₀ _ hx]
  exact subtype_active_hats_card s x

end
end R17
