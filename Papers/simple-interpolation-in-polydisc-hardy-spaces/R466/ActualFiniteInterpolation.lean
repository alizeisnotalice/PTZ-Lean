import R466.ActualHarmonicPolydisc
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem bounded_analytic_hardy_extension {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (g:(Fin d→ℂ)→ℂ) (hc:Continuous g) (ha:PolydiscAnalytic g):
    ∃ f:HardySpace d p,∀ z∈polydisc d 1,f.val z=g z:=by
  let F:(Fin d→ℂ)→ℂ:=fun z=>if z∈polydisc d 1 then g z else 0
  have he:∀ z∈polydisc d 1,F z=g z:=fun z hz=>if_pos hz
  have hF:PolydiscAnalytic F:=by
    refine ⟨ha.1.congr he,?_⟩
    intro z hz j
    apply (ha.2 z hz j).congr
    intro w hw
    apply he
    intro k
    by_cases h:k=j
    · subst k
      simpa [Function.update_self,mem_ball,dist_zero_right] using hw
    · simpa [Function.update_of_ne h] using hz k
  obtain ⟨B,hB⟩:∃ B:ℝ,∀ z∈closedBall (0:(Fin d→ℂ)) 1,‖g z‖≤B:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hc.continuousOn
  have hbound:hardyENorm d p F≤ENNReal.ofReal B:=by
    unfold hardyENorm
    apply iSup_le
    intro R
    have H:∀ ξ:Fin d→Torus1,‖F (radialPoint R.val ξ)‖≤B:=by
      intro ξ
      rw [he _ (radialPoint_mem _ R.2.1.le R.2.2 _)]
      apply hB
      rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)]
      intro j
      rw [radialPoint_norm _ R.2.1.le]
      exact R.2.2.le
    simpa using (eLpNorm_le_of_ae_bound (p:=ENNReal.ofReal p) (μ:=torusMeasure d) (ae_of_all _ H))
  let f:HardySpace d p:=⟨F,⟨hF,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound,fun z hz=>if_neg hz⟩⟩
  exact ⟨f,he⟩

/-- Actual finite polynomial interpolation, choosing for each unequal node pair
a differing coordinate. This establishes the nonempty norm-infimum domain. -/
theorem finite_hardy_interpolation {κ:Type u} [Fintype κ] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z) (b:κ→ℂ):∃ f:HardySpace d p,∀ i,f.val (z i)=b i:=by
  classical
  have H:∀ i k:κ,∃ j:Fin d,i≠k→z i j≠z k j:=by
    intro i k
    by_cases hik:i=k
    · exact ⟨⟨0,hd⟩,fun h=>(h hik).elim⟩
    · have hn:z i≠z k:=fun e=>hik (hinj e)
      by_contra h
      push_neg at h
      exact hn (funext (fun j=>(h j).2))
  choose c hc using H
  let L:κ→(Fin d→ℂ)→ℂ:=fun i w=>∏ k∈Finset.univ.erase i,(w (c i k)-z k (c i k))/(z i (c i k)-z k (c i k))
  have hL:∀ i:κ,Continuous (L i):=by
    intro i
    apply continuous_finset_prod
    intro k hk
    exact ((continuous_apply (c i k)).sub continuous_const).div_const _
  have hLa:∀ i:κ,PolydiscAnalytic (L i):=by
    intro i
    refine ⟨(hL i).continuousOn,?_⟩
    intro w hw j
    apply DifferentiableOn.finset_prod
    intro k hk
    have Hdiff:DifferentiableOn ℂ (fun a:ℂ=>Function.update w j a (c i k)) (ball 0 1):=by
      by_cases he:c i k=j
      · rw [he]; simpa only [Function.update_self] using (differentiableOn_id : DifferentiableOn ℂ (id:ℂ→ℂ) (ball 0 1))
      · simpa [Function.update_of_ne he] using (differentiableOn_const (c:=w (c i k)) (𝕜:=ℂ) (s:=ball 0 1))
    exact (Hdiff.sub (differentiableOn_const _)).div_const _
  have hLval:∀ i k:κ,L i (z k)=if i=k then 1 else 0:=by
    intro i k
    by_cases hik:i=k
    · subst k
      rw [if_pos rfl]
      apply Finset.prod_eq_one
      intro l hl
      exact div_self (sub_ne_zero.mpr (hc i l (Ne.symm (Finset.ne_of_mem_erase hl))))
    · rw [if_neg hik]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik,Finset.mem_univ k⟩)
      simp
  let g:(Fin d→ℂ)→ℂ:=fun w=>∑ i,b i*L i w
  have hg:Continuous g:=continuous_finset_sum _ (fun i _=>continuous_const.mul (hL i))
  have hga:PolydiscAnalytic g:=by
    refine ⟨hg.continuousOn,?_⟩
    intro w hw j
    apply DifferentiableOn.sum
    intro i hi
    exact (differentiableOn_const _).mul ((hLa i).2 w hw j)
  obtain ⟨f,hf⟩:=bounded_analytic_hardy_extension (p:=p) g hg hga
  refine ⟨f,fun i=>?_⟩
  rw [hf _ (hz i)]
  unfold g
  simp [hLval]

def signedCostSet {κ:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (ε:SignFamily κ):Set ℝ:=
  {r|∃ f:HardySpace d p, (∀ i,f.val (z i)=(↑(signValue ε i):ℂ))∧‖f‖=r}

def signedCost {κ:Type u} {d:ℕ} {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (ε:SignFamily κ):ℝ:=
  sInf (signedCostSet (p:=p) z ε)

theorem signedCostSet_nonempty {κ:Type u} [Fintype κ] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z) (ε:SignFamily κ):(signedCostSet (p:=p) z ε).Nonempty:=by
  obtain ⟨f,hf⟩:=finite_hardy_interpolation hd (p:=p) z hz hinj (fun i=>(↑(signValue ε i):ℂ))
  exact ⟨‖f‖,f,hf,rfl⟩

theorem signedCost_nonneg {κ:Type u} [Fintype κ] {d:ℕ} (hd:0<d)
    {p:ℝ} [Fact (1≤p)] (z:κ→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (hinj:Function.Injective z) (ε:SignFamily κ):0≤signedCost (p:=p) z ε:=by
  apply le_csInf (signedCostSet_nonempty hd z hz hinj ε)
  rintro r ⟨f,hf,rfl⟩
  exact norm_nonneg _

end
end R466
