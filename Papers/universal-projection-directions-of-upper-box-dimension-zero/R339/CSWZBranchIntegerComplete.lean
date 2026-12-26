import R339.CSWZBranchGridComplete
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchNormalize (n:ℝ)(f:ℝ→ℝ):ℝ→ℝ:=fun x=>f (n*x)/n

lemma branchNormalize_lip {n:ℝ}(hn:0 < n){f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f):
    LipschitzWith D (branchNormalize n f):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have H:=hf.dist_le_mul (n*x) (n*y)
  rw [Real.dist_eq,Real.dist_eq,←mul_sub,abs_mul,abs_of_nonneg hn.le] at H
  unfold branchNormalize
  rw [Real.dist_eq,Real.dist_eq,←sub_div,abs_div,abs_of_pos hn]
  exact (div_le_iff₀ hn).mpr (by nlinarith only [H])

lemma branchNormalize_slope {n:ℝ}(hn:0 < n)(f:ℝ→ℝ){a b:ℝ}(hab:a < b):
    branchSlope (branchNormalize n f) a b=branchSlope f (n*a) (n*b):=by
  unfold branchSlope branchNormalize
  have hW:b-a≠0:=sub_ne_zero.mpr hab.ne'
  rw [←sub_div,←mul_sub]
  field_simp [hn.ne',hW]

lemma branchNormalize_linear {n:ℝ}(hn:0 < n){f:ℝ→ℝ}{a b s eps:ℝ}(hab:a < b)
    (h:branchAlmostLinear (branchNormalize n f) s eps a b):
    branchAlmostLinear f s eps (n*a) (n*b):=by
  have hS:=branchNormalize_slope hn f hab
  refine ⟨by rw [←hS];exact h.1,?_⟩
  intro y hy
  let x:=y/n
  have hX:x∈Icc a b:=⟨(le_div_iff₀ hn).mpr (by simpa [mul_comm n a] using hy.1),
    (div_le_iff₀ hn).mpr (by simpa [mul_comm n b] using hy.2)⟩
  have H:=h.2 x hX
  rw [hS] at H
  have hEq:n*x=y:=by unfold x;field_simp
  unfold branchNormalize at H
  rw [hEq] at H
  have hMul:=mul_le_mul_of_nonneg_left H hn.le
  rw [←abs_of_pos hn,←abs_mul] at hMul
  rw [abs_of_pos hn] at hMul -- restore the right side's real positive scale
  have hL:n*(f y/n-f (n*a)/n-branchSlope f (n*a) (n*b)*(x-a))=
      f y-f (n*a)-branchSlope f (n*a) (n*b)*(y-n*a):=by
    unfold x
    field_simp [hn.ne']
    <;> ring
  rw [hL] at hMul
  convert hMul using 1 <;> ring

lemma branchNormalize_superlinear {n:ℝ}(hn:0 < n){f:ℝ→ℝ}{a b s eps:ℝ}(hab:a < b)
    (h:branchAlmostSuperlinear (branchNormalize n f) s eps a b):
    branchAlmostSuperlinear f s eps (n*a) (n*b):=by
  have hS:=branchNormalize_slope hn f hab
  refine ⟨by rw [←hS];exact h.1,?_⟩
  intro y hy
  let x:=y/n
  have hX:x∈Icc a b:=⟨(le_div_iff₀ hn).mpr (by simpa [mul_comm n a] using hy.1),
    (div_le_iff₀ hn).mpr (by simpa [mul_comm n b] using hy.2)⟩
  have H:=h.2 x hX
  have hEq:n*x=y:=by unfold x;field_simp
  unfold branchNormalize at H
  rw [hEq] at H
  have hMul:=mul_le_mul_of_nonneg_left H hn.le
  have hL:n*(f (n*a)/n+s*(x-a)-eps*(b-a))=f (n*a)+s*(y-n*a)-eps*(n*b-n*a):=by
    unfold x
    field_simp [hn.ne']
    <;> ring
  rw [hL,←mul_div_assoc,mul_div_cancel_left₀ _ hn.ne'] at hMul
  exact hMul

def branchScaleCell (n:ℝ)(p:ℝ×ℝ):ℝ×ℝ:=(n*p.1,n*p.2)

lemma branchScaleCell_inj {n:ℝ}(hn:n≠0):Function.Injective (branchScaleCell n):=by
  intro p q H
  apply Prod.ext
  · exact mul_left_cancel₀ hn (congrArg Prod.fst H)
  · exact mul_left_cancel₀ hn (congrArg Prod.snd H)

lemma branchScale_pairwise {n:ℝ}(hn:0 < n)(L:Finset (ℝ×ℝ))
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    ((L.image (branchScaleCell n)):Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro a ha b hb hab
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hb
  have hpq:p≠q:=fun H=>hab (congrArg (branchScaleCell n) H)
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hP:x/n∈Ioo p.1 p.2:=by
    change n*p.1<x∧x<n*p.2 at hx
    exact ⟨(lt_div_iff₀ hn).mpr (by simpa [mul_comm n p.1] using hx.1),(div_lt_iff₀ hn).mpr (by simpa [mul_comm n p.2] using hx.2)⟩
  have hQ:x/n∈Ioo q.1 q.2:=by
    change n*q.1<x∧x<n*q.2 at hx'
    exact ⟨(lt_div_iff₀ hn).mpr (by simpa [mul_comm n q.1] using hx'.1),(div_lt_iff₀ hn).mpr (by simpa [mul_comm n q.2] using hx'.2)⟩
  exact Set.disjoint_left.mp (hD hp hq hpq) hP hQ

/-- Actual integer-endpoint decomposition on [0,n], with
uniform positive relative block length and the precise normalized
measure-loss rate. This is the form used for the multiscale
Furstenberg gain in CSWZ II §3.5. -/
theorem actual_branch_decomposition_integer (D:ℝ≥0){s t e0 eps ω:ℝ}
    (hst:s < t)(he:0 < eps)(hω:0 < ω):
    ∃τ:ℝ,0 < τ∧∃J:ℕ,∀n≥J,0 < n∧
      ∀f:ℝ→ℝ,LipschitzWith D f→f 0=0→
        (∀x∈Icc (0:ℝ) (n:ℝ),t*x-e0*(n:ℝ) ≤ f x)→
        ∃L:Finset (ℝ×ℝ),
          (∀p∈L,∃a b:ℕ,a < b∧b ≤ n∧p=((a:ℝ),(b:ℝ)))∧
          (L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
          (∀p∈L,τ*(n:ℝ) ≤ p.2-p.1)∧
          (∀p∈L,branchAlmostLinear f s eps p.1 p.2∨branchAlmostSuperlinear f s eps p.1 p.2)∧
          (1-e0/(t-s)-3*ω)*(n:ℝ) ≤ (∑p∈L,(p.2-p.1)):=by
  obtain ⟨τ,hτ,J,hJ⟩:=actual_branch_decomposition_grid D hst he hω
  refine ⟨τ,hτ,J,?_⟩
  intro n hn
  obtain ⟨hn0,hGrid⟩:=hJ n hn
  have hnR:0 < (n:ℝ):=by exact_mod_cast hn0
  refine ⟨hn0,?_⟩
  intro f hf hf0 hLow
  let g:=branchNormalize (n:ℝ) f
  have hg0:g 0=0:=by simp [g,branchNormalize,hf0]
  have hGLow:∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ g x:=by
    intro x hx
    have H:=hLow ((n:ℝ)*x) ⟨mul_nonneg hnR.le hx.1,by simpa using mul_le_mul_of_nonneg_left hx.2 hnR.le⟩
    change t*x-e0 ≤ f ((n:ℝ)*x)/(n:ℝ)
    exact (le_div_iff₀ hnR).mpr (by nlinarith only [H])
  obtain ⟨L,hL,hW,hRep,hLen⟩:=hGrid g (branchNormalize_lip hnR hf) hg0 hGLow
  let Z:=L.image (branchScaleCell (n:ℝ))
  have hZD:=branchScale_pairwise hnR L hL.2.1
  refine ⟨Z,?_,hZD,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨a,b,hab,hb,hqE⟩:=hRep q hq
    refine ⟨a,b,hab,hb,?_⟩
    rw [hqE]
    unfold branchScaleCell
    congr 1 <;> field_simp [hnR.ne']
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    have H:=mul_le_mul_of_nonneg_left (hW q hq) hnR.le
    change τ*(n:ℝ) ≤ (n:ℝ)*q.2-(n:ℝ)*q.1
    nlinarith only [H]
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact (hL.2.2 q hq).imp (branchNormalize_linear hnR (hL.1 q hq).2.1) (branchNormalize_superlinear hnR (hL.1 q hq).2.1)
  · have hInj:=branchScaleCell_inj hnR.ne'
    unfold Z
    rw [Finset.sum_image hInj.injOn]
    have hE:(∑p∈L,((branchScaleCell (n:ℝ) p).2-(branchScaleCell (n:ℝ) p).1))=
        (n:ℝ)*(∑p∈L,(p.2-p.1)):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p hp=>by unfold branchScaleCell;ring)
    rw [hE]
    calc
      _≤(∑p∈L,(p.2-p.1))*(n:ℝ):=mul_le_mul_of_nonneg_right hLen hnR.le
      _=_:=by ring

end
end R339.CSWZ
