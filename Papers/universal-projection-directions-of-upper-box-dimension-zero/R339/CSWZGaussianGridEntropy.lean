import R339.CSWZGridPartition
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E]

lemma gaussianGrid_weight {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(a:ℝ){h:ℝ}
    (hh:0<h)(i:Fin d→Fin N):
    cellWeight (gaussianProduct b v) (rectGridPartition b a hh N) (some i)=
      ∏j,(gaussianReal 0 (v j).toNNReal (lineGridCell a h (i j))).toReal:=by
  unfold cellWeight
  change (gaussianProduct b v (rectGridCell b a h i)).toReal=_
  unfold rectGridCell
  rw [gaussianProduct_rectangle b v _ (fun j=>lineGridCell_measurable a h (i j)),ENNReal.toReal_prod]

lemma gaussianGrid_box_mass {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)(a:ℝ){h:ℝ}
    (hh:0<h)(N:ℕ):
    (∑j∈Finset.univ.image (some:(Fin d→Fin N)→Option (Fin d→Fin N)),
      cellWeight (gaussianProduct b v) (rectGridPartition b a hh N) j)=
      (gaussianProduct b v (rectGridBox b a h N)).toReal:=by
  rw [Finset.sum_image (fun i _ j _ he=>Option.some.inj he)]
  unfold cellWeight
  change (∑i:Fin d→Fin N,(gaussianProduct b v (rectGridCell b a h i)).toReal)=_
  rw [←ENNReal.toReal_sum (fun i _=>measure_ne_top _ _),←measure_biUnion_finset]
  · congr 1
    simp only [Finset.mem_univ,Set.iUnion_true,rectGridCell_cover b a hh]
  · intro i hi j hj hne
    exact (rectGridPartition b a hh N).disjoint (fun H=>hne (Option.some.inj H))
  · exact fun i hi=>rectGridCell_measurable b a h i

lemma gaussianGrid_coordinate_ratio {v:ℝ≥0}{a h T:ℝ}(hh:0<h)(hT:0≤T)
    (N M:ℕ)(hM:0<M)(ha: -T≤a)(hb:a+N*h≤T)(hBudget:T*h≤v)(hv:0<v)
    (i:Fin (N*M)):
    (gaussianReal 0 v (lineGridCell a (h/M) i)).toReal ≤
      Real.exp 1/(M:ℝ)*(gaussianReal 0 v (lineGridCell a h (lineGridParent hM i))).toReal:=by
  let j:=lineGridParent hM i
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  let c:=a+(i.val:ℝ)*(h/M)
  let e:=a+((i.val:ℝ)+1)*(h/M)
  let A:=a+(j.val:ℝ)*h
  let B:=a+((j.val:ℝ)+1)*h
  have hAB:A<B:=by dsimp [A,B];nlinarith
  have hce:c<e:=by dsimp [c,e];nlinarith [show 0<h/M by positivity]
  have hSub:Ico c e⊆Ico A B:=lineGrid_refine a hh hM i
  have hAc:A≤c:=(hSub (show c∈Ico c e from ⟨le_rfl,hce⟩)).1
  have heB:e≤B:=by
    have hcB:c<B:=(hSub (show c∈Ico c e from ⟨le_rfl,hce⟩)).2
    exact le_of_not_gt (fun h=> (lt_irrefl B) ((hSub (show B∈Ico c e from ⟨hcB.le,h⟩)).2))
  have hA: -T≤A:=by dsimp [A];linarith [show 0≤(j.val:ℝ)*h by positivity]
  have hB:B≤T:=by
    dsimp [B]
    have H:(j.val:ℝ)+1≤N:=by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [mul_le_mul_of_nonneg_right H hh.le]
  have hD:B-A=h:=by dsimp [A,B];ring
  have hec:e-c=h/M:=by dsimp [c,e];ring
  have H:=gaussian_interval_density_compare hv hAB hce.le hAc heB hT hA hB (by rwa [hD])
  rw [hD,hec] at H
  have hratio:h/(M:ℝ)/h=1/(M:ℝ):=by field_simp;ring
  rw [hratio] at H
  simpa [div_eq_mul_inv,one_mul] using H

/-- Actual Gaussian local entropy gain on nested finite grids.
Every active coordinate with sufficiently large variance supplies
log M−1 entropy; the outside cell is charged only its mass.
Inactive and zero-variance coordinates require no regularity. -/
theorem gaussianGrid_entropy_gain {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(v:Fin d→ℝ)
    (hv:∀j,0≤v j)(a:ℝ){h T:ℝ}(hh:0<h)(hT:0≤T)(N M:ℕ)(hM:0<M)(hLog:1≤Real.log M)
    (ha: -T≤a)(hb:a+N*h≤T)(A:Finset (Fin d)){p:ℝ}(hp:0<p)(hBudget:T*h≤p)
    (hActive:∀j∈A,p≤v j):
    (A.card:ℝ)*(Real.log M-1)*(gaussianProduct b v (rectGridBox b a h N)).toReal≤
      cellEntropy (gaussianProduct b v) (rectGridPartition b a (h:=h/M) (by positivity) (N*M))-
      cellEntropy (gaussianProduct b v) (rectGridPartition b a hh N):=by
  let μ:=gaussianProduct b v
  let P:=rectGridPartition b a (h:=h/M) (by positivity) (N*M)
  let Q:=rectGridPartition b a hh N
  let G:=Finset.univ.image (some:(Fin d→Fin N)→Option (Fin d→Fin N))
  let t:ℝ:=(A.card:ℝ)*(Real.log M-1)
  have ht:0≤t:=mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hLog)
  have hRef:refinesCells P Q (rectGridParent hM):=rectGridPartition_refinement b a hh N M hM
  have hSmall:∀j∈G,∀i:Option (Fin d→Fin (N*M)),rectGridParent hM i=j→
      cellWeight μ P i≤Real.exp (-t)*cellWeight μ Q j:=by
    intro j hj i he
    obtain ⟨j',_,rfl⟩:=Finset.mem_image.mp hj
    cases i with
    |none=>simp [rectGridParent] at he
    |some i=>
      have hj':j'=(fun k=>lineGridParent hM (i k)):=(Option.some.inj he).symm
      rw [hj']
      unfold μ P Q
      rw [gaussianGrid_weight,gaussianGrid_weight]
      let r:Fin d→ℝ:=fun k=>(gaussianReal 0 (v k).toNNReal (lineGridCell a (h/M) (i k))).toReal
      let s:Fin d→ℝ:=fun k=>(gaussianReal 0 (v k).toNNReal (lineGridCell a h (lineGridParent hM (i k)))).toReal
      let c:ℝ:=Real.exp 1/(M:ℝ)
      have hc:0<c:=by unfold c;positivity
      have H:∀k:Fin d,r k≤(if k∈A then c else 1)*s k:=by
        intro k
        by_cases hk:k∈A
        · rw [if_pos hk]
          have hv0:0<v k:=hp.trans_le (hActive k hk)
          have hv':0<(v k).toNNReal:=by exact_mod_cast (show 0<(v k).toNNReal.toReal by simpa [Real.coe_toNNReal _ (hv k)] using hv0)
          exact gaussianGrid_coordinate_ratio hh hT N M hM ha hb (by rw [Real.coe_toNNReal _ (hv k)];exact hBudget.trans (hActive k hk)) hv' (i k)
        · rw [if_neg hk,one_mul]
          unfold r s
          exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
            (measure_mono (lineGrid_refine a hh hM (i k)))
      change (∏k,r k)≤Real.exp (-t)*(∏k,s k)
      have hp':(∏k:Fin d,if k∈A then c else 1)=Real.exp (-t):=by
        rw [←Finset.prod_filter,show Finset.univ.filter (fun k=>k∈A)=A from by ext; simp,Finset.prod_const]
        have hec:c=Real.exp (1-Real.log M):=by unfold c;rw [Real.exp_sub,Real.exp_log (show 0<(M:ℝ) by positivity)]
        rw [hec,←Real.exp_nat_mul]
        unfold t
        congr 1
        ring
      calc
        _≤∏k,(if k∈A then c else 1)*s k:=Finset.prod_le_prod (fun k _=>ENNReal.toReal_nonneg) (fun k _=>H k)
        _=_:=by rw [Finset.prod_mul_distrib,hp']
  have H:=cell_entropy_good_increment μ P Q (rectGridParent hM) hRef G ht hSmall
  change t*(∑j∈G,cellWeight μ Q j)≤_ at H
  rw [show (∑j∈G,cellWeight μ Q j)=(μ (rectGridBox b a h N)).toReal from gaussianGrid_box_mass b v a hh N] at H
  exact H

end
end R339.CSWZ
