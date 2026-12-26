import R339.CSWZRectProbability
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma grid_rect_eq {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a h:ℝ)(i:Fin d→Fin N):
    rectGridCell b a h i=coordRectangle b (fun j=>a+(i j).val*h) h:=by
  ext x
  unfold rectGridCell coordRectangle lineGridCell
  simp only [Set.mem_setOf_eq]
  constructor <;> intro hx j <;> have H:=hx j <;> exact ⟨H.1,by linarith [H.2]⟩

lemma option_partition_outside_diff {J:Type*}[Fintype J](P:FiniteCells (Option J) E)(μ ν:Measure E)
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν]{e:ℝ}
    (h:∀i:J,|cellWeight μ P (some i)-cellWeight ν P (some i)| ≤ e):
    |cellWeight μ P none-cellWeight ν P none| ≤ (Fintype.card J:ℝ)*e:=by
  have hμ:=cellWeight_sum μ P
  have hν:=cellWeight_sum ν P
  rw [Fintype.sum_option] at hμ hν
  have H:cellWeight μ P none-cellWeight ν P none=∑i:J,(cellWeight ν P (some i)-cellWeight μ P (some i)):=by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [H]
  calc
    _ ≤ ∑i:J,|cellWeight ν P (some i)-cellWeight μ P (some i)|:=Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑_i:J,e:=Finset.sum_le_sum fun i _=>by rw [abs_sub_comm];exact h i
    _=_:=by simp

/-- For each fixed finite grid whose boundaries avoid zero, the
entropy of a genuine centered finite-array sum is uniformly
close to that of its own covariance Gaussian once the cubic
array budget is small enough. This is an actual quantitative
CLT-to-discrete-entropy bridge, uniform over all finite atom laws,
including singular covariances and varying orthonormal frames. -/
theorem array_grid_entropy_close {d:ℕ}(hd:Module.finrank ℝ E=d)(a h η:ℝ)(hh:0<h)(hη:0<η)(N:ℕ)
    (hAway:∀i:ℕ,i ≤ N→η ≤ |a+i*h|){ε:ℝ}(hε:0<ε):
    ∃ρ:ℝ,0<ρ∧∀l:List (FiniteArrayItem I E),
      (l.map fun A=>A.radius^3).sum ≤ ρ→
      |cellEntropy (arrayLaw l) (rectGridPartition (covBasis hd l) a hh N)-
        cellEntropy (arrayGaussian l) (rectGridPartition (covBasis hd l) a hh N)|<ε:=by
  let K:=Fintype.card (Option (Fin d→Fin N))
  obtain ⟨ζ,hζ,Hζ⟩:=shannon_uniform_closeness K hε
  let e:=ζ/(4*((K:ℝ)+1))
  have he:0<e:=by unfold e;positivity
  let δ:=min (h/4) (min (η/4) (e*η/(16*((d:ℝ)+1))))
  have hδ:0<δ:=by unfold δ;apply lt_min (by positivity);apply lt_min <;> positivity
  have hδ1:δ<h/2:=(min_le_left _ _ : δ ≤ h/4).trans_lt (by linarith)
  have hδ2:δ ≤ η/2:=(min_le_right _ _ : δ ≤ min (η/4) _).trans ((min_le_left _ _).trans (by linarith))
  have hδ3:δ ≤ e*η/(16*((d:ℝ)+1)):=(min_le_right _ _ : δ ≤ min (η/4) _).trans (min_le_right _ _)
  have hBoundary:8*(d:ℝ)*δ/η ≤ e:=by
    have H:δ* (16*((d:ℝ)+1)) ≤ e*η:=(le_div_iff₀ (by positivity)).mp hδ3
    apply (div_le_iff₀ hη).mpr
    nlinarith [mul_nonneg hδ.le (show 0 ≤ (d:ℝ) by positivity)]
  have hTests:∀i:Fin d→Fin N,∃M:ℝ,0 ≤ M∧∀b:OrthonormalBasis (Fin d) ℝ E,∀x:E,
      ‖iteratedFDeriv ℝ 3 (rectLower b (fun j=>a+(i j).val*h) h δ hδ hδ1) x‖ ≤ M ∧
      ‖iteratedFDeriv ℝ 3 (rectUpper b (fun j=>a+(i j).val*h) h δ hh hδ) x‖ ≤ M:=
    fun i=>rectTests_uniform_third _ h δ hh hδ hδ1
  choose M hM H using hTests
  let B:ℝ:=1+∑i,M i
  have hB:0<B:=by unfold B;linarith [Finset.sum_nonneg (fun i (_:i∈Finset.univ)=>hM i)]
  have hBi:∀i,M i ≤ B:=by
    intro i
    unfold B
    linarith [Finset.single_le_sum (f:=M) (fun j _=>hM j) (Finset.mem_univ i)]
  let C:ℝ:=B/2*(1+(d:ℝ)^4*gaussianCubeConstant)
  have hC:0<C:=by unfold C;exact mul_pos (by positivity) (by nlinarith [gaussianCubeConstant_nonneg,mul_nonneg (show 0≤(d:ℝ)^4 by positivity) gaussianCubeConstant_nonneg])
  let ρ:=e/C
  refine ⟨ρ,by unfold ρ;positivity,?_⟩
  intro l hl
  let b:=covBasis hd l
  let v:=covEigen hd l
  have hv:∀i,0 ≤ v i:=covEigen_nonneg hd l
  have hGaussian:arrayGaussian l=gaussianProduct b v:=(arrayGaussian_spectral hd l).trans (gaussianFinite_product b v hv)
  rw [hGaussian]
  let P:=rectGridPartition b a hh N
  have hSmall:∀i:Fin d→Fin N,|cellWeight (arrayLaw l) P (some i)-cellWeight (arrayGaussian l) P (some i)| ≤ 2*e:=by
    intro i
    let q:Fin d→ℝ:=fun j=>a+(i j).val*h
    have hL:|(∫x,rectLower b q h δ hδ hδ1 x ∂arrayLaw l)-(∫x,rectLower b q h δ hδ hδ1 x ∂arrayGaussian l)| ≤ e:=by
      have hA:=finite_array_gaussian_approx b l (rectLower b q h δ hδ hδ1) (rectLower_smooth b q h δ hδ hδ1)
        (M:=B) (B:=1) (fun x=>((H i b x).1).trans (hBi i))
        (fun x=>by rw [abs_of_nonneg (rectLower_bounds b q h δ hδ hδ1 x).1];exact (rectLower_bounds b q h δ hδ hδ1 x).2) 0
      have hR:C*(l.map fun A=>A.radius^3).sum ≤ e:=by
        refine (mul_le_mul_of_nonneg_left hl hC.le).trans_eq ?_
        unfold ρ;field_simp
      exact (by simpa [zero_add,C] using hA : _ ≤ C*(l.map fun A=>A.radius^3).sum).trans hR
    have hU:|(∫x,rectUpper b q h δ hh hδ x ∂arrayLaw l)-(∫x,rectUpper b q h δ hh hδ x ∂arrayGaussian l)| ≤ e:=by
      have hA:=finite_array_gaussian_approx b l (rectUpper b q h δ hh hδ) (rectUpper_smooth b q h δ hh hδ)
        (M:=B) (B:=1) (fun x=>((H i b x).2).trans (hBi i))
        (fun x=>by rw [abs_of_nonneg (rectUpper_bounds b q h δ hh hδ x).1];exact (rectUpper_bounds b q h δ hh hδ x).2) 0
      have hR:C*(l.map fun A=>A.radius^3).sum ≤ e:=by
        refine (mul_le_mul_of_nonneg_left hl hC.le).trans_eq ?_
        unfold ρ;field_simp
      exact (by simpa [zero_add,C] using hA : _ ≤ C*(l.map fun A=>A.radius^3).sum).trans hR
    rw [hGaussian] at hL hU ⊢
    have ha:∀j,η ≤ |q j|:=fun j=>hAway (i j).val (i j).isLt.le
    have hb:∀j,η ≤ |q j+h|:=by intro j;have H:=hAway ((i j).val+1) (i j).isLt;simpa [q,Nat.cast_add,add_mul,add_assoc] using H
    have Hc:=rectProbability_compare b v q h δ η hh hδ hδ1 hη hδ2 ha hb (arrayLaw l) hL hU
    unfold cellWeight P
    change |(arrayLaw l).real (rectGridCell b a h i)-(gaussianProduct b v).real (rectGridCell b a h i)| ≤ _
    rw [grid_rect_eq b a h i]
    exact Hc.trans (by linarith [hBoundary])
  have hAll:∀i:Option (Fin d→Fin N),|cellWeight (arrayLaw l) P i-cellWeight (arrayGaussian l) P i|<ζ:=by
    intro i
    cases i with
    |some i=>exact (hSmall i).trans_lt (by unfold e;rw [←mul_div_assoc];apply (div_lt_iff₀ (by positivity)).mpr;nlinarith [mul_nonneg (Nat.cast_nonneg K) hζ.le])
    |none=>
      have H:=option_partition_outside_diff P (arrayLaw l) (arrayGaussian l) hSmall
      have hK:Fintype.card (Fin d→Fin N) ≤ K:=by simp [K]
      calc
        _ ≤ _:=H
        _ ≤ (K:ℝ)*(2*e):=mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (by positivity)
        _<ζ:=by unfold e;rw [←mul_div_assoc,←mul_div_assoc];apply (div_lt_iff₀ (by positivity)).mpr;nlinarith [mul_nonneg (Nat.cast_nonneg K) hζ.le]
  change |cellEntropy (arrayLaw l) P-cellEntropy (gaussianProduct b v) P|<ε
  rw [←hGaussian]
  exact Hζ Finset.univ (by simp [K]) (cellWeight (arrayLaw l) P) (cellWeight (arrayGaussian l) P)
    (fun i _=>⟨cellWeight_nonneg _ _ _,cellWeight_le_one _ _ _⟩)
    (fun i _=>⟨cellWeight_nonneg _ _ _,cellWeight_le_one _ _ _⟩) (fun i _=>hAll i)

end
end R339.CSWZ
