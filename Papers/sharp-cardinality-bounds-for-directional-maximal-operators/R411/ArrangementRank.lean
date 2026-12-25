import R411.ArrangementFaces
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ)

def normalSpan (σ:Fin F→Option Bool):Submodule ℝ (DVec d) :=
  Submodule.span ℝ (a '' {j|σ j=none})

def normalRank (σ:Fin F→Option Bool):ℕ:=Module.finrank ℝ (normalSpan a σ)

lemma normalRank_le (σ:Fin F→Option Bool):normalRank a σ≤d:=by
  simpa [normalRank,finrank_euclideanSpace_fin] using Submodule.finrank_le (normalSpan a σ)

lemma normalSpan_mono {τ σ:Fin F→Option Bool}(h:below τ σ):normalSpan a σ≤normalSpan a τ:=by
  apply Submodule.span_mono
  rintro v ⟨j,hj,rfl⟩
  refine ⟨j,?_,rfl⟩
  rcases h j with H|H;exact H;exact H.trans hj

lemma diff_orthogonal {σ:Fin F→Option Bool}{x y:DVec d}(hx:x∈closedFace a c σ)
    (hy:y∈closedFace a c σ):y-x∈(normalSpan a σ)ᗮ:=by
  rw [Submodule.mem_orthogonal]
  intro v hv
  apply Submodule.span_induction (p:=fun w _=>inner ℝ w (y-x)=0) ?_ ?_ ?_ ?_ hv
  · rintro v ⟨j,hj,rfl⟩
    change σ j=none at hj
    have X:=hx j;have Y:=hy j
    simp [weakSign,hj] at X Y
    rw [inner_sub_right]
    unfold value at X Y
    linarith
  · simp
  · intro x y _ _ h₁ h₂
    rw [inner_add_left,h₁,h₂,add_zero]
  · intro r x _ h
    rw [real_inner_smul_left,h,mul_zero]

lemma strict_normalSpan {τ σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈exactFace a c σ)(hy:y∈exactFace a c τ)(h:strictBelow τ σ):
    normalSpan a σ<normalSpan a τ:=by
  apply lt_of_le_of_ne (normalSpan_mono a h.1)
  intro E
  obtain ⟨j,hj,hs⟩:=strictBelow_exists h
  have vmem:a j∈normalSpan a τ:=Submodule.subset_span ⟨j,hj,rfl⟩
  have vOrth: y-x∈(normalSpan a σ)ᗮ :=
    diff_orthogonal a c (exact_mem_closed a c hx) (closedFace_subset a c h.1 (exact_mem_closed a c hy))
  have inn:inner ℝ (a j) (y-x)=0:=((Submodule.mem_orthogonal _ _).mp vOrth) _ (by rwa [E])
  rw [inner_sub_right] at inn
  have Y: value a c j y=0:=(exactFace_zero a c hy j).2 hj
  have X: value a c j x≠0:=fun e=>hs ((exactFace_zero a c hx j).1 e)
  apply X;unfold value at *;linarith

lemma strict_normalRank {τ σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈exactFace a c σ)(hy:y∈exactFace a c τ)(h:strictBelow τ σ):
    normalRank a σ<normalRank a τ :=
  Submodule.finrank_lt_finrank_of_lt (strict_normalSpan a c hx hy h)

lemma face_eq_singleton_of_rank {σ:Fin F→Option Bool}(hr:normalRank a σ=d)
    {x y:DVec d}(hx:x∈closedFace a c σ)(hy:y∈closedFace a c σ):
    x=y:=by
  have top:(normalSpan a σ)=⊤:=by
    apply Submodule.eq_top_of_finrank_eq
    rwa [finrank_euclideanSpace_fin]
  have hyx:=diff_orthogonal a c hx hy
  rw [top,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at hyx
  exact (sub_eq_zero.mp hyx).symm

end
end R411.Arrangement
