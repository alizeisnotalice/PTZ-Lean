import R368.ActualOperator
namespace R368
open scoped InnerProductSpace BigOperators ENNReal
noncomputable section
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {f:ℕ→H} {A:ℝ} {η:ℕ→ℝ}

def coefficientSeq (D:WeightedReconData (𝕜:=𝕜) f A η) (x:CoeffDomain D):lp (fun _:ℕ=>𝕜) ⊤:=
  ⟨fun n=>(D.w n:𝕜)*⟪f n,x.val⟫_𝕜,memℓp_infty (by
    have hx:=x.mem
    unfold inCoeffDomain at hx
    simpa [norm_mul,RCLike.norm_ofReal,fun n=>abs_of_pos (D.w_pos n)] using hx)⟩

lemma coefficientSeq_norm (D:WeightedReconData (𝕜:=𝕜) f A η) (x:CoeffDomain D):
    ‖coefficientSeq D x‖=coeffNorm (𝕜:=𝕜) f D.w x.val:=by
  rw [lp.norm_eq_ciSup]
  unfold coeffNorm
  change (⨆ n:ℕ,‖(D.w n:𝕜)*⟪f n,x.val⟫_𝕜‖)=_
  simp_rw [norm_mul,RCLike.norm_ofReal,abs_of_pos (D.w_pos _)]

theorem coefficient_synthesis (D:WeightedReconData (𝕜:=𝕜) f A η) (x:CoeffDomain D):
    synthesisOperator (𝕜:=𝕜) D.u D.summable_norm_u (coefficientSeq D x)=x.val:=by
  change (∑' n,((D.w n:𝕜)*⟪f n,x.val⟫_𝕜) • D.u n)=x.val
  exact (D.hasSum_recon x.val x.mem).tsum_eq

/-- The physical coefficient map is an isometric linear embedding into
actual ℓ∞, with a bounded left inverse defined on every bounded sequence. -/
def coefficientIso (D:WeightedReconData (𝕜:=𝕜) f A η) (hA:0<A):
    letI:NormedAddCommGroup (CoeffDomain D):=NormedAddCommGroup.ofCore (CoeffDomain.core hA)
    letI:NormedSpace 𝕜 (CoeffDomain D):=NormedSpace.ofCore (CoeffDomain.core hA)
    CoeffDomain D→ₗᵢ[𝕜] lp (fun _:ℕ=>𝕜) ⊤:=by
  letI:NormedAddCommGroup (CoeffDomain D):=NormedAddCommGroup.ofCore (CoeffDomain.core hA)
  letI:NormedSpace 𝕜 (CoeffDomain D):=NormedSpace.ofCore (CoeffDomain.core hA)
  refine ⟨{toFun:=coefficientSeq D,map_add':=?_,map_smul':=?_},?_⟩
  · intro x y
    ext n
    change (D.w n:𝕜)*⟪f n,x.val+y.val⟫_𝕜=(D.w n:𝕜)*⟪f n,x.val⟫_𝕜+(D.w n:𝕜)*⟪f n,y.val⟫_𝕜
    rw [inner_add_right,mul_add]
  · intro c x
    ext n
    change (D.w n:𝕜)*⟪f n,c•x.val⟫_𝕜=c*((D.w n:𝕜)*⟪f n,x.val⟫_𝕜)
    rw [inner_smul_right];ring
  · intro x
    exact coefficientSeq_norm D x

end
end R368
