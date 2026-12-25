import R407.ActualPaperImage
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 3500000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}[TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (p:ℝ)[Fact (1≤p)]

theorem actualSchurCbBudget_closed (m:Γ→ℂ):IsClosed {B:ℝ|actualSchurCbBudget p m B}:=by
  have hEq:{B:ℝ|actualSchurCbBudget p m B}={B:ℝ|0≤B ∧
    ∀(n k:ℕ)(ι:Fin n↪Γ)(A:Matrix (Fin n×Fin k) (Fin n×Fin k) ℂ),
      finiteSchatten p (schurAmplify m ι A)≤B*finiteSchatten p A}:=by
    ext B
    exact actualSchurCbBudget_iff_rectangular p m B
  rw [hEq]
  simp only [setOf_and,setOf_forall]
  refine isClosed_Ici.inter ?_
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro ι
  apply isClosed_iInter
  intro A
  exact isClosed_le continuous_const (continuous_id.mul continuous_const)

/-- For a truly completely bounded Schur symbol the infimum of
all-dimensional genuine norm caps is itself a valid cap. -/
theorem actualSchurCbNorm_attained (m:Γ→ℂ)(h:SchurCoreCbBounded p m):
    actualSchurCbBudget p m (actualSchurCbNorm p m):=by
  obtain ⟨B,hB⟩:=(actualSchurCbBounded_iff_paper p m).mpr h
  have hne:{B:ℝ|actualSchurCbBudget p m B}.Nonempty:=⟨B,hB⟩
  have hl:BddBelow {B:ℝ|actualSchurCbBudget p m B}:=⟨0,fun B hB=>hB.1⟩
  exact (actualSchurCbBudget_closed p m).csInf_mem hne hl

variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hρ:Function.Injective ρ)[DiscreteTopology (Set.range (matRep ρ))](hd:2≤d)

/-- R407 V6 Theorem 1.1, explicit attainment of the optimal completely
bounded quotient extension norm by the actual constant-in-vector
symbol. All bounds are literal uniform operator norms, at every
positive finite matrix level, and the optimal cap is valid. -/
theorem paperR407_optimal_cb_attained (m:Γ→ℂ)(h:SchurCoreCbBounded p m):
    let Q:=paperRealizationDomain ρ hρ (lt_of_lt_of_le (by norm_num:0<(2:ℕ)) hd)
    let B:=actualSchurCbNorm p m
    ∃(hm:∀g,‖m g‖≤B),
      actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
        ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) B
      ∧ sInf {t:ℝ|actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
        ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) t}=B
      ∧ sInf (actualQuotientBudgets Q.D Q.hD ρ Q.hdis Q.e Q.he p m)=B:=by
  intro Q B
  have hB:actualSchurCbBudget p m B:=actualSchurCbNorm_attained p m h
  have hm:=finiteLabelSchurBound_symbol m (zero_lt_one.trans_le (Fact.out:(1:ℝ)≤p)) hB.2.1
  refine ⟨hm,actualSchurCbBudget_ambient Q.D Q.hD ρ Q.hdis Q.e Q.he p Q.hpos m hm hB,?_,?_⟩
  · have hSet:{t:ℝ|actualFourierCbBudget Q.D Q.hD ρ Q.hdis Q.e Q.he p (fun z=>m z.2)
        ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) t}={t:ℝ|actualSchurCbBudget p m t}:=by
      ext t
      exact actual_constant_cb_budget_eq Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m hB.1 hm t
    rw [hSet]
    rfl
  · exact actual_quotient_norm_eq_all Q.D Q.hD ρ Q.hDX Q.hU Q.hdis Q.e Q.he p Q.hpos Q.hHom m

end
end R407
