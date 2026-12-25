import R407.ActualTraceSimpleSupport
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma actualTraceMoment_sub_finite (T U:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)(hU:U∈TrueOrbitVNSet D hD)
    {p:ℝ}(hp:1≤p)(hTf:actualTraceMoment D hD p T≠∞)(hUf:actualTraceMoment D hD p U≠∞):
    actualTraceMoment D hD p (T-U)≠∞:=by
  rw [show T-U=T+(-1:ℂ)•U by simp [sub_eq_add_neg]]
  apply actualTraceMoment_add_finite D hD _ _ hT (trueOrbitVN_smul D hD U hU _) hp hTf
  rw [actualTraceMoment_smul D hD U _ (zero_lt_one.trans_le hp)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUf

/-- Canonical actual finite simple block, with a finite measurable
partition of the exhausting spatial set and an exhausting finite set
of genuine orbit matrix rows and columns. -/
def exhaustionSimpleOp (n:ℕ)(q:SimpleFunc D ((orbitExhaustionLabels (Γ:=Γ) n)×(orbitExhaustionLabels (Γ:=Γ) n)→ℂ)) : OrbitOp (Γ:=Γ) D :=
  simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈orbitExhaustionLabels (Γ:=Γ) n))
    (simpleCornerCell D (orbitExhaustionSet D n) q)
    (simpleCornerCell_measurable D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) q)
    (fun k=>fun i j=>k.val (i,j))

lemma exhaustionSimpleOp_mem (n:ℕ)(q:SimpleFunc D ((orbitExhaustionLabels (Γ:=Γ) n)×(orbitExhaustionLabels (Γ:=Γ) n)→ℂ)):
    exhaustionSimpleOp D hD n q∈TrueOrbitVNSet D hD :=by
  unfold exhaustionSimpleOp
  exact simpleBlock_mem_actual D hD _ _ _ _

lemma exhaustionSimpleOp_supported (n:ℕ)(q:SimpleFunc D ((orbitExhaustionLabels (Γ:=Γ) n)×(orbitExhaustionLabels (Γ:=Γ) n)→ℂ)):
    exhaustionSimpleOp D hD n q*orbitFiniteP D hD n=exhaustionSimpleOp D hD n q :=by
  unfold exhaustionSimpleOp orbitFiniteP
  apply simpleBlock_mul_finiteProjection D hD _ _ _ _ (fun i=>i.property)
  intro k x hx
  exact (simpleCornerCell_sub D _ q k hx).2

/-- Every bounded finite trace-p element of the true group von Neumann
algebra is approximated in its actual trace norm by finite Haar/Schur
matrix fields, not just in the strong operator topology. -/
theorem actual_simple_trace_dense (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)
    {p:ℝ}(hp:1≤p)(hTf:actualTraceMoment D hD p T≠∞){ε:ℝ}(hε:0<ε):
    ∃ (n:ℕ)(q:SimpleFunc D ((orbitExhaustionLabels (Γ:=Γ) n)×(orbitExhaustionLabels (Γ:=Γ) n)→ℂ)),
      actualTraceMoment D hD p (exhaustionSimpleOp D hD n q)≠∞ ∧
      actualTracePNorm D hD p (T-exhaustionSimpleOp D hD n q)<ε:=by
  have hp0:0<p:=zero_lt_one.trans_le hp
  let X (m:ℕ):=T*cfc (traceHighPass m) (star T*T)
  have hcut:=tracePNorm_tendsto_zero D hD (fun m=>T-X m) hp0 (cutoffTraceMoment_error_tendsto D hD T hT hp0 hTf)
  obtain ⟨m,hm⟩:=((tendsto_order.mp hcut).2 (ε/3) (by positivity)).exists
  let Q:=cfc (traceHighCarrier m) (star T*T)
  let Q':=cfc (traceHighCarrier m) (T*star T)
  obtain ⟨hXm,hQ,hQ',hXQ,hQX,hQf,hQ'f⟩:=actual_cutoff_finite_carriers D hD T hT hp0 hTf m
  have hXf:actualTraceMoment D hD p (X m)≠∞:=cutoffTraceMoment_finite D hD T hp0 hTf m
  have hcorner:=twoCarrier_finite_corner_dense D hD (X m) Q Q' hXm hQ hQ' hQf hQ'f hXQ hQX hp
  obtain ⟨n,hn⟩:=((tendsto_order.mp hcorner).2 (ε/3) (by positivity)).exists
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  let U:=P*X m*P
  have hP:0≤P:=orbitFiniteP_nonneg D hD n
  have hPf:localizedTraceWeight D hD P≠∞:=(orbitFiniteP_trace_finite D hD n).ne
  have hPm:P∈TrueOrbitVNSet D hD:=orbitFiniteP_mem D hD n
  have hP2:P*P=P:=by rw [←pow_two];exact (orbitFiniteP_proj D hD n).1
  have hUm:U∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (actual_bicomm_mul _ hPm hXm) hPm
  have hUP:U*P=U:=by unfold U;rw [mul_assoc (_*_) P P,hP2]
  have hUf:actualTraceMoment D hD p U≠∞:=finiteMoment_of_carrier D hD U P hP hPf hUP hp0
  let C:ℝ:=(localizedTraceWeight D hD P).toReal^(1/p)
  have hC:0≤C:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  let δ:ℝ:=(ε/3)/(C+1)
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨q,hq⟩:=actual_finiteCorner_uniform_simple D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
    (orbitExhaustionSet_finite D n) (X m) hXm (orbitExhaustionLabels (Γ:=Γ) n) hδ
  let S:=exhaustionSimpleOp D hD n q
  have hSP:S*P=S:=exhaustionSimpleOp_supported D hD n q
  have hSm:S∈TrueOrbitVNSet D hD:=exhaustionSimpleOp_mem D hD n q
  have hSf:actualTraceMoment D hD p S≠∞:=finiteMoment_of_carrier D hD S P hP hPf hSP hp0
  have hUS:(U-S)*P=U-S:=by rw [sub_mul,hUP,hSP]
  have hUSf:actualTraceMoment D hD p (U-S)≠∞:=finiteMoment_of_carrier D hD (U-S) P hP hPf hUS hp0
  have hUSn:actualTracePNorm D hD p (U-S)<ε/3:=by
    have hh:=actualTracePNorm_le_opnorm_carrier D hD (U-S) P hP hPf hUS hp0
    change ‖U-S‖≤δ at hq
    have hbound:actualTracePNorm D hD p (U-S)≤δ*C:=hh.trans (mul_le_mul_of_nonneg_right hq hC)
    apply hbound.trans_lt
    have he:δ*(C+1)=ε/3:=div_mul_cancel₀ _ (by positivity)
    nlinarith
  have hTXf:=actualTraceMoment_sub_finite D hD T (X m) hT hXm hp hTf hXf
  have hXUf:=actualTraceMoment_sub_finite D hD (X m) U hXm hUm hp hXf hUf
  have hTXm:=trueOrbitVN_sub D hD T (X m) hT hXm
  have hXUm:=trueOrbitVN_sub D hD (X m) U hXm hUm
  have hUSm:=trueOrbitVN_sub D hD U S hUm hSm
  have hsum:=actualTraceMoment_add_finite D hD _ _ hTXm hXUm hp hTXf hXUf
  have hTri1:=actualTracePNorm_triangle D hD _ _ hTXm hXUm hp hTXf hXUf
  have hTri2:=actualTracePNorm_triangle D hD ((T-X m)+(X m-U)) (U-S)
    (trueOrbitVN_add D hD _ _ hTXm hXUm) hUSm hp hsum hUSf
  have he:(T-X m)+(X m-U)+(U-S)=T-S:=by abel
  rw [he] at hTri2
  change actualTracePNorm D hD p (T-X m)<ε/3 at hm
  change actualTracePNorm D hD p (X m-U)<ε/3 at hn
  exact ⟨n,q,hSf,by change actualTracePNorm D hD p (T-S)<ε;linarith⟩
end
end R407
