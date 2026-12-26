import R339.CSWZStickyNumericBudgets
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Exact local-smallness assertion in the same actual finite
geometry. It is discharged either by local-to-global or the
geometric endpoint theorem, not assumed in the final result. -/
def StickyLocalSmallAt (k m j:ℕ)(γ t σ η b:ℝ):Prop:=
  ∀ (P:Finset (Param (k+m))) (μ:Param (k+m) → ℝ),
  (∀p∈P,p∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)) → 
  ∀{I:Type}(center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ),
  F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → 
  (∀i∈F,∀a,|center i a| ≤ 1) → (∀i∈F,(cells i).Nonempty) → 
  (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) → 
  WeightedIndexedLiteralSpread j cells F ν γ ((dyScale j)^(-b)) → 
    (∑i∈F,ν i*finiteMass (stickyLocalBad P (center i) j σ η) μ) ≤ (dyScale j)^(3*b)/16

lemma sticky_local_endpoint_small (k m:ℕ)(hm:0 < m)(γ t η b:ℝ)(j:ℕ):
    StickyLocalSmallAt k m j γ t (m:ℝ) η b:=by
  intro P μ hP hReg I center cells F ν hF hν hM hCenter hCells hCell hSp
  simp only [sticky_local_bad_endpoint_empty hm,finiteMass,Finset.sum_empty,mul_zero,Finset.sum_const_zero]
  exact div_nonneg (Real.rpow_nonneg (dyScale_pos j).le _) (by norm_num)

theorem sticky_local_from_previous {k m:ℕ}{γ t σ η b e:ℝ}(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)
    (hη:0 < η)(hb:0 < b)(he:0 < e)(hBudget:5*b < η*e)
    (J0:ℕ)(H:∀j ≥ J0,StickyAverageAt k m j γ t σ e):
    ∃J:ℕ,∀j ≥ J,StickyLocalSmallAt k m j γ t σ η b:=by
  obtain ⟨J1,H1⟩:=sticky_local_bad_eventually ht hσ hσm he hη hb.le (show 0 < 4*b by positivity) (by linarith : 4*b < η*e-b) J0 H
  have hSmall:∀ᶠ j:ℕ in atTop,(dyScale j)^b < 1/16:=(dyScale_pos_power_zero hb).eventually (gt_mem_nhds (by norm_num:0 < (1/16:ℝ)))
  obtain ⟨J2,H2⟩:=eventually_atTop.mp hSmall
  refine ⟨max J1 J2,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hM hCenter hCells hCell hSp
  have H2':(dyScale j)^b ≤ 1/16:=(H2 j (by omega:J2 ≤ j)).le
  have hE:(dyScale j)^(4*b) ≤ (dyScale j)^(3*b)/16:=by
    rw [show 4*b=3*b+b by ring,Real.rpow_add (dyScale_pos j),div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using H2') (Real.rpow_nonneg (dyScale_pos j).le _)
  exact (H1 j (by omega:J1 ≤ j) P μ hBox hReg center cells F ν hF hν hM hCenter hCells hCell hSp).trans hE

/-- Actual sticky self-improvement (finite weighted approximate-fiber
receiver). The small-local input is supplied by the preceding
theorems. The proof constructs heavy shear rectangles, actual
projection graphs and a weighted common-reference direction;
all numerical and geometric budgets are fully discharged. -/
theorem actual_sticky_improve {k m:ℕ}{γ t σ η b ζ α χ:ℝ}(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)
    (hη:0 < η)(hη1:η < 1/2)(hb:0 < b)(hζ:0 < ζ)(hα:0 ≤ α)(hχ:0 < χ)
    (hAb:t-σ+2*ζ+2*b < α)(hYb:ζ+11*b+η*(m:ℝ) < χ/2)(hDb:ζ+20*b < χ/2)(hGb:2*ζ+13*b < χ/2)
    (J0:ℕ)(hABC:∀l ≥ J0,WeightedABCAt k m l α σ γ χ)
    (J1:ℕ)(hLocal:∀j ≥ J1,StickyLocalSmallAt k m j γ t σ η b):
    StickyAverage k m γ t (σ-ζ):=by
  let K:=stickyGeoK k m t
  have hK1:1 ≤ K:=(stickyGeoK_bounds k m t).1
  have hK:0 < K:=by linarith
  obtain ⟨J2,Hnum⟩:=sticky_numeric_eventually k m t σ ζ b η α χ K hK hα hχ.le hAb hYb hDb hGb
  let K0:=stickyWindowK m
  have hSmall:∀ᶠ j:ℕ in atTop,2*K0*(dyScale j)^(1/2-η) < 1:=
    ((dyScale_pos_power_zero (sub_pos.mpr hη1)).const_mul (2*K0)).eventually (gt_mem_nhds (by simp:2*K0*0 < 1))
  have hClusterSmall:∀ᶠ j:ℕ in atTop,8*(8:ℝ)^(k*m)*(((j:ℝ)+1)^2*(dyScale j)^(2*b)) < 1:=
    ((dyScale_quadratic_decay (show 0 < 2*b by positivity)).const_mul (8*(8:ℝ)^(k*m))).eventually (gt_mem_nhds (by simp:8*(8:ℝ)^(k*m)*0 < 1))
  obtain ⟨J3,H3⟩:=eventually_atTop.mp (hSmall.and hClusterSmall)
  let J:=max (max J1 J2) (max J3 (2*(max J0 (m+4))))
  refine ⟨b,hb,J,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  let n:=j/2
  let l:=j-n
  let Δ:=dyScale n
  let s:=dyScale l
  let a:=δ^b
  let B:=δ^(-b)
  let M:=δ^(ζ-σ)
  have hδ:=dyScale_pos j
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos l
  have ha:0 < a:=Real.rpow_pos_of_pos hδ _
  have hB:0 < B:=Real.rpow_pos_of_pos hδ _
  have hn:m+4 ≤ n:=by
    have H:2*(max J0 (m+4)) ≤ j:= (le_max_right _ _).trans ((le_max_right _ _).trans hj)
    have HH:=le_max_right J0 (m+4)
    unfold n
    omega
  have hJl:J0 ≤ l:=by
    have H:2*(max J0 (m+4)) ≤ j:= (le_max_right _ _).trans ((le_max_right _ _).trans hj)
    have HH:=le_max_left J0 (m+4)
    unfold l n
    omega
  have hj1:J1 ≤ j:=by unfold J at hj;omega
  have hj2:J2 ≤ j:=by unfold J at hj;omega
  have hj3:J3 ≤ j:=by unfold J at hj;omega
  obtain ⟨hnl,hlj,hln,hδE,hDs,hS1,hD1,hD2,hS2⟩:=sticky_half_scale j
  have hr0:dyScale (n-(m+4)) ≤ δ^η:=by
    have hrE:dyScale (n-(m+4))=K0*Δ:=by
      unfold K0
      rw [sticky_windowK_pow]
      have H:dyScale n=dyScale (m+4)*dyScale (n-(m+4)):=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
      unfold Δ
      rw [H,←mul_assoc,inv_mul_cancel₀ (dyScale_pos _).ne',one_mul]
    have hK0:0 ≤ K0:=by unfold K0 stickyWindowK stickyWindowL;positivity
    rw [hrE]
    calc
      _ ≤ K0*(2*δ^(1/2:ℝ)):=mul_le_mul_of_nonneg_left hD2 hK0
      _=(2*K0*δ^(1/2-η))*δ^η:=by rw [mul_assoc (2*K0),←Real.rpow_add hδ,sub_add_cancel];ring
      _ ≤ δ^η:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (H3 j hj3).1.le (Real.rpow_nonneg hδ.le _)
  let A:=fun i=> highFiberSet P (center i) δ 1 M
  let Bad:=fun i=> stickyLocalBad P (center i) j σ η
  let Q:=fun i=> A i\Bad i
  have hPmass:finiteMass P μ ≤ B:=by
    have H:=hReg.2.1 0 1 (dyScale_le_one j)
    rw [unit_closedPart_eq hBox,Real.one_rpow,mul_one] at H
    exact H
  by_cases hGoal:(∑i∈F,ν i*finiteMass (highFiberSet P (center i) δ 1 (δ^(-(σ-ζ)))) μ) ≤ a
  · exact hGoal
  · exfalso
    have hFail:a ≤ ∑i∈F,ν i*finiteMass (A i) μ:=by
      unfold A M
      rw [show ζ-σ= -(σ-ζ) by ring]
      exact le_of_lt (lt_of_not_ge hGoal)
    have hLo0:=hLocal j hj1 P μ hBox hReg center cells F ν hF hν hMass hCenter hCells hCell hSpread
    have hLo:(∑i∈F,ν i*finiteMass (Bad i) μ) ≤ a^2/(16*B):=by
      refine hLo0.trans_eq ?_
      change δ^(3*b)/16=(δ^b)^2/(16*δ^(-b))
      have H:(δ^b)^2=δ^(2*b):=by rw [←Real.rpow_mul_natCast hδ.le];congr 1;ring
      rw [H,Real.rpow_neg hδ.le]
      field_simp [(Real.rpow_pos_of_pos hδ b).ne']
      rw [show δ^(3*b)=δ^(2*b)*δ^b by unfold δ;rw [←Real.rpow_add hδ];congr 1;ring]
    have hA:∀i∈F,A i⊆P:=fun i hi p hp=> (highFiberSet_mem.mp hp).1
    have hBad:∀i∈F,Bad i⊆P:=by
      intro i hi p hp
      obtain ⟨pq,hpq,hp⟩:=Finset.mem_biUnion.mp hp
      exact (highFiberSet_mem.mp hp).1
    obtain ⟨T,hTF,hTm,hTQ⟩:=sticky_good_direction_family F ν hν hMass P μ hReg.1 A Bad hA hBad a B ha hB hPmass hFail hLo
    let C':=δ^(-5*b)
    have hC':0 < C':=Real.rpow_pos_of_pos hδ _
    have hSp:WeightedIndexedLiteralSpread j cells T ν γ B:=fun U hU l hL=> hSpread U (hU.trans hTF) l hL
    have hClust:(8:ℝ)^(k*m)*(j+2)*(B/C') < finiteMass T ν:=by
      have H:= (H3 j hj3).2
      have hC:B/C'=δ^(4*b):=by unfold B C' δ;rw [←Real.rpow_sub hδ,show -b-(-5*b)=4*b by ring]
      have hPoly:(j:ℝ)+2 ≤ 2*((j:ℝ)+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
      have h0:4*((8:ℝ)^(k*m)*(j+2)*δ^(2*b)) < 1:=by
        calc
          _ ≤ 8*(8:ℝ)^(k*m)*(((j:ℝ)+1)^2*δ^(2*b)):=by
            rw [show 4*((8:ℝ)^(k*m)*(j+2)*δ^(2*b))=(4*(8:ℝ)^(k*m)*δ^(2*b))*((j:ℝ)+2) by ring,
              show 8*(8:ℝ)^(k*m)*(((j:ℝ)+1)^2*δ^(2*b))=(4*(8:ℝ)^(k*m)*δ^(2*b))*(2*((j:ℝ)+1)^2) by ring]
            exact mul_le_mul_of_nonneg_left hPoly (by positivity)
          _ < _:=H
      have HH:((8:ℝ)^(k*m)*(j+2)*(B/C')) < a/(4*B):=by
        rw [hC]
        have hE:δ^(4*b)=δ^(2*b)*δ^(2*b):=by rw [←Real.rpow_add hδ];congr 1;ring
        rw [hE,←mul_assoc]
        have H1:((8:ℝ)^(k*m)*(j+2)*δ^(2*b)) < 1/4:=by linarith only [h0]
        have H2:=mul_lt_mul_of_pos_right H1 (Real.rpow_pos_of_pos hδ (2*b))
        refine H2.trans_eq ?_
        unfold a B δ
        rw [Real.rpow_neg hδ.le]
        field_simp [(Real.rpow_pos_of_pos hδ b).ne']
        rw [show (dyScale j)^(2*b)=(dyScale j)^b*(dyScale j)^b by rw [←Real.rpow_add hδ];congr 1;ring]
      exact HH.trans_le hTm
    have hGoodQ:∀i∈T,GoodStickyFamily P (Q i) (center i) j σ η ζ:=by
      intro i hi p hp
      obtain ⟨hHp,hB⟩:=Finset.mem_sdiff.mp hp
      obtain ⟨hp,hHigh⟩:=highFiberSet_mem.mp hHp
      exact ⟨hp,hHigh,hB⟩
    have hDE:(fun a b:Param (k+m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Param (k+m))):=Subsingleton.elim _ _
    rw [hDE] at hTQ
    obtain ⟨i0,hi0,S,hST,w,hSN,hw,hwM,hInter,hDist,hRel,hCells',hCell',hSpread'⟩:=
      sticky_actual_reference (hnl.trans hlj) center cells T ν (fun i hi=> hν i (hTF hi))
      (fun i hi=> hCells i (hTF hi)) (fun i hi=> hCell i (hTF hi)) γ B C' hB.le hC' hSp hClust
      P μ hReg.1 Q (fun i hi p hp=> (hGoodQ i hi p hp).1) (a/4) B (by positivity) hB hPmass (fun i hi=> by simpa only [Q] using hTQ i hi)
    let f:=affineGridMap Δ⁻¹ (-Δ⁻¹ • center i0)
    let P0:=Q i0
    let c:=δ^(3*b)/32
    let D:=32*δ^(-9*b)
    have hInt:∀i∈S,c ≤ finiteMass (P0∩Q i) μ:=by
      intro i hi
      have H:=hInter i hi
      have hE:(a/4)^2/(2*B)=c:=by
        unfold a B c δ
        rw [div_pow,←Real.rpow_mul_natCast hδ.le,Real.rpow_neg hδ.le]
        norm_num
        field_simp [(Real.rpow_pos_of_pos hδ b).ne']
        rw [show (dyScale j)^(3*b)=(dyScale j)^(b*2)*(dyScale j)^b by rw [←Real.rpow_add hδ];congr 1;ring]
        ring
      rw [hDE] at H
      exact hE ▸ H
    have hDsp:WeightedIndexedLiteralSpread l (fun i=> f '' cells i) S w γ D:=by
      change WeightedIndexedLiteralSpread l (fun i=> f '' cells i) S w γ (C'*(2*B^2/(a/4)^2)) at hSpread'
      have HE:C'*(2*B^2/(a/4)^2)=D:=by
        unfold C' B a D δ
        rw [div_pow,←Real.rpow_mul_natCast hδ.le,←Real.rpow_mul_natCast hδ.le]
        norm_num
        rw [div_div_eq_mul_div]
        rw [show (dyScale j)^(-(5*b))*(2*(dyScale j)^(-(b*2))*16/(dyScale j)^(b*2))=
          32*((dyScale j)^(-5*b)*(dyScale j)^(-b*2)/(dyScale j)^(b*2)) by ring,←Real.rpow_add hδ,←Real.rpow_sub hδ]
        congr 1
        ring
      rwa [HE] at hSpread'
    have hRel':∀i∈S,∀v,|relativeDirection Δ (center i0) (center i) v| ≤ 1:=hRel
    have hCell'':∀i∈S,∀θ∈f '' cells i,dist θ (relativeDirection Δ (center i0) (center i)) ≤ s:=hCell'
    obtain ⟨hRect,hGlob,hMicro,hCoarse,hAmax,hDirAmax,hYmax,hYnum⟩:=
      actual_sticky_geometry_budgets j b t σ η ζ ht hσ hσm hη.le hn hr0 P P0 μ hBox hReg (center i0) (hCenter i0 (hTF hi0))
      (hGoodQ i0 hi0) S Q center (fun i hi=> hCenter i (hTF (hST hi))) hRel' (fun i hi=> hGoodQ i (hST hi))
    obtain ⟨hAsize,hYfrost,hDnum,hGsize,hGproj⟩:=Hnum j hj2
    exact sticky_ABC_from_budgets (j:=j) (n:=n) (hnl.trans hlj) P0 μ
      (fun p hp=> hReg.1 p (hGoodQ i0 hi0 p hp).1) (fun p hp=> hBox p (hGoodQ i0 hi0 p hp).1)
      S w hw hwM Q (center i0) center (fun i=> f '' cells i) hRel' hCell''
      α σ γ χ D c (K*δ^(-t/2-b)) (K*δ^(σ-ζ-t-b)) (K*δ^(t-σ/2-2*b)) (K*δ^(t/2-b))
      (K*δ^((σ-t)/2-ζ-b)) (K*δ^(-σ/2)) (K*δ^(-σ/2-η*(m:ℝ)))
      (by unfold c;positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by unfold D;positivity)
      hDsp (hABC l hJl) hInt hRect hGlob hMicro hCoarse hAmax hDirAmax hYmax hYnum hAsize hYfrost hDnum hGsize hGproj

end
end R339.CSWZ
