import R324.ActualHeatPathSquareLp
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

set_option maxHeartbeats 2000000 in
theorem actual_heatReal_long_square_Lp {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {g:Plane→ℝ}(hmg:Measurable g)(hg:Integrable g){M p:ℝ}(hM:∀x,|g x|≤M)(hp:1<p):
    (∫⁻x,squareMoment (fun i:Fin (n+1)=>
      heatReal (s (i.val+1)+s (i.val+1)) g x-heatReal (s i.val+s i.val) g x) p)≤
      heatAdaptiveLpC p*(∫⁻x,ENNReal.ofReal (|g x|^p)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→ℕ→ℝ:=fun z k=>rootedHeatPath (n:=n) s g k z
  let b:((Fin (n+1)→Plane)×Plane)→Fin (n+1)→ℝ:=fun z i=>a z (i.val+1)-a z i.val
  have ha:∀k,Measurable (fun z=>a z k):=fun k=>rootedHeatPath_measurable (n:=n) s hmg k
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>(ha (i.val+1)).sub (ha i.val)
  have hi:∀x k,Integrable (fun z=>a (z,x) k) ν:=fun x k=>(integrable_const M).mono'
    ((ha k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound (n:=n) s hmg hM k (x+(∑i:Fin (n+1),z i),z))
  have hPt:∀x,squareMoment (fun i:Fin (n+1)=>
      heatReal (s (i.val+1)+s (i.val+1)) g x-heatReal (s i.val+s i.val) g x) p≤
        ∫⁻z,squareMoment (b (z,x)) p ∂ν:=by
    intro x
    have he:∀i:Fin (n+1),heatReal (s (i.val+1)+s (i.val+1)) g x-heatReal (s i.val+s i.val) g x=(∫z,b (z,x) i ∂ν):=by
      intro i
      exact congrArg₂ (·-·) ((actual_rootedHeatPath_average (n:=n) s hs hEnd hmg hM (by omega:i.val+1≤n+1) x).symm)
        ((actual_rootedHeatPath_average (n:=n) s hs hEnd hmg hM (by omega:i.val≤n+1) x).symm) |>.trans
        ((integral_sub (hi x (i.val+1)) (hi x i.val)).symm)
    simp_rw [he]
    exact actual_squareMoment_average (I:=Fin (n+1)) (E:=ℝ) (Y:=Fin (n+1)→Plane) ν (fun z=>b (z,x)) (fun i=>(hb i).comp (measurable_id.prodMk measurable_const))
      (fun i=>(hi x (i.val+1)).sub (hi x i.val)) hp.le
  refine (lintegral_mono hPt).trans ?_
  rw [←lintegral_prod_symm _ (squareMoment_measurable (I:=Fin (n+1)) (E:=ℝ) b hb p).aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun z=>squareMoment (fun i:Fin (n+1)=>heatPath (n:=n) s g (i.val+1) z-heatPath (n:=n) s g i.val z) p
  have hF:Measurable F:=squareMoment_measurable (I:=Fin (n+1)) (E:=ℝ) _ (fun i=>(heatPath_measurable (n:=n) s hmg (i.val+1)).sub (heatPath_measurable (n:=n) s hmg i.val)) _
  change (∫⁻z,F (z.2+(∑i:Fin (n+1),z.1 i),z.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral (n:=n) s F hF,←actual_terminal_path_energy_Lp (n:=n) s hEnd g hmg p]
  exact actual_heatPath_square_Lp (n:=n) s hs hmg hg hM hp
end
end R324
