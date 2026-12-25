import R248.ActualCubeLaw

/-! Genuine complete-coordinate integration by parts in finite product
Lebesgue space. The bridge works with actual line derivatives and
integrability; the weighted applications instantiate all hypotheses. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def CoordDeriv {d:ℕ} (i:Fin d) (f f1:R245.HeatSpace d→ℝ):Prop:=
  ∀ x,HasDerivAt (fun h=>f (R245.coordLine x i h)) (f1 x) 0

theorem coordDeriv_const {d:ℕ} (i:Fin d) (c:ℝ):CoordDeriv i (fun _=>c) (fun _=>0):=fun _=>hasDerivAt_const _ _

theorem coordDeriv_add {d:ℕ} {i:Fin d} {f f1 g g1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1):CoordDeriv i (fun y=>f y+g y) (fun y=>f1 y+g1 y):=fun x=>(hf x).add (hg x)

theorem coordDeriv_sub {d:ℕ} {i:Fin d} {f f1 g g1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1):CoordDeriv i (fun y=>f y-g y) (fun y=>f1 y-g1 y):=fun x=>(hf x).sub (hg x)

theorem coordDeriv_mul {d:ℕ} {i:Fin d} {f f1 g g1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1):
    CoordDeriv i (fun y=>f y*g y) (fun y=>f1 y*g y+f y*g1 y):=by
  intro x
  simpa only [R245.coordLine_zero] using (hf x).mul (hg x)

theorem coordDeriv_div {d:ℕ} {i:Fin d} {f f1 g g1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1) (hg0:∀ x,g x≠0):
    CoordDeriv i (fun y=>f y/g y) (fun y=>(f1 y*g y-f y*g1 y)/(g y)^2):=by
  intro x
  have H:=(hf x).div (hg x) (by simpa using hg0 x)
  simpa only [R245.coordLine_zero] using H

theorem coordDeriv_sq {d:ℕ} {i:Fin d} {f f1:R245.HeatSpace d→ℝ}
    (hf:CoordDeriv i f f1):CoordDeriv i (fun y=>f y^2) (fun y=>2*f y*f1 y):=by
  intro x
  have H:=(hf x).pow 2
  simpa only [R245.coordLine_zero,show (2:ℕ)-1=1 by norm_num,pow_one,Nat.cast_ofNat] using H

theorem coordDeriv_unique {d:ℕ} {i:Fin d} {f g h:R245.HeatSpace d→ℝ}
    (hg:CoordDeriv i f g) (hh:CoordDeriv i f h):g=h:=funext fun x=>(hg x).unique (hh x)

theorem splitCoord_shift {n:ℕ} (i:Fin (n+1)) (s h:ℝ) (v:R245.HeatSpace n):
    R245.coordLine ((splitCoord i).symm (s,v)) i h=(splitCoord i).symm (s+h,v):=by
  apply funext
  rw [i.forall_iff_succAbove]
  constructor
  · simp only [R245.coordLine_same,splitCoord_symm_same]
  · intro j
    have hn:i.succAbove j≠i:=Fin.succAbove_ne _ _
    simp [R245.coordLine,hn,splitCoord_symm_other]

theorem coordDeriv_section {n:ℕ} {i:Fin (n+1)} {f f1:R245.HeatSpace (n+1)→ℝ}
    (hf:CoordDeriv i f f1) (v:R245.HeatSpace n) (s:ℝ):
    HasDerivAt (fun a=>f ((splitCoord i).symm (a,v))) (f1 ((splitCoord i).symm (s,v))) s:=by
  have H:=hf ((splitCoord i).symm (s,v))
  simp_rw [splitCoord_shift] at H
  have HH:=H.comp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
  simpa [Function.comp_def] using HH

theorem coord_global_IBP {n:ℕ} (i:Fin (n+1))
    {u u1 v v1:R245.HeatSpace (n+1)→ℝ}
    (hu:CoordDeriv i u u1) (hv:CoordDeriv i v v1)
    (hA:Integrable (fun x=>u x*v1 x))
    (hB:Integrable (fun x=>u1 x*v x))
    (hC:Integrable (fun x=>u x*v x)):
    ∫ x,u x*v1 x= -∫ x,u1 x*v x:=by
  let E:=splitCoord i
  let μ:Measure (ℝ×R245.HeatSpace n):=volume.prod volume
  have hE:MeasurePreserving E.symm μ volume:=(splitCoord_preserving i).symm
  have hA':Integrable (fun z:ℝ×R245.HeatSpace n=>u (E.symm z)*v1 (E.symm z)) μ:=
    (hE.integrable_comp_emb E.symm.measurableEmbedding).mpr hA
  have hB':Integrable (fun z:ℝ×R245.HeatSpace n=>u1 (E.symm z)*v (E.symm z)) μ:=
    (hE.integrable_comp_emb E.symm.measurableEmbedding).mpr hB
  have hC':Integrable (fun z:ℝ×R245.HeatSpace n=>u (E.symm z)*v (E.symm z)) μ:=
    (hE.integrable_comp_emb E.symm.measurableEmbedding).mpr hC
  rw [←hE.integral_comp E.symm.measurableEmbedding (fun x=>u x*v1 x),
    ←hE.integral_comp E.symm.measurableEmbedding (fun x=>u1 x*v x),
    integral_prod_symm _ hA',integral_prod_symm _ hB',←integral_neg]
  apply integral_congr_ae
  filter_upwards [hA'.prod_left_ae,hB'.prod_left_ae,hC'.prod_left_ae] with y ha hb hc
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun s=>coordDeriv_section hu y s) (fun s=>coordDeriv_section hv y s) ha hb hc

end
end R248.Actual
