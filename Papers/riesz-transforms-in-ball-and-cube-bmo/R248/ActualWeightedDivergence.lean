import R248.ActualCubeGrowth

/-! The fixed-time true weighted Bochner identity for coordinate divergence.
All integrations by parts have verified coordinate derivatives and integrable
Gaussian envelopes. Mixed derivatives are the covariance derivatives of the
actual posterior, and the curvature tensor is diagonal for the true cube. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem weighted_adjoint {n:ℕ} {t:ℝ} (ht:0<t) (i:Fin (n+1))
    {f f1 g g1:R245.HeatSpace (n+1)→ℝ}
    (hf:CoordDeriv i f f1) (hg:CoordDeriv i g g1)
    (hF:CubeGrowth 0 f) (hF1:CubeGrowth 0 f1) (hG:CubeGrowth 1 g) (hG1:CubeGrowth 1 g1):
    ∫ x,cubeDensity t x*f x*g1 x=
      ∫ x,cubeDensity t x*(-f1 x-cubeScore t i x*f x)*g x:=by
  let w:R245.HeatSpace (n+1)→ℝ:=cubeDensity t
  let sc:=cubeScore (d:=n+1) t i
  have hsc:=cubeScore_growth (d:=n+1) ht i
  have hB:CubeGrowth 1 (fun x=>sc x*f x+f1 x):=
    (hsc.mul hF).add (hF1.mono (by decide))
  have hA:Integrable (fun x=>w x*f x*g1 x):=by
    have H:=((hF.mul hG1).integrable (by decide) ht)
    apply H.congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hC:Integrable (fun x=>w x*f x*g x):=by
    have H:=((hF.mul hG).integrable (by decide) ht)
    apply H.congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hD:Integrable (fun x=>(w x*sc x*f x+w x*f1 x)*g x):=by
    have HH:=((hB.mul hG).integrable (by decide) ht)
    apply HH.congr
    exact Eventually.of_forall fun x=>by dsimp [w];ring
  have hW:CoordDeriv i w (fun x=>w x*sc x):=cubeDensity_coord_deriv ht i
  have H:=coord_global_IBP i (coordDeriv_mul hW hf) hg hA hD hC
  rw [←integral_neg] at H
  apply H.trans
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by dsimp [w,sc];ring

def cubeAdjoint {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (i:Fin d) (x:R245.HeatSpace d):ℝ:=
    -cubePostD t q i x-cubeScore t i x*cubePosterior t q x

def cubeAdjointDerivative {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ) (j i:Fin d) (x:R245.HeatSpace d):ℝ:=
    -cubePostD2 t q j i x-cubeScore t j x*cubePostD t q i x+
      (if i=j then posteriorCurvature t (x j)*cubePosterior t q x else 0)

theorem cubeAdjoint_coord_deriv {d:ℕ} {t:ℝ} (ht:0<t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    CoordDeriv i (cubeAdjoint t q j) (cubeAdjointDerivative t q j i):=by
  intro x
  have hD:=(cubePostD_coord_deriv ht j i hq hM hb) x
  have hF:=(cubePosterior_coord_deriv ht i hq hM hb) x
  have hS:=cubeScore_coord_deriv ht x i j
  have H:=hD.neg.sub (hS.mul hF)
  simp only [R245.coordLine_zero] at H
  convert H using 1
  unfold cubeAdjointDerivative
  by_cases hij:i=j <;> simp [hij] <;> ring

theorem cubeAdjoint_growth {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    CubeGrowth 1 (cubeAdjoint t q i):=by
  have hd:=cubePostD_growth ht i hq hM hb
  exact (hd.neg.mono (by decide)).sub ((cubeScore_growth ht i).mul (cubePosterior_growth ht hq hM hb))

theorem cubeAdjointDerivative_growth {d:ℕ} {t:ℝ} (ht:0<t) (i j:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    CubeGrowth 1 (cubeAdjointDerivative t q j i):=by
  have hd:=cubePostD2_growth ht j i hq hM hb
  have hg:=cubePostD_growth ht i hq hM hb
  have hF:=cubePosterior_growth ht hq hM hb
  have hκ:CubeGrowth 0 (fun x=>if i=j then posteriorCurvature t (x j)*cubePosterior t q x else 0):=by
    by_cases hij:i=j
    · simpa only [if_pos hij] using (cubeCurvature_growth ht j).mul hF
    · simp only [if_neg hij]
      exact cubeGrowth_bounded (M:=0) measurable_const le_rfl (fun _=>by simp)
  exact ((hd.neg.mono (by decide)).sub ((cubeScore_growth ht j).mul hg)).add (hκ.mono (by decide))

theorem cubeAdjoint_pair_identity {n:ℕ} {t:ℝ} (ht:0<t) (i j:Fin (n+1))
    {f g:R245.HeatSpace (n+1)→ℝ} (hf:Measurable f) (hg:Measurable g)
    {M:ℝ} (hM:0≤M) (hfb:∀ x,|f x|≤M) (hgb:∀ x,|g x|≤M):
    ∫ x,cubeDensity t x*cubeAdjoint t f i x*cubeAdjoint t g j x=
      (∫ x,cubeDensity t x*cubePostD t f j x*cubePostD t g i x)+
      (if i=j then ∫ x,cubeDensity t x*posteriorCurvature t (x j)*cubePosterior t f x*cubePosterior t g x else 0):=by
  let w:=cubeDensity (d:=n+1) t
  let P:=cubePosterior t f
  let Q:=cubePosterior t g
  let H:=cubePostD t g i
  let HP:=cubePostD t f j
  let K:R245.HeatSpace (n+1)→ℝ:=fun x=> -cubePostD2 t g i j x-cubeScore t j x*H x
  let D:R245.HeatSpace (n+1)→ℝ:=fun x=>if i=j then posteriorCurvature t (x j)*Q x else 0
  have H1:=weighted_adjoint ht i (cubePosterior_coord_deriv ht i hf hM hfb)
    (cubeAdjoint_coord_deriv ht i j hg hM hgb)
    (cubePosterior_growth ht hf hM hfb)
    (cubePostD_growth ht i hf hM hfb)
    (cubeAdjoint_growth ht j hg hM hgb)
    (cubeAdjointDerivative_growth ht i j hg hM hgb)
  have H2:=weighted_adjoint ht j (cubePostD_coord_deriv ht i j hg hM hgb)
    (cubePosterior_coord_deriv ht j hf hM hfb)
    (cubePostD_growth ht i hg hM hgb)
    (cubePostD2_growth ht i j hg hM hgb)
    ((cubePosterior_growth ht hf hM hfb).mono (by decide))
    ((cubePostD_growth ht j hf hM hfb).mono (by decide))
  have hK:CubeGrowth 1 K:=
    ((cubePostD2_growth ht i j hg hM hgb).neg.mono (by decide)).sub
      ((cubeScore_growth ht j).mul (cubePostD_growth ht i hg hM hgb))
  have hD:CubeGrowth 0 D:=by
    by_cases hij:i=j
    · simpa only [D,if_pos hij] using (cubeCurvature_growth ht j).mul (cubePosterior_growth ht hg hM hgb)
    · simpa only [D,if_neg hij] using (cubeGrowth_bounded (d:=n+1) (f:=fun _=>0) measurable_const (M:=0) le_rfl (fun _=>by simp))
  have hI:Integrable (fun x=>w x*P x*K x):=by
    apply (((cubePosterior_growth ht hf hM hfb).mul hK).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [w,P];ring
  have hJ:Integrable (fun x=>w x*P x*D x):=by
    apply (((cubePosterior_growth ht hf hM hfb).mul hD).integrable (by decide) ht).congr
    exact Eventually.of_forall fun x=>by dsimp [w,P];ring
  have hSplit:(∫ x,w x*P x*cubeAdjointDerivative t g j i x)=
      (∫ x,w x*P x*K x)+(∫ x,w x*P x*D x):=by
    rw [←integral_add hI hJ]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      unfold K D cubeAdjointDerivative
      dsimp only
      rw [cubePostD2_symmetric t j i g x]
      ring
  calc
    _=(∫ x,w x*P x*cubeAdjointDerivative t g j i x):=H1.symm
    _=_:=hSplit
    _=_:=by
      have h2:(∫ x,w x*P x*K x)=(∫ x,w x*HP x*H x):=by
        apply Eq.trans _ (Eq.trans H2.symm _)
        · apply integral_congr_ae
          exact Eventually.of_forall fun x=>by dsimp [w,P,K,H];ring
        · apply integral_congr_ae
          exact Eventually.of_forall fun x=>by dsimp [w,HP,H];ring
      rw [h2]
      congr 1
      by_cases hij:i=j
      · simp only [D,if_pos hij]
        apply integral_congr_ae
        exact Eventually.of_forall fun x=>by dsimp [w,P,Q];ring
      · simp [D,hij]

end
end R248.Actual
