import R324.ActualRadialContinuum
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3200000
variable {n N:ℕ}
attribute [local irreducible] radialGridN radialGrid

lemma finiteJumpCount_congr_differences {E:Type*}[NormedAddCommGroup E](a b:Time N→E)(lam:ℝ)
    (h:∀i j,i<j→‖a j-a i‖=‖b j-b i‖):
    finiteJumpCount a lam=finiteJumpCount b lam:=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro S hS
  constructor
  · intro hJ
    exact ⟨hJ.1,fun p hp=>by rw [←h _ _ (hJ.1.1 p hp)];exact hJ.2 p hp⟩
  · intro hJ
    exact ⟨hJ.1,fun p hp=>by rw [h _ _ (hJ.1.1 p hp)];exact hJ.2 p hp⟩

lemma actual_signedTail_truncation_diff_norm {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    (r:Time N→ℝ)(hr:Monotone r)(R:ℝ)(hR:∀i,0<r i∧r i<R):
    ∀i j:Time N,i<j→‖angularSignedTail Ω f (r j) x-angularSignedTail Ω f (r i) x‖=
      ‖angularTruncation Ω f (r j) R x-angularTruncation Ω f (r i) R x‖:=by
  intro i j hij
  rw [←angularSignedTail_sub_good h (hR i).1 (hR i).2.le,←angularSignedTail_sub_good h (hR j).1 (hR j).2.le]
  congr 1
  ring

def actualFullAngularMaxSq (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2)):ℝ≥0∞:=
  ⨆u:{u:ℝ // 0<u},⨆v:{v:ℝ // 0<v},ENNReal.ofReal (‖angularTruncation Ω f u v x‖^2)
def actualFullAngularVariationSq (Ω f:Vec (n+2)→ℂ)(q:ℝ)(x:Vec (n+2)):ℝ≥0∞:=
  allPositiveVariationSq (fun r=>angularSignedTail Ω f r x) q
def actualFullAngularJumpCount (Ω f:Vec (n+2)→ℂ)(lam:ℝ)(x:Vec (n+2)):ℝ≥0∞:=
  allPositiveJumpCount (fun r=>angularSignedTail Ω f r x) lam

lemma actualFullAngularMaxSq_eq_path {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x):
    actualFullAngularMaxSq Ω f x=allPositiveMaxSq (fun r=>angularSignedTail Ω f r x):=by
  unfold actualFullAngularMaxSq allPositiveMaxSq
  apply le_antisymm
  · apply iSup_le
    intro u
    apply iSup_le
    intro v
    by_cases huv:u.val≤v.val
    · rw [←angularSignedTail_sub_good h u.prop huv]
      exact le_iSup_of_le u (le_iSup (fun v:{v:ℝ // 0<v}=>ENNReal.ofReal (‖angularSignedTail Ω f u x-angularSignedTail Ω f v x‖^2)) v)
    · have he:Set.Ioc u.val v.val=∅:=Set.Ioc_eq_empty (not_lt_of_ge (le_of_not_ge huv))
      simp [angularTruncation,radialResponse,he]
  · apply iSup_le
    intro u
    apply iSup_le
    intro v
    rcases le_total u.val v.val with huv|hvu
    · rw [angularSignedTail_sub_good h u.prop huv]
      exact le_iSup_of_le u (le_iSup (fun v:{v:ℝ // 0<v}=>ENNReal.ofReal (‖angularTruncation Ω f u v x‖^2)) v)
    · rw [norm_sub_rev,angularSignedTail_sub_good h v.prop hvu]
      exact le_iSup_of_le v (le_iSup (fun u:{u:ℝ // 0<u}=>ENNReal.ofReal (‖angularTruncation Ω f v u x‖^2)) u)

lemma gridMaxSq_le_angular {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)(m:ℕ):
    gridMaxSq (fun r=>angularSignedTail Ω f r x) m≤finiteAngularMaxSq Ω f (radialGrid m) x:=by
  unfold gridMaxSq pathDiameterSq
  apply Finset.sup_le
  intro p hp
  rcases le_total p.1 p.2 with h1|h2
  · change ENNReal.ofReal (‖angularSignedTail Ω f (radialGrid m p.1) x-angularSignedTail Ω f (radialGrid m p.2) x‖^2)≤_
    rw [angularSignedTail_sub_good h (radialGrid_pos m _) ((radialGrid_strictMono m).monotone h1)]
    exact familyMaxSq_ge (I:=Interval (radialGridN m)) (fun p=>angularTruncation Ω f (radialGrid m p.1) (radialGrid m p.2) x) p
  · change ENNReal.ofReal (‖angularSignedTail Ω f (radialGrid m p.1) x-angularSignedTail Ω f (radialGrid m p.2) x‖^2)≤_
    rw [norm_sub_rev,angularSignedTail_sub_good h (radialGrid_pos m _) ((radialGrid_strictMono m).monotone h2)]
    exact familyMaxSq_ge (I:=Interval (radialGridN m)) (fun p=>angularTruncation Ω f (radialGrid m p.1) (radialGrid m p.2) x) (p.2,p.1)

/-- Full maximal truncation over all real positive inner/outer radii,
arbitrary measurable L² input and mean-zero LlogL angular kernel. -/
theorem actual_L2_full_max {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A:ℝ}(hA:0<A)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    (∫⁻x,actualFullAngularMaxSq Ω f x)≤ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridMaxSq (a x) m
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf hF
  have he:∀ᵐx:Vec (n+2)∂volume,actualFullAngularMaxSq Ω f x=⨆m,F m x:=by
    filter_upwards [hg] with x hx
    rw [actualFullAngularMaxSq_eq_path hx,allPositiveMaxSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx)]
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>familyMaxSq_measurable _ (fun p:Interval (radialGridN m)=>
    (angularSignedTail_measurable hmΩ hmf (radialGrid m p.1)).sub (angularSignedTail_measurable hmΩ hmf (radialGrid m p.2)))
  rw [lintegral_iSup hM (fun m k hmk x=>gridMaxSq_mono (a x) hmk)]
  apply iSup_le
  intro m
  exact (lintegral_mono_ae (hg.mono fun x hx=>gridMaxSq_le_angular hx m)).trans
    (actual_L2_finite_max (radialGrid m) (radialGrid_strictMono m).monotone (radialGrid_pos m) hmΩ hmf hZero hA hMod hF)

theorem actual_L2_full_variation {q:ℝ}(hq:2<q){Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,actualFullAngularVariationSq Ω f q x)≤ENNReal.ofReal ((4*planarVariationC2 q*A*L)^2):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridVariationSq (a x) q m
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf (hInput.trans_lt ENNReal.ofReal_lt_top)
  have he:∀ᵐx:Vec (n+2)∂volume,actualFullAngularVariationSq Ω f q x=⨆m,F m x:=by
    filter_upwards [hg] with x hx
    exact allPositiveVariationSq_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by linarith:0<q)
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>(finiteVariationPower_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _).pow_const _
  rw [lintegral_iSup hM (fun m k hmk x=>gridVariationSq_mono (a x) (by linarith:0<q) hmk)]
  apply iSup_le
  intro m
  let R:=radialGrid m (Fin.last (radialGridN m))+1
  have hR:∀i:Time (radialGridN m),0<radialGrid m i∧radialGrid m i<R:=fun i=>⟨radialGrid_pos m i,
    lt_of_le_of_lt ((radialGrid_strictMono m).monotone (Fin.le_last i)) (lt_add_one _)⟩
  have hEq:∀ᵐx:Vec (n+2)∂volume,F m x=(finiteVariationPower (fun i=>angularTruncation Ω f (radialGrid m i) R x) q)^(2/q):=by
    filter_upwards [hg] with x hx
    unfold F gridVariationSq a
    rw [finiteVariationPower_congr_differences _ _ q (actual_signedTail_truncation_diff_norm hx (radialGrid m) (radialGrid_strictMono m).monotone R hR)]
  rw [lintegral_congr_ae hEq]
  exact actual_L2_finite_variation hq (radialGrid m) R (radialGrid_strictMono m).monotone hR hmΩ hmf hZero hA hL hMod hInput

theorem actual_L2_full_jump {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,actualFullAngularJumpCount Ω f (4*lam) x)≤
      ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1:=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:=fun (x:Vec (n+2)) r=>angularSignedTail Ω f r x
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m x=>gridJumpCount (a x) (4*lam) m
  have hg:=actual_angularLocalGood_ae hmΩ hΩ hmf (hInput.trans_lt ENNReal.ofReal_lt_top)
  have he:∀ᵐx:Vec (n+2)∂volume,actualFullAngularJumpCount Ω f (4*lam) x=⨆m,F m x:=by
    filter_upwards [hg] with x hx
    exact allPositiveJumpCount_eq_grid _ (actual_angularSignedTail_good_continuousOn hx) (by positivity:0<4*lam)
  rw [lintegral_congr_ae he]
  have hM:∀m,Measurable (F m):=fun m=>jumpCount_ennreal_measurable _
    (fun i=>angularSignedTail_measurable hmΩ hmf (radialGrid m i)) _
  rw [lintegral_iSup hM (fun m k hmk x=>gridJumpCount_mono (a x) (4*lam) hmk)]
  apply iSup_le
  intro m
  let R:=radialGrid m (Fin.last (radialGridN m))+1
  have hR:∀i:Time (radialGridN m),0<radialGrid m i∧radialGrid m i<R:=fun i=>⟨radialGrid_pos m i,
    lt_of_le_of_lt ((radialGrid_strictMono m).monotone (Fin.le_last i)) (lt_add_one _)⟩
  have hEq:∀ᵐx:Vec (n+2)∂volume,F m x=(finiteJumpCount (fun i=>angularTruncation Ω f (radialGrid m i) R x) (4*lam):ℝ≥0∞):=by
    filter_upwards [hg] with x hx
    unfold F gridJumpCount a
    rw [finiteJumpCount_congr_differences _ _ _ (actual_signedTail_truncation_diff_norm hx (radialGrid m) (radialGrid_strictMono m).monotone R hR)]
  rw [lintegral_congr_ae hEq]
  exact actual_L2_finite_jump (radialGrid m) R (radialGrid_strictMono m).monotone hR hmΩ hmf hZero hA hL hlam hMod hInput
end
end R324
