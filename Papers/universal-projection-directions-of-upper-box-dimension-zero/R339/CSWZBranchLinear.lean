import R339.CSWZBranchGapCover
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchSlope (f:ℝ→ℝ)(a b:ℝ):ℝ:=(f b-f a)/(b-a)

def branchAlmostLinear (f:ℝ→ℝ)(s eps a b:ℝ):Prop:=
  s-eps ≤ branchSlope f a b ∧
  ∀y∈Icc a b,|f y-f a-branchSlope f a b*(y-a)| ≤ eps*(b-a)

def branchAlmostSuperlinear (f:ℝ→ℝ)(s eps a b:ℝ):Prop:=
  |branchSlope f a b-s| ≤ eps∧∀y∈Icc a b,f a+s*(y-a)-eps*(b-a) ≤ f y

lemma branchGap_almostSuperlinear {f:ℝ→ℝ}{s eps a b:ℝ}(he:0 ≤ eps)
    (h:branchGap (fun x=>f x-s*x) a b):branchAlmostSuperlinear f s eps a b:=by
  obtain ⟨hE,hF⟩:=branchGap_superlinear h
  have hba:b-a≠0:=ne_of_gt (sub_pos.mpr h.2.2.1)
  unfold branchAlmostSuperlinear branchSlope
  rw [hE,mul_div_cancel_right₀ _ hba,sub_self,abs_zero]
  exact ⟨he,fun y hy=>(sub_le_self _ (mul_nonneg he (sub_nonneg.mpr h.2.2.1.le))).trans (hF y hy)⟩

lemma branchLinear_of_local_tangent {f:ℝ→ℝ}{s eps a b x v:ℝ}(hba:a < b)(hx:x∈Icc a b)
    (he:0 ≤ eps)(hv:s ≤ v)
    (hT:∀y∈Icc a b,|f y-f x-v*(y-x)| ≤ eps/4*(b-a)):
    branchAlmostLinear f s eps a b:=by
  have hW:0 < b-a:=sub_pos.mpr hba
  have ha:=hT a ⟨le_rfl,hba.le⟩
  have hb:=hT b ⟨hba.le,le_rfl⟩
  have hErr:|f b-f a-v*(b-a)| ≤ eps/2*(b-a):=by
    rw [show f b-f a-v*(b-a)=(f b-f x-v*(b-x))-(f a-f x-v*(a-x)) by ring]
    exact (abs_sub _ _).trans (by linarith only [ha,hb])
  have hS:|branchSlope f a b-v| ≤ eps/2:=by
    unfold branchSlope
    rw [div_sub' hW.ne',mul_comm (b-a) v,abs_div,abs_of_pos hW]
    exact (div_le_iff₀ hW).mpr hErr
  refine ⟨by linarith only [(abs_le.mp hS).1,hv,he],?_⟩
  intro y hy
  have hY:=hT y hy
  have hT2:|f y-f a-v*(y-a)| ≤ eps/2*(b-a):=by
    rw [show f y-f a-v*(y-a)=(f y-f x-v*(y-x))-(f a-f x-v*(a-x)) by ring]
    exact (abs_sub _ _).trans (by linarith only [hY,ha])
  have hSlope:|(branchSlope f a b-v)*(y-a)| ≤ eps/2*(b-a):=by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact mul_le_mul hS (sub_le_sub_right hy.2 a) (sub_nonneg.mpr hy.1) (by positivity)
  rw [show f y-f a-branchSlope f a b*(y-a)=(f y-f a-v*(y-a))-(branchSlope f a b-v)*(y-a) by ring]
  exact (abs_sub _ _).trans (by linarith only [hT2,hSlope])

/-- Derivative linearization gives every sufficiently short interval
containing the contact point, not merely a selected interval. -/
lemma branchContact_uniform_local_linear {f:ℝ→ℝ}{s eps x v:ℝ}
    (hx:x∈branchContact (fun y=>f y-s*y))(hx1:x < 1)(hd:HasDerivAt f v x)(he:0 < eps):
    ∃r:ℝ,0 < r∧∀a b:ℝ,a < b→x∈Icc a b→b-a < r→branchAlmostLinear f s eps a b:=by
  have hv:=branchContact_deriv_ge hx hx1 hd
  have hT:∀ᶠ y in 𝓝 x,|f y-f x-v*(y-x)| ≤ eps/4*|y-x|:=by
    have H:∀ᶠ y in 𝓝 x,‖f y-f x-(y-x)•v‖ ≤ eps/4*‖y-x‖:=
      ((hasDerivAt_iff_isLittleO.mp hd).bound (show 0 < eps/4 by positivity))
    simpa [Real.norm_eq_abs,smul_eq_mul,mul_comm v] using H
  obtain ⟨r,hr,hrS⟩:=Metric.mem_nhds_iff.mp hT
  refine ⟨r,hr,fun a b hab hxa hw=>branchLinear_of_local_tangent hab hxa he.le hv ?_⟩
  intro y hy
  have hyx:|y-x| ≤ b-a:=abs_le.mpr ⟨by linarith only [hy.1,hxa.2],by linarith only [hy.2,hxa.1]⟩
  have hyB:y∈Metric.ball x r:=by rw [Metric.mem_ball,Real.dist_eq];exact hyx.trans_lt hw
  exact (hrS hyB).trans (mul_le_mul_of_nonneg_left hyx (by positivity))

def branchGridCell (n i:ℕ):ℝ×ℝ:=((i:ℝ)/(n+1),((i+1:ℕ):ℝ)/(n+1))
def branchGrid (n:ℕ):Finset (ℝ×ℝ):=(Finset.range (n+1)).image (branchGridCell n)

lemma branchGrid_width (n i:ℕ):
    (branchGridCell n i).2-(branchGridCell n i).1=1/((n:ℝ)+1):=by
  unfold branchGridCell
  push_cast
  ring

lemma branchGrid_bounds {n:ℕ}{p:ℝ×ℝ}(hp:p∈branchGrid n):0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1:=by
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
  have hI:i < n+1:=Finset.mem_range.mp hi
  have hW:0 < 1/((n:ℝ)+1):=by positivity
  refine ⟨by unfold branchGridCell;positivity,by linarith only [branchGrid_width n i,hW],?_⟩
  change ((i+1:ℕ):ℝ)/((n:ℝ)+1) ≤ 1
  apply (div_le_iff₀ (by positivity)).mpr
  norm_cast
  omega

lemma branchGrid_pairwise (n:ℕ):(branchGrid n:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro p hp q hq hne
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
  have hIJ:i≠j:=fun H=>hne (congrArg (branchGridCell n) H)
  rcases lt_or_gt_of_ne hIJ with H|H
  · have h:(branchGridCell n i).2 ≤ (branchGridCell n j).1:=div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
    exact Set.disjoint_left.mpr fun x hx hx'=>(not_le_of_gt hx.2) (h.trans hx'.1.le)
  · have h:(branchGridCell n j).2 ≤ (branchGridCell n i).1:=div_le_div_of_nonneg_right (by exact_mod_cast H) (by positivity)
    exact Set.disjoint_left.mpr fun x hx hx'=>(not_le_of_gt hx'.2) (h.trans hx.1.le)

lemma branchGrid_covers (n:ℕ){x:ℝ}(hx:x∈Ico (0:ℝ) 1):
    ∃p∈branchGrid n,x∈Icc p.1 p.2:=by
  let i:=⌊((n:ℝ)+1)*x⌋₊
  have hA:0 ≤ ((n:ℝ)+1)*x:=mul_nonneg (by positivity) hx.1
  have hi:i < n+1:=Nat.floor_lt (by positivity) |>.mpr (by push_cast; nlinarith only [hx.2,show 0<((n:ℝ)+1) by positivity,mul_lt_mul_of_pos_left hx.2 (show 0<((n:ℝ)+1) by positivity)])
  have hL:(i:ℝ) ≤ ((n:ℝ)+1)*x:=Nat.floor_le hA
  have hU:((n:ℝ)+1)*x<(i:ℝ)+1:=Nat.lt_floor_add_one _
  refine ⟨branchGridCell n i,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi),?_⟩
  change (i:ℝ)/((n:ℝ)+1) ≤ x∧x ≤ ((i+1:ℕ):ℝ)/((n:ℝ)+1)
  refine ⟨(div_le_iff₀ (by positivity)).mpr (by linarith only [hL,show x*((n:ℝ)+1)=((n:ℝ)+1)*x from mul_comm _ _]),?_⟩
  apply (le_div_iff₀ (by positivity)).mpr
  push_cast
  linarith only [hU,show x*((n:ℝ)+1)=((n:ℝ)+1)*x from mul_comm _ _]

end
end R339.CSWZ
