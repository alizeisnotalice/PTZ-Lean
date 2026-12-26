import Directional.ExampleTree
namespace Directional
open Set Filter Metric MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def firstAxis {D:ℕ} (hD:3 ≤ D):EVec D:=EuclideanSpace.single (xIndex hD) 1
lemma firstAxis_norm {D:ℕ} (hD:3 ≤ D):‖firstAxis hD‖=1:=by
  simp [firstAxis,EuclideanSpace.norm_single]
lemma firstAxis_Y {D:ℕ} (hD:3 ≤ D):Y hD (firstAxis hD)=0:=by
  change EuclideanSpace.single (xIndex hD) (1:ℝ) (yIndex hD)=0
  rw [EuclideanSpace.single_apply]
  exact if_neg (by intro h;have H:=congrArg Fin.val h;change (1:ℕ)=0 at H;omega)

lemma rawVec_decomp {D n:ℕ} (hD:3 ≤ D) (s:word n):
    rawVec s=firstAxis hD+t s•EuclideanSpace.single (yIndex hD) 1+
      z s•EuclideanSpace.single (zIndex hD) 1:=by
  ext i
  change (if i.val=0 then 1 else if i.val=1 then t s else if i.val=2 then z s else 0)=
    (EuclideanSpace.single (xIndex hD) 1 i)+t s*(EuclideanSpace.single (yIndex hD) 1 i)+
      z s*(EuclideanSpace.single (zIndex hD) 1 i)
  simp only [EuclideanSpace.single_apply,Fin.ext_iff,xIndex,yIndex,zIndex]
  by_cases h0:i.val=0
  · simp [h0]
  · by_cases h1:i.val=1
    · simp [h1]
    · by_cases h2:i.val=2
      · simp [h2]
      · simp [h0,h1,h2]

lemma rawVec_error {D n:ℕ} (hD:3 ≤ D) (s:word n):
    ‖(rawVec s:EVec D)-firstAxis hD‖ ≤ t s+z s:=by
  rw [rawVec_decomp hD s]
  rw [show firstAxis hD+t s•EuclideanSpace.single (yIndex hD) 1+
      z s•EuclideanSpace.single (zIndex hD) 1-firstAxis hD=
      t s•EuclideanSpace.single (yIndex hD) 1+z s•EuclideanSpace.single (zIndex hD) 1 by abel]
  have H:=norm_add_le (t s•EuclideanSpace.single (yIndex hD) (1:ℝ))
    (z s•EuclideanSpace.single (zIndex hD) (1:ℝ))
  rw [norm_smul,norm_smul,EuclideanSpace.norm_single,EuclideanSpace.norm_single,norm_one,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (t_pos s),
    abs_of_nonneg ((amplitude_pos n).le.trans (z_lower s))] at H
  exact H

lemma normalized_error {D n:ℕ} (hD:3 ≤ D) (s:word n):
    dist (direction s:EVec D) (firstAxis hD) ≤ 2*(t s+z s):=by
  let v:EVec D:=rawVec s
  let e:=firstAxis hD
  have hv:0<‖v‖:=norm_pos_iff.mpr (rawVec_ne hD s)
  have hstep:‖direction s-v‖=|1-‖v‖|:=by
    change ‖‖v‖⁻¹•v-v‖=_
    rw [show ‖v‖⁻¹•v-v=(‖v‖⁻¹-1)•v by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    rw [←abs_of_pos hv,←abs_mul]
    congr 1
    field_simp [hv.ne']
  have h1:‖direction s-v‖ ≤ ‖v-e‖:=by
    rw [hstep,abs_sub_comm,←firstAxis_norm hD]
    exact abs_norm_sub_norm_le _ _
  rw [dist_eq_norm]
  have H:=norm_add_le (direction s-v) (v-e)
  rw [sub_add_sub_cancel] at H
  have h2:‖v-e‖ ≤ t s+z s:=rawVec_error hD s
  change ‖direction s-e‖ ≤ _
  linarith

lemma direction_not_first {D n:ℕ} (hD:3 ≤ D) (s:word n):
    (direction s:EVec D)≠firstAxis hD:=by
  intro h
  have H:=direction_ratio hD s (Y hD)
  rw [h,firstAxis_Y,zero_div,raw_Y] at H
  exact (t_pos s).ne' H.symm

lemma block_uniform_close {D:ℕ} (hD:3 ≤ D) {ε:ℝ} (hε:0<ε):
    ∃ K:ℕ,∀ n:ℕ,K ≤ n→∀ s:word (n+2),
      dist (direction s:EVec D) (firstAxis hD)<ε:=by
  have ht: Tendsto (fun n:ℕ=>q^(n+1)) atTop (𝓝 0):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).comp (tendsto_add_atTop_nat 1)
  have hz:Tendsto (fun n:ℕ=>q*(q^2)^n) atTop (𝓝 0):=by
    have H: Tendsto (fun n:ℕ=>q*(q^2)^n) atTop (𝓝 (q*0)):=tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) q2_lt_one)
    simpa using H
  have ha:Tendsto (fun n:ℕ=>2*(q^(n+1)+2*(q*(q^2)^n))) atTop (𝓝 0):=by
    have H:Tendsto (fun n:ℕ=>2*(q^(n+1)+2*(q*(q^2)^n))) atTop (𝓝 ((2:ℝ)*(0+2*0))) := tendsto_const_nhds.mul (ht.add (tendsto_const_nhds.mul hz))
    simpa using H
  obtain ⟨K,hK⟩:=eventually_atTop.mp (ha.eventually (eventually_lt_nhds hε))
  refine ⟨K,fun n hn s=>?_⟩
  have hx:t s ≤ q^(n+1):=by simpa only [Nat.add_sub_cancel] using t_bound (n:=n+2) (by omega) s
  have hy:z s ≤ 2*(q*(q^2)^n):=(z_upper (by omega) s).trans
    (mul_le_mul_of_nonneg_left (amplitude_bound n) (by norm_num))
  exact (normalized_error hD s).trans_lt ((mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num)).trans_lt (hK n hn))

/-- The original constructed set has exactly one accumulation point,
the first unit coordinate vector, in the actual Euclidean topology. -/
theorem actual_example_unique_accumulation {D:ℕ} (hD:3 ≤ D):
    ∀ x:EVec D,AccPt x (𝓟 (directions hD))↔x=firstAxis hD:=by
  intro x
  constructor
  · intro ha
    by_contra! hx
    let e:=firstAxis hD
    let ε:=dist x e/2
    have hε:0<ε:=div_pos (dist_pos.mpr hx) (by norm_num)
    obtain ⟨K,hK⟩:=block_uniform_close hD hε
    let F:Set (EVec D):=⋃ i:Fin (K+2),Set.range (direction (D:=D) (n:=i.val))
    have hF:F.Finite:=finite_iUnion (fun _=>finite_range _)
    have hsub:directions hD∩ball x ε⊆F:=by
      intro y hy
      obtain ⟨n,s,rfl⟩:=mem_iUnion.mp hy.1
      by_cases hn:n.val<K+2
      · exact mem_iUnion.mpr ⟨⟨n.val,hn⟩,⟨s,rfl⟩⟩
      · have hq:K ≤ n.val-2:=by omega
        have hclose:dist (direction s:EVec D) e<ε:=by
          have he:n.val-2+2=n.val:=by omega
          have H:=hK (n.val-2) hq
          rw [he] at H
          exact H s
        have ht:=dist_triangle x (direction s:EVec D) e
        have hy':dist (direction s:EVec D) x<ε:=hy.2
        rw [dist_comm x (direction s:EVec D)] at ht
        dsimp [ε] at hclose hy'
        linarith
    let U:=ball x ε\(F\{x})
    have hU:IsOpen U:=isOpen_ball.sdiff (hF.diff).isClosed
    have hxU:x∈U:=⟨mem_ball_self hε,by simp⟩
    obtain ⟨y,hy,hne⟩:=accPt_iff_nhds.mp ha U (hU.mem_nhds hxU)
    have hyF:y∈F:=hsub ⟨hy.2,hy.1.1⟩
    exact hy.1.2 ⟨hyF,hne⟩
  · rintro rfl
    apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨ε,hε,hUE⟩:=Metric.mem_nhds_iff.mp hU
    obtain ⟨K,hK⟩:=block_uniform_close hD hε
    let s:word (K+2):=fun _=>false
    refine ⟨direction s,⟨hUE (hK K le_rfl s),?_⟩,direction_not_first hD s⟩
    exact mem_iUnion.mpr ⟨⟨K+2,by omega⟩,⟨s,rfl⟩⟩

theorem actual_example_fixed_denominator_infinite {D:ℕ} (hD:3 ≤ D) {η:ℝ} (hη:0<η):
    treeWeight (X hD) η (directions hD)=⊤:=by
  by_contra h
  obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
  obtain ⟨n,hn⟩:=exists_nat_gt (1/(400*η))
  let m:=max (max n k) 2
  have hm2:2 ≤ m:=le_max_right _ _
  have hmk:k ≤ m:=(le_max_right n k).trans (le_max_left _ _)
  have hmn:n ≤ m:=(le_max_left n k).trans (le_max_left _ _)
  have hmR:0<(m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hmN:(n:ℝ) ≤ m:=by exact_mod_cast hmn
  have hbound:1/(400*(m:ℝ)) ≤ η:=by
    apply (div_le_iff₀ (by positivity:0<400*(m:ℝ))).mpr
    have H:= (div_lt_iff₀ (by positivity:0<400*η)).mp (hn.trans_le hmN)
    nlinarith
  have ht:HasTree (X hD) η k (directions hD):=
    ((actual_example_tree hD hm2).tolerance hbound).truncate hmk
  have hw:(treeWeight (X hD) η (directions hD)) ≤ (k:ℕ∞):=hk.ge
  exact (treeWeight_le_iff.mp hw) ht

theorem actual_example_infinite {D:ℕ} (hD:3 ≤ D) {η:ℝ} (hη:0<η):
    adaptiveWeight η (directions hD)=⊤:=by
  have H:treeWeight (X hD) η (directions hD) ≤ adaptiveWeight η (directions hD):=
    le_iSup (fun h:Form (EVec D)=>treeWeight h η (directions hD)) (X hD)
  rw [actual_example_fixed_denominator_infinite hD hη] at H
  exact top_le_iff.mp H

end Example
end
end Directional
