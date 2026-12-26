import R157.DilationShell
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

lemma shell_open_interior (D:DilationData d):∃x:X (d+1),∃r:ℝ,0<r∧ball x r⊆shell D:=by
  let v:X (d+1):=EuclideanSpace.single 0 1
  have hv:v≠0:=by intro H;have H0:=congrArg (fun x:X (d+1)=>x 0) H;simp [v] at H0
  have hV:=D.star_pos hv
  let t:ℝ:=(1+1/D.c)/2
  have ht:1<t:=by
    have H:(1:ℝ)<1/D.c:=(lt_div_iff₀ D.c_pos).2 (by simpa using D.c_lt_one)
    unfold t
    linarith
  have htC:D.c*t<1:=by
    unfold t
    have h:D.c*(1/D.c)=1:=by field_simp [D.c_pos.ne']
    linarith [D.c_lt_one]
  let x: X (d+1):=(t/D.star v)•v
  have hx:D.star x=t:=by
    unfold x
    have ht0:0<t:=by linarith
    rw [D.star_smul,abs_of_nonneg (div_nonneg ht0.le hV.le),div_mul_cancel₀ _ hV.ne']
  let U: Set (X (d+1)):={y | 1<D.star y ∧ D.star (D.B⁻¹ y)<1}
  have hU:IsOpen U:=by
    change IsOpen ({y:X (d+1)|1<D.star y}∩{y:X (d+1)|D.star (D.B⁻¹ y)<1})
    exact (isOpen_lt continuous_const D.star_continuous).inter (isOpen_lt (D.star_continuous.comp D.B.symm.continuous) continuous_const)
  have hX:x∈U:=⟨by rw [hx];exact ht,(D.star_contract x).trans_lt (by rw [hx];exact htC)⟩
  obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.mp hU x hX
  exact ⟨x,r,hr,hrU.trans (fun y hy=>⟨hy.1.le,hy.2⟩)⟩

lemma low_shell_diameter (D:DilationData d){ε:ℝ}(hε:0<ε):
    ∃r:ℕ,0<r∧∀x∈(D.B⁻¹^r) '' shell D,∀y∈(D.B⁻¹^r) '' shell D,dist x y<ε:=by
  let M:ℝ:=1+2*‖D.B.toContinuousLinearMap‖*D.C
  have hM:0<M:=by have h:=D.C_ge_one;positivity
  obtain ⟨k,hk⟩:=exists_pow_lt_of_lt_one (div_pos hε hM) D.c_lt_one
  refine ⟨k+1,by omega,?_⟩
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩:=hx
  obtain ⟨v,hv,rfl⟩:=hy
  have hp:D.c^(k+1)≤D.c^k:=pow_le_pow_of_le_one D.c_pos.le D.c_lt_one.le (by omega)
  rw [dist_eq_norm,←map_sub]
  refine (inversePow_norm_le D.B D.hN D.contract (k+1) (u-v)).trans_lt ?_
  have hUV:‖u-v‖≤2*‖D.B.toContinuousLinearMap‖:=(norm_sub_le _ _).trans (by
    have huN:‖u‖≤‖D.B.toContinuousLinearMap‖:=(shell_norm_bounds D hu).2
    have hvN:‖v‖≤‖D.B.toContinuousLinearMap‖:=(shell_norm_bounds D hv).2
    linarith)
  have hB:(D.c^(k+1))*D.C*‖u-v‖≤D.c^(k+1)*M:=by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg D.c_pos.le _)
    unfold M
    have hC:0≤D.C:=by linarith [D.C_ge_one]
    nlinarith [mul_le_mul_of_nonneg_left hUV hC]
  exact hB.trans_lt ((mul_le_mul_of_nonneg_right hp hM.le).trans_lt ((lt_div_iff₀ hM).1 hk))

lemma large_shell_contains_ball (D:DilationData d){R:ℝ}(hR:0<R):
    ∃p:ℕ,∀q:ℕ,p≤q→∃x:X (d+1),ball x R⊆(D.B^q) '' shell D:=by
  obtain ⟨x,r,hr,hb⟩:=shell_open_interior D
  have hc:D.C>0:=by have h:=D.C_ge_one;linarith
  obtain ⟨p,hp⟩:=exists_pow_lt_of_lt_one (div_pos hr (mul_pos hc hR)) D.c_lt_one
  refine ⟨p,fun q hq=>⟨(D.B^q) x,?_⟩⟩
  intro y hy
  refine ⟨(D.B⁻¹^q) y,?_ ,?_⟩
  · apply hb
    have hEq:(D.B⁻¹^q) ((D.B^q) x)=x:=by rw [←aut_mul_apply,inv_pow,inv_mul_cancel];rfl
    rw [Metric.mem_ball,dist_eq_norm,←hEq,←map_sub]
    refine (inversePow_norm_le D.B D.hN D.contract q (y-(D.B^q) x)).trans_lt ?_
    have hyN:‖y-(D.B^q) x‖<R:=by simpa [Metric.mem_ball,dist_eq_norm] using hy
    have hqP:D.c^q≤D.c^p:=pow_le_pow_of_le_one D.c_pos.le D.c_lt_one.le hq
    calc
      _≤D.c^q*D.C*R:=mul_le_mul_of_nonneg_left hyN.le (mul_nonneg (pow_nonneg D.c_pos.le _) hc.le)
      _≤D.c^p*(D.C*R):=by rw [mul_assoc];exact mul_le_mul_of_nonneg_right hqP (mul_nonneg hc.le hR.le)
      _<r:=(lt_div_iff₀ (mul_pos hc hR)).1 hp
  · rw [←aut_mul_apply,inv_pow,mul_inv_cancel];rfl

lemma large_shell_avoids (D:DilationData d){R:ℝ}(hR:0<R):
    ∃p:ℕ,∀q:ℕ,p≤q→Disjoint ((D.B^q) '' shell D) (closedBall (0:X (d+1)) R):=by
  have hC:0<D.C:=by have h:=D.C_ge_one;linarith
  obtain ⟨p,hp⟩:=exists_pow_lt_of_lt_one (inv_pos.mpr (mul_pos hC hR)) D.c_lt_one
  refine ⟨p,fun q hq=>Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ hy
  have hyN:‖(D.B^q) x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hy
  have hEq:(D.B⁻¹^q) ((D.B^q) x)=x:=by rw [←aut_mul_apply,inv_pow,inv_mul_cancel];rfl
  have h:=D.star_pow_contract q ((D.B^q) x)
  rw [hEq] at h
  have hqP:D.c^q≤D.c^p:=pow_le_pow_of_le_one D.c_pos.le D.c_lt_one.le hq
  have hFinal:D.star x<1:=calc
    _≤D.c^q*D.star ((D.B^q) x):=h
    _≤D.c^q*(D.C*R):=mul_le_mul_of_nonneg_left ((D.star_upper _).trans
      (mul_le_mul_of_nonneg_left hyN hC.le)) (pow_nonneg D.c_pos.le _)
    _≤D.c^p*(D.C*R):=mul_le_mul_of_nonneg_right hqP (mul_nonneg hC.le hR.le)
    _<1:=by rw [←one_div] at hp;exact (lt_div_iff₀ (mul_pos hC hR)).1 hp
  exact (not_lt_of_ge hx.1) hFinal

end
end R157
