import Directional.ActualRankWitness
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {d n:ℕ}

def quotientBy (h:Form (EVec d)) (v u:EVec d):ℝ:=⟪v,u⟫_ℝ/h u
structure SelectionFamily (d n:ℕ) where
  witnesses:Fin n→Finset (EVec d)
  nonempty:∀ i,(witnesses i).Nonempty
  spans:∀ i,Submodule.span ℝ (↑(witnesses i):Set (EVec d))=⊤

namespace SelectionFamily
variable (A:SelectionFamily d n) (h:Form (EVec d))
def qlo (i:Fin n) (v:EVec d):ℝ:=(A.witnesses i).inf' (A.nonempty i) (quotientBy h v)
def qhi (i:Fin n) (v:EVec d):ℝ:=(A.witnesses i).sup' (A.nonempty i) (quotientBy h v)
def qmid (i:Fin n) (v:EVec d):ℝ:=(A.qlo h i v+A.qhi h i v)/2
def qwidth (i:Fin n) (v:EVec d):ℝ:=A.qhi h i v-A.qlo h i v

lemma qlo_le (i:Fin n)(v u:EVec d)(hu:u∈A.witnesses i):A.qlo h i v≤quotientBy h v u:=
  Finset.inf'_le _ hu
lemma le_qhi (i:Fin n)(v u:EVec d)(hu:u∈A.witnesses i):quotientBy h v u≤A.qhi h i v:=
  Finset.le_sup' _ hu
lemma qlo_le_qhi (i:Fin n)(v:EVec d):A.qlo h i v≤A.qhi h i v:=by
  obtain ⟨u,hu⟩:=A.nonempty i
  exact (A.qlo_le h i v u hu).trans (A.le_qhi h i v u hu)
lemma qwidth_nonneg (i:Fin n)(v:EVec d):0≤A.qwidth h i v:=sub_nonneg.mpr (A.qlo_le_qhi h i v)
lemma qmid_error (i:Fin n)(v u:EVec d)(hu:u∈A.witnesses i):
    |quotientBy h v u-A.qmid h i v| ≤ A.qwidth h i v/2:=by
  unfold qmid qwidth
  exact abs_le.mpr ⟨by linarith [A.qlo_le h i v u hu],by linarith [A.le_qhi h i v u hu]⟩

lemma qlo_continuous (i:Fin n):Continuous (A.qlo h i):=
  Continuous.finset_inf'_apply _ (fun u _=>continuous_id.inner continuous_const |>.div_const _)
lemma qhi_continuous (i:Fin n):Continuous (A.qhi h i):=
  Continuous.finset_sup'_apply _ (fun u _=>continuous_id.inner continuous_const |>.div_const _)
lemma qmid_continuous (i:Fin n):Continuous (A.qmid h i):=
  ((A.qlo_continuous h i).add (A.qhi_continuous h i)).div_const _
lemma qwidth_continuous (i:Fin n):Continuous (A.qwidth h i):=
  (A.qhi_continuous h i).sub (A.qlo_continuous h i)

lemma quotientBy_neg (v u:EVec d):quotientBy h (-v) u= -quotientBy h v u:=by unfold quotientBy;rw [inner_neg_left,neg_div]
lemma qlo_neg (i:Fin n)(v:EVec d):A.qlo h i (-v)= -A.qhi h i v:=by
  apply le_antisymm
  · obtain ⟨u,hu,he⟩:=Finset.exists_mem_eq_sup' (A.nonempty i) (quotientBy h v)
    rw [show A.qhi h i v=quotientBy h v u from he,←quotientBy_neg h v u]
    exact A.qlo_le h i (-v) u hu
  · unfold qlo
    apply Finset.le_inf'
    intro u hu
    rw [quotientBy_neg h]
    exact neg_le_neg (A.le_qhi h i v u hu)
lemma qhi_neg (i:Fin n)(v:EVec d):A.qhi h i (-v)= -A.qlo h i v:=by
  have H:=A.qlo_neg h i (-v)
  rw [neg_neg] at H
  linarith
lemma qmid_neg (i:Fin n)(v:EVec d):A.qmid h i (-v)= -A.qmid h i v:=by
  unfold qmid
  rw [A.qlo_neg,A.qhi_neg]
  ring
lemma qwidth_neg (i:Fin n)(v:EVec d):A.qwidth h i (-v)=A.qwidth h i v:=by
  unfold qwidth
  rw [A.qlo_neg,A.qhi_neg]
  ring

lemma qwidth_zero_constant (hn:∀ i u,u∈A.witnesses i→h u≠0) (i:Fin n)(v:EVec d)
    (hz:A.qwidth h i v=0):
    (innerSL ℝ v).toLinearMap=A.qmid h i v•h:=by
  let b:=A.qmid h i v
  let D:Form (EVec d):=(innerSL ℝ v).toLinearMap-b•h
  have hD:∀ u∈A.witnesses i,D u=0:=by
    intro u hu
    have H:=A.qmid_error h i v u hu
    rw [hz,zero_div] at H
    have HH:|quotientBy h v u-A.qmid h i v|=0:=le_antisymm H (abs_nonneg _)
    rw [abs_eq_zero,sub_eq_zero] at HH
    change ⟪v,u⟫_ℝ/h u=b at HH
    have H0:⟪v,u⟫_ℝ=b*h u:=(div_eq_iff (hn i u hu)).mp HH
    simp only [D,LinearMap.sub_apply,ContinuousLinearMap.coe_coe,innerSL_apply,LinearMap.smul_apply,smul_eq_mul,H0,sub_self]
  have hS:Submodule.span ℝ (↑(A.witnesses i):Set (EVec d))≤LinearMap.ker D:=
    Submodule.span_le.mpr (fun u hu=>LinearMap.mem_ker.mpr (hD u hu))
  rw [A.spans i] at hS
  ext u
  have h0:=LinearMap.mem_ker.mp (hS (Submodule.mem_top (R:=ℝ) (x:=u)))
  change ((innerSL ℝ v).toLinearMap-b•h) u=0 at h0
  exact sub_eq_zero.mp h0

lemma qmid_of_form_constant (hn:∀ i u,u∈A.witnesses i→h u≠0) (v:EVec d)(b:ℝ)
    (he:(innerSL ℝ v).toLinearMap=b•h) (i:Fin n):
    A.qmid h i v=b:=by
  have hQ:∀ u∈A.witnesses i,quotientBy h v u=b:=by
    intro u hu
    have H:=LinearMap.congr_fun he u
    change ⟪v,u⟫_ℝ=b*h u at H
    exact (div_eq_iff (hn i u hu)).mpr H
  have hlo:A.qlo h i v=b:=by
    apply le_antisymm
    · obtain ⟨u,hu⟩:=A.nonempty i
      exact (A.qlo_le h i v u hu).trans_eq (hQ u hu)
    · exact Finset.le_inf' _ _ (fun u hu=>(hQ u hu).ge)
  have hhi:A.qhi h i v=b:=by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun u hu=>(hQ u hu).le)
    · obtain ⟨u,hu⟩:=A.nonempty i
      exact (hQ u hu).symm.le.trans (A.le_qhi h i v u hu)
  unfold qmid
  rw [hlo,hhi]
  ring

variable (hn:0<n)
def minWidth (v:EVec d):ℝ:=Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i=>A.qwidth h i v)
def admitted (i:Fin n)(v:EVec d):ℝ:=max 0 (2*A.minWidth h hn v-A.qwidth h i v)
def totalAdmitted (v:EVec d):ℝ:=∑ i:Fin n,A.admitted h hn i v
def numerator (v:EVec d):ℝ:=∑ i:Fin n,A.admitted h hn i v*A.qmid h i v
def mean (v:EVec d):ℝ:=if A.minWidth h hn v=0 then A.qmid h ⟨0,hn⟩ v else
  A.numerator h hn v/A.totalAdmitted h hn v

lemma minWidth_le (v:EVec d)(i:Fin n):A.minWidth h hn v≤A.qwidth h i v:=
  Finset.inf'_le _ (Finset.mem_univ i)
lemma minWidth_attains (v:EVec d):∃ i:Fin n,A.minWidth h hn v=A.qwidth h i v:=by
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_inf' (show (Finset.univ:Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,Finset.mem_univ _⟩) (fun i=>A.qwidth h i v)
  exact ⟨i,hi⟩
lemma minWidth_nonneg (v:EVec d):0≤A.minWidth h hn v:=by
  obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
  rw [hi];exact A.qwidth_nonneg h i v
lemma admitted_nonneg (i:Fin n)(v:EVec d):0≤A.admitted h hn i v:=le_max_left _ _
lemma totalAdmitted_pos (v:EVec d)(hp:0<A.minWidth h hn v):0<A.totalAdmitted h hn v:=by
  obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
  have hA:A.admitted h hn i v=A.minWidth h hn v:=by
    unfold admitted
    rw [←hi,show 2*A.minWidth h hn v-A.minWidth h hn v=A.minWidth h hn v by ring,max_eq_right hp.le]
  exact hp.trans_le (hA.symm ▸ Finset.single_le_sum (fun j _=>A.admitted_nonneg h hn j v) (Finset.mem_univ i))

lemma minWidth_continuous:Continuous (A.minWidth h hn):=Continuous.finset_inf'_apply _ (fun i _=>A.qwidth_continuous h i)
lemma admitted_continuous (i:Fin n):Continuous (A.admitted h hn i):=
  continuous_const.max ((continuous_const.mul (A.minWidth_continuous h hn)).sub (A.qwidth_continuous h i))
lemma totalAdmitted_continuous:Continuous (A.totalAdmitted h hn):=continuous_finset_sum _ (fun i _=>A.admitted_continuous h hn i)
lemma numerator_continuous:Continuous (A.numerator h hn):=
  continuous_finset_sum _ (fun i _=>(A.admitted_continuous h hn i).mul (A.qmid_continuous h i))

lemma minWidth_neg (v:EVec d):A.minWidth h hn (-v)=A.minWidth h hn v:=by
  unfold minWidth
  simp_rw [A.qwidth_neg]
lemma admitted_neg (i:Fin n)(v:EVec d):A.admitted h hn i (-v)=A.admitted h hn i v:=by
  unfold admitted;rw [A.minWidth_neg,A.qwidth_neg]
lemma totalAdmitted_neg (v:EVec d):A.totalAdmitted h hn (-v)=A.totalAdmitted h hn v:=by
  unfold totalAdmitted;simp_rw [A.admitted_neg]
lemma numerator_neg (v:EVec d):A.numerator h hn (-v)= -A.numerator h hn v:=by
  unfold numerator
  simp_rw [A.admitted_neg,A.qmid_neg,mul_neg,Finset.sum_neg_distrib]
theorem mean_odd (v:EVec d):A.mean h hn (-v)= -A.mean h hn v:=by
  unfold mean
  rw [A.minWidth_neg,A.qmid_neg,A.numerator_neg,A.totalAdmitted_neg]
  split_ifs <;> first | rfl | rw [neg_div]

lemma mean_between (v:EVec d)(L U:ℝ)(hL:∀ i,L≤A.qmid h i v)(hU:∀ i,A.qmid h i v≤U):
    L≤A.mean h hn v ∧ A.mean h hn v≤U:=by
  unfold mean
  split_ifs with hm
  · exact ⟨hL _,hU _⟩
  · have hw:0<A.minWidth h hn v:=lt_of_le_of_ne (A.minWidth_nonneg h hn v) (Ne.symm hm)
    have hT:=A.totalAdmitted_pos h hn v hw
    constructor
    · apply (le_div_iff₀ hT).mpr
      unfold totalAdmitted numerator
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>by rw [mul_comm L];exact mul_le_mul_of_nonneg_left (hL i) (A.admitted_nonneg h hn i v))
    · apply (div_le_iff₀ hT).mpr
      unfold totalAdmitted numerator
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>by rw [mul_comm U];exact mul_le_mul_of_nonneg_left (hU i) (A.admitted_nonneg h hn i v))

/-- The weighted minimum-window mean is a continuous odd function on the
whole actual Euclidean dual coordinate space, including all zero widths. -/
theorem mean_continuous (hh:∀ i u,u∈A.witnesses i→h u≠0):Continuous (A.mean h hn):=by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv:A.minWidth h hn v=0
  · obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
    have h0:A.qwidth h i v=0:=hi.symm.trans hv
    let b:=A.qmid h i v
    have he:=A.qwidth_zero_constant h hh i v h0
    have hmid:∀ j,A.qmid h j v=b:=A.qmid_of_form_constant h hh v b he
    have hMean:A.mean h hn v=b:=by unfold mean;rw [if_pos hv];exact hmid _
    let L:=fun w:EVec d=>Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i=>A.qmid h i w)
    let U:=fun w:EVec d=>Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i=>A.qmid h i w)
    have hLc:Continuous L:=Continuous.finset_inf'_apply _ (fun j _=>A.qmid_continuous h j)
    have hUc:Continuous U:=Continuous.finset_sup'_apply _ (fun j _=>A.qmid_continuous h j)
    have hLv:L v=b:=by unfold L;simp_rw [hmid];simp
    have hUv:U v=b:=by unfold U;simp_rw [hmid];simp
    change Tendsto (A.mean h hn) (𝓝 v) (𝓝 (A.mean h hn v))
    rw [hMean]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto L (𝓝 v) (𝓝 b) from hLv ▸ hLc.continuousAt)
      (show Tendsto U (𝓝 v) (𝓝 b) from hUv ▸ hUc.continuousAt)
    · intro w;exact (A.mean_between h hn w (L w) (U w) (fun i=>Finset.inf'_le _ (Finset.mem_univ i)) (fun i=>show A.qmid h i w≤Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun j=>A.qmid h j w) from Finset.le_sup' (fun j:Fin n=>A.qmid h j w) (Finset.mem_univ i))).1
    · intro w;exact (A.mean_between h hn w (L w) (U w) (fun i=>Finset.inf'_le _ (Finset.mem_univ i)) (fun i=>show A.qmid h i w≤Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun j=>A.qmid h j w) from Finset.le_sup' (fun j:Fin n=>A.qmid h j w) (Finset.mem_univ i))).2
  · have hp:0<A.minWidth h hn v:=lt_of_le_of_ne (A.minWidth_nonneg h hn v) (Ne.symm hv)
    have hD:=((A.numerator_continuous h hn).continuousAt.div (A.totalAdmitted_continuous h hn).continuousAt
      (A.totalAdmitted_pos h hn v hp).ne')
    have hN:∀ᶠ w in 𝓝 v,0<A.minWidth h hn w:=(A.minWidth_continuous h hn).continuousAt.eventually (Ioi_mem_nhds hp)
    have hEq:A.mean h hn=ᶠ[𝓝 v](fun w=>A.numerator h hn w/A.totalAdmitted h hn w):=by
      filter_upwards [hN] with w hw;unfold mean;rw [if_neg hw.ne']
    exact hD.congr hEq.symm
end SelectionFamily
end
end Directional
