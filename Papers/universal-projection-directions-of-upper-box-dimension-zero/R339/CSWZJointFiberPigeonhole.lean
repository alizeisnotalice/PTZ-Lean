import R339.CSWZProtectedRefinement
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4200000

lemma fiberSet_pos {I A:Type*}(J:Finset I)(Z:I→A){y:A}(hy:y∈J.image Z):
    0<(fiberSet J Z y).card:=by
  obtain ⟨x,hx,hxy⟩:=Finset.mem_image.mp hy
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hxy⟩⟩

lemma fiberSet_card_le {I A:Type*}{J T:Finset I}(h:T⊆J)(Z:I→A)(y:A):
    (fiberSet T Z y).card≤(fiberSet J Z y).card:=Finset.card_le_card (fun x hx=>Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)

lemma log_fiber_lt {I A:Type*}(J:Finset I)(Z:I→A)(x:I):
    Nat.log 2 ((fiberSet J Z (Z x)).card)<Nat.log 2 J.card+1:=by
  exact Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_filter_le _ _))

lemma dyadic_class_fiber {I A:Type*}(J:Finset I)(Z:I→A){y z:A}
    (hy:y∈J.image Z)(hz:z∈J.image Z)
    (he:Nat.log 2 ((fiberSet J Z y).card)=Nat.log 2 ((fiberSet J Z z).card)):
    (fiberSet J Z y).card<2*(fiberSet J Z z).card:=by
  have h1:=Nat.lt_pow_succ_log_self (by norm_num:1<2) ((fiberSet J Z y).card)
  have h2:=Nat.pow_log_le_self 2 (fiberSet_pos J Z hz).ne'
  rw [he,pow_succ,Nat.mul_comm] at h1
  exact h1.trans_le (Nat.mul_le_mul_left 2 h2)

/-- Exact simultaneous dyadic class selection for arbitrary finite
incidence maps, with a logarithmic number of bins per map. -/
theorem joint_fiber_dyadic_class {I:Type*}{R:ℕ}{A:Fin R→Type*}(J:Finset I)(hJ:J.Nonempty)
    (Z:(i:Fin R)→I→A i):
    ∃T⊆J,T.Nonempty∧J.card≤(Nat.log 2 J.card+1)^R*T.card∧
      ∀i,∀y∈T.image (Z i),∀z∈T.image (Z i),
        (fiberSet J (Z i) y).card<2*(fiberSet J (Z i) z).card:=by
  let L:=Nat.log 2 J.card+1
  let bin:=fun x:I=>fun i:Fin R=>(⟨Nat.log 2 ((fiberSet J (Z i) (Z i x)).card),log_fiber_lt J (Z i) x⟩:Fin L)
  let W:=fun b:Fin R→Fin L=>J.filter fun x=>bin x=b
  obtain ⟨x,hx⟩:=hJ
  obtain ⟨b,hb,hMax⟩:=Finset.exists_max_image Finset.univ (fun b=>(W b).card) (⟨bin x,Finset.mem_univ _⟩)
  let T:=W b
  have hCount:J.card≤L^R*T.card:=by
    calc
      _=∑v:Fin R→Fin L,(W v).card:=Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_univ _)
      _≤∑v:Fin R→Fin L,T.card:=Finset.sum_le_sum fun v _=>hMax v (Finset.mem_univ _)
      _=_:=by simp [Fintype.card_fun]
  have hT:T.Nonempty:=Finset.card_pos.mp (by by_contra! H;rw [show T.card=0 by omega,mul_zero] at hCount;exact (not_le_of_gt (Finset.card_pos.mpr ⟨x,hx⟩)) hCount)
  refine ⟨T,Finset.filter_subset _ _,hT,hCount,?_⟩
  intro i y hy z hz
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hz
  have hEq:bin a=bin e:=(Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp he).2.symm
  have hLog:=congrArg Fin.val (congrFun hEq i)
  exact dyadic_class_fiber J (Z i) (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1)
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1) hLog

/-- Uniform protected fibers with explicit finite constants, the
first half of CSWZ II Lemma 3.12. No asymptotic or selection premise
is assumed. Additional maps may be included in the same family. -/
theorem joint_fiber_protect_uniform {I:Type*}{R:ℕ}(hR:0<R){A:Fin R→Type*}(J:Finset I)(hJ:J.Nonempty)
    (Z:(i:Fin R)→I→A i):
    let L:ℝ:=(Nat.log 2 J.card+1:ℕ)
    let κ:ℝ:=1/(2*(R:ℝ)*L^R)
    ∃U⊆J,U.Nonempty∧(J.card:ℝ)/(2*L^R)≤U.card∧
      (∀i,Protected J U (Z i) κ)∧
      ∀i,∀y∈U.image (Z i),∀z∈U.image (Z i),(fiberSet U (Z i) y).card≤(2/κ)*(fiberSet U (Z i) z).card:=by
  dsimp
  obtain ⟨T,hTJ,hT,hCount,hClass⟩:=joint_fiber_dyadic_class J hJ Z
  obtain ⟨U,hUT,hUlow,hU,hProt⟩:=simultaneous_protected_refine hR J T hT hTJ Z
  have hJpos:0<(J.card:ℝ):=by exact_mod_cast hJ.card_pos
  let L:ℝ:=(Nat.log 2 J.card+1:ℕ)
  let κ:ℝ:=1/(2*(R:ℝ)*L^R)
  have hL:0<L:=by unfold L;positivity
  have hRpos:0<(R:ℝ):=by exact_mod_cast hR
  have hκ:0<κ:=div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hRpos) (pow_pos hL _))
  have hCountR:(J.card:ℝ)≤L^R*(T.card:ℝ):=by unfold L;exact_mod_cast hCount
  have hU':(J.card:ℝ)/(2*L^R)≤(U.card:ℝ):=by
    apply (div_le_iff₀ (by positivity:0<2*L^R)).mpr
    have H:=mul_le_mul_of_nonneg_left hUlow (show 0≤2*L^R by positivity)
    linarith
  have hκlow:κ≤(T.card:ℝ)/(2*(R:ℝ)*(J.card:ℝ)):=by
    unfold κ
    rw [div_le_div_iff₀ (by positivity:0<2*(R:ℝ)*L^R) (by positivity:0<2*(R:ℝ)*(J.card:ℝ))]
    have H:=mul_le_mul_of_nonneg_left hCountR (by positivity:0≤2*(R:ℝ))
    linarith
  have hP:∀i,Protected J U (Z i) κ:=by
    intro i y hy
    exact (mul_le_mul_of_nonneg_right hκlow (Nat.cast_nonneg _)).trans (hProt i y hy)
  refine ⟨U,hUT.trans hTJ,hU,hU',hP,?_⟩
  intro i y hy z hz
  have hyT:=Finset.image_subset_image hUT hy
  have hzT:=Finset.image_subset_image hUT hz
  have hd:((fiberSet U (Z i) y).card:ℝ)≤2*((fiberSet J (Z i) z).card:ℝ):=by
    exact_mod_cast (fiberSet_card_le (hUT.trans hTJ) (Z i) y).trans (hClass i y hyT z hzT).le
  have hp:=hP i z hz
  rw [show (2/κ:ℝ)*(fiberSet U (Z i) z).card=2*((fiberSet U (Z i) z).card/κ) by ring]
  exact hd.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hκ).mpr (by linarith [hp])) (by norm_num))
end
end R339.CSWZ
