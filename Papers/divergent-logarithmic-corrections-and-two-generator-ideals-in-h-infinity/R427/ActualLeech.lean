import R427.Leech

/-! Genuine Gram positivity of the radial weighted Hardy kernel and exact
Schur-Leech receiver. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
local notation "conj" => starRingEnd ℂ

def diskCross (i j : unitDisk) := i.1 * conj j.1

lemma diskCross_norm_lt (i j : unitDisk) : ‖diskCross i j‖<1 := by
  unfold diskCross
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) ((mem_unitDisk_iff _).mp j.prop).le).trans_lt
    ((mem_unitDisk_iff _).mp i.prop)

lemma summable_mass_geom (s : ℕ→ℝ) (hs0 : ∀ n,0≤s n) (hs1 : ∀ n,s n≤1)
    (x : ℂ) (hx : ‖x‖<1) : Summable (fun n=> (s n:ℂ)*x^n) := by
  apply Summable.of_norm_bounded (fun n=>‖x‖^n)
    (summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)] using hx))
  intro n
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hs0 n)]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) _) (hs1 n)

def scalarLeechKernel (τ : ℂ→ℂ) (s : ℕ→ℝ) (i j : unitDisk) : ℂ :=
  ∑' n, (289*(s n:ℂ) - τ i.1 * conj (τ j.1)) * diskCross i j^n

lemma scalarLeech_term_summable (τ : ℂ→ℂ) (s : ℕ→ℝ) (hs0 : ∀ n,0≤s n)
    (hs1 : ∀ n,s n≤1) (i j : unitDisk) :
    Summable (fun n=>(289*(s n:ℂ)-τ i.1*conj (τ j.1))*diskCross i j^n) := by
  apply ((summable_mass_geom s hs0 hs1 _ (diskCross_norm_lt i j)).mul_left (289:ℂ)).sub
    ((summable_geometric_of_norm_lt_one (diskCross_norm_lt i j)).mul_left (τ i.1*conj (τ j.1))) |>.congr
  intro n; ring

lemma scalarLeech_hermitian (τ : ℂ→ℂ) (s : ℕ→ℝ) (i j : unitDisk) :
    conj (scalarLeechKernel τ s j i)=scalarLeechKernel τ s i j := by
  unfold scalarLeechKernel
  rw [Complex.conj_tsum]
  apply tsum_congr
  intro n
  have h : conj (diskCross j i)=diskCross i j := by simp [diskCross,mul_comm]
  rw [map_mul,map_pow,h]
  congr 1
  simp [Complex.conj_ofReal,mul_comm,show conj (289:ℂ)=289 from map_natCast (starRingEnd ℂ) 289]

lemma scalarLeech_kernel_value (τ : ℂ→ℂ) (s : ℕ→ℝ) (hs0 : ∀ n,0≤s n)
    (hs1 : ∀ n,s n≤1) (i j : unitDisk) :
    scalarLeechKernel τ s i j =
      289*(∑' n,(s n:ℂ)*diskCross i j^n) -
        τ i.1 * conj (τ j.1) * (1 - diskCross i j)⁻¹ := by
  unfold scalarLeechKernel
  simp_rw [sub_mul]
  have hterm : ∀ n, (289:ℂ)*(s n:ℂ)*diskCross i j^n=289*((s n:ℂ)*diskCross i j^n) := by intro n; ring
  simp_rw [hterm]
  rw [Summable.tsum_sub ((summable_mass_geom s hs0 hs1 _ (diskCross_norm_lt i j)).mul_left _) 
    ((summable_geometric_of_norm_lt_one (diskCross_norm_lt i j)).mul_left _),
    tsum_mul_left,tsum_mul_left,tsum_geometric_of_norm_lt_one (diskCross_norm_lt i j)]

lemma cumulative_mass_geom (w : ℕ→ℝ) (hw : ∀ n,0≤w n) (ht : ∀ n,cumulativeMass w n≤1)
    (x : ℂ) (hx : ‖x‖<1) :
    (1-x)*(∑' n,(cumulativeMass w n:ℂ)*x^n) = ∑' n,(w n:ℂ)*x^n := by
  let s := cumulativeMass w
  have hs0 := cumulativeMass_nonneg w hw
  have hS := summable_mass_geom s hs0 ht x hx
  have hw1 : ∀ n,w n≤1 := fun n=>(single_le_sum (f:=w) (fun i _=>hw i) (mem_range.mpr (Nat.lt_succ_self n))).trans (ht n)
  have hW := summable_mass_geom w hw hw1 x hx
  have hstep : ∀ n, s (n+1)-s n=w (n+1) := by
    intro n; unfold s cumulativeMass
    rw [sum_range_succ]; ring
  let S := ∑' n,(s n:ℂ)*x^n
  have hshift : x*S=∑' n,(s n:ℂ)*x^(n+1) := by
    unfold S
    rw [← hS.tsum_mul_left x]
    apply tsum_congr; intro n; rw [pow_succ]; ring
  have hzero : (s 0:ℂ)*x^0=(w 0:ℂ)*x^0 := by simp [s,cumulativeMass]
  change (1-x)*S = _
  rw [sub_mul,one_mul,hshift]
  conv_lhs => lhs; change ∑' n,(s n:ℂ)*x^n; rw [hS.tsum_eq_zero_add]
  rw [hW.tsum_eq_zero_add,hzero,add_sub_assoc]
  congr 1
  rw [← Summable.tsum_sub ((summable_nat_add_iff 1).2 hS) 
    (((hS.mul_left x).congr fun n=>by rw [pow_succ]; ring))]
  apply tsum_congr
  intro n
  rw [← sub_mul,← Complex.ofReal_sub,hstep]

/-- Finite-point energy turns the actual radial kernel into a positive
semidefinite quadratic form for every finite sampling family. -/
lemma scalarLeech_finite_positive {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤radialProfile w ‖z‖)
    {l : ℕ} (z : Fin l→unitDisk) (c : Fin l→ℂ) :
    0 ≤ (∑ i,∑ j,conj (c i)*scalarLeechKernel τ (cumulativeMass w) (z i) (z j)*c j).re := by
  let s := cumulativeMass w
  let Z := fun i=> (z i).1
  let d := fun i=>conj (c i)
  let t := fun i=>d i*τ (Z i)
  have hz : ∀ i,Z i∈unitDisk := fun i=>(z i).prop
  have hs0 := cumulativeMass_nonneg w hw
  have hs1 : ∀ n,s n≤1 := fun n=>(hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
  have hE := actual_scalar_kernel_positive hτ w hw hws htotal hgate Z d hz
  have hA := weightedMomentEnergy_summable s Z d hs0 hs1 hz
  have hB := pointMoment_energy_summable Z t hz
  have hq : ∀ n : ℕ,
      (∑ i,∑ j,conj (c i) * ((289*(s n:ℂ)-τ (Z i)*conj (τ (Z j)))*diskCross (z i) (z j)^n) * c j) =
      ((289*(s n*‖pointMoment Z d n‖^2)-‖pointMoment Z t n‖^2:ℝ):ℂ) := by
    intro n
    rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_mul]
    have H (a : ℂ) : ((‖a‖^2:ℝ):ℂ)=a*conj a := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [H,H]
    norm_num
    unfold pointMoment
    simp only [map_sum,map_mul,map_pow,starRingEnd_self_apply,t,d]
    simp_rw [sum_mul,mul_sum]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [diskCross,Z,mul_pow]
    ring
  have hp : ∀ i j : Fin l,Summable (fun n=>conj (c i) *
        ((289*(s n:ℂ)-τ (Z i)*conj (τ (Z j)))*diskCross (z i) (z j)^n) * c j) := by
    intro i j
    exact ((scalarLeech_term_summable τ s hs0 hs1 (z i) (z j)).mul_left (conj (c i))).mul_right (c j)
  have hsum : (∑ i,∑ j,conj (c i)*scalarLeechKernel τ s (z i) (z j)*c j)=
      ∑' n, (∑ i,∑ j,conj (c i) * ((289*(s n:ℂ)-τ (Z i)*conj (τ (Z j)))*diskCross (z i) (z j)^n) * c j) := by
    unfold scalarLeechKernel
    rw [Summable.tsum_finsetSum (fun i _=>summable_sum (fun j _=>hp i j))]
    apply sum_congr rfl
    intro i _
    rw [Summable.tsum_finsetSum (fun j _=>hp i j)]
    apply sum_congr rfl
    intro j _
    rw [tsum_mul_right,tsum_mul_left]
  change 0≤(∑ i,∑ j,conj (c i)*scalarLeechKernel τ s (z i) (z j)*c j).re
  rw [hsum,show (fun n=>∑ i,∑ j,conj (c i) * ((289*(s n:ℂ)-τ (Z i)*conj (τ (Z j)))*diskCross (z i) (z j)^n) * c j) =
      (fun n=>((289*(s n*‖pointMoment Z d n‖^2)-‖pointMoment Z t n‖^2:ℝ):ℂ)) from funext hq,
      ← Complex.ofReal_tsum,Complex.ofReal_re,Summable.tsum_sub (hA.mul_left _) hB,tsum_mul_left]
  exact sub_nonneg.mpr hE

theorem actual_scalar_Leech_gram_positive {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤radialProfile w ‖z‖)
    (u : unitDisk →₀ ℂ) :
    0 ≤ (gramForm (scalarLeechKernel τ (cumulativeMass w)) u u).re := by
  classical
  let e := u.support.equivFin
  let z : Fin u.support.card→unitDisk := fun i=> (e.symm i).1
  let c : Fin u.support.card→ℂ := fun i=>u (z i)
  have H := scalarLeech_finite_positive hτ w hw hws htotal hgate z c
  let K := scalarLeechKernel τ (cumulativeMass w)
  have he : gramForm K u u = ∑ i : Fin u.support.card, ∑ j : Fin u.support.card,
      conj (c i)*K (z i) (z j)*c j := by
    unfold gramForm Finsupp.sum
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv e
    intro i
    have hi : z (e i) = i.1 := by simp [z]
    simp only [c,hi]
    rw [← Finset.sum_coe_sort]
    apply Fintype.sum_equiv e
    intro j
    have hj : z (e j) = j.1 := by simp [z]
    simp [c,hj]
  change 0 ≤ (gramForm K u u).re
  rw [he]
  exact H

section Row
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Exact norm-factorization for the genuine analytic row after its
off-diagonal scalar profile is identified. -/
theorem actual_radial_profile_factorization (F : ℂ→(E→L[ℂ] ℂ)) {τ : ℂ→ℂ}
    (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤radialProfile w ‖z‖)
    (hprofile : ∀ i j : unitDisk, F i.1 ((F j.1).adjoint 1)=
      ∑' n,(w n:ℂ)*diskCross i j^n) :
    ∃ G : ℂ→E,DifferentiableOn ℂ G unitDisk ∧ (∀ z∈unitDisk,‖G z‖≤17) ∧
      ∀ z∈unitDisk,F z (G z)=τ z := by
  let K := scalarLeechKernel τ (cumulativeMass w)
  let a := fun z=> (17:ℂ) • (F z).adjoint 1
  have hp : ∀ i j : unitDisk, ⟪a i.1,a j.1⟫=
      289*(∑' n,(w n:ℂ)*diskCross i j^n) := by
    intro i j
    simp only [a,inner_smul_left,inner_smul_right,show conj (17:ℂ)=17 from map_natCast (starRingEnd ℂ) 17]
    rw [ContinuousLinearMap.adjoint_inner_left,RCLike.inner_apply]
    have hh := hprofile i j
    simp only [map_one,mul_one] at *
    rw [hh]
    ring
  have hs0 := cumulativeMass_nonneg w hw
  have hs1 : ∀ n,cumulativeMass w n≤1 := fun n=>(hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
  have hId : ∀ i j : unitDisk, ⟪a i.1,a j.1⟫ + (i.1*conj j.1)*K i j =
      τ i.1*conj (τ j.1)+K i j := by
    intro i j
    let X := diskCross i j
    have hx : X≠1 := by
      intro h
      have hn := diskCross_norm_lt i j
      change ‖X‖<1 at hn
      simpa [h] using hn
    have hnz : 1-X≠0 := sub_ne_zero.mpr (Ne.symm hx)
    have hk : (1-X)*K i j = 289*(∑' n,(w n:ℂ)*X^n)-τ i.1*conj (τ j.1) := by
      unfold K
      rw [scalarLeech_kernel_value τ _ hs0 hs1]
      change (1-X)*(289*(∑' n,(cumulativeMass w n:ℂ)*X^n)-
        τ i.1*conj (τ j.1)*(1-X)⁻¹)=_
      rw [mul_sub,← mul_assoc, mul_comm (1-X) 289,mul_assoc,
        cumulative_mass_geom w hw hs1 X (diskCross_norm_lt i j)]
      field_simp
    rw [hp i j]
    change 289*(∑' n,(w n:ℂ)*X^n)+X*K i j=_
    linear_combination -hk
  obtain ⟨g,hg,hgb,he⟩ := leech_of_positive_kernel a τ K
    (scalarLeech_hermitian τ _) (actual_scalar_Leech_gram_positive hτ w hw hws htotal hgate) hId
  refine ⟨fun z=>(17:ℂ) • g z, hg.const_smul _,?_,?_⟩
  · intro z hz
    rw [norm_smul,show ‖(17:ℂ)‖=17 by norm_num]
    nlinarith [hgb z hz]
  · intro z hz
    have hh := he z hz
    simp only [a,inner_smul_left,show conj (17:ℂ)=17 from map_natCast (starRingEnd ℂ) 17,
      ContinuousLinearMap.adjoint_inner_left,RCLike.inner_apply,map_one,mul_one] at hh
    rw [map_smul,smul_eq_mul,hh]

end Row

end
end R427
