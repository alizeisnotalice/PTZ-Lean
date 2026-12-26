import R427.ActualLeech
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars

/-! Holomorphic polarization and exact radial coefficient extraction. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
local notation "conj" => starRingEnd ℂ
set_option maxHeartbeats 1000000

lemma scalar_series_unique (a b : ℕ→ℂ) (f : ℂ→ℂ)
    (ha : ∀ z∈unitDisk,HasSum (fun n=>a n*z^n) (f z))
    (hb : ∀ z∈unitDisk,HasSum (fun n=>b n*z^n) (f z)) : a=b := by
  let r : NNReal := 1/2
  have hr : (r:ℂ)∈unitDisk := by
    apply (mem_unitDisk_iff _).2
    change ‖((1/2:ℝ):ℂ)‖<1
    norm_num [Complex.norm_real]
  have H (c : ℕ→ℂ) (hc : ∀ z∈unitDisk,HasSum (fun n=>c n*z^n) (f z)) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    let p := FormalMultilinearSeries.ofScalars ℂ c
    have hsum := (hc _ hr).summable.norm
    have hsum' : Summable (fun n=>‖p n‖*(r:ℝ)^n) := by
      convert hsum using 1
      ext n
      rw [FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow]
      congr 2
      norm_num [r,Complex.norm_real]
    have hh : HasFPowerSeriesOnBall f p 0 (r:ENNReal) := by
      refine ⟨p.le_radius_of_summable hsum',by norm_num [r],?_⟩
      intro z hz
      rw [zero_add]
      have hz' : z∈unitDisk := by
        rw [Metric.emetric_ball_nnreal] at hz
        exact Metric.ball_subset_ball (by norm_num [r]) hz
      convert hc z hz' using 2 with n
      rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
    exact hh.hasFPowerSeriesAt
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ
    ((H a ha).eq_formalMultilinearSeries (H b hb))

/-- A holomorphic one-variable function zero on a nontrivial real interval is
zero throughout the corresponding disk. -/
lemma disk_zero_from_real {f : ℂ→ℂ} {R : ℝ} (hR : 0<R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hzero : ∀ t : ℝ,|t|<R → f (t:ℂ)=0) :
    ∀ z∈Metric.ball (0:ℂ) R,f z=0 := by
  have hcl : (0:ℂ)∈closure ({z | f z=0}\{0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (R/2) (ε/2)
    have ht : 0<t := lt_min (by linarith) (by linarith)
    have htR : t<R := (min_le_left _ _).trans_lt (by linarith)
    have htε : t<ε := (min_le_right _ _).trans_lt (by linarith)
    refine ⟨(t:ℂ),⟨hzero t (by rwa [abs_of_pos ht]),?_⟩,?_⟩
    · simpa using (ne_of_gt ht)
    · simpa [dist_zero_left,Complex.norm_real,abs_of_pos ht] using htε
  exact fun z hz=>(hf.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_mem_closure
    (convex_ball (0:ℂ) R).isPreconnected (mem_ball_self hR) hcl hz

/-- Holomorphic complexification of diagonal equality. The hypothesis along
all affine paths is satisfied by the actual row kernel below (not merely
separate continuity). -/
theorem two_variable_polarization_zero (K : ℂ→ℂ→ℂ)
    (hpath : ∀ a b c d : ℂ, ∀ R : ℝ,
      (∀ x ∈ Metric.ball (0:ℂ) R,a*x+b∈unitDisk ∧ c*x+d∈unitDisk) →
      DifferentiableOn ℂ (fun x=>K (a*x+b) (c*x+d)) (Metric.ball 0 R))
    (hdiag : ∀ z∈unitDisk,K z (conj z)=0) :
    ∀ z∈unitDisk,∀ t∈unitDisk,K z t=0 := by
  let R : ℝ := 1/4
  have hR : 0<R := by norm_num [R]
  have hball : ∀ z∈Metric.ball (0:ℂ) R,‖z‖<R := fun z hz=>mem_ball_zero_iff.mp hz
  have hsmall : ∀ x∈Metric.ball (0:ℂ) R,∀ y∈Metric.ball (0:ℂ) R, x+y*I∈unitDisk ∧ x-y*I∈unitDisk := by
    intro x hx y hy
    have xx := hball x hx
    have yy := hball y hy
    constructor
    · apply (mem_unitDisk_iff _).2
      apply (norm_add_le _ _).trans_lt
      rw [norm_mul,Complex.norm_I,mul_one]
      exact (add_lt_add xx yy).trans (by norm_num [R])
    · apply (mem_unitDisk_iff _).2
      apply (norm_sub_le _ _).trans_lt
      rw [norm_mul,Complex.norm_I,mul_one]
      exact (add_lt_add xx yy).trans (by norm_num [R])
  have hxzero : ∀ y : ℝ,|y|<R → ∀ x∈Metric.ball (0:ℂ) R,
      K (x+(y:ℂ)*I) (x-(y:ℂ)*I)=0 := by
    intro y hy
    have hy' : (y:ℂ)∈Metric.ball (0:ℂ) R := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]; exact hy
    apply disk_zero_from_real hR
    · convert hpath 1 ((y:ℂ)*I) 1 (-((y:ℂ)*I)) R (fun x hx=>by
        simpa [sub_eq_add_neg] using hsmall x hx (y:ℂ) hy') using 1
      funext x; simp [sub_eq_add_neg]
    · intro t ht
      have ht' : (t:ℂ)∈Metric.ball (0:ℂ) R := by
        rwa [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]
      have he : conj ((t:ℂ)+(y:ℂ)*I)=(t:ℂ)-(y:ℂ)*I := by simp [sub_eq_add_neg]
      rw [← he]
      exact hdiag _ (hsmall (t:ℂ) ht' (y:ℂ) hy').1
  have hboth : ∀ x∈Metric.ball (0:ℂ) R,∀ y∈Metric.ball (0:ℂ) R,
      K (x+y*I) (x-y*I)=0 := by
    intro x hx
    apply disk_zero_from_real hR
    · convert hpath I x (-I) x R (fun y hy=>by
        convert hsmall x hx y hy using 1 <;> ring) using 1
      funext y
      congr 1 <;> ring
    · intro y hy
      exact hxzero y hy x hx
  have hlocal : ∀ z∈Metric.ball (0:ℂ) R,∀ t∈Metric.ball (0:ℂ) R,K z t=0 := by
    intro z hz t ht
    let x := (z+t)/2
    let y := (z-t)/(2*I)
    have hx : x∈Metric.ball (0:ℂ) R := by
      rw [mem_ball_zero_iff]
      dsimp [x]
      rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
      exact (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2 ((norm_add_le z t).trans_lt (by convert add_lt_add (hball z hz) (hball t ht) using 1 <;> ring))
    have hy : y∈Metric.ball (0:ℂ) R := by
      rw [mem_ball_zero_iff]
      dsimp [y]
      rw [norm_div,norm_mul,Complex.norm_I,mul_one,show ‖(2:ℂ)‖=2 by norm_num]
      exact (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2 ((norm_sub_le z t).trans_lt (by convert add_lt_add (hball z hz) (hball t ht) using 1 <;> ring))
    have h1 : x+y*I=z := by dsimp [x,y]; field_simp; ring
    have h2 : x-y*I=t := by dsimp [x,y]; field_simp; ring
    simpa [h1,h2] using hboth x hx y hy
  have hfirst : ∀ t∈Metric.ball (0:ℂ) R,∀ z∈unitDisk,K z t=0 := by
    intro t ht
    have ht' : t∈unitDisk := (mem_unitDisk_iff _).2 ((hball t ht).trans (by norm_num [R]))
    have hd : DifferentiableOn ℂ (fun z=>K z t) unitDisk := by
      simpa using hpath 1 0 0 t 1 (fun x hx=>by simpa using And.intro (show x∈unitDisk from hx) ht')
    have hf : (fun z=>K z t)=ᶠ[𝓝 (0:ℂ)] 0 :=
      (show ∀ᶠ x in 𝓝 (0:ℂ),x∈Metric.ball (0:ℂ) R from Metric.ball_mem_nhds _ hR).mono (fun z hz=>hlocal z hz t ht)
    exact fun z hz=>(hd.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self (by norm_num)) hf hz
  intro z hz
  have hd : DifferentiableOn ℂ (fun t=>K z t) unitDisk := by
    simpa using hpath 0 z 1 0 1 (fun x hx=>by simpa using And.intro hz (show x∈unitDisk from hx))
  have hf : (fun t=>K z t)=ᶠ[𝓝 (0:ℂ)] 0 :=
    (show ∀ᶠ x in 𝓝 (0:ℂ),x∈Metric.ball (0:ℂ) R from Metric.ball_mem_nhds _ hR).mono (fun t ht=>hfirst t ht z hz)
  exact fun t ht=>(hd.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0:ℂ) 1).isPreconnected (mem_ball_self (by norm_num)) hf ht

section RealRows
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def rowRieszMap : (E→L[ℂ] ℂ) →SL[starRingEnd ℂ] E :=
  (ContinuousLinearMap.apply ℂ E (1:ℂ)).comp
    (ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] lemma rowRieszMap_apply (T : E→L[ℂ] ℂ) : rowRieszMap T=T.adjoint 1 := rfl

lemma rowRiesz_norm (T : E→L[ℂ] ℂ) : ‖rowRieszMap T‖=‖T‖ := by
  have hu : ‖T.adjoint (1:ℂ)‖ ≤ ‖T.adjoint‖ := by simpa using T.adjoint.le_opNorm (1:ℂ)
  have hd : ‖T.adjoint‖≤‖T.adjoint (1:ℂ)‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro c
    rw [show T.adjoint c = c • T.adjoint (1:ℂ) from by rw [← map_smul]; simp,
      norm_smul,mul_comm]
  rw [rowRieszMap_apply,← ContinuousLinearMap.adjoint.norm_map T]
  exact le_antisymm hu hd

def analyticReverseRiesz (F : ℂ→(E→L[ℂ] ℂ)) (z : ℂ) : E := rowRieszMap (F (conj z))
lemma analyticReverseRiesz_diff {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk) :
    DifferentiableOn ℂ (analyticReverseRiesz F) unitDisk := by
  intro z hz
  have hz' : conj z∈unitDisk := (mem_unitDisk_iff _).2 (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp hz)
  have h := hF.differentiableAt (Metric.isOpen_ball.mem_nhds hz')
  exact (h.comp_semilinear₂ rowRieszMap (starL ℂ (A:=ℂ)).toContinuousLinearMap).differentiableWithinAt

def actualRowKernel (F : ℂ→(E→L[ℂ] ℂ)) (z t : ℂ) : ℂ :=
  F z (analyticReverseRiesz F t)

lemma actualRowKernel_diag (F : ℂ→(E→L[ℂ] ℂ)) (z : ℂ) :
    actualRowKernel F z (conj z)=((‖F z‖^2:ℝ):ℂ) := by
  unfold actualRowKernel analyticReverseRiesz
  rw [starRingEnd_self_apply]
  have h := (F z).adjoint_inner_left (rowRieszMap (F z)) (1:ℂ)
  simp only [← rowRieszMap_apply,RCLike.inner_apply,map_one,mul_one] at h
  rw [← h,inner_self_eq_norm_sq_to_K,rowRiesz_norm]
  push_cast
  rfl

lemma actualRowKernel_path {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (a b c d : ℂ) (R : ℝ)
    (h : ∀ x∈Metric.ball (0:ℂ) R,a*x+b∈unitDisk ∧ c*x+d∈unitDisk) :
    DifferentiableOn ℂ (fun x=>actualRowKernel F (a*x+b) (c*x+d)) (Metric.ball 0 R) := by
  intro x hx
  have h1 := (hF.differentiableAt (Metric.isOpen_ball.mem_nhds (h x hx).1)).comp x
    (show DifferentiableAt ℂ (fun t:ℂ=>a*t+b) x by fun_prop)
  have h2 := ((analyticReverseRiesz_diff hF).differentiableAt
    (Metric.isOpen_ball.mem_nhds (h x hx).2)).comp x
    (show DifferentiableAt ℂ (fun t:ℂ=>c*t+d) x by fun_prop)
  exact (h1.clm_apply h2).differentiableWithinAt

def IsRadialNorm (F : ℂ→(E→L[ℂ] ℂ)) : Prop :=
  ∀ z∈unitDisk,∀ w∈unitDisk, ‖z‖=‖w‖→‖F z‖=‖F w‖

lemma actualRowKernel_rotate {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (φ : ℂ) (hφ : ‖φ‖=1) :
    ∀ z∈unitDisk,∀ t∈unitDisk,
      actualRowKernel F (φ*z) (conj φ*t)=actualRowKernel F z t := by
  have hmem : ∀ x∈unitDisk, φ*x∈unitDisk := by
    intro x hx; apply (mem_unitDisk_iff _).2; rw [norm_mul,hφ,one_mul]; exact (mem_unitDisk_iff _).mp hx
  have hmem' : ∀ x∈unitDisk, conj φ*x∈unitDisk := by
    intro x hx; apply (mem_unitDisk_iff _).2; rw [norm_mul,Complex.norm_conj,hφ,one_mul]; exact (mem_unitDisk_iff _).mp hx
  let K : ℂ→ℂ→ℂ := fun z t=>actualRowKernel F (φ*z) (conj φ*t)-actualRowKernel F z t
  have hpath : ∀ a b c d : ℂ,∀ R : ℝ,
      (∀ x∈Metric.ball (0:ℂ) R,a*x+b∈unitDisk ∧ c*x+d∈unitDisk) →
      DifferentiableOn ℂ (fun x=>K (a*x+b) (c*x+d)) (Metric.ball 0 R) := by
    intro a b c d R h
    have hd := actualRowKernel_path hF (φ*a) (φ*b) (conj φ*c) (conj φ*d) R
      (fun x hx=>by simpa only [mul_add,mul_assoc] using And.intro (hmem _ (h x hx).1) (hmem' _ (h x hx).2))
    exact (by simpa only [K,mul_add,mul_assoc] using hd.sub (actualRowKernel_path hF a b c d R h))
  have hdiag : ∀ z∈unitDisk,K z (conj z)=0 := by
    intro z hz
    unfold K
    rw [← map_mul,actualRowKernel_diag,actualRowKernel_diag,hrad _ (hmem _ hz) _ hz]
    · ring
    · simp [norm_mul,hφ]
  intro z hz t ht
  exact sub_eq_zero.mp (two_variable_polarization_zero K hpath hdiag z hz t ht)

def actualRowCoeff (F : ℂ→(E→L[ℂ] ℂ)) (n : ℕ) : E→L[ℂ] ℂ :=
  (n.factorial:ℂ)⁻¹ • iteratedDeriv n F 0

lemma actualRowCoeff_hasSum {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    {z : ℂ} (hz : z∈unitDisk) :
    HasSum (fun n=>z^n • actualRowCoeff F n) (F z) := by
  convert Complex.hasSum_taylorSeries_on_ball hF hz using 2 with n
  simp only [actualRowCoeff,sub_zero,smul_smul,mul_comm]

lemma rowRieszCoeff_hasSum {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    {t : ℂ} (ht : t∈unitDisk) :
    HasSum (fun n=>t^n • rowRieszMap (actualRowCoeff F n)) (analyticReverseRiesz F t) := by
  have ht' : conj t∈unitDisk := (mem_unitDisk_iff _).2 (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp ht)
  have H := rowRieszMap.hasSum (actualRowCoeff_hasSum hF ht')
  refine H.congr_fun ?_
  intro n
  rw [map_smulₛₗ,map_pow,starRingEnd_self_apply]

lemma row_coeff_rotate {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (φ : ℂ) (hφ : ‖φ‖=1) :
    ∀ n m, φ^n*conj φ^m * actualRowCoeff F n (rowRieszMap (actualRowCoeff F m)) =
      actualRowCoeff F n (rowRieszMap (actualRowCoeff F m)) := by
  let A := actualRowCoeff F
  let B := analyticReverseRiesz F
  have hmem : ∀ x∈unitDisk, φ*x∈unitDisk := by
    intro x hx; apply (mem_unitDisk_iff _).2; rw [norm_mul,hφ,one_mul]; exact (mem_unitDisk_iff _).mp hx
  have hmem' : ∀ x∈unitDisk, conj φ*x∈unitDisk := by
    intro x hx; apply (mem_unitDisk_iff _).2; rw [norm_mul,Complex.norm_conj,hφ,one_mul]; exact (mem_unitDisk_iff _).mp hx
  have hzcoeff : ∀ t∈unitDisk,∀ n,φ^n*A n (B (conj φ*t))=A n (B t) := by
    intro t ht
    have hd := scalar_series_unique (fun n=>φ^n*A n (B (conj φ*t)))
      (fun n=>A n (B t)) (fun z=>F z (B t)) ?_ ?_
    · exact fun n=>congrFun hd n
    · intro z hz
      have H := (ContinuousLinearMap.apply ℂ ℂ (B (conj φ*t))).hasSum
        (actualRowCoeff_hasSum hF (hmem z hz))
      have he := actualRowKernel_rotate hF hrad φ hφ z hz t ht
      change F (φ*z) (B (conj φ*t))=F z (B t) at he
      simp only
      rw [← he]
      apply H.congr_fun
      intro n
      change (φ^n*A n (B (conj φ*t)))*z^n = ((φ*z)^n • A n) (B (conj φ*t))
      rw [ContinuousLinearMap.smul_apply,smul_eq_mul,mul_pow]; ring
    · intro z hz
      have H := (ContinuousLinearMap.apply ℂ ℂ (B t)).hasSum (actualRowCoeff_hasSum hF hz)
      apply H.congr_fun
      intro n
      change A n (B t)*z^n=(z^n • A n) (B t)
      simp [mul_comm,smul_eq_mul]
  intro n m
  have hd := scalar_series_unique (fun m=>φ^n*conj φ^m*A n (rowRieszMap (A m)))
    (fun m=>A n (rowRieszMap (A m))) (fun t=>A n (B t)) ?_ ?_
  · exact congrFun hd m
  · intro t ht
    have H := ((A n).hasSum (rowRieszCoeff_hasSum hF (hmem' t ht))).mul_left (φ^n)
    simp only
    rw [← hzcoeff t ht n]
    apply H.congr_fun
    intro j
    change (φ^n*conj φ^j*A n (rowRieszMap (A j)))*t^j =
      φ^n*A n ((conj φ*t)^j • rowRieszMap (A j))
    rw [map_smul,smul_eq_mul,mul_pow]; ring
  · intro t ht
    apply ((A n).hasSum (rowRieszCoeff_hasSum hF ht)).congr_fun
    intro j
    rw [map_smul,smul_eq_mul,mul_comm]

lemma exists_phase_power_distinct (n m : ℕ) (hnm : n≠m) :
    ∃ φ : ℂ,‖φ‖=1 ∧ φ^n≠φ^m := by
  wlog h : n<m generalizing n m
  · obtain ⟨φ,hφ,hp⟩ := this m n (Ne.symm hnm) (by omega)
    exact ⟨φ,hφ,Ne.symm hp⟩
  let k := m-n
  have hk : k>0 := by omega
  let θ : ℝ := Real.pi/k
  let φ := Complex.exp ((θ:ℂ)*I)
  have hφ : ‖φ‖=1 := by simp [φ,Complex.norm_exp]
  have hpow : φ^k=(-1:ℂ) := by
    unfold φ
    rw [← Complex.exp_nat_mul,show (k:ℂ)*((θ:ℂ)*I)=(Real.pi:ℂ)*I from by
      have hk' : (k:ℂ)≠0 := by exact_mod_cast (ne_of_gt hk)
      push_cast [θ]
      field_simp]
    exact Complex.exp_pi_mul_I
  refine ⟨φ,hφ,?_⟩
  intro he
  have hp : φ^m= -φ^n := by
    rw [show m=n+k by omega,pow_add,hpow,mul_neg_one]
  have hz : φ^n≠0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  rw [hp] at he
  exact hz (by linear_combination he/2)

lemma radial_coeff_orthogonal {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) {n m : ℕ} (hnm : n≠m) :
    actualRowCoeff F n (rowRieszMap (actualRowCoeff F m))=0 := by
  obtain ⟨φ,hφ,hd⟩ := exists_phase_power_distinct n m hnm
  have hrot := row_coeff_rotate hF hrad φ hφ n m
  have hmul : φ^m*conj φ^m=1 := by rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hφ]; norm_num
  have hne : φ^n*conj φ^m≠1 := by
    intro h
    have he : φ^n=φ^m := by linear_combination φ^m*h - φ^n*hmul
    exact hd he
  have hh : (φ^n*conj φ^m-1)*actualRowCoeff F n (rowRieszMap (actualRowCoeff F m))=0 := by
    linear_combination hrot
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hne)
def radialWeights (F : ℂ→(E→L[ℂ] ℂ)) : ℕ→ℝ := fun n=>‖actualRowCoeff F n‖^2

lemma row_coeff_diagonal (F : ℂ→(E→L[ℂ] ℂ)) (n : ℕ) :
    actualRowCoeff F n (rowRieszMap (actualRowCoeff F n))= (radialWeights F n:ℂ) := by
  let T := actualRowCoeff F n
  have h := T.adjoint_inner_left (rowRieszMap T) (1:ℂ)
  simp only [← rowRieszMap_apply,RCLike.inner_apply,map_one,mul_one] at h
  rw [← h,inner_self_eq_norm_sq_to_K,rowRiesz_norm]
  simp [radialWeights,T,Complex.ofReal_pow]

lemma radial_row_coeff_eval {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) {t : ℂ} (ht : t∈unitDisk) (n : ℕ) :
    actualRowCoeff F n (analyticReverseRiesz F t)=
      (radialWeights F n:ℂ)*t^n := by
  let A := actualRowCoeff F
  let w := radialWeights F
  have H := (A n).hasSum (rowRieszCoeff_hasSum hF ht)
  have H' : HasSum (fun m=>if m=n then (w n:ℂ)*t^n else 0) ((w n:ℂ)*t^n) := hasSum_ite_eq n _
  have he : ∀ m : ℕ, (A n) (t^m • rowRieszMap (A m)) =
      if m=n then (w n:ℂ)*t^n else 0 := by
    intro m
    rw [map_smul,smul_eq_mul]
    by_cases hm : m=n
    · subst m; simp only [if_pos rfl,if_true,A,w,row_coeff_diagonal,mul_comm]
    · rw [if_neg hm,radial_coeff_orthogonal hF hrad (Ne.symm hm),mul_zero]
  exact H.unique (H'.congr_fun he)

lemma actual_radial_kernel_hasSum {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) {z t : ℂ} (hz : z∈unitDisk) (ht : t∈unitDisk) :
    HasSum (fun n=>(radialWeights F n:ℂ)*(z*t)^n) (actualRowKernel F z t) := by
  have H := (ContinuousLinearMap.apply ℂ ℂ (analyticReverseRiesz F t)).hasSum
    (actualRowCoeff_hasSum hF hz)
  refine H.congr_fun ?_
  intro n
  change (radialWeights F n:ℂ)*(z*t)^n=(z^n • actualRowCoeff F n) (analyticReverseRiesz F t)
  rw [ContinuousLinearMap.smul_apply,smul_eq_mul,radial_row_coeff_eval hF hrad ht,mul_pow]
  ring

lemma actual_radial_profile_hasSum {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) {z : ℂ} (hz : z∈unitDisk) :
    HasSum (fun n=>radialWeights F n * ‖z‖^(2*n)) (‖F z‖^2) := by
  have hz' : conj z∈unitDisk := (mem_unitDisk_iff _).2
    (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp hz)
  have H := actual_radial_kernel_hasSum hF hrad hz hz'
  rw [actualRowKernel_diag] at H
  apply Complex.hasSum_ofReal.mp
  refine H.congr_fun ?_
  intro n
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_mul,Complex.ofReal_pow,pow_mul,
    Complex.ofReal_pow]

theorem radial_weight_sum {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (hbound : ∀ z∈unitDisk,‖F z‖≤1) :
    Summable (radialWeights F) ∧ ∑' n,radialWeights F n≤1 := by
  let w := radialWeights F
  have hw : ∀ n,0≤w n := fun n=>sq_nonneg _
  have hfin : ∀ N, ∑ n∈range N,w n≤1 := by
    intro N
    have hR : ∀ r : ℝ,0≤r → r<1 → ∑ n∈range N,w n*r^(2*n)≤1 := by
      intro r hr0 hr1
      have hz : (r:ℂ)∈unitDisk := (mem_unitDisk_iff _).2 (by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0])
      have H := actual_radial_profile_hasSum hF hrad hz
      have H' := H.summable.sum_le_tsum (range N) (fun n _=>mul_nonneg (hw n) (pow_nonneg (norm_nonneg _) _))
      rw [H.tsum_eq] at H'
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr0] at H'
      exact H'.trans (by nlinarith [norm_nonneg (F (r:ℂ)),hbound (r:ℂ) hz])
    let r : ℕ→ℝ := fun k=>1-(1/2:ℝ)^k
    have ht : Tendsto r atTop (𝓝 1) := by
      have H := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)
      simpa [r] using tendsto_const_nhds.sub H
    let P : ℝ→ℝ := fun x=>∑ n∈range N,w n*x^(2*n)
    have hP : Continuous P := by unfold P; fun_prop
    have hh : Tendsto (P ∘ r) atTop (𝓝 (P 1)) := hP.continuousAt.tendsto.comp ht
    have hre : ∀ k, (P ∘ r) k≤1 := by
      intro k
      apply hR
      · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
      · exact sub_lt_self _ (pow_pos (by norm_num) _)
    simpa [P] using le_of_tendsto hh (Eventually.of_forall hre)
  exact ⟨summable_of_sum_range_le hw hfin,Real.tsum_le_of_sum_range_le hw hfin⟩

/-- The complete positive radial-row assertion of manuscript §6: actual Hilbert
operator rows, not a coefficient interface. The norm bound 17 strengthens 20.
No separability needed. -/
theorem paper_radial_row_theorem {F : ℂ→(E→L[ℂ] ℂ)} (hF : DifferentiableOn ℂ F unitDisk)
    (hrad : IsRadialNorm F) (hbound : ∀ z∈unitDisk,‖F z‖≤1)
    {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ unitDisk)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤‖F z‖^2) :
    ∃ G : ℂ→E,DifferentiableOn ℂ G unitDisk ∧ (∀ z∈unitDisk,‖G z‖≤17) ∧
      ∀ z∈unitDisk,F z (G z)=τ z := by
  let w := radialWeights F
  obtain ⟨hws,htotal⟩ := radial_weight_sum hF hrad hbound
  apply actual_radial_profile_factorization F hτ w (fun n=>sq_nonneg _) hws htotal
  · intro z hz
    rw [radialProfile,(actual_radial_profile_hasSum hF hrad hz).tsum_eq]
    exact hgate z hz
  · intro i j
    have ht : conj j.1∈unitDisk := (mem_unitDisk_iff _).2
      (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp j.prop)
    have H := (actual_radial_kernel_hasSum hF hrad i.prop ht).tsum_eq
    simpa [actualRowKernel,analyticReverseRiesz,diskCross] using H.symm

end RealRows

end
end R427
