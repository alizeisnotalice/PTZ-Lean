import R157.CoronaCompactRowFactors
import R157.AnalyticCompactMatrixInverse
import R157.CoronaBoundaryMatrixReceiver
namespace R157
open Real
open Set Filter Metric Complex MeasureTheory Matrix
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 750000
local instance coronaMatPolyPeriodPos:Fact (0<2*Real.pi):=⟨by positivity⟩
variable {m n l:ℕ}

abbrev CoronaEntryAnalytic {m n:ℕ}(K:Set ℂ)(P:ℂ→Matrix (Fin m) (Fin n) ℂ):Prop:=
  EntryAnalytic K P
lemma corona_entry_analytic_const {m n:ℕ}(K:Set ℂ)(P:Matrix (Fin m) (Fin n) ℂ):
    CoronaEntryAnalytic K (fun _=>P):=entryAnalytic_const K P
lemma corona_entry_analytic_mul {m n p:ℕ}{K:Set ℂ}{P:ℂ→Matrix (Fin m) (Fin n) ℂ}
    {Q:ℂ→Matrix (Fin n) (Fin p) ℂ}(hP:CoronaEntryAnalytic K P)(hQ:CoronaEntryAnalytic K Q):
    CoronaEntryAnalytic K (fun z=>P z*Q z):=entryAnalytic_mul hP hQ
lemma corona_entry_analytic_det {m:ℕ}{K:Set ℂ}{P:ℂ→Matrix (Fin m) (Fin m) ℂ}
    (hP:CoronaEntryAnalytic K P):AnalyticOnNhd ℂ (fun z=>(P z).det) K:=entryAnalytic_det hP
lemma corona_entry_analytic_adj {m:ℕ}{K:Set ℂ}{P:ℂ→Matrix (Fin m) (Fin m) ℂ}
    (hP:CoronaEntryAnalytic K P):CoronaEntryAnalytic K (fun z=>Matrix.adjugate (P z)):=
  entryAnalytic_adj hP

/-- Full actual H² polynomial preimages for a finite analytic matrix
row near the disk, given constant determinant tests with a uniform
gap. All constants are uniform in the degree of the input and depend
only on finite channel counts and the compact-value test bounds.
No Corona theorem or assumed multiplier inverse appears. -/
theorem corona_actual_matrix_polynomial_solve {R:ℝ}(hR:1<R)
    (P:ℂ→Matrix (Fin m) (Fin n) ℂ)(hP:CoronaEntryAnalytic (ball 0 R) P)
    (Q:Fin l→Matrix (Fin n) (Fin m) ℂ)
    (δ CP C:ℝ)(hδ:0<δ)(hCP:0≤CP)(hC:0<C)
    (hGap:∀z∈ball (0:ℂ) R,δ≤∑i:Fin l,‖(P z*Q i).det‖^2)
    (hPb:∀t s z,z∈closedBall (0:ℂ) 1→‖P z t s‖≤CP)
    (hDb:∀i z,z∈closedBall (0:ℂ) 1→‖(P z*Q i).det‖≤C)
    (hUb:∀i z,z∈closedBall (0:ℂ) 1→∀s t,‖(Q i*Matrix.adjugate (P z*Q i)) s t‖≤C)
    (A:Fin m→Fin n→ℕ→ℂ)(ha:∀t s,Summable (fun j=>‖A t s j‖))
    (hA:∀t s,EqOn (fun z=>P z t s) (fun z=>∑'j,A t s j*z^j) (closedBall 0 1))
    (y:Fin m→CoronaHardySeq)(N:ℕ):
    ∃x:Fin n→CoronaHardySeq,
      (∀t k,∑s:Fin n,∑j∈Finset.range (k+1),A t s j*x s (k-j)=coronaPolynomialSeq (y t) N k)∧
      (∀s,‖x s‖≤(l:ℝ)*C*(C*δ⁻¹+(l:ℝ)*C*coronaCorrectionC l C δ⁻¹)*
        ∑t:Fin m,‖coronaPolynomialSeq (y t) N‖):=by
  classical
  let d:=fun i:Fin l=>fun z:ℂ=>(P z*Q i).det
  let U:=fun i:Fin l=>fun z:ℂ=>Q i*Matrix.adjugate (P z*Q i)
  let K:=δ⁻¹
  let E:=C*K+(l:ℝ)*C*coronaCorrectionC l C K
  have hK:0≤K:=inv_nonneg.mpr hδ.le
  have hE:0≤E:=by
    have H:=coronaCorrectionC_nonneg l hC.le hK
    unfold E;positivity
  have hSub:closedBall (0:ℂ) 1⊆ball 0 R:=closedBall_subset_ball hR
  have hd:∀i,AnalyticOnNhd ℂ (d i) (ball 0 R):=fun i=>
    corona_entry_analytic_det (corona_entry_analytic_mul hP (corona_entry_analytic_const _ _))
  have hU:∀i,CoronaEntryAnalytic (ball 0 R) (U i):=fun i=>
    corona_entry_analytic_mul (corona_entry_analytic_const _ _) (corona_entry_analytic_adj
      (corona_entry_analytic_mul hP (corona_entry_analytic_const _ _)))
  have hDen:∀z∈ball (0:ℂ) R,coronaDenominator d z≠0:=by
    intro z hz
    rw [coronaDenominator_real]
    exact Complex.ofReal_ne_zero.mpr ((hδ.trans_le (hGap z hz)).ne')
  have hInv:∀z∈closedBall (0:ℂ) 1,‖(coronaDenominator d z)⁻¹‖≤K:=by
    intro z hz
    rw [coronaDenominator_real,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact inv_le_inv₀ (hδ.trans_le (hGap z (hSub hz))) hδ |>.mpr (hGap z (hSub hz))
  obtain ⟨ad,had⟩:=Classical.skolem.mp (fun i=>corona_actual_analytic_coeffs hR (hd i))
  obtain ⟨au,hau⟩:=Classical.skolem.mp (fun i=>Classical.skolem.mp (fun s=>Classical.skolem.mp
    (fun t=>corona_actual_analytic_coeffs hR (hU i s t))))
  obtain ⟨b,hb⟩:=Classical.skolem.mp (fun t=>actual_scalar_Hardy_polynomial_solve hR d hd
    hDen C K hC.le hK hDb hInv ad (fun i=>(had i).1) (fun i=>(had i).2.2.1) (y t) N)
  let p:=fun t=>coronaPolynomialSeq (y t) N
  let H:=fun t=>coronaPositiveBoundary (p t)
  let P_B:=fun t s=>coronaAnalyticBoundary ((hP t s).continuousOn.mono hSub) CP hCP (hPb t s)
  let d_B:=fun i=>coronaAnalyticBoundary ((hd i).continuousOn.mono hSub) C hC.le (hDb i)
  let U_B:=fun i s t=>coronaAnalyticBoundary ((hU i s t).continuousOn.mono hSub) C hC.le
    (fun z hz=>hUb i z hz s t)
  have hRows:∀t,∑i:Fin l,coronaBoundaryCLM (d_B i) (coronaPositiveBoundary (b t i))=H t:=by
    intro t
    exact corona_row_actual_boundary_eq d (fun i=>(hd i).continuousOn.mono hSub) C hC.le
      hDb ad (fun i=>(had i).1) (fun i=>(had i).2.2.1) (b t) (p t) (hb t).1
  obtain ⟨v,hv⟩:=Classical.skolem.mp (fun i=>Classical.skolem.mp (fun s=>Classical.skolem.mp
    (fun t=>corona_actual_positive_multiplier ((hU i s t).continuousOn.mono hSub) C hC.le
      (fun z hz=>hUb i z hz s t) (au i s t) (hau i s t).1 (hau i s t).2.2.1 (b t i))))
  let x:=fun s:Fin n=>∑i:Fin l,∑t:Fin m,v i s t
  have hX:∀s,coronaPositiveBoundary (x s)=∑i:Fin l,∑t:Fin m,
      coronaBoundaryCLM (U_B i s t) (coronaPositiveBoundary (b t i)):=by
    intro s
    unfold x
    simp only [coronaPositiveBoundary_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro t ht
    exact (hv i s t).1
  have hFact:∀ᵐz∂coronaHaar,∀i:Fin l,∀t u:Fin m,
      ∑s:Fin n,(P_B t s).val z*(U_B i s u).val z=
        if t=u then (d_B i).val z else 0:=by
    filter_upwards [] with z i t u
    let w:=coronaCirclePoint z
    have H':P w*U i w=d i w•(1:Matrix (Fin m) (Fin m) ℂ):=by
      unfold U d
      rw [←Matrix.mul_assoc,Matrix.mul_adjugate]
    have H'' := congrArg (fun A:Matrix (Fin m) (Fin m) ℂ=>A t u) H'
    change (P w*U i w) t u=(d i w •(1:Matrix (Fin m) (Fin m) ℂ)) t u at H''
    rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] at H''
    by_cases ht:t=u<;> simp [ht] at H'' ⊢
    all_goals exact H''
  have hMat:=corona_boundary_matrix_receiver P_B U_B d_B
    (fun i t=>coronaPositiveBoundary (b t i)) H hFact hRows
  have hEqB:∀t:Fin m,∑s:Fin n,coronaBoundaryCLM (P_B t s) (coronaPositiveBoundary (x s))=H t:=by
    intro t
    simp_rw [hX]
    exact hMat t
  refine ⟨x,?_ ,?_⟩
  · intro t k
    have H':=congrArg (fun G:CoronaL2=>coronaFourierBasis.repr G (k:ℤ)) (hEqB t)
    rw [map_sum,lp.coeFn_sum,Finset.sum_apply] at H'
    have HE:∀s:Fin n,coronaFourierBasis.repr
        (coronaBoundaryCLM (P_B t s) (coronaPositiveBoundary (x s))) (k:ℤ)=
        ∑j∈Finset.range (k+1),A t s j*x s (k-j):=by
      intro s
      rw [show coronaFourierBasis.repr _ _=fourierCoeff
          (coronaBoundaryCLM (P_B t s) (coronaPositiveBoundary (x s))) (k:ℤ)
          from fourierBasis_repr _ _]
      exact corona_positive_product_coefficient ((hP t s).continuousOn.mono hSub) CP hCP
        (hPb t s) (A t s) (ha t s) (hA t s) (x s) k
    simp_rw [HE] at H'
    have HH:coronaFourierBasis.repr (H t) (k:ℤ)=p t k:=
      (fourierBasis_repr _ _).trans (coronaPositiveBoundary_coefficient _ _)
    exact H'.trans HH
  · intro s
    have hV:∀i t,‖v i s t‖≤C*(E*‖p t‖):=fun i t=>(hv i s t).2.2.trans
      (mul_le_mul_of_nonneg_left ((hb t).2 i) hC.le)
    unfold x
    refine (norm_sum_le _ _).trans ?_
    have H':(∑i:Fin l,‖∑t:Fin m,v i s t‖)≤∑i:Fin l,∑t:Fin m,C*(E*‖p t‖):=
      Finset.sum_le_sum (fun i _=>(norm_sum_le _ _).trans (Finset.sum_le_sum (fun t _=>hV i t)))
    refine H'.trans_eq ?_
    simp only [←mul_assoc,←Finset.mul_sum,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,E,K]
    ring
end
end R157
