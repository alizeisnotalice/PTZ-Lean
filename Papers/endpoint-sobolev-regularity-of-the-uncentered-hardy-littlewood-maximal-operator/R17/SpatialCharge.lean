import R17.RefinementDefect

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {P Q E:Type*} [Fintype P] [Fintype Q] [DecidableEq P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact weighted fiber sum bound for a finite spatial parent association
with bounded multiplicity. -/
theorem parentMultiplicity_bound (p:Q→P) (D:P→ℝ) (N:ℕ)
    (hD:∀p,0≤D p) (hN:∀a,(univ.filter fun q=>p q=a).card≤N):
    (∑ q,D (p q))≤(N:ℝ)*∑ a,D a := by
  have he : (∑ q,D (p q))=∑ a,∑q∈univ.filter (fun q=>p q=a),D a := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [sum_ite_eq]
    simp
  rw [he,mul_sum]
  apply sum_le_sum
  intro a ha
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN a) (hD a)

/-- Source §4 spatial direction charge: each comparison chooses an
actual no-smaller cell sharing a parent with both interpolation weights
bounded below. With bounded parent multiplicity, the entire angular
charge is paid by the true global mass defect; no pairwise angle cost
is double-counted without a factor. -/
theorem spatial_direction_charge (w:P→Q→ℝ) (a:Q→ℝ) (θ:Q→E)
    (A:P→ℝ) (θp:P→E) (p:Q→P) (v:Q→Q) (N:ℕ) {c:ℝ}
    (hc:0<c) (hw:∀p q,0≤w p q) (ha:∀q,0≤a q)
    (hunit:∀q,‖θ q‖=1) (hunitp:∀p,‖θp p‖=1)
    (hvec:∀p,(∑q,(w p q*a q) • θ q)=A p • θp p)
    (hcol:∀q,∑p,w p q=1)
    (hlarge:∀q,a q≤a (v q))
    (h1:∀q,c≤w (p q) q) (h2:∀q,c≤w (p q) (v q))
    (hmul:∀a,(univ.filter fun q=>p q=a).card≤N):
    (∑ q,a q*‖θ (v q)-θ q‖^2)≤
      (8*(N:ℝ)/c)*((∑q,a q)-(∑p,A p)) := by
  let Δ:P→ℝ:=fun p=>∑q,w p q*a q*‖θ q-θp p‖^2
  have hΔ(p:P):0≤Δ p:=
    sum_nonneg fun q _=>mul_nonneg (mul_nonneg (hw p q) (ha q)) (sq_nonneg _)
  have hq(q:Q):a q*‖θ (v q)-θ q‖^2≤(4/c)*Δ (p q):=by
    have H:=direction_pair_charge (ha q) (hlarge q) hc.le (h1 q) (h2 q)
      (θ q) (θ (v q)) (θp (p q))
    have hD1:w (p q) q*a q*‖θ q-θp (p q)‖^2≤Δ (p q):=
      single_le_sum (fun z _=>mul_nonneg (mul_nonneg (hw (p q) z) (ha z)) (sq_nonneg ‖θ z-θp (p q)‖)) (mem_univ q)
    have hD2:w (p q) (v q)*a (v q)*‖θ (v q)-θp (p q)‖^2≤Δ (p q):=
      single_le_sum (fun z _=>mul_nonneg (mul_nonneg (hw (p q) z) (ha z)) (sq_nonneg ‖θ z-θp (p q)‖)) (mem_univ (v q))
    rw [norm_sub_rev] at H
    have hB : c*(a q*‖θ (v q)-θ q‖^2)≤4*Δ (p q):=by nlinarith
    rw [show (4/c)*Δ (p q)=4*Δ (p q)/c by ring]
    exact (le_div_iff₀ hc).mpr (by linarith)
  have H0 := sum_le_sum (s:=(univ:Finset Q)) (fun q _=>hq q)
  rw [←mul_sum] at H0
  have H1:=parentMultiplicity_bound p Δ N hΔ hmul
  have H2:=mul_le_mul_of_nonneg_left H1 (div_nonneg (by norm_num :0≤(4:ℝ)) hc.le)
  have Hdef:=global_refinement_defect w a θ A θp hcol hunit hunitp hvec
  change (∑q,a q)-(∑p,A p)=(1/2:ℝ)*∑p,Δ p at Hdef
  refine H0.trans (H2.trans_eq ?_)
  rw [Hdef]
  ring

end
end R17
