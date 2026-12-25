import R210.ActualRotatingMax
import R210.BoundaryLayer
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

lemma frequencyComplex_norm (ξ:Plane):‖frequencyComplex ξ‖=‖ξ‖:=by
  have h1:‖frequencyComplex ξ‖^2=(ξ 0)^2+(ξ 1)^2:=by
    rw [Complex.sq_norm];simp [frequencyComplex,Complex.normSq_apply,pow_two]
  have h2:‖ξ‖^2=(ξ 0)^2+(ξ 1)^2:=by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two];simp [Real.norm_eq_abs,sq_abs]
  nlinarith [norm_nonneg (frequencyComplex ξ),norm_nonneg ξ]

def apothem (N:ℕ):ℝ:=Real.cos (Real.pi/(N:ℝ))
def angleStep (N:ℕ):ℝ:=2*Real.pi/(N:ℝ)
def normalAngle (N:ℕ) (α:ℝ) (j:ℤ):ℝ:=α+angleStep N*(j:ℝ)
def polygon (N:ℕ) (α:ℝ):Set Plane:={ξ|∀ j:ℤ,coord (normalAngle N α j) ξ≤apothem N}

lemma apothem_pos {N:ℕ} (hN:3≤N):0 < apothem N:=by
  have hn:0<(N:ℝ):=by exact_mod_cast (by omega:0 < N)
  have hnt:2<(N:ℝ):=by exact_mod_cast (by omega:2<N)
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have H:0≤Real.pi/(N:ℝ):=by positivity
    linarith [Real.pi_pos]
  · rw [div_lt_iff₀ hn]
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hnt)]

lemma apothem_le_one (N:ℕ):apothem N≤1:=Real.cos_le_one _
lemma angleStep_pos {N:ℕ} (hN:0 < N):0 < angleStep N:=by unfold angleStep;positivity

lemma nearest_normal {N:ℕ} (hN:0 < N) (α t:ℝ):
    ∃ j:ℤ,|t-normalAngle N α j|≤Real.pi/(N:ℝ):=by
  let a:ℝ:=angleStep N
  have ha:0 < a:=angleStep_pos hN
  let u:ℝ:=(t-α)/a
  let j:ℤ:=⌊u+1/2⌋
  have h1:=Int.floor_le (u+1/2)
  have h2:=Int.lt_floor_add_one (u+1/2)
  change (j:ℝ)≤u+1/2 at h1
  change u+1/2<(j:ℝ)+1 at h2
  have H:|u-(j:ℝ)|≤1/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨j,?_⟩
  have E:t-normalAngle N α j=a*(u-(j:ℝ)):=by
    unfold normalAngle
    change t-(α+a*(j:ℝ))=a*(u-(j:ℝ))
    unfold u
    field_simp [ha.ne'];ring
  rw [E,abs_mul,abs_of_pos ha]
  have E':a*(1/2)=Real.pi/(N:ℝ):=by unfold a angleStep;ring
  exact (mul_le_mul_of_nonneg_left H ha.le).trans_eq E'

lemma coord_abs_le_norm (θ:ℝ) (ξ:Plane):|coord θ ξ|≤‖ξ‖:=by
  have H:=coord_tac_sq θ ξ
  nlinarith [sq_nonneg (tac θ ξ),sq_abs (coord θ ξ),norm_nonneg ξ,abs_nonneg (coord θ ξ)]

lemma polygon_closed (N:ℕ) (α:ℝ):IsClosed (polygon N α):=by
  have H:polygon N α=⋂ j:ℤ,{ξ:Plane|coord (normalAngle N α j) ξ≤apothem N}:=by ext ξ;simp [polygon]
  rw [H]
  exact isClosed_iInter (fun j=>isClosed_le (coord_continuous _) continuous_const)

lemma polygon_convex (N:ℕ) (α:ℝ):Convex ℝ (polygon N α):=by
  intro x hx y hy a b ha hb hab j
  have hx':coord (normalAngle N α j) x≤apothem N:=hx j
  have hy':coord (normalAngle N α j) y≤apothem N:=hy j
  have E:coord (normalAngle N α j) (a•x+b•y)=a*coord (normalAngle N α j) x+b*coord (normalAngle N α j) y:=by
    unfold coord;simp [PiLp.add_apply,PiLp.smul_apply];ring
  rw [E]
  calc
    _ ≤ a*apothem N+b*apothem N:=add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    _ = _:=by rw [←add_mul,hab,one_mul]

theorem inner_disk_subset (N:ℕ) (α:ℝ):closedBall (0:Plane) (apothem N)⊆polygon N α:=by
  intro ξ hξ j
  simp only [mem_closedBall,dist_zero_right] at hξ
  exact (le_abs_self _).trans ((coord_abs_le_norm _ _).trans hξ)

theorem polygon_subset_disk {N:ℕ} (hN:3≤N) (α:ℝ):polygon N α⊆closedBall (0:Plane) 1:=by
  intro ξ hx
  have hn:0 < N:=by omega
  obtain ⟨j,hj⟩:=nearest_normal hn α (frequencyComplex ξ).arg
  have hA:=apothem_pos hN
  have hp:=Real.pi_pos
  have hn':0<(N:ℝ):=by exact_mod_cast hn
  have hP:Real.pi/(N:ℝ)≤Real.pi:=by rw [div_le_iff₀ hn'];nlinarith [show (1:ℝ)≤N by exact_mod_cast (by omega:1≤N)]
  have hcos:apothem N≤Real.cos (normalAngle N α j-(frequencyComplex ξ).arg):=by
    unfold apothem
    have H:|normalAngle N α j-(frequencyComplex ξ).arg|≤Real.pi/(N:ℝ):=by rwa [abs_sub_comm]
    have G:=Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _,H.trans hP⟩ ⟨by positivity,hP⟩ H
    rwa [Real.cos_abs] at G
  have H:=hx j
  rw [coord_cos,frequencyComplex_norm] at H
  have H1:‖ξ‖*apothem N≤apothem N:=(mul_le_mul_of_nonneg_left hcos (norm_nonneg _)).trans H
  rw [mem_closedBall,dist_zero_right]
  by_contra! hbad
  nlinarith [mul_pos (sub_pos.mpr hbad) hA]

lemma polygon_compact {N:ℕ} (hN:3≤N) (α:ℝ):IsCompact (polygon N α):=
  (isCompact_closedBall _ _).of_isClosed_subset (polygon_closed N α) (polygon_subset_disk hN α)

lemma coord_periodic (θ:ℝ) (j:ℤ) (ξ:Plane):coord (θ+j*(2*Real.pi)) ξ=coord θ ξ:=by
  unfold coord
  rw [Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

lemma normalAngle_mod {N:ℕ} (hN:0 < N) (α:ℝ) (j:ℤ):
    normalAngle N α j=normalAngle N α (j%(N:ℤ))+(j/(N:ℤ):ℤ)*(2*Real.pi):=by
  have h:=Int.emod_add_ediv j (N:ℤ)
  have hreal:((j%(N:ℤ):ℤ):ℝ)+(N:ℝ)*((j/(N:ℤ):ℤ):ℝ)=(j:ℝ):=by exact_mod_cast h
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  unfold normalAngle angleStep
  field_simp [hn.ne']
  linear_combination -(2*Real.pi)*hreal

lemma polygon_finite {N:ℕ} (hN:0 < N) (α:ℝ):
    polygon N α={ξ|∀ j:Fin N,coord (normalAngle N α j.val) ξ≤apothem N}:=by
  ext ξ
  constructor
  · exact fun h j=>h _
  · intro h j
    let k:=j%(N:ℤ)
    have hn:0<(N:ℤ):=by exact_mod_cast hN
    have hk0:0≤k:=Int.emod_nonneg _ hn.ne'
    have hk:k<(N:ℤ):=Int.emod_lt_of_pos _ hn
    let i:Fin N:=⟨k.toNat,by exact_mod_cast (Int.toNat_lt (by omega)).mpr hk⟩
    have he:(i.val:ℤ)=k:=Int.toNat_of_nonneg hk0
    have H:=h i
    rw [he] at H
    rw [normalAngle_mod hN α j,coord_periodic]
    exact H

def polygonSymbol (N:ℕ) (α:ℝ):Symbol:=⟨(polygon N α).indicator (fun _=>1),
    measurable_const.indicator (polygon_closed N α).measurableSet,
    ⟨1,fun ξ=>by by_cases h:ξ∈polygon N α;simp [h];simp [h]⟩⟩

lemma polygonSymbol_compact {N:ℕ} (hN:3≤N) (α:ℝ):CompactFrequency (polygonSymbol N α):=
  ⟨1,fun ξ hξ=>by change (polygon N α).indicator (fun _=> (1:ℂ)) ξ=0; exact Set.indicator_of_notMem (fun h=>hξ (polygon_subset_disk hN α h)) _⟩

end
end R210.Actual
