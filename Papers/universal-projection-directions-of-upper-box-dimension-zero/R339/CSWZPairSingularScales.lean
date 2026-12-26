import R339.CSWZPairActual
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory Metric Set
open scoped Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma centralAt_snap_margin {d L i:ℕ}{x:Param d}(h:centralAt L i x)(a:Fin d):
    baseScale L i/4  ≤  x a-(snap (baseScale L i) x) a ∧
      x a-(snap (baseScale L i) x) a  <  3*baseScale L i/4  :=  by
  let s := baseScale L i
  have hs:0 < s := baseScale_pos _ _
  have H := h a
  change (1:ℝ)/4 ≤ Int.fract (x a/s)∧Int.fract (x a/s) < 3/4 at H
  have he:Int.fract (x a/s)*s=x a-(snap s x) a := by
    unfold snap gridCenter gridIndex
    have hF:Int.fract (x a/s)=x a/s-(⌊x a/s⌋:ℝ) := by linarith [Int.fract_add_floor (x a/s)]
    rw [hF]
    field_simp [hs.ne'] <;> ring
  change s/4  ≤  x a-(snap s x) a∧x a-(snap s x) a < 3*s/4
  rw [←he]
  constructor <;> nlinarith [(mul_le_mul_of_nonneg_right H.1 hs.le),mul_lt_mul_of_pos_right H.2 hs]

lemma centralAt_same_parent {d L i:ℕ}{x y:Param d}
    (h:centralAt L i x)(hD:dist y x  <  baseScale L i/4):
    snap (baseScale L i) y=snap (baseScale L i) x := by
  let s := baseScale L i
  let u := gridIndex s x
  have hs:0 < s := baseScale_pos _ _
  have hY:y∈gridCell s u := by
    intro a
    have H := centralAt_snap_margin h a
    change s/4  ≤  x a-(gridCenter s u) a∧x a-(gridCenter s u) a < 3*s/4 at H
    have hDist := dist_le_pi_dist y x a
    rw [Real.dist_eq] at hDist
    have hC := abs_lt.mp (hDist.trans_lt hD)
    change (u a:ℝ)*s ≤ y a∧y a < ((u a:ℝ)+1)*s
    change s/4 ≤ x a-(u a:ℝ)*s∧x a-(u a:ℝ)*s < 3*s/4 at H
    constructor <;> linarith [H.1,H.2,hC.1,hC.2]
  have he: gridIndex s y=u := (gridCell_iff hs _ _).mp hY
  change gridCenter s (gridIndex s y)=gridCenter s u
  rw [he]

lemma inner_frame_scalarDot {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(e:E)(x:Param d):
    inner ℝ e (framePoint b x)=scalarDot (fun i=>basisCoord b i e) x := by
  have H := b.sum_repr (framePoint b x)
  have H2:∑i:Fin d,x i•b i=framePoint b x := by simpa [←basisCoord_repr,framePoint_coord] using H
  rw [←H2,inner_sum]
  unfold scalarDot
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right]
  change x i * inner ℝ e (b i)=inner ℝ (b i) e*x i
  rw [real_inner_comm e (b i),mul_comm]

lemma frame_normal_coordinates_nonzero {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E){e:E}(he:‖e‖=1):
    (fun i:Fin d=>basisCoord b i e)≠(0:Param d) := by
  intro H
  have H':e=framePoint b 0 := by calc
      _=framePoint b (fun i:Fin d=>basisCoord b i e) := (framePoint_coord_inverse b e).symm
      _=_ := congrArg (framePoint b) H
  rw [H',framePoint_zero,norm_zero] at he
  norm_num at he

lemma scalarDot_translate {d:ℕ}(v x t:Param d):
    scalarDot v (x+t)=scalarDot v x+scalarDot v t := by
  unfold scalarDot
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

/-- An actual central parent with all occupied child cubes
meeting one real hyperplane produces an actual singular
dyadic scale. The tube estimate uses the true point in the
half-open child cube, not a chosen representative normal. -/
theorem central_plane_parent_singular {d L i:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (Param d))(x:Param d)(hx:x∈P)(hCent:centralAt L i x)
    (hPlane:∀u∈cubeParent L i P,planeHitChildren b (baseScale L (i+1))
      (cubeChildren L i (cubeParent L (i+1) P) u))
    (r β:ℝ)(hr:0 < r)(hrS:r ≤ baseScale L i/4)(hWidth:baseScale L (i+1) ≤ β*r):
    actualSingular (P:Set (Param d)) x r β := by
  let u := snap (baseScale L i) x
  have hu:u∈cubeParent L i P := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨e,he,c,hE⟩ := hPlane u hu
  let a:Param d := fun i=>basisCoord b i e
  have ha:a≠0 := frame_normal_coordinates_nonzero b he
  let v := normalizedNormal a
  refine ⟨v,c/normalL1 a,normalizedNormal_unit ha,?_⟩
  intro y hy hD
  have hD':dist y x < baseScale L i/4 := hD.trans_le ((div_le_self hr.le (by linarith [Nat.cast_nonneg (α:=ℝ) d]:1 ≤ (d:ℝ)+1)).trans hrS)
  have hY := centralAt_same_parent hCent hD'
  let z := snap (baseScale L (i+1)) y
  have hz:z∈cubeChildren L i (cubeParent L (i+1) P) u := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    change snap (baseScale L i) (snap (baseScale L (i+1)) y)=u
    rw [snap_base_nested (Nat.le_succ i),hY]
  obtain ⟨p,hp,hpc⟩ := hE z hz
  have hYcell:y∈gridCell (baseScale L (i+1)) (gridIndex (baseScale L (i+1)) y) := (gridCell_iff (baseScale_pos _ _) _ _).mpr rfl
  have hpDist:dist y p ≤ baseScale L (i+1) := by
    apply (dist_pi_le_iff (baseScale_pos _ _).le).mpr
    intro a
    rw [Real.dist_eq,abs_le]
    have H := hYcell a
    have H':z a ≤ y a∧y a < z a+baseScale L (i+1) := by
      change ((gridIndex (baseScale L (i+1)) y a:ℤ):ℝ)*baseScale L (i+1) ≤ y a ∧ y a < (((gridIndex (baseScale L (i+1)) y a:ℤ):ℝ)+1)*baseScale L (i+1) at H
      change ((gridIndex (baseScale L (i+1)) y a:ℤ):ℝ)*baseScale L (i+1) ≤ y a ∧y a < ((gridIndex (baseScale L (i+1)) y a:ℤ):ℝ)*baseScale L (i+1)+baseScale L (i+1)
      exact ⟨H.1,by linarith [H.2]⟩
    constructor <;> linarith [H'.1,H'.2,(hp a).1,(hp a).2]
  have hpc':scalarDot a p=c := by rw [←inner_frame_scalarDot];exact hpc
  have hDot:scalarDot v p=c/normalL1 a := by rw [show v=normalizedNormal a from rfl,normalizedNormal_dot,hpc']
  rw [←hDot]
  exact (dot_le_dist _ _ _ (normalizedNormal_unit ha)).trans (hpDist.trans hWidth)

lemma translate_singular_back {d:ℕ}(P:Finset (Param d))(t x:Param d)(r β:ℝ)
    (H:actualSingular ((t+ᵥP:Finset (Param d)):Set (Param d)) (x+t) r β):
    actualSingular (P:Set (Param d)) x r β := by
  obtain ⟨v,c,hv,h⟩ := H
  refine ⟨v,c-scalarDot v t,hv,?_⟩
  intro y hy hD
  have hy':y+t∈t+ᵥP := Finset.mem_vadd_finset.mpr ⟨y,hy,by simp [vadd_eq_add,add_comm]⟩
  have H := h (y+t) hy' (by simpa using hD)
  rw [scalarDot_translate] at H
  convert H using 1 <;> ring

/-- Genuine disjoint dyadic index ranges selected at every
low-branch block; no approximate count of scales. -/
theorem low_blocks_singular_count {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (hL:12 ≤ L)(P:Finset (Param d))(t:Param d)
    (J:Finset ℕ)(hJ:J⊆Finset.range n)(β:ℝ)(hβ:0 < β)
    (hβL:dyScale (L/2) ≤ β)
    (hCent:∀x∈t+ᵥP,∀i < n,centralAt L i x)
    (hPlane:∀i∈J,∀u∈cubeParent L i (t+ᵥP),planeHitChildren b (baseScale L (i+1))
      (cubeChildren L i (cubeParent L (i+1) (t+ᵥP)) u)):
    ∀x∈P, J.card*(L/2-1) ≤ (singularScales (P:Set (Param d)) x (L*n) β).card ∧
      (J.card:ℝ)*(L:ℝ)/3 ≤ (singularScales (P:Set (Param d)) x (L*n) β).card := by
  let K := Finset.Icc 2 (L/2)
  let f := fun p:ℕ×ℕ=>L*p.1+p.2
  intro x hx
  have hInj:Set.InjOn f (J×ˢK:Finset (ℕ×ℕ)) := by
    intro p hp q hq he
    have hp':p.2∈K := (Finset.mem_product.mp hp).2
    have hq':q.2∈K := (Finset.mem_product.mp hq).2
    have hpk:p.2 < L := by have H: p.2 ≤ L/2 := (Finset.mem_Icc.mp hp').2;omega
    have hqk:q.2 < L := by have H:q.2 ≤ L/2 := (Finset.mem_Icc.mp hq').2;omega
    change L*p.1+p.2=L*q.1+q.2 at he
    have h2 := congrArg (fun z:ℕ=>z%L) he
    have he2:p.2=q.2 := by simpa [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hpk,Nat.mod_eq_of_lt hqk] using h2
    apply Prod.ext
    · rw [he2] at he
      exact Nat.eq_of_mul_eq_mul_left (by omega:0 < L) (Nat.add_right_cancel he)
    · exact he2
  have hAll:(J×ˢK).image f⊆singularScales (P:Set (Param d)) x (L*n) β := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hpJ,hpK⟩ := Finset.mem_product.mp hp
    have hi:p.1 < n := Finset.mem_range.mp (hJ hpJ)
    obtain ⟨hq2,hqL⟩ := Finset.mem_Icc.mp hpK
    have hq:p.2 ≤ L := by omega
    have hj:L*p.1+p.2 ≤ L*n := by
      calc
        _ ≤ L*(p.1+1) := by rw [Nat.mul_succ];omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by unfold f;omega),?_⟩
    let r := dyScale (L*p.1+p.2)
    have hr:0 < r := dyScale_pos _
    have hrS:r ≤ baseScale L p.1/4 := by
      unfold r baseScale
      rw [show L*p.1+p.2=p.2+L*p.1 by omega]
      unfold dyScale
      rw [pow_add]
      have H:((2:ℝ)⁻¹)^p.2 ≤ 1/4 := by
        have H:=dyScale_le 2 p.2 hq2
        norm_num [dyScale] at H ⊢
        exact H
      nlinarith [mul_le_mul_of_nonneg_right H (pow_nonneg (by norm_num:(0:ℝ) ≤ 2⁻¹) (L*p.1))]
    have hChild:baseScale L (p.1+1) ≤ β*r := by
      have he:baseScale L (p.1+1)=dyScale (L-p.2)*r := by
        unfold baseScale r dyScale
        rw [←pow_add,Nat.mul_succ]
        congr 1
        omega
      rw [he]
      have H:dyScale (L-p.2) ≤ β := (dyScale_le (L/2) (L-p.2) (by omega)).trans hβL
      exact mul_le_mul_of_nonneg_right H hr.le
    have hx':x+t∈t+ᵥP := Finset.mem_vadd_finset.mpr ⟨x,hx,by simp [vadd_eq_add,add_comm]⟩
    exact translate_singular_back P t x r β (central_plane_parent_singular b (t+ᵥP) (x+t) hx' (hCent _ hx' _ hi) (hPlane _ hpJ) r β hr hrS hChild)
  have H := Finset.card_le_card hAll
  rw [Finset.card_image_of_injOn hInj,Finset.card_product] at H
  have hK:K.card=L/2-1 := by simp [K,Nat.card_Icc]
  rw [hK] at H
  have hRate:(L:ℝ)/3 ≤ ((L/2-1:ℕ):ℝ) := by
    have H':L ≤ 2*(L/2)+1 := by omega
    have H'':(L:ℝ) ≤ 2*((L/2:ℕ):ℝ)+1 := by exact_mod_cast H'
    rw [Nat.cast_sub (by omega:1 ≤ L/2)]
    have hR:(12:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  refine ⟨H,?_⟩
  calc
    _=(J.card:ℝ)*((L:ℝ)/3):=by ring
    _≤(J.card:ℝ)*((L/2-1:ℕ):ℝ):=mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg _)
    _≤_:=by exact_mod_cast H
end
end R339.CSWZ
