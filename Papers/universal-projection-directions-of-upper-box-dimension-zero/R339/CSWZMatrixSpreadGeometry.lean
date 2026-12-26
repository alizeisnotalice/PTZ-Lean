import R339.CSWZAllDyadicFlattening
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def slopeApply {k m:ℕ}(θ:Param (k*m))(b:Param m):Param k := 
  fun i=>∑j:Fin m,paramEntry θ i j*b j

lemma slopeApply_dist {k m:ℕ}(θ φ:Param (k*m))(b:Param m):
    dist (slopeApply θ b) (slopeApply φ b)  ≤  normalL1 b*dist θ φ := by
  have hN:0 ≤ normalL1 b := Finset.sum_nonneg fun _ _=>abs_nonneg _
  apply (dist_pi_le_iff (mul_nonneg hN dist_nonneg)).mpr
  intro i
  rw [Real.dist_eq]
  unfold slopeApply
  change |(∑j:Fin m,paramEntry θ i j*b j)-(∑j:Fin m,paramEntry φ i j*b j)| ≤ _
  rw [←Finset.sum_sub_distrib]
  calc
    _ ≤ ∑j:Fin m,|paramEntry θ i j*b j-paramEntry φ i j*b j| := Finset.abs_sum_le_sum_abs _ _
    _=∑j:Fin m,|paramEntry θ i j-paramEntry φ i j| * |b j| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←sub_mul,abs_mul]
    _ ≤ ∑j:Fin m,dist θ φ*|b j| := Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (by
      simpa [paramEntry,Real.dist_eq] using dist_le_pi_dist θ φ (finProdFinEquiv (i,j))) (abs_nonneg _)
    _=_ := by unfold normalL1;rw [←Finset.mul_sum,mul_comm]

lemma modelNormal_L1 {k m:ℕ}(v:Param k)(b:Param m):
    normalL1 (modelNormal v b)=normalL1 v*normalL1 b := by
  unfold normalL1
  rw [←Equiv.sum_comp (finProdFinEquiv (m := k) (n := m)) (fun h=>|modelNormal v b h|)]
  rw [Fintype.sum_prod_type]
  simp only [modelNormal,Equiv.symm_apply_apply,abs_mul]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]

lemma scalarDot_slope_model {k m:ℕ}(v:Param k)(b:Param m)(θ:Param (k*m)):
    scalarDot (modelNormal v b) θ=scalarDot v (slopeApply θ b) := by
  unfold scalarDot
  rw [←Equiv.sum_comp (finProdFinEquiv (m := k) (n := m)) (fun h=>modelNormal v b h*θ h)]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [slopeApply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [modelNormal,Equiv.symm_apply_apply,paramEntry]
  ring

lemma L1_normal_large_coord {D:ℕ}(v:Param D)(hv:unitL1 v):
    ∃i:Fin D,1/((D:ℝ)+1) ≤ |v i| := by
  by_contra! h
  have H:(1:ℝ) ≤ (D:ℝ)*(1/((D:ℝ)+1)) := by
    calc
      _=∑i:Fin D,|v i|:=hv.symm
      _ ≤ ∑i:Fin D,(1/((D:ℝ)+1)) := Finset.sum_le_sum fun i _=>(h i).le
      _=_ := by simp
  have hD:0 < (D:ℝ)+1 := by positivity
  rw [mul_one_div] at H
  have  := (le_div_iff₀ hD).mp H
  linarith

lemma scalarDot_single {D:ℕ}(v:Param D)(i:Fin D):
    scalarDot v (Pi.single i 1)=v i := by
  unfold scalarDot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hn
    simp [Pi.single_eq_of_ne hn]
  · simp

/-- A normalized-L1 linear functional small in absolute
value yields a genuine Euclidean point on the same plane:
adjust just one coordinate of magnitude at least 1/(D+1). -/
theorem normalized_dot_euclidean_witness {D:ℕ}(v x:Param D)(c w:ℝ)(hv:unitL1 v)(hw:0 < w)
    (H:|scalarDot v x-c| < w/((D:ℝ)+1)):
    ∃y:Param D,scalarDot v y=c∧euclideanDist x y < w := by
  obtain ⟨i,hi⟩ := L1_normal_large_coord v hv
  have hI:0 < |v i| := (by positivity:0 < (1:ℝ)/((D:ℝ)+1)).trans_le hi
  have hvi:v i≠0 := abs_pos.mp hI
  let a:ℝ := (scalarDot v x-c)/v i
  let y:Param D := x-a•(Pi.single i (1:ℝ):Param D)
  have he:scalarDot v y=c := by
    unfold y
    rw [scalarDot_sub,scalarDot_smul,scalarDot_single]
    unfold a
    field_simp [hvi] <;> ring
  have hDist:euclideanDist x y=|a| := by
    unfold euclideanDist y
    have H':∀j:Fin D,x j-(x-a•(Pi.single i (1:ℝ):Param D)) j=if j=i then a else 0 := by
      intro j
      by_cases h:j=i
      · subst j;simp [Pi.single_eq_same,Pi.sub_apply,Pi.smul_apply]
      · simp [Pi.single_eq_of_ne h,h,Pi.sub_apply,Pi.smul_apply]
    simp_rw [H']
    rw [show (∑j:Fin D,(if j=i then a else 0)^2)=a^2 by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hn;simp [hn]
      · simp]
    exact Real.sqrt_sq_eq_abs a
  have H':|a| < w := by
    unfold a
    rw [abs_div]
    apply (div_lt_iff₀ hI).mpr
    exact H.trans_le (by
      simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left hi hw.le)
  exact ⟨y,he,hDist.trans_lt H'⟩

lemma literal_tube_of_model_dot {k m:ℕ}(v:Param k)(b:Param m)(θ:Param (k*m))(c w:ℝ)
    (hv:unitL1 v)(hb:b≠0)(hw:0 < w)
    (H:|scalarDot v (slopeApply θ b)-c| < normalL1 b*(w/(((k*m:ℕ):ℝ)+1))):
    EuclideanModelTube v b c w θ := by
  have hv':v≠0 := by
    intro he
    rw [he] at hv
    simp [unitL1] at hv
  have hModel := modelNormal_ne_zero hv' hb
  have hN:normalL1 (modelNormal v b)=normalL1 b := by rw [modelNormal_L1];change normalL1 v=1 at hv;rw [hv,one_mul]
  let n := normalizedNormal (modelNormal v b)
  have hn:unitL1 n := normalizedNormal_unit hModel
  have hB:0 < normalL1 b := normalL1_pos hb
  have H':|scalarDot n θ-c/normalL1 b| < w/(((k*m:ℕ):ℝ)+1) := by
    change |scalarDot (normalizedNormal (modelNormal v b)) θ-c/normalL1 b| < _
    rw [normalizedNormal_dot,hN,scalarDot_slope_model,←sub_div,abs_div,abs_of_pos hB]
    exact (div_lt_iff₀ hB).mpr (by simpa [mul_comm] using H)
  obtain ⟨y,hy,hDist⟩ := normalized_dot_euclidean_witness n θ (c/normalL1 b) w hn hw H'
  refine ⟨y,?_,hDist⟩
  change scalarDot (normalizedNormal (modelNormal v b)) y=c/normalL1 b at hy
  rw [normalizedNormal_dot,hN] at hy
  exact (div_left_inj' hB.ne').mp hy

def directionOutput {k m:ℕ}(B N:ℕ)(b:Param m)(g:Fin (k*m)→ℕ):Param k := 
  snap (baseScale B N) (slopeApply (directionCenter B N g) b)

lemma directionOutput_grid {k m B N:ℕ}(b:Param m)(F:Finset (Fin (k*m)→ℕ)):
    GridPoints (baseScale B N) (F.image (directionOutput B N b)) := by
  intro x hx
  obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨_,rfl⟩

lemma directionOutput_near {k m B N:ℕ}(b:Param m)(g:Fin (k*m)→ℕ){θ:Param (k*m)}
    (hθ:θ∈baseCell (2^B) N g):
    dist (directionOutput B N b g) (slopeApply θ b) ≤ (normalL1 b+1)*baseScale B N := by
  let δ := baseScale B N
  have hN:0 ≤ normalL1 b := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have H1:dist (directionOutput B N b g) (slopeApply (directionCenter B N g) b) ≤ δ := by
    rw [dist_comm]
    exact snap_dist (baseScale_pos B N) _
  have H2 :=  (slopeApply_dist (directionCenter B N g) θ b).trans (mul_le_mul_of_nonneg_left
      (by simpa [dist_comm] using directionCenter_dist hθ) hN)
  exact (dist_triangle _ _ _).trans (by linarith [H1,H2])

/-- Actual rank-one model hyperplane pullback through the
true matrix map and through each actual direction cell.
Errors are explicit in the fine lattice width delta. -/
theorem direction_singular_pullback {k m B N:ℕ}(b:Param m)(hb:b≠0)
    (F:Finset (Fin (k*m)→ℕ))(Q:Finset (Param k))
    (θ:Param (k*m))(g:Fin (k*m)→ℕ)(hg:g∈F)(hgQ:directionOutput B N b g∈Q)
    (hθ:θ∈baseCell (2^B) N g)
    (r s β γ:ℝ)(hr:0 < r)(hs:0 < s)(hγ:0 < γ)
    (hNear:2*(normalL1 b+1)*baseScale B N+normalL1 b*s ≤ r/((k:ℝ)+1))
    (hTube:β*r+(normalL1 b+1)*baseScale B N < normalL1 b*(γ*s/(((k*m:ℕ):ℝ)+1)))
    (H:actualSingular (Q:Set (Param k)) (directionOutput B N b g) r β):
    LiteralSingular (cellUnion (2^B) N (F.filter fun i=>directionOutput B N b i∈Q)) θ s γ := by
  obtain ⟨v,c,hv,hH⟩ := H
  have hv':v≠0 := by intro h;rw [h] at hv;simp [unitL1] at hv
  refine ⟨v,b,c,hv',hb,?_⟩
  intro ψ hψ hD
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hψ
  obtain ⟨hiF,hiCell⟩ := Set.mem_iUnion.mp hi
  have hIQ:directionOutput B N b i∈Q := (Finset.mem_filter.mp hiF).2
  have hB:0 < normalL1 b := normalL1_pos hb
  have h1 := directionOutput_near b i hiCell
  have h2 := directionOutput_near b g hθ
  have h3:dist (slopeApply ψ b) (slopeApply θ b) < normalL1 b*s := 
    (slopeApply_dist ψ θ b).trans_lt (mul_lt_mul_of_pos_left ((dist_le_euclideanDist ψ θ).trans_lt hD) hB)
  have h4:dist (directionOutput B N b i) (directionOutput B N b g) < r/((k:ℝ)+1) := by
    have hT1 := dist_triangle (directionOutput B N b i) (slopeApply ψ b) (directionOutput B N b g)
    have hT2 := dist_triangle (slopeApply ψ b) (slopeApply θ b) (directionOutput B N b g)
    rw [dist_comm (slopeApply θ b)] at hT2
    linarith only [hT1,hT2,h1,h2,h3,hNear]
  have hDot := hH (directionOutput B N b i) hIQ h4
  have hD2 := dot_le_dist v (slopeApply ψ b) (directionOutput B N b i) hv
  rw [dist_comm] at hD2
  have hD3:|scalarDot v (slopeApply ψ b)-c| ≤ β*r+(normalL1 b+1)*baseScale B N := by
    have hT := abs_add_le (scalarDot v (slopeApply ψ b)-scalarDot v (directionOutput B N b i))
      (scalarDot v (directionOutput B N b i)-c)
    rw [show scalarDot v (slopeApply ψ b)-scalarDot v (directionOutput B N b i)+(scalarDot v (directionOutput B N b i)-c)=scalarDot v (slopeApply ψ b)-c by ring] at hT
    linarith only [hT,hDot,hD2,h1]
  exact literal_tube_of_model_dot v b ψ c (γ*s) hv hb (mul_pos hγ hs) (hD3.trans_lt hTube)
end
end R339.CSWZ
