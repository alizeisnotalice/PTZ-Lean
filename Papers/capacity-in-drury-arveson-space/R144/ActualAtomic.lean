import R144.ActualRKHS
import R144.MaxPrinciple

/-! Exact positive atomic potentials in the constructed Drury--Arveson space.
All masses are genuine finite sums, and the energy is the actual Hilbert
norm square, rather than a free real parameter. -/
namespace R144.Actual
open Complex Set
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def atomicMass (S : Finset (Ball H)) (w : Ball H→ℝ) : ℝ := ∑ z∈S,w z

def atomicPotential (S : Finset (Ball H)) (w : Ball H→ℝ) (x : Ball H) : ℝ :=
  ∑ z∈S,w z * R x.val z.val

def atomicVector (S : Finset (Ball H)) (w : Ball H→ℝ) : DruryHilbert H :=
  ∑ z∈S, (w z:ℂ) • kernelVector z

lemma atomicEval (S : Finset (Ball H)) (w : Ball H→ℝ) (x : Ball H) :
    (druryEval (atomicVector S w) x).re=atomicPotential S w x := by
  unfold druryEval atomicVector atomicPotential
  simp only [inner_sum,inner_smul_right,kernelVector_inner,Complex.re_sum,R,Complex.re_ofReal_mul]

lemma atomicEnergy (S : Finset (Ball H)) (w : Ball H→ℝ) :
    ‖atomicVector S w‖^2 = ∑ z∈S,w z*atomicPotential S w z := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ)]
  change (⟪atomicVector S w,atomicVector S w⟫_ℂ).re=_
  have h : ⟪atomicVector S w,atomicVector S w⟫_ℂ =
      ∑ z∈S, (w z:ℂ)*⟪kernelVector z,atomicVector S w⟫_ℂ := by
    change ⟪∑ z∈S,(w z:ℂ) • kernelVector z,atomicVector S w⟫_ℂ=_
    simp only [sum_inner,inner_smul_left,Complex.conj_ofReal]
  rw [h,Complex.re_sum]
  exact Finset.sum_congr rfl (fun z _ => by rw [Complex.re_ofReal_mul,←atomicEval]; rfl)


lemma potential_nonneg (S : Finset (Ball H)) {w : Ball H→ℝ} (hw : ∀ z∈S,0≤w z)
    (x : Ball H) : 0≤atomicPotential S w x :=
  Finset.sum_nonneg (fun z hz=>mul_nonneg (hw z hz) (R_nonneg x.property z.property))

lemma potential_subset_le {S T : Finset (Ball H)} (hT : T⊆S)
    {w : Ball H→ℝ} (hw : ∀ z∈S,0≤w z) (x : Ball H) :
    atomicPotential T w x≤atomicPotential S w x := by
  unfold atomicPotential
  exact Finset.sum_le_sum_of_subset_of_nonneg hT
    (fun z hz _=>mul_nonneg (hw z hz) (R_nonneg x.property z.property))

lemma atomicEnergy_le_mass {S T : Finset (Ball H)} (hT : T⊆S)
    {w : Ball H→ℝ} (hw : ∀ z∈S,0≤w z) (hU : ∀ z∈S,atomicPotential S w z≤1) :
    ‖atomicVector T w‖^2≤atomicMass T w := by
  rw [atomicEnergy,atomicMass]
  apply Finset.sum_le_sum
  intro z hz
  have hh := (potential_subset_le hT hw z).trans (hU z (hT hz))
  simpa using mul_le_mul_of_nonneg_left hh (hw z (hT hz))

lemma atomicEnergy_ge_half_mass_sq {S : Finset (Ball H)} {w : Ball H→ℝ}
    (hw : ∀ z∈S,0≤w z) :
    (atomicMass S w)^2/2≤‖atomicVector S w‖^2 := by
  rw [atomicEnergy,atomicMass,pow_two,Finset.sum_mul]
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro z hz
  have h : (∑ y∈S,w y)/2≤atomicPotential S w z := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun y hy=>by
      have hh:=mul_le_mul_of_nonneg_left (half_le_R z.property y.property) (hw y hy)
      linarith)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (hw z hz)

lemma atomicEval_cs {S : Finset (Ball H)} (w : Ball H→ℝ) (x : Ball H) :
    (atomicPotential S w x)^2≤(K x.val x.val).re*‖atomicVector S w‖^2 := by
  rw [←atomicEval]
  -- Switch the diagonal kernel into the kernel vector's norm.
  change (⟪kernelVector x,atomicVector S w⟫_ℂ).re^2≤(K x.val x.val).re*‖atomicVector S w‖^2
  have hK : (K x.val x.val).re=‖kernelVector x‖^2 := by rw [norm_sq_eq_re_inner (𝕜:=ℂ),kernelVector_inner]; rfl
  rw [hK,←mul_pow]
  have ha := (Complex.abs_re_le_norm ⟪kernelVector x,atomicVector S w⟫_ℂ).trans (norm_inner_le_norm _ _)
  have hp := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rwa [sq_abs] at hp

/-- All genuine positive finite atomic charges with potential <=1 on their
support obey the 81s box-mass bound of the paper. -/
theorem atomic_box_mass {S : Finset (Ball H)} {w : Ball H→ℝ}
    (hw : ∀ z∈S,0≤w z) (hU : ∀ z∈S,atomicPotential S w z≤1)
    (x : Ball H) {s : ℝ} (hs0 : 0<s) :
    atomicMass (S.filter (fun z=>Δ x.val z.val<s)) w≤81*s := by
  classical
  let T := S.filter (fun z=>Δ x.val z.val<s)
  let m := atomicMass T w
  have hT : T⊆S := Finset.filter_subset _ _
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun z hz=>hw z (hT hz))
  change m ≤ 81*s
  apply box_mass_bound hs0
  · intro hs
    exact (atomicEnergy_ge_half_mass_sq (fun z hz=>hw z (hT hz))).trans (atomicEnergy_le_mass hT hw hU)
  · intro hs
    by_cases h0 : T=∅
    · simp [m,h0,atomicMass]
    obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr h0
    let q : H := ((1-s)*‖x.val‖⁻¹) • x.val
    have hqB : q∈openUnitBall H :=
      (box_point_geometry x.property z.property hs0 hs (Finset.mem_filter.mp hz).2).1
    let y : Ball H := ⟨q,hqB⟩
    have hR : ∀ z∈T,(9*s)⁻¹≤R y.val z.val := fun z hz =>
      (box_point_geometry x.property z.property hs0 hs (Finset.mem_filter.mp hz).2).2.2.2.1
    have hK : (K y.val y.val).re≤s⁻¹ :=
      (box_point_geometry x.property z.property hs0 hs (Finset.mem_filter.mp hz).2).2.2.2.2
    have hEval : m/(9*s)≤atomicPotential T w y := by
      change atomicMass T w/(9*s)≤_
      rw [atomicMass,Finset.sum_div]
      unfold atomicPotential
      exact Finset.sum_le_sum (fun z hz=>by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (hR z hz) (hw z (hT hz)))
    apply box_energy_chain hs0 (R_pos y.property y.property) hK (atomicEnergy_le_mass hT hw hU)
      (atomicEval_cs w y)
    exact pow_le_pow_left₀ (div_nonneg hm0 (by positivity)) hEval 2

lemma dyadic_shell_index {δ t : ℝ} (hδ : 0<δ) (ht : δ≤t) :
    ∃ j : ℕ, (2:ℝ)^j*δ≤t ∧ t<(2:ℝ)^(j+1)*δ := by
  have he : ∃ j : ℕ,t<(2:ℝ)^(j+1)*δ := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (t/δ) (show (1:ℝ)<2 by norm_num)
    refine ⟨j,?_⟩
    have hh := (div_lt_iff₀ hδ).mp hj
    rw [pow_succ]
    nlinarith [show 0≤(2:ℝ)^j*δ by positivity]
  let j := Nat.find he
  refine ⟨j,?_,Nat.find_spec he⟩
  by_cases h0 : j=0
  · simpa [h0] using ht
  · have hlt : j-1<j := by omega
    have hn := Nat.find_min he hlt
    have hh : j-1+1=j := by omega
    rwa [hh,not_lt] at hn

/-- The actual discrete charge weak maximum principle. No assumptions
on an abstract near or far contribution: both are constructed from the
genuine kernel, box-mass estimate and real dyadic shell partition. -/
theorem actual_atomic_weak_max {S : Finset (Ball H)} {w : Ball H→ℝ}
    (hw : ∀ z∈S,0≤w z) (hU : ∀ z∈S,atomicPotential S w z≤1) (x : Ball H) :
    atomicPotential S w x≤1440 := by
  classical
  by_cases hS : S=∅
  · simp [hS,atomicPotential]
  obtain ⟨y,hy,hmin⟩ := S.exists_min_image (fun z=>Δ x.val z.val) (Finset.nonempty_iff_ne_empty.mpr hS)
  let δ := Δ x.val y.val
  let d := D x.val y.val
  have hδ : 0<δ := Δ_pos x.property y.property
  have hd : 0≤d := D_nonneg x.property y.property
  have hdδ : d≤δ := D_le_Δ _ _
  let Far := S.filter (fun z=>4*d≤D x.val z.val)
  let Near := S.filter (fun z=>¬4*d≤D x.val z.val)
  have hsplit : atomicPotential S w x = atomicPotential Far w x + atomicPotential Near w x := by
    unfold atomicPotential
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hFar : atomicPotential Far w x≤144*atomicPotential S w y := by
    unfold atomicPotential
    calc
      _ ≤ ∑ z∈Far, w z*(144*R y.val z.val) := by
        apply Finset.sum_le_sum
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        exact mul_le_mul_of_nonneg_left
          (R_le_144_mul_of_far x.property y.property z.property (hmin z hz'.1) hz'.2) (hw z hz'.1)
      _ = 144*atomicPotential Far w y := by
        unfold atomicPotential
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _=>by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (potential_subset_le (Finset.filter_subset _ _) hw y) (by norm_num)
  have hex : ∀ z∈Near,∃ j : ℕ,(2:ℝ)^j*δ≤Δ x.val z.val ∧ Δ x.val z.val<(2:ℝ)^(j+1)*δ :=
    fun z hz=>dyadic_shell_index hδ (hmin z (Finset.mem_filter.mp hz).1)
  let J : Ball H → ℕ := fun z => if hz : z∈Near then Classical.choose (hex z hz) else 0
  have hJ : ∀ z∈Near,(2:ℝ)^(J z)*δ≤Δ x.val z.val ∧ Δ x.val z.val<(2:ℝ)^(J z+1)*δ := by
    intro z hz
    simpa only [J,dif_pos hz] using Classical.choose_spec (hex z hz)
  have hNear : atomicPotential Near w x≤
      ∑' j : ℕ,4*d*(81*((2:ℝ)^(j+1)*δ)/((2:ℝ)^j*δ)^2) := by
    unfold atomicPotential
    rw [←Finset.sum_fiberwise_of_maps_to (t:=Near.image J)
      (fun z hz=>Finset.mem_image.mpr ⟨z,hz,rfl⟩) (fun z=>w z*R x.val z.val)]
    calc
      _ ≤ ∑ j∈Near.image J,4*d*(81*((2:ℝ)^(j+1)*δ)/((2:ℝ)^j*δ)^2) := by
        apply Finset.sum_le_sum
        intro j hj
        let T := Near.filter (fun z=>J z=j)
        let bd := 4*d/((2:ℝ)^j*δ)^2
        have hbd : 0≤bd := by positivity
        have hR : ∀ z∈T,R x.val z.val≤bd := by
          intro z hz
          have hz' := Finset.mem_filter.mp hz
          have hnear := not_le.mp (Finset.mem_filter.mp hz'.1).2
          have hlower := (hJ z hz'.1).1
          rw [hz'.2] at hlower
          exact R_le_shell_bound_of_near x.property z.property hδ hnear hlower
        have hbox : T⊆S.filter (fun z=>Δ x.val z.val<(2:ℝ)^(j+1)*δ) := by
          intro z hz
          have hz' := Finset.mem_filter.mp hz
          have hhigh := (hJ z hz'.1).2
          rw [hz'.2] at hhigh
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz'.1).1,hhigh⟩
        have hm : atomicMass T w≤81*((2:ℝ)^(j+1)*δ) := by
          have hmass : atomicMass T w ≤ atomicMass (S.filter (fun z=>Δ x.val z.val<(2:ℝ)^(j+1)*δ)) w := by
            unfold atomicMass
            exact Finset.sum_le_sum_of_subset_of_nonneg hbox (fun z hz _=>hw z (Finset.mem_filter.mp hz).1)
          exact hmass.trans (atomic_box_mass hw hU x (by positivity))
        change ∑ z∈T,w z*R x.val z.val≤_
        calc
          _ ≤ ∑ z∈T,w z*bd := Finset.sum_le_sum (fun z hz=>
            mul_le_mul_of_nonneg_left (hR z hz) (hw z (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1))
          _ = bd*atomicMass T w := by unfold atomicMass; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
          _ ≤ bd*(81*((2:ℝ)^(j+1)*δ)) := mul_le_mul_of_nonneg_left hm hbd
          _ = _ := by unfold bd; ring
      _ ≤ _ := (dyadic_shell_hasSum (d:=d) hδ).summable.sum_le_tsum _ (fun _ _=>by positivity)
  exact weak_max_principle_bound hδ hdδ (hU y hy) hsplit.le hFar hNear

end
end R144.Actual
