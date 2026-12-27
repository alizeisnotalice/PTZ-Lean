import Caloric.PackingBoxes
import Caloric.ActualAmbientDimension
import Caloric.ActualDyadicPotential

/-! Exact separation of distinct physical children, propagated to
all deeper levels and giving the actual equal mass of retained
rectangles. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory Finset

theorem packFin_coord_gap {m:ℕ} {a b:Fin m} (hab:a≠b) :
    1≤|(a:ℝ)-(b:ℝ)| := by
  rcases lt_or_gt_of_ne (show (a:ℕ)≠b from fun h=>hab (Fin.ext h)) with h|h
  · have hh : (a:ℝ)+1≤(b:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonpos (by linarith)];linarith
  · have hh : (b:ℝ)+1≤(a:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    rw [abs_of_nonneg (by linarith)];linarith

theorem packChild_separated {n:ℕ} (k:ℕ) (c:SpaceTime n)
    {d e:PackDigit n k} (hne:d≠e)
    {z w:SpaceTime n}
    (hz:z∈packRect (packChildCenter k c d) (packR n (k+1)))
    (hw:w∈packRect (packChildCenter k c e) (packR n (k+1))) :
    7*packV n k/8≤dist z w := by
  have hV := packV_pos n k
  have hR := packR_succ_le_spacing n k
  by_cases hde:d.1=e.1
  · have htime : d.2≠e.2 := fun h=>hne (Prod.ext hde h)
    have hcent : timeValue (packChildCenter k c d).2-timeValue (packChildCenter k c e).2=
        (packV n k)^2*((d.2:ℝ)-(e.2:ℝ)) := by
      change timeValue c.2+(packR n k)^2*((d.2:ℝ)+1/2)/(packM n k:ℝ)^2-(packR n k)^2/2-
        (timeValue c.2+(packR n k)^2*((e.2:ℝ)+1/2)/(packM n k:ℝ)^2-(packR n k)^2/2)=_
      unfold packV;ring
    have hc : (packV n k)^2≤|timeValue (packChildCenter k c d).2-timeValue (packChildCenter k c e).2| := by
      rw [hcent,abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact le_mul_of_one_le_right (sq_nonneg _) (packFin_coord_gap htime)
    have hsum : |timeValue (packChildCenter k c d).2-timeValue (packChildCenter k c e).2|≤
        |timeValue z.2-timeValue w.2|+(packR n (k+1))^2 := by
      let cd:=timeValue (packChildCenter k c d).2
      let ce:=timeValue (packChildCenter k c e).2
      calc
        |cd-ce|=|(cd-timeValue z.2)+(timeValue z.2-timeValue w.2)+(timeValue w.2-ce)| := by ring_nf
        _≤|cd-timeValue z.2|+|timeValue z.2-timeValue w.2|+|timeValue w.2-ce| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _≤_ := by rw [abs_sub_comm cd (timeValue z.2)];linarith [hz.2,hw.2]
    have hr2 := pow_le_pow_left₀ (packR_pos n (k+1)).le hR 2
    rw [parabolic_dist]
    apply le_trans _ (le_max_right _ _)
    have hsq : (7*packV n k/8)^2≤|timeValue z.2-timeValue w.2| := by
      nlinarith [hc,hsum,hr2,sq_nonneg (packV n k)]
    calc
      _=√((7*packV n k/8)^2) := (sqrt_sq (by positivity)).symm
      _≤_ := sqrt_le_sqrt hsq
  · have hex : ∃ i:Fin n,d.1 i≠e.1 i := by
      by_contra! h;exact hde (funext h)
    obtain ⟨i,hi⟩ := hex
    have hcent : (packChildCenter k c d).1 i-(packChildCenter k c e).1 i=
        packV n k*((d.1 i:ℝ)-(e.1 i:ℝ)) := by
      change c.1 i+packR n k*((d.1 i:ℝ)+1/2)/(packM n k:ℝ)-packR n k/2-
        (c.1 i+packR n k*((e.1 i:ℝ)+1/2)/(packM n k:ℝ)-packR n k/2)=_
      unfold packV;ring
    have hc : packV n k≤|(packChildCenter k c d).1 i-(packChildCenter k c e).1 i| := by
      rw [hcent,abs_mul,abs_of_pos hV]
      exact le_mul_of_one_le_right hV.le (packFin_coord_gap hi)
    have hsum : |(packChildCenter k c d).1 i-(packChildCenter k c e).1 i|≤
        |z.1 i-w.1 i|+packR n (k+1) := by
      let cd:=(packChildCenter k c d).1 i
      let ce:=(packChildCenter k c e).1 i
      calc
        |cd-ce|=|(cd-z.1 i)+(z.1 i-w.1 i)+(w.1 i-ce)| := by ring_nf
        _≤|cd-z.1 i|+|z.1 i-w.1 i|+|w.1 i-ce| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _≤_ := by rw [abs_sub_comm cd (z.1 i)];linarith [hz.1 i,hw.1 i]
    calc
      _≤|z.1 i-w.1 i| := by linarith
      _≤‖z.1-w.1‖ := by
        simpa [PiLp.sub_apply,Real.norm_eq_abs] using PiLp.norm_apply_le (z.1-w.1) i
      _≤dist z w := by rw [parabolic_dist];exact le_max_left _ _

theorem packV_decreasing (n:ℕ) : Antitone (packV n) := by
  apply antitone_nat_of_succ_le
  intro k
  exact (packV_le_R n (k+1)).trans ((packR_succ_le_spacing n k).trans (by linarith [packV_pos n k]))

/-- First-difference geometry remains valid for arbitrarily deep
descendants, even on closed rectangle faces. -/
theorem packBoxes_first_difference {n:ℕ} {ω η:PackPath n} {j k:ℕ}
    (hjk:j<k) (hpre:∀ i<j,ω i=η i) (hne:ω j≠η j)
    {z w:SpaceTime n} (hz:z∈packBox ω k) (hw:w∈packBox η k) :
    7*packV n j/8≤dist z w := by
  have hz' := packBox_antitone ω (show j+1≤k by omega) hz
  have hw' := packBox_antitone η (show j+1≤k by omega) hw
  have h := packCenter_prefix j hpre
  change z∈packRect (packChildCenter j (packCenter ω j) (ω j)) _ at hz'
  change w∈packRect (packChildCenter j (packCenter η j) (η j)) _ at hw'
  rw [←h] at hw'
  exact packChild_separated j _ hne hz' hw'

theorem packBoxes_separated {n k:ℕ} {e f:PackWord n (k+1)}
    (hne:e≠f) {z w:SpaceTime n}
    (hz:z∈packBox (packExtend e) (k+1))
    (hw:w∈packBox (packExtend f) (k+1)) :
    7*packV n k/8≤dist z w := by
  have hex : ∃ j:ℕ,j<k+1 ∧ packExtend e j≠packExtend f j := by
    by_contra! h
    apply hne
    funext i
    simpa using h i i.isLt
  let j:=Nat.find hex
  have hj := Nat.find_spec hex
  have hpre : ∀ i<j,packExtend e i=packExtend f i := by
    intro i hi
    by_contra hne
    exact (not_le_of_gt hi) (Nat.find_min' hex ⟨by omega,hne⟩)
  have hs := packBoxes_first_difference hj.1 hpre hj.2 hz hw
  exact (by linarith [packV_decreasing n (show j≤k by omega)] : 7*packV n k/8≤7*packV n j/8).trans hs

theorem packLimit_mem_word_iff {n k:ℕ} (e:PackWord n k) (ω:PackPath n) :
    packLimit ω∈packBox (packExtend e) k ↔ ω∈packCylinder e := by
  constructor
  · intro hz
    cases k with
    | zero => intro i;exact Fin.elim0 i
    | succ k =>
      by_contra h
      have hne : packWordOf ω (k+1)≠e := by
        intro hEq
        apply h
        intro i
        exact congrFun hEq i
      have hself : packLimit ω∈packBox (packExtend (packWordOf ω (k+1))) (k+1) := by
        unfold packBox
        rw [packCenter_prefix (ω:=packExtend (packWordOf ω (k+1))) (η:=ω) (k+1) (fun i hi=>by simp [packExtend,packWordOf,hi])]
        exact packLimit_mem ω _
      have hsep := packBoxes_separated hne hself hz
      rw [dist_self] at hsep
      linarith [packV_pos n k]
  · intro h
    have he : packCenter (packExtend e) k=packCenter ω k := by
      apply packCenter_prefix
      intro i hi
      simpa [packExtend,hi] using (h ⟨i,hi⟩).symm
    unfold packBox
    rw [he]
    exact packLimit_mem ω k

/-- The genuine source measure gives exactly one equal-mass cylinder
per closed spatial-time rectangle, with no boundary double count. -/
theorem packMeasure_box_mass {n k:ℕ} (e:PackWord n k) :
    packMeasure n (packBox (packExtend e) k)=(packP n k:ℝ≥0∞)⁻¹ := by
  have hm : MeasurableSet (packBox (packExtend e) k) := (packRect_closed _ _).measurableSet
  rw [packMeasure,Measure.map_apply (packLimit_measurable n) hm]
  have he : packLimit ⁻¹' packBox (packExtend e) k=packCylinder e := by
    ext ω
    exact packLimit_mem_word_iff e ω
  rw [he,packCylinder_mass]

theorem packWord_card (n k:ℕ) : Fintype.card (PackWord n k)=packP n k := by
  classical
  simp_rw [PackWord,Fintype.card_pi,packDigit_card]
  rw [Fin.prod_univ_eq_prod_range]
  exact packCount_product n k

end Caloric.Actual
