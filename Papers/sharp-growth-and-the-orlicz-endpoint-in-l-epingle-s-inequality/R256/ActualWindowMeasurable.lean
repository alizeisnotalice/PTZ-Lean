import R256.ActualContinuousLux

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

abbrev RatUnit := {q : ℚ // (q:ℝ) ∈ Icc 0 1}

def ratToUnit (q : RatUnit) : Icc (0:ℝ) 1 := ⟨q.1,q.2⟩

theorem ratToUnit_dense : DenseRange ratToUnit := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  by_cases hx0 : (x:ℝ)=0
  · refine ⟨⟨0,by norm_num⟩,?_⟩
    rw [Subtype.dist_eq,Real.dist_eq,hx0]
    simpa [ratToUnit] using hε
  · have hx : 0<(x:ℝ) := lt_of_le_of_ne x.property.1 (Ne.symm hx0)
    have hlt : max 0 ((x:ℝ)-ε) < (x:ℝ) := max_lt hx (by linarith)
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hlt
    have hq : (q:ℝ)∈Icc 0 1 := ⟨(le_max_left ..).trans hq₁.le,hq₂.le.trans x.property.2⟩
    refine ⟨⟨q,hq⟩,?_⟩
    rw [Subtype.dist_eq,Real.dist_eq]
    change |(x:ℝ)-(q:ℝ)| < ε
    rw [abs_of_pos (sub_pos.mpr hq₂)]
    exact (sub_lt_comm.mp ((le_max_right ..).trans_lt hq₁))

variable {H : Type*} [NormedAddCommGroup H]

theorem windowSq_eq_rat (m : ℝ→H) (hm : ContinuousOn m (Icc 0 1))
    (k : ℕ) (x : ℝ) :
    windowSq m k x = ⨆ s : RatUnit, ⨆ t : RatUnit,
       windowTermPhi (fun d=>d^2) m k (ratToUnit s) (ratToUnit t) x := by
  apply le_antisymm
  · unfold windowSq
    refine iSup_le fun s=>iSup_le fun t=>?_ 
    by_cases hst : |(s:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧ |(t:ℝ)-x|<(2:ℝ)^(-(k:ℤ))
    · rw [windowTermPhi,if_pos hst]
      let B := ⨆ s : RatUnit, ⨆ t : RatUnit, windowTermPhi (fun d=>d^2) m k (ratToUnit s) (ratToUnit t) x
      change _ ≤ B
      by_contra! h
      let U : Set (Icc (0:ℝ) 1 × Icc (0:ℝ) 1) :=
        {z | |(z.1:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧ |(z.2:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧
           B < ENNReal.ofReal ((2:ℝ)^k*‖m z.2-m z.1‖^2)}
      have hc : Continuous (fun s : Icc (0:ℝ) 1 => m s) := continuousOn_iff_continuous_restrict.mp hm
      have hnorm : Continuous (fun z : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 =>
          ENNReal.ofReal ((2:ℝ)^k*‖m z.2-m z.1‖^2)) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul (((hc.comp continuous_snd).sub (hc.comp continuous_fst)).norm.pow 2))
      have hU : IsOpen U :=
        (isOpen_lt (show Continuous (fun z : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 => |(z.1:ℝ)-x|) by fun_prop) continuous_const).inter
         ((isOpen_lt (show Continuous (fun z : Icc (0:ℝ) 1 × Icc (0:ℝ) 1 => |(z.2:ℝ)-x|) by fun_prop) continuous_const).inter
           (isOpen_lt continuous_const hnorm))
      have hmem : (s,t) ∈ U := ⟨hst.1,hst.2,h⟩
      obtain ⟨⟨a,b⟩,hab⟩ := (ratToUnit_dense.prodMap ratToUnit_dense).exists_mem_open hU ⟨(s,t),hmem⟩
      have hab' : |(ratToUnit a:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧ |(ratToUnit b:ℝ)-x|<(2:ℝ)^(-(k:ℤ)) ∧
           B < ENNReal.ofReal ((2:ℝ)^k*‖m (ratToUnit b)-m (ratToUnit a)‖^2) := hab
      have hle : windowTermPhi (fun d=>d^2) m k (ratToUnit a) (ratToUnit b) x ≤ B := by
        unfold B
        exact le_iSup_of_le a (le_iSup_of_le b le_rfl)
      rw [windowTermPhi,if_pos ⟨hab'.1,hab'.2.1⟩] at hle
      exact (not_lt_of_ge hle) hab'.2.2
    · rw [windowTermPhi,if_neg hst]
      exact bot_le
  · refine iSup_le fun s=>iSup_le fun t=>?_
    unfold windowSq
    exact le_iSup_of_le (ratToUnit s) (le_iSup_of_le (ratToUnit t) le_rfl)

section Random
variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem windowSq_joint_measurable (m : Ω→ℝ→H)
    (hm : ∀ y, Measurable (fun ω=>m ω y)) (hc : ∀ ω, ContinuousOn (m ω) (Icc 0 1))
    (k : ℕ) :
    Measurable (fun z : Ω×ℝ=>windowSq (m z.1) k z.2) := by
  have heq : (fun z : Ω×ℝ=>windowSq (m z.1) k z.2) =
      fun z=>⨆ s : RatUnit,⨆ t : RatUnit,windowTermPhi (fun d=>d^2) (m z.1) k (ratToUnit s) (ratToUnit t) z.2 :=
    funext fun z=>windowSq_eq_rat (m z.1) (hc z.1) k z.2
  rw [heq]
  apply Measurable.iSup
  intro s
  apply Measurable.iSup
  intro t
  let A : Set (Ω×ℝ) := {z | |(ratToUnit s:ℝ)-z.2|<(2:ℝ)^(-(k:ℤ)) ∧ |(ratToUnit t:ℝ)-z.2|<(2:ℝ)^(-(k:ℤ))}
  have hA : MeasurableSet A := by
    exact (measurableSet_lt (show Measurable (fun z : Ω×ℝ=> |(ratToUnit s:ℝ)-z.2|) by fun_prop)
      (measurable_const (a:=(2:ℝ)^(-(k:ℤ))))).inter
      (measurableSet_lt (show Measurable (fun z : Ω×ℝ=> |(ratToUnit t:ℝ)-z.2|) by fun_prop) measurable_const)
  unfold windowTermPhi
  apply Measurable.ite hA
  · apply ENNReal.measurable_ofReal.comp
    apply measurable_const.mul
    exact ((((hm (ratToUnit t)).comp measurable_fst).sub ((hm (ratToUnit s)).comp measurable_fst)).norm.pow_const (2:ℕ))
  · exact measurable_const

end Random
end R256.Actual
