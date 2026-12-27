import Caloric.PackingScales
import Caloric.ActualDimensions
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-! Genuine concentric spatial/time rectangles of Theorem 3. The
ambient metric remains the original Euclidean-space snowflaked-time
metric. Sup-coordinate boxes implement its equivalent sup-norm
construction; Euclidean diameter estimates keep the metric exact. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory Finset

abbrev PackDigit (n k:ℕ) := (Fin n→Fin (packM n k)) × Fin (packM n k^2)
abbrev PackPath (n:ℕ) := ∀ k,PackDigit n k
abbrev PackWord (n k:ℕ) := ∀ i:Fin k,PackDigit n i

instance (n k:ℕ) : Nonempty (PackDigit n k) :=
  ⟨(fun _=>⟨0,packM_pos n k⟩,⟨0,pow_pos (packM_pos n k) 2⟩)⟩

theorem packDigit_card (n k:ℕ) : Fintype.card (PackDigit n k)=packCount n k := by
  simp only [PackDigit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,packCount]
  rw [←pow_add]

def packExtend {n k:ℕ} (e : PackWord n k) : PackPath n :=
  fun i=>if h:i<k then e ⟨i,h⟩ else Classical.choice inferInstance

@[simp] theorem packExtend_prefix {n k:ℕ} (e : PackWord n k) (i:Fin k) :
    packExtend e i=e i := by simp [packExtend,i.isLt]

def packWordOf {n:ℕ} (ω:PackPath n) (k:ℕ) : PackWord n k := fun i=>ω i

def packWordChild {n k:ℕ} (e:PackWord n k) (d:PackDigit n k) : PackWord n (k+1) :=
  fun i=>if h:(i:ℕ)<k then e ⟨i,h⟩ else
    cast (congrArg (PackDigit n) (show (i:ℕ)=k by omega)).symm d

def packDigitLaw (n:ℕ) : Measure (PackPath n) :=
  Measure.infinitePi (fun k=>uniformOn (univ : Set (PackDigit n k)))

instance packDigitLaw_probability (n:ℕ) : IsProbabilityMeasure (packDigitLaw n) := by
  unfold packDigitLaw;infer_instance

def packCylinder {n k:ℕ} (e:PackWord n k) : Set (PackPath n) :=
  {ω | ∀ i:Fin k,ω i=e i}

theorem packCylinder_measurable {n k:ℕ} (e:PackWord n k) : MeasurableSet (packCylinder e) := by
  have h : packCylinder e=⋂ i:Fin k,{ω | ω i=e i} := by ext ω;simp [packCylinder]
  rw [h]
  exact MeasurableSet.iInter (fun i=>(measurable_pi_apply (i:ℕ)) (measurableSet_singleton _))

theorem packCount_product (n k:ℕ) : (∏ i∈range k,packCount n i)=packP n k := by
  induction k with
  | zero => simp
  | succ k hk => rw [prod_range_succ,hk,packP_succ]

theorem packCylinder_mass {n k:ℕ} (e:PackWord n k) :
    packDigitLaw n (packCylinder e)=(packP n k:ℝ≥0∞)⁻¹ := by
  let T (i:ℕ) : Set (PackDigit n i) :=
    if h:i<k then {e ⟨i,h⟩} else univ
  have h : packCylinder e=((range k:Finset ℕ):Set ℕ).pi T := by
    ext ω
    simp only [packCylinder,mem_setOf_eq,Set.mem_pi,Finset.mem_coe,Finset.mem_range]
    constructor
    · intro hw i hi
      simpa [T,hi] using hw ⟨i,hi⟩
    · intro hw i
      simpa [T,i.isLt] using hw i i.isLt
  unfold packDigitLaw
  rw [h,Measure.infinitePi_pi _ (fun i _=>by unfold T;split_ifs <;> simp)]
  calc
    _=∏ i∈range k,(packCount n i:ℝ≥0∞)⁻¹ := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [T,Finset.mem_range.mp hi,uniformOn_univ,packCount,pow_add]
    _=(packP n k:ℝ≥0∞)⁻¹ := by
      rw [←ENNReal.prod_inv_distrib (fun i hi j hj hij=>Or.inl (by exact_mod_cast (packCount_pos n i).ne')),
        ←Nat.cast_prod,packCount_product]

/-- Center of the starting box [0,1]^n × [1,2]. -/
def packRootCenter (n:ℕ) : SpaceTime n :=
  paraMake (WithLp.toLp 2 (fun _=>1/2),3/2)

def packChildCenter {n:ℕ} (k:ℕ) (c:SpaceTime n) (d:PackDigit n k) :
    SpaceTime n :=
  paraMake (WithLp.toLp 2 (fun i=>c.1 i+packR n k*((d.1 i:ℝ)+1/2)/(packM n k:ℝ)-packR n k/2),
    timeValue c.2+(packR n k)^2*((d.2:ℝ)+1/2)/(packM n k:ℝ)^2-(packR n k)^2/2)

def packCenter {n:ℕ} (ω:PackPath n) : ℕ→SpaceTime n
  | 0 => packRootCenter n
  | k+1 => packChildCenter k (packCenter ω k) (ω k)

def packRect {n:ℕ} (c:SpaceTime n) (r:ℝ) : Set (SpaceTime n) :=
  {z | (∀ i:Fin n, |z.1 i-c.1 i|≤r/2) ∧
    |timeValue z.2-timeValue c.2|≤r^2/2}

def packBox {n:ℕ} (ω:PackPath n) (k:ℕ) : Set (SpaceTime n) :=
  packRect (packCenter ω k) (packR n k)

theorem packRootCenter_coord (n:ℕ) (i:Fin n) : (packRootCenter n).1 i=1/2 := rfl
theorem packRootCenter_time (n:ℕ) : timeValue (packRootCenter n).2=3/2 := rfl
theorem packBox_zero_bounds {n:ℕ} {ω:PackPath n} {z:SpaceTime n}
    (hz:z∈packBox ω 0) :
    (∀ i:Fin n,z.1 i∈Icc (0:ℝ) 1) ∧ timeValue z.2∈Icc (1:ℝ) 2 := by
  change (∀ i:Fin n, |z.1 i-(packRootCenter n).1 i|≤packR n 0/2) ∧
    |timeValue z.2-timeValue (packRootCenter n).2|≤(packR n 0)^2/2 at hz
  simp only [packRootCenter_coord,packRootCenter_time,packR_zero,one_pow,abs_le] at hz
  exact ⟨fun i=>⟨by linarith [(hz.1 i).1],by linarith [(hz.1 i).2]⟩,
    by constructor <;> linarith [hz.2.1,hz.2.2]⟩

theorem packRect_center_mem {n:ℕ} (c:SpaceTime n) {r:ℝ} (hr:0≤r) :
    c∈packRect c r := by simp [packRect,show 0≤r/2 by positivity,show 0≤r^2/2 by positivity]

theorem packRect_closed {n:ℕ} (c:SpaceTime n) (r:ℝ) : IsClosed (packRect c r) := by
  let F (i:Fin n) : SpaceTime n→ℝ := fun z=>|z.1 i-c.1 i|
  let G : SpaceTime n→ℝ := fun z=>|timeValue z.2-timeValue c.2|
  have he : packRect c r=(⋂ i:Fin n,F i ⁻¹' Iic (r/2)) ∩ G ⁻¹' Iic (r^2/2) := by
    ext z;simp [packRect,F,G]
  rw [he]
  exact (isClosed_iInter (fun _=>isClosed_Iic.preimage (by unfold F;fun_prop))).inter
    (isClosed_Iic.preimage (by unfold G;fun_prop))

/-- The exact two coordinate bounds imply the real Euclidean metric
distance, using norm-square over coordinates rather than identifying
the paper's equivalent sup norm with the Euclidean norm. -/
theorem packRect_dist_le {n:ℕ} {c z w:SpaceTime n} {r:ℝ} (hr:0≤r)
    (hz:z∈packRect c r) (hw:w∈packRect c r) :
    dist z w≤((n:ℝ)+1)*r := by
  have hcoord (i:Fin n) : |z.1 i-w.1 i|≤r := by
    calc
      _≤|z.1 i-c.1 i|+|w.1 i-c.1 i| := by
        rw [show z.1 i-w.1 i=(z.1 i-c.1 i)-(w.1 i-c.1 i) by ring]
        exact abs_sub _ _
      _≤r/2+r/2 := add_le_add (hz.1 i) (hw.1 i)
      _=r := by ring
  have htime : |timeValue z.2-timeValue w.2|≤r^2 := by
    calc
      _≤|timeValue z.2-timeValue c.2|+|timeValue w.2-timeValue c.2| := by
        rw [show timeValue z.2-timeValue w.2=(timeValue z.2-timeValue c.2)-(timeValue w.2-timeValue c.2) by ring]
        exact abs_sub _ _
      _≤r^2/2+r^2/2 := add_le_add hz.2 hw.2
      _=_ := by ring
  rw [parabolic_dist,max_le_iff]
  constructor
  · have hsq : ‖z.1-w.1‖^2≤(n:ℝ)*r^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc
        _≤∑ i:Fin n,r^2 := by
          apply Finset.sum_le_sum
          intro i hi
          simpa [PiLp.sub_apply,Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _=_ := by simp [nsmul_eq_mul]
    have hn : (0:ℝ)≤n := by positivity
    have hnr : (n:ℝ)*r^2≤(((n:ℝ)+1)*r)^2 := by
      nlinarith [mul_nonneg (show 0≤(n:ℝ)^2+n+1 by positivity) (sq_nonneg r)]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp (hsq.trans hnr)
  · calc
      _≤√(r^2) := Real.sqrt_le_sqrt htime
      _=r := Real.sqrt_sq hr
      _≤_ := by nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n) hr]

theorem packRect_compact {n:ℕ} (c:SpaceTime n) {r:ℝ} (hr:0≤r) :
    IsCompact (packRect c r) := by
  let I (i:Fin n) := Set.Icc (c.1 i-r/2) (c.1 i+r/2)
  let J := Set.Icc (timeValue c.2-r^2/2) (timeValue c.2+r^2/2)
  let f (p:(Fin n→ℝ)×ℝ) : SpaceTime n := paraMake (WithLp.toLp 2 p.1,p.2)
  have hI : IsCompact (Set.univ.pi I) := by
    convert isCompact_pi_infinite (s:=I) (fun _=>isCompact_Icc) using 1
    ext x;simp [Set.mem_pi]
  have hf : Continuous f := continuous_paraMake.comp
    (((PiLp.continuous_toLp 2 _).comp continuous_fst).prodMk continuous_snd)
  have he : packRect c r=f '' ((Set.univ.pi I) ×ˢ J) := by
    ext z
    constructor
    · intro hz
      refine ⟨((fun i=>z.1 i),timeValue z.2),?_,?_⟩
      · refine ⟨?_,?_⟩
        · intro i hi
          have h := abs_le.mp (hz.1 i)
          exact ⟨by change c.1 i-r/2≤z.1 i;linarith [h.1],by change z.1 i≤c.1 i+r/2;linarith [h.2]⟩
        · have h := abs_le.mp hz.2
          exact ⟨by change timeValue c.2-r^2/2≤timeValue z.2;linarith [h.1],by change timeValue z.2≤timeValue c.2+r^2/2;linarith [h.2]⟩
      · apply Prod.ext
        · ext i;rfl
        · exact timeMake_value z.2
    · rintro ⟨p,hp,rfl⟩
      refine ⟨fun i=>abs_le.mpr ?_,abs_le.mpr ?_⟩
      · have h := hp.1 i (mem_univ i)
        change c.1 i-r/2≤p.1 i ∧ p.1 i≤c.1 i+r/2 at h
        change -(r/2)≤p.1 i-c.1 i ∧ p.1 i-c.1 i≤r/2
        constructor <;> linarith [h.1,h.2]
      · have h := hp.2
        change timeValue c.2-r^2/2≤p.2 ∧ p.2≤timeValue c.2+r^2/2 at h
        change -(r^2/2)≤p.2-timeValue c.2 ∧ p.2-timeValue c.2≤r^2/2
        constructor <;> linarith [h.1,h.2]
  rw [he]
  exact (hI.prod isCompact_Icc).image hf

/-- Concentric cell center satisfies the exact coordinate margins. -/
theorem packCell_center_margin (m:ℕ) (hm:0<m) (d:Fin m) :
    |((d:ℝ)+1/2)/(m:ℝ)-1/2|≤1/2-1/(2*(m:ℝ)) := by
  have hM : (0:ℝ)<m := by exact_mod_cast hm
  have hd0 : 0≤(d:ℝ) := by positivity
  have hd : (d:ℝ)+1≤(m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt d.isLt
  rw [abs_le]
  constructor
  · have h : 1/(2*(m:ℝ))≤((d:ℝ)+1/2)/(m:ℝ) := by
      rw [show 1/(2*(m:ℝ))=(1/2)/(m:ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hM.le
    linarith
  · have h : ((d:ℝ)+1/2)/(m:ℝ)≤1-1/(2*(m:ℝ)) := by
      rw [show 1-1/(2*(m:ℝ))=((m:ℝ)-1/2)/(m:ℝ) by field_simp <;> ring]
      exact div_le_div_of_nonneg_right (by linarith) hM.le
    linarith


theorem packChildCenter_space_margin {n:ℕ} (k:ℕ) (c:SpaceTime n)
    (d:PackDigit n k) (i:Fin n) :
    |(packChildCenter k c d).1 i-c.1 i|≤packR n k/2-packV n k/2 := by
  have he : (packChildCenter k c d).1 i-c.1 i =
      packR n k*(((d.1 i:ℝ)+1/2)/(packM n k:ℝ)-1/2) := by
    change c.1 i+packR n k*((d.1 i:ℝ)+1/2)/(packM n k:ℝ)-packR n k/2-c.1 i=_
    ring
  rw [he,abs_mul,abs_of_pos (packR_pos n k)]
  have h := mul_le_mul_of_nonneg_left
    (packCell_center_margin _ (packM_pos n k) (d.1 i)) (packR_pos n k).le
  unfold packV
  convert h using 1 <;> ring

theorem packChildCenter_time_margin {n:ℕ} (k:ℕ) (c:SpaceTime n)
    (d:PackDigit n k) :
    |timeValue (packChildCenter k c d).2-timeValue c.2|≤(packR n k)^2/2-(packV n k)^2/2 := by
  have he : timeValue (packChildCenter k c d).2-timeValue c.2 =
      (packR n k)^2*(((d.2:ℝ)+1/2)/(packM n k:ℝ)^2-1/2) := by
    change timeValue c.2+(packR n k)^2*((d.2:ℝ)+1/2)/(packM n k:ℝ)^2-(packR n k)^2/2-timeValue c.2=_
    ring
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have h := mul_le_mul_of_nonneg_left
    (packCell_center_margin _ (pow_pos (packM_pos n k) 2) d.2) (sq_nonneg (packR n k))
  push_cast at h
  unfold packV
  convert h using 1 <;> ring

theorem packChild_subset {n:ℕ} (k:ℕ) (c:SpaceTime n) (d:PackDigit n k) :
    packRect (packChildCenter k c d) (packR n (k+1)) ⊆ packRect c (packR n k) := by
  intro z hz
  have hR : packR n (k+1)≤packV n k := (packR_succ_le_spacing n k).trans
    (by linarith [packV_pos n k])
  have hR2 := pow_le_pow_left₀ (packR_pos n (k+1)).le hR 2
  constructor
  · intro i
    calc
      _≤|z.1 i-(packChildCenter k c d).1 i|+|(packChildCenter k c d).1 i-c.1 i| := by
        rw [show z.1 i-c.1 i=(z.1 i-(packChildCenter k c d).1 i)+((packChildCenter k c d).1 i-c.1 i) by ring]
        exact abs_add_le _ _
      _≤packR n (k+1)/2+(packR n k/2-packV n k/2) :=
        add_le_add (hz.1 i) (packChildCenter_space_margin k c d i)
      _≤_ := by linarith
  · calc
      _≤|timeValue z.2-timeValue (packChildCenter k c d).2|+
          |timeValue (packChildCenter k c d).2-timeValue c.2| := by
        rw [show timeValue z.2-timeValue c.2=
          (timeValue z.2-timeValue (packChildCenter k c d).2)+(timeValue (packChildCenter k c d).2-timeValue c.2) by ring]
        exact abs_add_le _ _
      _≤(packR n (k+1))^2/2+((packR n k)^2/2-(packV n k)^2/2) :=
        add_le_add hz.2 (packChildCenter_time_margin k c d)
      _≤_ := by linarith

theorem packBox_antitone {n:ℕ} (ω:PackPath n) : Antitone (packBox ω) := by
  apply antitone_nat_of_succ_le
  intro k
  exact packChild_subset k _ _

theorem packCenter_prefix {n:ℕ} {ω η:PackPath n} (k:ℕ)
    (h:∀ i<k,ω i=η i) : packCenter ω k=packCenter η k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [packCenter]
    rw [ih (fun i hi=>h i (by omega)),h k (by omega)]

def packLimit {n:ℕ} (ω:PackPath n) : SpaceTime n :=
  Classical.choose (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (packBox ω) (fun k=>packBox_antitone ω (Nat.le_succ k))
    (fun k=>⟨packCenter ω k,packRect_center_mem _ (packR_pos n k).le⟩)
    (packRect_compact _ (packR_pos n 0).le)
    (fun k=>packRect_closed _ _))

theorem packLimit_mem {n:ℕ} (ω:PackPath n) (k:ℕ) : packLimit ω∈packBox ω k := by
  unfold packLimit
  exact mem_iInter.mp (Classical.choose_spec _) k

theorem packCenter_measurable {n:ℕ} (k:ℕ) : Measurable (fun ω:PackPath n=>packCenter ω k) := by
  induction k with
  | zero => exact measurable_const
  | succ k hk =>
    change Measurable (fun ω:PackPath n=>packChildCenter k (packCenter ω k) (ω k))
    apply continuous_paraMake.measurable.comp
    apply Measurable.prodMk
    · apply (PiLp.continuous_toLp 2 _).measurable.comp
      apply measurable_pi_iff.mpr
      intro i
      have h₁ : Measurable (fun ω:PackPath n=> (packCenter ω k).1 i) :=
        (PiLp.continuous_apply 2 _ i).measurable.comp hk.fst
      have h₂ : Measurable (fun ω:PackPath n=> ((ω k).1 i:ℝ)) :=
        (measurable_of_finite (fun d:PackDigit n k=>(d.1 i:ℝ))).comp (measurable_pi_apply k)
      exact ((h₁.add ((measurable_const.mul (h₂.add measurable_const)).div_const _)).sub_const _)
    · have h₁ := continuous_timeValue.measurable.comp hk.snd
      have h₂ : Measurable (fun ω:PackPath n=>((ω k).2:ℝ)) :=
        (measurable_of_finite (fun d:PackDigit n k=>(d.2:ℝ))).comp (measurable_pi_apply k)
      exact ((h₁.add ((measurable_const.mul (h₂.add measurable_const)).div_const _)).sub_const _)

theorem packCenter_tendsto {n:ℕ} (ω:PackPath n) :
    Tendsto (packCenter ω) atTop (𝓝 (packLimit ω)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _=>dist_nonneg)
    (fun k=>packRect_dist_le (packR_pos n k).le (packRect_center_mem _ (packR_pos n k).le) (packLimit_mem ω k))
  simpa using (packR_tendsto_zero n).const_mul ((n:ℝ)+1)

theorem packLimit_measurable (n:ℕ) : Measurable (@packLimit n) :=
  measurable_of_tendsto_metrizable (fun k=>packCenter_measurable k)
    (tendsto_pi_nhds.mpr (fun ω=>packCenter_tendsto ω))

def packLevel (n k:ℕ) : Set (SpaceTime n) := ⋃ e:PackWord n k,packBox (packExtend e) k

def packSet (n:ℕ) : Set (SpaceTime n) := ⋂ k,packLevel n k

theorem packLevel_compact (n k:ℕ) : IsCompact (packLevel n k) :=
  isCompact_iUnion (fun e=>packRect_compact _ (packR_pos n k).le)

theorem packSet_compact (n:ℕ) : IsCompact (packSet n) :=
  (packLevel_compact n 0).of_isClosed_subset
    (isClosed_iInter fun k=>(packLevel_compact n k).isClosed) (iInter_subset _ _)

theorem packLimit_mem_set {n:ℕ} (ω:PackPath n) : packLimit ω∈packSet n := by
  apply mem_iInter.mpr
  intro k
  refine mem_iUnion.mpr ⟨packWordOf ω k,?_⟩
  have he : packCenter (packExtend (packWordOf ω k)) k=packCenter ω k :=
    packCenter_prefix k (fun i hi=>by simp [packExtend,packWordOf,hi])
  unfold packBox
  rw [he]
  exact packLimit_mem ω k

def packMeasure (n:ℕ) : Measure (SpaceTime n) := Measure.map packLimit (packDigitLaw n)

instance packMeasure_probability (n:ℕ) : IsProbabilityMeasure (packMeasure n) :=
  (Measure.isProbabilityMeasure_map_iff (packLimit_measurable n).aemeasurable).2 inferInstance

theorem packMeasure_supported (n:ℕ) : packMeasure n (packSet n)ᶜ=0 := by
  rw [packMeasure,Measure.map_apply (packLimit_measurable n) (packSet_compact n).isClosed.measurableSet.compl]
  have h : packLimit ⁻¹' (packSet n)ᶜ=∅ := by
    ext ω; simp [packLimit_mem_set ω]
  rw [h,measure_empty]

theorem packSet_bounds {n:ℕ} {z:SpaceTime n} (hz:z∈packSet n) :
    (∀ i:Fin n,z.1 i∈Icc (0:ℝ) 1) ∧ timeValue z.2∈Icc (1:ℝ) 2 := by
  obtain ⟨e,he⟩ := mem_iUnion.mp (mem_iInter.mp hz 0)
  exact packBox_zero_bounds he

end Caloric.Actual
