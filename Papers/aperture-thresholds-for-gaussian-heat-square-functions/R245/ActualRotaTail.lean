import R245.ActualCore
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma heatPos_one {d:ℕ} (t:ℝ) (ht:0≤t) (x:HeatSpace d):
    heatPos t (fun _=>1) x=1 := by
  by_cases h:t=0
  · simp [h,heatPos_zero]
  · rw [heatPos,if_neg h]
    simp only [mul_one]
    exact heatDensity_mass _ _ (lt_of_le_of_ne ht (Ne.symm h))

lemma heatPos_add_actual {d:ℕ} (t:ℝ) {g h:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) (hh:Measurable h) (x:HeatSpace d):
    heatPos t (fun y=>g y+h y) x=heatPos t g x+heatPos t h x := by
  by_cases hz:t=0
  · simp [hz,heatPos_zero]
  · simp only [heatPos,if_neg hz,mul_add]
    exact lintegral_add_left ((heatDensity_section_measurable t x).mul hg) _

lemma heatPos_param_measurable {d:ℕ} (t:ℝ) {g:ℝ×HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) : Measurable (fun ax:ℝ×HeatSpace d=>heatPos t (fun y=>g (ax.1,y)) ax.2) := by
  by_cases h:t=0
  · simpa [h,heatPos_zero] using hg
  unfold heatPos
  simp only [if_neg h]
  have h1 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact (((heatDensity_fixed_measurable t).comp h1).mul (hg.comp h2)).lintegral_prod_right'

def rotaValue {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) :=
    heatPos ((j:ℝ)*δ) g

def rotaHit {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) (a:ℝ) (x:HeatSpace d) : ℝ≥0∞ :=
    if ENNReal.ofReal a<rotaValue δ g j x then 1 else 0

/-- Conditional tail of the finite stationary Gaussian path, calculated
by the last-crossing recursion, retaining the real heat law. -/
def rotaTail {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) :
    ℕ→ℝ→HeatSpace d→ℝ≥0∞
  | 0 => rotaHit δ g j
  | n+1 => fun a x =>
      let P:=heatPos δ (rotaTail δ g (j+1) n a) x
      P+rotaHit δ g j a x*(1-P)

lemma rotaHit_joint_measurable {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j:ℕ):
    Measurable (fun ax:ℝ×HeatSpace d=>rotaHit δ g j ax.1 ax.2) := by
  unfold rotaHit rotaValue
  exact measurable_const.ite
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
      ((heatPos_measurable _ hg).comp measurable_snd)) measurable_const

lemma rotaTail_joint_measurable {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ):
    Measurable (fun ax:ℝ×HeatSpace d=>rotaTail δ g j n ax.1 ax.2) := by
  induction n generalizing j with
  | zero => exact rotaHit_joint_measurable δ hg j
  | succ n ih =>
    have hP := heatPos_param_measurable δ (ih (j+1))
    exact hP.add ((rotaHit_joint_measurable δ hg j).mul (measurable_const.sub hP))

lemma rotaTail_measurable {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ) (a:ℝ):
    Measurable (rotaTail δ g j n a) :=
  (rotaTail_joint_measurable δ hg j n).comp (measurable_const.prodMk measurable_id)

lemma rotaHit_le_one {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) (a:ℝ) (x:HeatSpace d):
    rotaHit δ g j a x≤1 := by unfold rotaHit; split <;> simp

lemma rotaTail_le_one {d:ℕ} (δ:ℝ) (hδ:0≤δ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (a:ℝ) (x:HeatSpace d):
    rotaTail δ g j n a x≤1 := by
  induction n generalizing j x with
  | zero => exact rotaHit_le_one δ g j a x
  | succ n ih =>
    rw [rotaTail]
    dsimp
    have hP : heatPos δ (rotaTail δ g (j+1) n a) x≤1 := by
      rw [←heatPos_one δ hδ x]
      exact heatPos_mono δ (fun y=>ih (j+1) y) x
    calc
      _ ≤ heatPos δ (rotaTail δ g (j+1) n a) x+1*(1-heatPos δ (rotaTail δ g (j+1) n a) x) :=
        add_le_add_left (mul_le_mul_right' (rotaHit_le_one δ g j a x) _) _
      _ = 1 := by rw [one_mul,add_tsub_cancel_of_le hP]

lemma rotaHit_le_tail {d:ℕ} (δ:ℝ) (hδ:0≤δ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (a:ℝ) (x:HeatSpace d) :
    rotaHit δ g j a x≤rotaTail δ g j n a x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [rotaTail]
    dsimp
    have hP : heatPos δ (rotaTail δ g (j+1) n a) x≤1 := by
      rw [←heatPos_one δ hδ x]
      exact heatPos_mono δ (fun y=>rotaTail_le_one δ hδ g (j+1) n a y) x
    unfold rotaHit
    split
    · rw [one_mul,add_tsub_cancel_of_le hP]
    · simp

lemma rotaTail_advance {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (a:ℝ) (x:HeatSpace d) :
    heatPos δ (rotaTail δ g (j+1) n a) x≤rotaTail δ g j (n+1) a x := by
  rw [rotaTail]; exact le_self_add

lemma rotaTail_later_hit {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (j n i:ℕ) (hi:i≤n) (a:ℝ) (x:HeatSpace d) :
    heatPos ((i:ℝ)*δ) (rotaHit δ g (j+i) a) x≤rotaTail δ g j n a x := by
  induction n generalizing j i x with
  | zero =>
    have : i=0:=Nat.eq_zero_of_le_zero hi
    subst i
    simpa [rotaTail,heatPos_zero]
  | succ n ih =>
    cases i with
    | zero => simpa [heatPos_zero] using rotaHit_le_tail δ hδ g j (n+1) a x
    | succ i =>
      have hi' : i≤n:=Nat.le_of_succ_le_succ hi
      have hsum : ((i+1:ℕ):ℝ)*δ=δ+(i:ℝ)*δ := by push_cast; ring
      rw [hsum,←heatPos_semigroup δ ((i:ℝ)*δ) hδ (by positivity)
        (show Measurable (rotaHit δ g (j+(i+1)) a) from
          (rotaHit_joint_measurable δ hg _).comp (measurable_const.prodMk measurable_id)) x]
      apply le_trans _ (rotaTail_advance δ g j n a x)
      apply heatPos_mono
      intro y
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1) i hi' y

lemma rotaValue_step {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j:ℕ) (x:HeatSpace d):
    heatPos δ (rotaValue δ g j) x=rotaValue δ g (j+1) x := by
  unfold rotaValue
  rw [heatPos_semigroup δ ((j:ℝ)*δ) hδ (by positivity) hg]
  congr 2
  push_cast; ring

/-- Actual last-crossing inequality. Reversible heat pairing recursively
transfers each layer's value to the first observed location. -/
theorem rotaTail_weak {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (j n:ℕ) (a:ℝ) :
    ENNReal.ofReal a*(∫⁻ x,rotaTail δ g j n a x)≤∫⁻ x,rotaValue δ g j x*rotaTail δ g j n a x := by
  have hm (j:ℕ):Measurable (rotaValue δ g j):=heatPos_measurable _ hg
  have hit_bound (j:ℕ) (x:HeatSpace d) (b:ℝ≥0∞) : ENNReal.ofReal a*(rotaHit δ g j a x*b)≤
    rotaValue δ g j x*(rotaHit δ g j a x*b) := by
    unfold rotaHit
    split
    · rename_i h; exact mul_le_mul_right' h.le _
    · simp
  induction n generalizing j with
  | zero =>
    rw [←lintegral_const_mul _ (rotaTail_measurable δ hg j 0 a)]
    exact lintegral_mono (fun x=>by simpa [rotaTail] using hit_bound j x 1)
  | succ n ih =>
    let P:=heatPos δ (rotaTail δ g (j+1) n a)
    let D:=fun x=>rotaHit δ g j a x*(1-P x)
    have hPm:Measurable P:=heatPos_measurable _ (rotaTail_measurable δ hg _ _ a)
    have hDm:Measurable D:=((rotaHit_joint_measurable δ hg j).comp
      (measurable_const.prodMk measurable_id)).mul (measurable_const.sub hPm)
    have hpart : ENNReal.ofReal a*(∫⁻ x,P x)≤∫⁻ x,rotaValue δ g j x*P x := by
      dsimp [P]
      rw [heatPos_preserves_mass δ hδ (rotaTail_measurable δ hg _ _ a),
        heatPos_reversible δ (hm j) (rotaTail_measurable δ hg _ _ a)]
      simp_rw [rotaValue_step δ hδ hg,mul_comm (rotaTail δ g (j+1) n a _)]
      exact ih (j+1)
    have hDpart : ENNReal.ofReal a*(∫⁻ x,D x)≤∫⁻ x,rotaValue δ g j x*D x := by
      rw [←lintegral_const_mul _ hDm]
      exact lintegral_mono (fun x=>hit_bound j x (1-P x))
    change ENNReal.ofReal a*(∫⁻ x,P x+D x)≤∫⁻ x,rotaValue δ g j x*(P x+D x)
    rw [lintegral_add_left hPm, mul_add]
    simp_rw [mul_add]
    rw [lintegral_add_left ((hm j).mul hPm)]
    exact add_le_add hpart hDpart

end
end R245
#print axioms R245.rotaTail_weak
#print axioms R245.rotaTail_later_hit
