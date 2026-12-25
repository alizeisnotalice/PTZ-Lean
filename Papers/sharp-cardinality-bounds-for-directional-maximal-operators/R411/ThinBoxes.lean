import R411.ThinPlaneFrames
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 500000

def splitBox {a b : ℕ} (l1 u1 : Fin a→ℝ) (l2 u2 : Fin b→ℝ) : Set (DVec (a+b)) :=
  eucBox (Fin.addCases l1 l2) (Fin.addCases u1 u2)
lemma splitBox_mem {a b : ℕ} {l1 u1 : Fin a→ℝ} {l2 u2 : Fin b→ℝ} {x : DVec (a+b)} :
    x∈splitBox l1 u1 l2 u2 ↔
      (∀ i, eucPre x i∈Icc (l1 i) (u1 i)) ∧ (∀ i,eucPost x i∈Icc (l2 i) (u2 i)) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa [splitBox,eucBox] using h (Fin.castAdd b i)
    · intro i
      simpa [splitBox,eucBox] using h (Fin.natAdd a i)
  · rintro ⟨h1,h2⟩
    intro i
    induction i using Fin.addCases with
    | left i => simpa using h1 i
    | right i => simpa using h2 i

lemma splitBox_volume {a b : ℕ} (l1 u1 : Fin a→ℝ) (l2 u2 : Fin b→ℝ) :
    volume (splitBox l1 u1 l2 u2) =
      (∏ i,ENNReal.ofReal (u1 i-l1 i))*(∏ i,ENNReal.ofReal (u2 i-l2 i)) := by
  unfold splitBox
  rw [eucBox_volume,Fin.prod_univ_add]
  simp

lemma eucNorm_le_sum_norm {n : ℕ} (x : DVec n) : ‖x‖≤∑ i, |x i| := by
  have H : (∑ i,EuclideanSpace.single i (x i))=x := by
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    funext j
    rw [map_sum,Finset.sum_apply]
    change (∑ i,EuclideanSpace.single i (x i) j)=x j
    simp [EuclideanSpace.single_apply,Pi.single_apply]
  calc
    ‖x‖ = ‖∑ i,EuclideanSpace.single i (x i)‖ := by rw [H]
    _ ≤ ∑ i,‖EuclideanSpace.single i (x i)‖ := norm_sum_le _ _
    _ = _ := by simp [EuclideanSpace.norm_single,Real.norm_eq_abs]

lemma euc_coord_abs_le_norm {n : ℕ} (x : DVec n) (i : Fin n) : |x i|≤‖x‖ := by
  have H : (x i)^2≤‖x‖^2 := by
    rw [eucNorm_sq_sum]
    exact Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)
  rw [← sq_abs (x i)] at H
  exact le_of_sq_le_sq H (norm_nonneg _)

def thinInputBox (a b : ℕ) (δ s : ℝ) : Set (DVec (a+b)) :=
  splitBox (fun _=>-(3*δ*s)) (fun _=>3*δ*s) (fun _=>-(2*s)) (fun _=>2*s)
def thinBoxTest (a b : ℕ) (δ s : ℝ) : DInput (a+b) :=
  (thinInputBox a b δ s).indicator (fun _=>1)

def thinCenter (a : ℕ) (ha : 0<a) (s : ℝ) : DVec a :=
  (s/3)•EuclideanSpace.single ⟨0,ha⟩ 1

def thinOutputBox (a b : ℕ) (ha : 0<a) (s : ℝ) : Set (DVec (a+b)) :=
  splitBox (fun i=>thinCenter a ha s i-s/(1024*a)) (fun i=>thinCenter a ha s i+s/(1024*a))
    (fun _=>-s) (fun _=>s)

def thinFiberBox (b : ℕ) (t0 δ s : ℝ) : Set (DVec (1+b)) :=
  splitBox (fun _=>t0-δ*s) (fun _=>t0+δ*s)
    (fun _=>-(s/(4*((b:ℝ)+1)))) (fun _=>s/(4*((b:ℝ)+1)))

lemma thinInputBox_volume (a b : ℕ) (δ s : ℝ) :
    volume (thinInputBox a b δ s)=ENNReal.ofReal (6*δ*s)^a*ENNReal.ofReal (4*s)^b := by
  unfold thinInputBox
  rw [splitBox_volume]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [show 3*δ*s- -(3*δ*s)=6*δ*s by ring,show 2*s- -(2*s)=4*s by ring]

lemma thinOutputBox_volume (a b : ℕ) (ha : 0<a) (s : ℝ) :
    volume (thinOutputBox a b ha s)=ENNReal.ofReal (s/(512*a))^a*ENNReal.ofReal (2*s)^b := by
  unfold thinOutputBox
  rw [splitBox_volume]
  have H (i : Fin a) : thinCenter a ha s i+s/(1024*a)-(thinCenter a ha s i-s/(1024*a))=s/(512*a) := by
    have h : (a:ℝ)≠0 := by exact_mod_cast ha.ne'
    field_simp [h]
    ring
  simp only [H,
    show s- -s=2*s by ring,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma thinFiberBox_volume (b : ℕ) (t0 δ s : ℝ) :
    volume (thinFiberBox b t0 δ s)=ENNReal.ofReal (2*δ*s)*ENNReal.ofReal (s/(2*((b:ℝ)+1)))^b := by
  unfold thinFiberBox
  rw [splitBox_volume]
  simp only [show t0+δ*s-(t0-δ*s)=2*δ*s by ring,
    show s/(4*((b:ℝ)+1))- -(s/(4*((b:ℝ)+1)))=s/(2*((b:ℝ)+1)) by field_simp [show (b:ℝ)+1≠0 by positivity]; ring,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]

lemma thinOutput_near {a b : ℕ} (ha : 0<a) {s : ℝ} (hs : 0<s)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s) :
    ‖eucPre x-thinCenter a ha s‖≤s/1024 := by
  have h1 := (splitBox_mem.mp hx).1
  apply (eucNorm_le_sum_norm _).trans
  calc
    _ ≤ ∑ _i : Fin a, s/(1024*a) := by
      apply Finset.sum_le_sum
      intro i _
      have H := h1 i
      change |(eucPre x) i-thinCenter a ha s i|≤s/(1024*a)
      exact abs_le.mpr ⟨by linarith [H.1],by linarith [H.2]⟩
    _ = _ := by
      simp only [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
      field_simp [show (a:ℝ)≠0 by exact_mod_cast ha.ne']
      ring

lemma thinCenter_norm (a : ℕ) (ha : 0<a) {s : ℝ} (hs : 0<s) :
    ‖thinCenter a ha s‖=s/3 := by
  rw [thinCenter,norm_smul,EuclideanSpace.norm_single,norm_one,mul_one,Real.norm_eq_abs,abs_of_pos (by positivity)]

lemma thinOutput_norm {a b : ℕ} (ha : 0<a) {s : ℝ} (hs : 0<s)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s) :
    s/4≤‖eucPre x‖ ∧ ‖eucPre x‖≤s/2 := by
  have H := (abs_norm_sub_norm_le (eucPre x) (thinCenter a ha s)).trans (thinOutput_near ha hs hx)
  rw [thinCenter_norm a ha hs] at H
  exact ⟨by linarith [(abs_le.mp H).1],by linarith [(abs_le.mp H).2]⟩

lemma thinOutput_small_near {a b : ℕ} (ha : 0<a) {s : ℝ} (hs : 0<s)
    {x : DVec (a+b)} (hx : x∈thinOutputBox a b ha s) :
    ‖(-EuclideanSpace.single ⟨0,ha⟩ (1:ℝ):DVec a)- ‖eucPre x‖⁻¹•(-eucPre x)‖≤1/32 := by
  let u : DVec a := EuclideanSpace.single ⟨0,ha⟩ (1:ℝ)
  have hu : ‖u‖=1 := by unfold u; rw [EuclideanSpace.norm_single,norm_one]
  have H0 := thinOutput_near ha hs hx
  obtain ⟨hx0,hx1⟩ := thinOutput_norm ha hs hx
  have hp : 0<‖eucPre x‖ := by linarith
  have H : |‖eucPre x‖-s/3|≤s/1024 :=
    (by simpa [thinCenter_norm a ha hs] using (abs_norm_sub_norm_le (eucPre x) (thinCenter a ha s)).trans H0)
  change ‖-u-‖eucPre x‖⁻¹•(-eucPre x)‖≤1/32
  rw [show -u-‖eucPre x‖⁻¹•(-eucPre x)=‖eucPre x‖⁻¹•(eucPre x-‖eucPre x‖•u) by
    rw [smul_neg,smul_sub,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_inv_mul]
  apply (div_le_iff₀ hp).2
  have HE : eucPre x-‖eucPre x‖•u = (eucPre x-thinCenter a ha s)+(s/3-‖eucPre x‖)•u := by
    unfold thinCenter u
    rw [sub_smul]; abel
  rw [HE]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,hu,mul_one,abs_sub_comm]
  linarith

lemma thinFiber_inside_ball {b : ℕ} {δ s t0 : ℝ} (hd : 0<δ) (hd1 : δ≤1/32)
    (hs : 0<s) (ht0 : s/4≤t0) (ht1 : t0≤s/2) :
    thinFiberBox b t0 δ s⊆ball (0:DVec (1+b)) s := by
  intro y hy
  obtain ⟨h1,h2⟩ := splitBox_mem.mp hy
  have H : ∀ i : Fin 1, |y (Fin.castAdd b i)|≤s/2+δ*s := by
    intro i
    have ht := h1 i
    change y (Fin.castAdd b i)∈Icc (t0-δ*s) (t0+δ*s) at ht
    exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have Hb : ∀ j : Fin b, |y (Fin.natAdd 1 j)|≤s/(4*((b:ℝ)+1)) :=
    fun j=>abs_le.mpr (h2 j)
  have Hsum := eucNorm_le_sum_norm y
  rw [Fin.sum_univ_add,Fin.sum_univ_one] at Hsum
  have HbSum : (∑ j : Fin b, |y (Fin.natAdd 1 j)|)≤s/4 := by
    calc
      _ ≤ ∑ _j : Fin b,s/(4*((b:ℝ)+1)) := Finset.sum_le_sum (fun j _=>Hb j)
      _ = (b:ℝ)*(s/(4*((b:ℝ)+1))) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith
  rw [mem_ball,dist_zero_right]
  have Hδ := mul_le_mul_of_nonneg_right hd1 hs.le
  linarith [H 0,HbSum,Hsum]

end
end R411
