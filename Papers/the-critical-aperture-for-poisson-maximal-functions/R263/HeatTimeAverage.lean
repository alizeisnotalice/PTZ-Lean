import R263.HeatHopfEnergy
namespace R263
open MeasureTheory Set Filter Real R245 Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

lemma rpow_iSup_pos {ι:Sort*} (h:ι→ℝ≥0∞) {p:ℝ} (hp:0<p):
    (⨆ i,h i)^p=⨆ i,(h i)^p := by
  exact (ENNReal.orderIsoRpow p hp).map_iSup h

lemma discreteHeatMax_monotone {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (x:HSpace d):
    Monotone (fun N=>discreteHeatMax h g N x) := by
  intro N M hNM
  apply iSup_le
  intro i
  exact le_iSup (fun j:Fin M=>discreteHeatAvg h g (j.val+1) x) (Fin.castLE hNM i)

def discreteHeatMaxAll {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (x:HSpace d) : ℝ≥0∞ :=
  ⨆ N:ℕ,discreteHeatMax h g N x

lemma discreteHeatMaxAll_measurable {d:ℕ} (h:ℝ) {g:HSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (discreteHeatMaxAll h g) :=
  Measurable.iSup fun N=>discreteHeatMax_measurable h hg N

lemma discreteHeatMaxAll_energy {d:ℕ} (h:ℝ) (hh:0≤h) {g:HSpace d→ℝ≥0∞} (hg:Measurable g)
    (hgi:(∫⁻ x,g x)≠⊤) (B:ℝ≥0∞) (hBfin:B≠⊤) (hB:∀ x,g x≤B)
    {p:ℝ} (hp:1<p):
    ∫⁻ x,discreteHeatMaxAll h g x^p≤ENNReal.ofReal (hopfConstant p)*(∫⁻ x,g x^p) := by
  unfold discreteHeatMaxAll
  simp_rw [rpow_iSup_pos _ (by linarith:0<p)]
  rw [lintegral_iSup (fun n=>(discreteHeatMax_measurable h hg n).pow_const _) (fun n m hnm x=>
    ENNReal.rpow_le_rpow (discreteHeatMax_monotone h g x hnm) (by linarith:0≤p))]
  exact iSup_le fun n=>discreteHeatMax_energy h hh hg hgi B hBfin hB hp n

lemma heatPos_sum {d:ℕ} (h:ℝ) {ι:Type*} (S:Finset ι) (f:ι→HSpace d→ℝ≥0∞)
    (hh:0≤h) (hf:∀i∈S,Measurable (f i)) (x:HSpace d) :
    heatPos h (fun z=>∑ i∈S,f i z) x=∑ i∈S,heatPos h (f i) x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [heatPos_const _ hh]
  | @insert i S hnot ih =>
    have hFi:Measurable (f i):=hf i (mem_insert_self _ _)
    have hFS:∀j∈S, Measurable (f j):=fun j hj=>hf j (mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hnot]
    rw [heatPos_add h hFi (Finset.measurable_sum _ hFS),ih hFS]

lemma timeHeat_joint_measurable {d:ℕ} {g:HSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (fun z:ℝ×HSpace d=>heatPos z.1 g z.2) :=
  heatPos_joint_measurable (hg.comp measurable_snd)

lemma timeHeatSlice_measurable {d:ℕ} {g:HSpace d→ℝ≥0∞} (hg:Measurable g) (x:HSpace d):
    Measurable (fun t:ℝ=>heatPos t g x) :=
  (timeHeat_joint_measurable hg).comp (measurable_id.prodMk measurable_const)

lemma heatSums_formula {d:ℕ} (h v:ℝ) (hh:0≤h) (hv:0≤v) {g:HSpace d→ℝ≥0∞}
    (hg:Measurable g) (n:ℕ) (x:HSpace d):
    heatSums h (heatPos v g) n x=∑ j∈Finset.range n,heatPos (v+(j:ℝ)*h) g x := by
  induction n generalizing x with
  | zero => simp [heatSums]
  | succ n ih =>
    rw [heatSums]
    change heatPos v g x+heatPos h (heatSums h (heatPos v g) n) x=_
    have he:heatSums h (heatPos v g) n=(fun z=>∑ j∈Finset.range n,heatPos (v+(j:ℝ)*h) g z):=funext ih
    rw [he,heatPos_sum h (Finset.range n) (fun j z=>heatPos (v+(j:ℝ)*h) g z) hh
      (fun j _=>heatPos_measurable _ hg),Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_succ]
    rw [add_comm (∑ j∈Finset.range n,heatPos (v+((j:ℝ)+1)*h) g x)]

    apply congrArg (fun z=>heatPos v g x+z)
    apply Finset.sum_congr rfl
    intro j hj
    rw [heatPos_semigroup h _ hh (by positivity) hg]
    congr 1
    ring

lemma heatPos_bounded {d:ℕ} (t:ℝ) (ht:0≤t) {g:HSpace d→ℝ≥0∞}
    (B:ℝ≥0∞) (hB:∀x,g x≤B) (x:HSpace d) :
    heatPos t g x≤B := (heatPos_mono t hB x).trans_eq (heatPos_const t ht B x)

lemma lintegral_translate_Ioc (a b:ℝ) (f:ℝ→ℝ≥0∞) (hf:Measurable f):
    ∫⁻ t in Ioc a (a+b),f t=∫⁻ v in Ioc 0 b,f (v+a) := by
  have H: (fun v:ℝ=>v+a) ⁻¹' Ioc a (a+b)=Ioc 0 b := by
    ext v; simp only [Set.mem_preimage,Set.mem_Ioc]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  have hm:MeasurePreserving (fun v:ℝ=>v+a) (volume.restrict (Ioc 0 b)) (volume.restrict (Ioc a (a+b))) := by
    rw [← H]; exact (measurePreserving_add_right volume a).restrict_preimage measurableSet_Ioc
  exact (hm.lintegral_comp hf).symm

lemma heat_integral_grid {d:ℕ} (h:ℝ) (hh:0<h) {g:HSpace d→ℝ≥0∞} (hg:Measurable g)
    (n:ℕ) (x:HSpace d) :
    ∫⁻ t in Ioc 0 ((n:ℝ)*h),heatPos t g x =
      ∫⁻ v in Ioc 0 h,heatSums h (heatPos v g) n x := by
  have hsplit : ∀ n:ℕ, (∫⁻ t in Ioc 0 ((n:ℝ)*h),heatPos t g x)=
      ∑ j∈Finset.range n,∫⁻ v in Ioc 0 h,heatPos (v+(j:ℝ)*h) g x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,← ih,Nat.cast_succ,add_mul,one_mul,
        ← Ioc_union_Ioc_eq_Ioc (by positivity:0≤(n:ℝ)*h) (by linarith: (n:ℝ)*h≤(n:ℝ)*h+h),
        lintegral_union measurableSet_Ioc Ioc_disjoint_Ioc_same,
        lintegral_translate_Ioc _ _ _ (timeHeatSlice_measurable hg x)]
  have hm (j:ℕ) : Measurable (fun v:ℝ=>heatPos (v+(j:ℝ)*h) g x) :=
    (timeHeatSlice_measurable hg x).comp (measurable_id.add_const _)
  rw [hsplit,← lintegral_finset_sum (Finset.range n) (fun j _=>hm j)]
  apply setLIntegral_congr_fun measurableSet_Ioc
  exact Eventually.of_forall fun v hv=>(heatSums_formula h v hh.le hv.1.le hg n x).symm

def heatAverage {d:ℕ} (s:ℝ) (g:HSpace d→ℝ≥0∞) (x:HSpace d):ℝ≥0∞ :=
  (ENNReal.ofReal s)⁻¹ * ∫⁻ t in Ioc 0 s,heatPos t g x

lemma heatAverage_measurable {d:ℕ} (s:ℝ) {g:HSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (heatAverage s g) := by
  unfold heatAverage
  have hm:Measurable (fun z:HSpace d×ℝ=>heatPos z.2 g z.1) :=
    (timeHeat_joint_measurable hg).comp measurable_swap
  exact measurable_const.mul hm.lintegral_prod_right'

end
end R263
