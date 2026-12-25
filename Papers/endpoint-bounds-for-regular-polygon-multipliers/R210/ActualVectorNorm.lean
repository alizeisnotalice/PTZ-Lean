import R210.ActualLpCompletionTools
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def vectorRoot {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):ℂ:=↑(Real.sqrt (squareProfile g x))

lemma vectorRoot_norm {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):
    ‖vectorRoot g x‖=Real.sqrt (squareProfile g x):=by
  unfold vectorRoot;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

lemma vectorRoot_le_sum {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):
    ‖vectorRoot g x‖≤∑ i,‖g i x‖:=by
  rw [vectorRoot_norm,Real.sqrt_le_iff]
  refine ⟨sum_nonneg fun _ _=>norm_nonneg _,?_⟩
  unfold squareProfile
  rw [pow_two,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun j _=>norm_nonneg (g j x)) hi) (norm_nonneg _)

lemma vectorRoot_mem {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):
    MemLp (vectorRoot g) 4 volume:=by
  have H:MemLp (fun x=>∑ i,‖g i x‖) 4 volume:=memLp_finset_sum _ (fun i _=>(hg i).norm)
  apply H.mono'
  · unfold vectorRoot
    exact Complex.continuous_ofReal.measurable.comp_aemeasurable
      ((squareProfile_mem2 hg).aestronglyMeasurable.aemeasurable.sqrt) |>.aestronglyMeasurable
  · exact Eventually.of_forall (vectorRoot_le_sum g)

lemma vectorRoot_triangle {ι:Type*} [Fintype ι] (g h:ι→Plane→ℂ) (x:Plane):
    ‖vectorRoot (g+h) x‖≤‖vectorRoot g x+vectorRoot h x‖:=by
  rw [vectorRoot_norm]
  let a:=fun i=>‖g i x‖
  let b:=fun i=>‖h i x‖
  have H:=Real.sum_mul_le_sqrt_mul_sqrt univ a b
  let A:=Real.sqrt (squareProfile g x)
  let B:=Real.sqrt (squareProfile h x)
  have hA:0≤A:=Real.sqrt_nonneg _
  have hB:0≤B:=Real.sqrt_nonneg _
  have HA:A^2=∑ i,a i^2:=Real.sq_sqrt (squareProfile_nonneg g x)
  have HB:B^2=∑ i,b i^2:=Real.sq_sqrt (squareProfile_nonneg h x)
  have HE:squareProfile (g+h) x≤(A+B)^2:=by
    unfold squareProfile
    calc
      _≤∑ i,(a i+b i)^2:=sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
      _=(∑ i,a i^2)+(∑ i,b i^2)+2*(∑ i,a i*b i):=by
        simp_rw [show ∀ i,(a i+b i)^2=a i^2+b i^2+2*(a i*b i) by intro i;ring,sum_add_distrib,mul_sum]
      _≤_:=by
        change ∑ i,a i^2+∑ i,b i^2+2*∑ i,a i*b i≤_
        rw [←HA,←HB]
        change ∑ i,a i*b i≤A*B at H
        nlinarith
  have H':Real.sqrt (squareProfile (g+h) x)≤A+B:=(Real.sqrt_le_iff.mpr ⟨add_nonneg hA hB,HE⟩)
  change _≤‖(A:ℂ)+(B:ℂ)‖
  rw [←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (add_nonneg hA hB)]
  exact H'

def vectorNorm {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):ℝ:=(eLpNorm (vectorRoot g) 4 volume).toReal

lemma vectorNorm_nonneg {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):0≤vectorNorm g:=ENNReal.toReal_nonneg

lemma vectorNorm_triangle {ι:Type*} [Fintype ι] {g h:ι→Plane→ℂ}
    (hg:∀ i,MemLp (g i) 4 volume) (hh:∀ i,MemLp (h i) 4 volume):
    vectorNorm (g+h)≤vectorNorm g+vectorNorm h:=by
  have hG:=vectorRoot_mem hg
  have hH:=vectorRoot_mem hh
  have H: eLpNorm (vectorRoot (g+h)) 4 volume≤eLpNorm (vectorRoot g) 4 volume+eLpNorm (vectorRoot h) 4 volume:=
    (eLpNorm_mono (vectorRoot_triangle g h)).trans (eLpNorm_add_le hG.aestronglyMeasurable hH.aestronglyMeasurable (by norm_num))
  have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hG.eLpNorm_ne_top,hH.eLpNorm_ne_top⟩) H
  rw [ENNReal.toReal_add hG.eLpNorm_ne_top hH.eLpNorm_ne_top] at HH
  exact HH

lemma vectorNorm_neg {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):vectorNorm (-g)=vectorNorm g:=by
  unfold vectorNorm
  congr 1
  apply eLpNorm_congr_norm_ae
  exact Eventually.of_forall fun x=>by rw [vectorRoot_norm,vectorRoot_norm];unfold squareProfile;simp

lemma vectorNorm_le_sum {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):
    vectorNorm g≤∑ i,(eLpNorm (g i) 4 volume).toReal:=by
  have H:eLpNorm (vectorRoot g) 4 volume≤eLpNorm (fun x=>∑ i,‖g i x‖) 4 volume:=eLpNorm_mono (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _=>norm_nonneg _)];exact vectorRoot_le_sum g x)
  have H1:eLpNorm (fun x=>∑ i,‖g i x‖) 4 volume≤∑ i,eLpNorm (g i) 4 volume:=by
    have H:=eLpNorm_sum_le (p:=4) (s:=Finset.univ) (f:=fun i x=>‖g i x‖) (fun i _=>(hg i).aestronglyMeasurable.norm) (by norm_num)
    have he:(∑ i:ι,fun x=>‖g i x‖)=(fun x=>∑ i,‖g i x‖):=by ext x;simp [Finset.sum_apply]
    rw [he] at H
    simpa [eLpNorm_norm] using H
  have Hfin:(∑ i,eLpNorm (g i) 4 volume)≠⊤:=ENNReal.sum_ne_top.mpr (fun i _=>(hg i).eLpNorm_ne_top)
  have HH:=ENNReal.toReal_mono Hfin (H.trans H1)
  rwa [ENNReal.toReal_sum (fun i _=>(hg i).eLpNorm_ne_top)] at HH

lemma vectorNorm_sq {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):
    vectorNorm g^2=squareEnergy g:=by
  have H:=eLpNorm_pow4_integral (vectorRoot_mem hg)
  have H':(∫ x,‖vectorRoot g x‖^4)=∫ x,(squareProfile g x)^2:=by
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by change ‖vectorRoot g x‖^4=(squareProfile g x)^2;rw [vectorRoot_norm,show (4:ℕ)=2*2 by norm_num,pow_mul,Real.sq_sqrt (squareProfile_nonneg g x)]
  rw [H'] at H
  have HH:=congrArg ENNReal.toReal H
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (integral_nonneg fun x=>sq_nonneg _)] at HH
  change vectorNorm g^4=∫ x,(squareProfile g x)^2 at HH
  have HE:=squareEnergy_sq g
  have hG:0≤vectorNorm g^2:=sq_nonneg _
  have hE:0≤squareEnergy g:=Real.sqrt_nonneg _
  have Hsq:(vectorNorm g^2)^2=(squareEnergy g)^2:=by rw [←pow_mul,HE];exact HH
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp Hsq with he|he
  · exact he
  · linarith


lemma vectorNorm_dist {ι:Type*} [Fintype ι] {g h:ι→Plane→ℂ}
    (hg:∀ i,MemLp (g i) 4 volume) (hh:∀ i,MemLp (h i) 4 volume):
    |vectorNorm g-vectorNorm h|≤∑ i,(eLpNorm (g i-h i) 4 volume).toReal:=by
  have hD:∀ i,MemLp ((g-h) i) 4 volume:=fun i=>(hg i).sub (hh i)
  have H:=vectorNorm_triangle hh hD
  have he:h+(g-h)=g:=by abel
  rw [he] at H
  have hD':∀ i,MemLp ((h-g) i) 4 volume:=fun i=>(hh i).sub (hg i)
  have H':=vectorNorm_triangle hg hD'
  have he':g+(h-g)=h:=by abel
  rw [he'] at H'
  have HE:h-g= -(g-h):=by ext i x;simp
  rw [HE,vectorNorm_neg] at H'
  have Hsum:vectorNorm (g-h)≤∑ i,(eLpNorm (g i-h i) 4 volume).toReal:=vectorNorm_le_sum hD
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem squareEnergy_tendsto {ι:Type*} [Fintype ι] (g:ℕ→ι→Plane→ℂ) (f:ι→Plane→ℂ)
    (hg:∀ n i,MemLp (g n i) 4 volume) (hf:∀ i,MemLp (f i) 4 volume)
    (h:∀ i,Tendsto (fun n=>eLpNorm (g n i-f i) 4 volume) atTop (𝓝 0)):
    Tendsto (fun n=>squareEnergy (g n)) atTop (𝓝 (squareEnergy f)):=by
  have H:∀ i,Tendsto (fun n=>(eLpNorm (g n i-f i) 4 volume).toReal) atTop (𝓝 0):=by
    intro i
    have HH:ContinuousAt ENNReal.toReal (0:ℝ≥0∞):=ENNReal.continuousAt_toReal (by norm_num)
    simpa using HH.tendsto.comp (h i)
  have Hsum:Tendsto (fun n=>∑ i,(eLpNorm (g n i-f i) 4 volume).toReal) atTop (𝓝 0):=by
    simpa using tendsto_finset_sum _ (fun i (_:i∈Finset.univ)=>H i)
  have hV:Tendsto (fun n=>vectorNorm (g n)) atTop (𝓝 (vectorNorm f)):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _=>abs_nonneg _) (fun n=>vectorNorm_dist (hg n) hf) Hsum
  have HH:=hV.pow 2
  simp_rw [vectorNorm_sq (hg _)] at HH
  rw [vectorNorm_sq hf] at HH
  exact HH

end
end R210.Actual
