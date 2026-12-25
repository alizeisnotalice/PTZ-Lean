import R210.ActualSpectralSupport
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

lemma mem2_normsq {g:Plane→ℂ} (hg:MemLp g 4 volume):
    MemLp (fun x=>‖g x‖^2) 2 volume:=by
  refine ⟨hg.aestronglyMeasurable.norm.pow 2,?_⟩
  have H:=eLpNorm_norm_rpow g (μ:=(volume:Measure Plane)) (p:=2) (q:=2) (by norm_num :0<(2:ℝ))
  norm_num [Real.rpow_two] at H
  rw [H]
  exact ENNReal.pow_lt_top hg.eLpNorm_lt_top

lemma square_norm_integrable {g:Plane→ℂ} (hg:MemLp g 4 volume):
    Integrable (fun x=>‖g x‖^4):=by
  have H:=hg.integrable_norm_rpow (by norm_num) (by norm_num)
  change Integrable (fun x=>‖g x‖^(4:ℝ)) volume at H
  simpa only [←Real.rpow_natCast _ 4,Nat.cast_ofNat] using H

lemma real_mem2_energy {g:Plane→ℝ} (hg:MemLp g 2 volume):
    ((eLpNorm g 2 volume).toReal)^2=∫ x,g x^2:=by
  rw [←Lp.norm_toLp g hg]
  let G:Plane→ℂ:=fun x=>g x
  have hG:MemLp G 2 volume:=hg.ofReal
  have hn:‖hG.toLp G‖=‖hg.toLp g‖:=by
    rw [Lp.norm_toLp,Lp.norm_toLp]
    congr 1
    exact eLpNorm_congr_norm_ae (Eventually.of_forall fun x=>by simp [G])
  rw [←hn,l2_energy]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp] with x hx
  rw [hx,show G x=(g x:ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma weighted_cs_real {g h:Plane→ℝ} (hg:MemLp g 2 volume) (hh:MemLp h 2 volume)
    (hg0:∀ x,0≤g x) (hh0:∀ x,0≤h x):
    (∫ x,g x*h x)≤Real.sqrt (∫ x,g x^2)*Real.sqrt (∫ x,h x^2):=by
  have H:=integral_mul_le_Lp_mul_Lq_of_nonneg (p:=2) (q:=2)
    Real.HolderConjugate.two_two (Eventually.of_forall hg0) (Eventually.of_forall hh0)
    (by simpa using hg) (by simpa using hh)
  simpa [Real.rpow_two,Real.sqrt_eq_rpow] using H

def squareProfile {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):ℝ:=∑ i,‖g i x‖^2
def squareEnergy {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):ℝ:=Real.sqrt (∫ x,(squareProfile g x)^2)

lemma squareProfile_nonneg {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ) (x:Plane):0≤squareProfile g x:=sum_nonneg fun _ _=>sq_nonneg _

lemma squareProfile_mem2 {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):MemLp (squareProfile g) 2 volume:=by
  classical
  have H:=memLp_finset_sum (s:=univ) (fun i _=>mem2_normsq (hg i))
  exact H

lemma squareEnergy_integrable {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume):
    Integrable (fun x=>(squareProfile g x)^2):=by
  have h:=squareProfile_mem2 hg
  simpa [Real.norm_eq_abs,sq_abs] using (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

lemma squareEnergy_sq {ι:Type*} [Fintype ι] (g:ι→Plane→ℂ):squareEnergy g^2=∫ x,(squareProfile g x)^2:=
  Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))

lemma pair_squareProfile {ι:Type*} [Fintype ι] {g:ι→Plane→ℂ} (hg:∀ i,MemLp (g i) 4 volume)
    {h:Plane→ℝ} (hh:MemLp h 2 volume) (hh0:∀ x,0≤h x):
    (∑ i,∫ x,‖g i x‖^2*h x)≤squareEnergy g*Real.sqrt (∫ x,h x^2):=by
  have H:=weighted_cs_real (squareProfile_mem2 hg) hh (squareProfile_nonneg g) hh0
  rw [←integral_finset_sum]
  · simpa [squareProfile,sum_mul,squareEnergy] using H
  · intro i hi
    exact (mem2_normsq (hg i)).integrable_mul hh
end
end R210.Actual
