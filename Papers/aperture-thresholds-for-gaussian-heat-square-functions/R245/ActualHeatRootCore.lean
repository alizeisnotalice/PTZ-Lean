import R245.ActualPositiveCore
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- A real family on actual Euclidean coordinates, with true C_t^1,C_x^2
derivatives and locally uniform bounds. This is a calculus interface only:
the Gaussian family used below is constructed from the actual kernel. -/
structure HeatSmoothFamily (d:ℕ) (T:ℝ) where
  val : ℝ→HeatSpace d→ℝ
  d1 : ℝ→Fin d→HeatSpace d→ℝ
  d2 : ℝ→Fin d→HeatSpace d→ℝ
  dt : ℝ→HeatSpace d→ℝ
  valM : ∀ s,Measurable (val s)
  d1M : ∀ s i,Measurable (d1 s i)
  d2M : ∀ s i,Measurable (d2 s i)
  dtM : ∀ s,Measurable (dt s)
  d1_actual : ∀ s∈Ioo (0:ℝ) T,∀ i x h,
    HasDerivAt (fun h=>val s (coordLine x i h)) (d1 s i (coordLine x i h)) h
  d2_actual : ∀ s∈Ioo (0:ℝ) T,∀ i x h,
    HasDerivAt (fun h=>d1 s i (coordLine x i h)) (d2 s i (coordLine x i h)) h
  dt_actual : ∀ s∈Ioo (0:ℝ) T,∀ x,HasDerivAt (fun s=>val s x) (dt s x) s
  bounded : ∀ a b:ℝ,0<a→a≤b→b<T→∃ M:ℝ,0<M∧∀ s∈Icc a b,∀ x,
    |val s x|≤M∧|dt s x|≤M∧∀ i,|d1 s i x|≤M∧|d2 s i x|≤M

def HeatSmoothFamily.evolve {d:ℕ} {T:ℝ} (H:HeatSmoothFamily d T) (c:ℝ) (hc:0<c):
    HeatSmoothFamily d T where
  val := fun s=>heatR (c*s) (H.val s)
  d1 := fun s i=>heatR (c*s) (H.d1 s i)
  d2 := fun s i=>heatR (c*s) (H.d2 s i)
  dt := fun s x=>c*(∑ i,heatR (c*s) (H.d2 s i) x)+heatR (c*s) (H.dt s) x
  valM := fun s=>heatR_point_measurable _ (H.valM s)
  d1M := fun s i=>heatR_point_measurable _ (H.d1M s i)
  d2M := fun s i=>heatR_point_measurable _ (H.d2M s i)
  dtM := fun s=>(measurable_const.mul (Finset.measurable_sum _ (fun i _=>heatR_point_measurable _ (H.d2M s i)))).add
    (heatR_point_measurable _ (H.dtM s))
  d1_actual := by
    intro s hs i x h
    obtain ⟨M,hM,hb⟩:=H.bounded s s hs.1 le_rfl hs.2
    exact coordDeriv_recenter i (fun x=>heatR_coord_shift_deriv (c*s) (mul_pos hc hs.1)
      (H.valM s) (H.d1M s i) M M hM.le hM.le
      (fun y=>(hb s ⟨le_rfl,le_rfl⟩ y).1) (fun y=>((hb s ⟨le_rfl,le_rfl⟩ y).2.2 i).1) x i
      (H.d1_actual s hs i)) x h
  d2_actual := by
    intro s hs i x h
    obtain ⟨M,hM,hb⟩:=H.bounded s s hs.1 le_rfl hs.2
    exact coordDeriv_recenter i (fun x=>heatR_coord_shift_deriv (c*s) (mul_pos hc hs.1)
      (H.d1M s i) (H.d2M s i) M M hM.le hM.le
      (fun y=>((hb s ⟨le_rfl,le_rfl⟩ y).2.2 i).1) (fun y=>((hb s ⟨le_rfl,le_rfl⟩ y).2.2 i).2) x i
      (H.d2_actual s hs i)) x h
  dt_actual := by
    intro s hs x
    let r:=min (s/2) ((T-s)/2)
    have hr:0<r:=lt_min (by linarith [hs.1]) (by linarith [hs.2])
    have hsa:0<s-r:=by dsimp[r]; have h:=min_le_left (s/2) ((T-s)/2);linarith [hs.1]
    have hsb:s+r<T:=by dsimp[r]; have h:=min_le_right (s/2) ((T-s)/2);linarith [hs.2]
    obtain ⟨M,hM,hb⟩:=H.bounded (s-r) (s+r) hsa (by linarith) hsb
    have hball (v:ℝ) (hv:v∈Metric.ball s r):v∈Icc (s-r) (s+r):=by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hv
      exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have h:=evolving_heatR_deriv c s hc hs.1
      H.valM H.dtM r M M hr hM.le hM.le
      (fun v hv y=>(hb v (hball v hv) y).1)
      (fun v hv y=>(hb v (hball v hv) y).2.1)
      (fun v hv y=>H.dt_actual v ⟨hsa.trans_le (hball v hv).1,(hball v hv).2.trans_lt hsb⟩ y) x
    have hbs (y:HeatSpace d):=hb s (by constructor <;> linarith : s∈Icc (s-r) (s+r)) y
    have hcomm:=heatR_time_commute (c*s) (mul_pos hc hs.1) (H.valM s) (H.d1M s) (H.d2M s)
      M M M hM.le hM.le hM.le (fun y=>(hbs y).1)
      (fun i y=>((hbs y).2.2 i).1) (fun i y=>((hbs y).2.2 i).2) x
      (fun i y h=>H.d1_actual s hs i y h) (fun i y h=>H.d2_actual s hs i y h)
    rw [hcomm,heatR_finsetSum (c*s) (mul_pos hc hs.1).le Finset.univ _
      (fun i _=>H.d2M s i) M hM.le (fun i _ y=>((hbs y).2.2 i).2) x] at h
    exact h
  bounded := by
    intro a b ha hab hbt
    obtain ⟨M,hM,hb⟩:=H.bounded a b ha hab hbt
    let C:=1+M+c*(d:ℝ)*M+M
    have hC:0<C:=by dsimp[C];positivity
    have hMC:M≤C:=by dsimp[C];nlinarith [mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg (α:=ℝ) d)) hM.le]
    refine ⟨C,hC,?_⟩
    intro s hs x
    have hsp:=ha.trans_le hs.1
    have hD (i:Fin d):|heatR (c*s) (H.d2 s i) x|≤M:=heatR_bounded _ (mul_pos hc hsp) (H.d2M s i)
      M hM.le (fun y=>((hb s hs y).2.2 i).2) x
    have hT:=heatR_bounded _ (mul_pos hc hsp) (H.dtM s) M hM.le (fun y=>(hb s hs y).2.1) x
    refine ⟨(heatR_bounded _ (mul_pos hc hsp) (H.valM s) M hM.le
      (fun y=>(hb s hs y).1) x).trans hMC,?_,?_⟩
    · calc
        _ ≤ |c*(∑ i,heatR (c*s) (H.d2 s i) x)|+|heatR (c*s) (H.dt s) x|:=abs_add_le _ _
        _ ≤ c*((d:ℝ)*M)+M:=by
          rw [abs_mul,abs_of_nonneg hc.le]
          apply add_le_add _ hT
          apply mul_le_mul_of_nonneg_left _ hc.le
          calc
            _ ≤ ∑ i,|heatR (c*s) (H.d2 s i) x|:=Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i:Fin d,M:=Finset.sum_le_sum fun i _=>hD i
            _ = _:=by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
        _≤C:=by dsimp[C];nlinarith
    · intro i
      exact ⟨(heatR_bounded _ (mul_pos hc hsp) (H.d1M s i) M hM.le (fun y=>((hb s hs y).2.2 i).1) x).trans hMC,
        (hD i).trans hMC⟩

def HeatSmoothFamily.square {d:ℕ} {T:ℝ} (H:HeatSmoothFamily d T):HeatSmoothFamily d T where
  val := fun s x=>(H.val s x)^2
  d1 := fun s i x=>2*H.val s x*H.d1 s i x
  d2 := fun s i x=>2*((H.d1 s i x)^2+H.val s x*H.d2 s i x)
  dt := fun s x=>2*H.val s x*H.dt s x
  valM := fun s=>(H.valM s).pow_const 2
  d1M := fun s i=>(measurable_const.mul (H.valM s)).mul (H.d1M s i)
  d2M := fun s i=>measurable_const.mul (((H.d1M s i).pow_const 2).add ((H.valM s).mul (H.d2M s i)))
  dtM := fun s=>(measurable_const.mul (H.valM s)).mul (H.dtM s)
  d1_actual := by
    intro s hs i x h
    convert (H.d1_actual s hs i x h).pow 2 using 1
    simp [pow_one]
  d2_actual := by
    intro s hs i x h
    convert ((H.d1_actual s hs i x h).mul (H.d2_actual s hs i x h)).const_mul 2 using 1 <;> ring
  dt_actual := by
    intro s hs x
    convert (H.dt_actual s hs x).pow 2 using 1
    simp [pow_one]
  bounded := by
    intro a b ha hab hbt
    obtain ⟨M,hM,hb⟩:=H.bounded a b ha hab hbt
    refine ⟨4*M^2,by positivity,?_⟩
    intro s hs x
    obtain ⟨hv,hT,hD⟩:=hb s hs x
    have hbmul {A B:ℝ} (hA:|A|≤M) (hB:|B|≤M):|A*B|≤M^2:=by
      rw [abs_mul,pow_two];exact mul_le_mul hA hB (abs_nonneg _) hM.le
    have hbsq {A:ℝ} (hA:|A|≤M):|A^2|≤M^2:=by rw [pow_two];exact hbmul hA hA
    refine ⟨(hbsq hv).trans (by nlinarith),?_,?_⟩
    · rw [mul_assoc,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
      nlinarith [hbmul hv hT]
    · intro i
      obtain ⟨h1,h2⟩:=hD i
      constructor
      · rw [mul_assoc,abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
        nlinarith [hbmul hv h1]
      · rw [abs_mul,abs_of_pos (by norm_num:0<(2:ℝ))]
        nlinarith [abs_add_le ((H.d1 s i x)^2) (H.val s x*H.d2 s i x),hbsq h1,hbmul hv h2]

end
end R245
#print axioms R245.HeatSmoothFamily.evolve
#print axioms R245.HeatSmoothFamily.square
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 9000000

/-- The actual backwards heat root used in the Gaussian comparison. -/
def heatRootFamily {d:ℕ} (T p:ℝ) (hp:1<p)
    (G:HeatSpace d→ℝ) (hG:Measurable G) (ε M:ℝ) (he:0<ε) (hM:0≤M)
    (hGb:∀ y,ε≤G y∧G y≤M):HeatSmoothFamily d T := by
  let α:ℝ:=1/p
  let U:ℝ→HeatSpace d→ℝ:=fun s=>heatR (T-s) G
  let D1:ℝ→Fin d→HeatSpace d→ℝ:=fun s i=>heatR_DK (T-s) G i
  let D2:ℝ→Fin d→HeatSpace d→ℝ:=fun s i=>heatR_D2 (T-s) G i
  let DT:ℝ→HeatSpace d→ℝ:=fun s=>heatR_Dt (T-s) G
  have hα:0<α:=by dsimp[α];positivity
  have hα1:α<1:= (div_lt_one (show 0<p by linarith)).2 hp
  have hGb' (y:HeatSpace d):|G y|≤M:=by rw [abs_of_nonneg (he.le.trans (hGb y).1)];exact (hGb y).2
  have hUm (s:ℝ):Measurable (U s):=heatR_point_measurable _ hG
  have h1m (s:ℝ) (i:Fin d):Measurable (D1 s i):=
    (heatR_DK_joint_measurable i hG).comp (measurable_const.prodMk measurable_id)
  have h2m (s:ℝ) (i:Fin d):Measurable (D2 s i):=
    (heatR_D2_joint_measurable i hG).comp (measurable_const.prodMk measurable_id)
  have hTm (s:ℝ):Measurable (DT s):=
    (heatR_Dt_joint_measurable hG).comp (measurable_const.prodMk measurable_id)
  have hUpos (s:ℝ) (hs:s<T) (x:HeatSpace d):0<U s x:=
    he.trans_le (heatR_preserves_bounds _ (by linarith) hG he.le hM hGb x).1
  have hUD1 (s:ℝ) (hs:s<T) (i:Fin d) (x:HeatSpace d) (h:ℝ):
      HasDerivAt (fun h=>U s (coordLine x i h)) (D1 s i (coordLine x i h)) h:=
    coordDeriv_recenter i (fun y=>heatR_coord_kernel_deriv (T-s) (by linarith)
      hG M hM hGb' y i) x h
  have hUD2 (s:ℝ) (hs:s<T) (i:Fin d) (x:HeatSpace d) (h:ℝ):
      HasDerivAt (fun h=>D1 s i (coordLine x i h)) (D2 s i (coordLine x i h)) h:=
    coordDeriv_recenter i (fun y=>heatR_second_kernel_deriv (T-s) (by linarith)
      hG M hM hGb' y i) x h
  have hUDT (s:ℝ) (hs:s<T) (x:HeatSpace d):
      HasDerivAt (fun s=>U s x) (-DT s x) s := by
    have h:=(heatR_time_kernel_deriv (T-s) (by linarith) hG M hM hGb' x).comp s
      ((hasDerivAt_const s T).sub (hasDerivAt_id s))
    simpa [U,DT,Function.comp_def] using h
  refine
    { val:=fun s x=>(U s x)^α
      d1:=fun s i x=>α*(U s x)^(α-1)*D1 s i x
      d2:=fun s i x=>α*(α-1)*(U s x)^(α-2)*(D1 s i x)^2+α*(U s x)^(α-1)*D2 s i x
      dt:=fun s x=> - (α*(U s x)^(α-1)*DT s x)
      valM:=fun s=>(hUm s).pow_const α
      d1M:=fun s i=>(measurable_const.mul ((hUm s).pow_const _)).mul (h1m s i)
      d2M:=fun s i=>((measurable_const.mul ((hUm s).pow_const _)).mul ((h1m s i).pow_const 2)).add
        ((measurable_const.mul ((hUm s).pow_const _)).mul (h2m s i))
      dtM:=fun s=>((measurable_const.mul ((hUm s).pow_const _)).mul (hTm s)).neg
      d1_actual:=?_
      d2_actual:=?_
      dt_actual:=?_
      bounded:=?_ }
  · intro s hs i x h
    have hder:=(hUD1 s hs.2 i x h).rpow_const (p:=α) (Or.inl (hUpos s hs.2 _).ne')
    convert hder using 1 <;> ring
  · intro s hs i x h
    have hder:=(((hUD1 s hs.2 i x h).rpow_const (p:=α-1) (Or.inl (hUpos s hs.2 _).ne')).const_mul α).mul
      (hUD2 s hs.2 i x h)
    convert hder using 1 <;> ring_nf
  · intro s hs x
    have hder:=(hUDT s hs.2 x).rpow_const (p:=α) (Or.inl (hUpos s hs.2 _).ne')
    convert hder using 1 <;> ring
  · intro a b ha hab hbt
    obtain ⟨D,hD,hDb⟩:=heatR_bounded_derivs (a:=T-b) (b:=T-a)
      (by linarith) (by linarith) hG M hM hGb'
    let C1:=α*ε^(α-1)
    let C2:=|α*(α-1)| *ε^(α-2)
    let C:=1+M^α+C1*D+C2*D^2
    have hC1:0≤C1:=by dsimp[C1];positivity
    have hC2:0≤C2:=by dsimp[C2];positivity
    have hC:0<C:=by dsimp[C];positivity
    refine ⟨C,hC,?_⟩
    intro s hs x
    have htime:T-s∈Icc (T-b) (T-a):=⟨by linarith [hs.2],by linarith [hs.1]⟩
    have hUb : ε≤U s x∧U s x≤M:=heatR_preserves_bounds _ (by linarith [hs.2]) hG he.le hM hGb x
    have hUp:0<U s x:=he.trans_le hUb.1
    have hpow1:(U s x)^(α-1)≤ε^(α-1):=Real.rpow_le_rpow_of_nonpos he hUb.1 (by linarith)
    have hpow2:(U s x)^(α-2)≤ε^(α-2):=Real.rpow_le_rpow_of_nonpos he hUb.1 (by linarith)
    have hC1':α*(U s x)^(α-1)≤C1:=mul_le_mul_of_nonneg_left hpow1 hα.le
    have hC2':|α*(α-1)| *(U s x)^(α-2)≤C2:=mul_le_mul_of_nonneg_left hpow2 (abs_nonneg _)
    have hC1D:C1*D≤C:=by dsimp[C]; nlinarith [Real.rpow_nonneg hM α,mul_nonneg hC2 (sq_nonneg D)]
    have hCM:M^α≤C:=by dsimp[C]; nlinarith [mul_nonneg hC1 hD.le,mul_nonneg hC2 (sq_nonneg D)]
    obtain ⟨hU,hDT,hDs⟩:=hDb (T-s) htime x
    refine ⟨?_,?_,?_⟩
    · rw [abs_of_nonneg (Real.rpow_nonneg hUp.le _)]
      exact (Real.rpow_le_rpow hUp.le hUb.2 hα.le).trans hCM
    · rw [abs_neg,abs_mul,abs_of_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hUp.le _))]
      exact (mul_le_mul hC1' hDT (abs_nonneg _) hC1).trans hC1D
    · intro i
      obtain ⟨hi1,hi2⟩:=hDs i
      constructor
      · rw [abs_mul,abs_of_nonneg (mul_nonneg hα.le (Real.rpow_nonneg hUp.le _))]
        exact (mul_le_mul hC1' hi1 (abs_nonneg _) hC1).trans hC1D
      · have hs2:(D1 s i x)^2≤D^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hi1 _
        calc
          _≤|α*(α-1)*(U s x)^(α-2)*(D1 s i x)^2|+|α*(U s x)^(α-1)*D2 s i x|:=abs_add_le _ _
          _=(|α*(α-1)| *(U s x)^(α-2))*(D1 s i x)^2+(α*(U s x)^(α-1))*|D2 s i x|:=by
            simp only [abs_mul,abs_of_nonneg hα.le,abs_of_nonneg (Real.rpow_nonneg hUp.le (α-2)),
              abs_of_nonneg (Real.rpow_nonneg hUp.le (α-1)),abs_of_nonneg (sq_nonneg (D1 s i x))]
          _≤C2*D^2+C1*D:=add_le_add (mul_le_mul hC2' hs2 (sq_nonneg _) hC2)
            (mul_le_mul hC1' hi2 (abs_nonneg _) hC1)
          _≤C:=by dsimp[C]; nlinarith [Real.rpow_nonneg hM α]

lemma heatRootFamily_val {d:ℕ} (T p:ℝ) (hp:1<p)
    (G:HeatSpace d→ℝ) (hG:Measurable G) (ε M:ℝ) (he:0<ε) (hM:0≤M)
    (hGb:∀ y,ε≤G y∧G y≤M) (s:ℝ) (x:HeatSpace d):
    (heatRootFamily T p hp G hG ε M he hM hGb).val s x=(heatR (T-s) G x)^(1/p):=rfl

lemma heatRootFamily_positive {d:ℕ} (T p:ℝ) (hp:1<p)
    (G:HeatSpace d→ℝ) (hG:Measurable G) (ε M:ℝ) (he:0<ε) (hM:0≤M)
    (hGb:∀ y,ε≤G y∧G y≤M) (s:ℝ) (hs:s≤T) (x:HeatSpace d):
    ε^(1/p)≤(heatRootFamily T p hp G hG ε M he hM hGb).val s x := by
  rw [heatRootFamily_val]
  exact Real.rpow_le_rpow he.le (heatR_preserves_bounds _ (by linarith) hG he.le hM hGb x).1 (by positivity)

lemma heatRootFamily_pde {d:ℕ} (T p:ℝ) (hp:1<p)
    (G:HeatSpace d→ℝ) (hG:Measurable G) (ε M:ℝ) (he:0<ε) (hM:0≤M)
    (hGb:∀ y,ε≤G y∧G y≤M) (s:ℝ) (hs:s<T) (x:HeatSpace d):
    let H:=heatRootFamily T p hp G hG ε M he hM hGb
    (∑ i,H.d2 s i x)+H.dt s x=-(p-1)*(∑ i,(H.d1 s i x)^2/H.val s x) := by
  intro H
  let α:ℝ:=1/p
  let U:=heatR (T-s) G x
  let Z:=fun i:Fin d=>heatR_DK (T-s) G i x
  let W:=fun i:Fin d=>heatR_D2 (T-s) G i x
  let Dt:=heatR_Dt (T-s) G x
  have hU:0<U:=he.trans_le (heatR_preserves_bounds _ (by linarith) hG he.le hM hGb x).1
  have hu:U^α>0:=Real.rpow_pos_of_pos hU _
  have hGb' (y:HeatSpace d):|G y|≤M:=by rw [abs_of_nonneg (he.le.trans (hGb y).1)];exact (hGb y).2
  have hDt:Dt=∑ i,W i:=heatR_Dt_sum_D2 (T-s) (by linarith) hG M hM hGb' x
  change (∑ i, (α*(α-1)*U^(α-2)*(Z i)^2+α*U^(α-1)*W i))+ -(α*U^(α-1)*Dt)=
    -(p-1)*(∑ i,(α*U^(α-1)*Z i)^2/U^α)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hDt]
  have hc:α*(α-1)=-(p-1)*α^2:=by dsimp[α];field_simp [ne_of_gt (by linarith:0<p)] <;> ring <;> simp
  have hpow : (U^(α-1))^2/U^α=U^(α-2):=by
    rw [←Real.rpow_natCast,←Real.rpow_mul hU.le,←Real.rpow_sub hU]
    congr 1; push_cast;ring
  have hterm (i:Fin d):(α*U^(α-1)*Z i)^2/U^α=α^2*U^(α-2)*(Z i)^2:=by
    rw [mul_pow,mul_pow,←hpow]
    ring
  simp_rw [hterm]
  rw [←Finset.mul_sum,hc]
  ring

end
end R245
#print axioms R245.heatRootFamily_pde
