import R210.ActualAnnularReceiver
import R210.ActualMultiscaleAll
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

abbrev CoarseLabel (j:ℕ):=Fin (2^(j+1))
abbrev ScaleLabel (j:ℕ):=Fin (j+2)
abbrev FineLabel (j:ℕ):=CoarseLabel j × Fin (2^(j+1))
def coarseH (j:ℕ):ℝ:=2/(2^(j+1):ℝ)
def refineCount {j:ℕ} (m:ScaleLabel j):ℕ:=2^m.val
def fineH {j:ℕ} (m:ScaleLabel j):ℝ:=coarseH j/(refineCount m:ℝ)
def fineIndex {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):ℕ:=i.1.val*refineCount m+i.2.val
def fineValid {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):Prop:=i.2.val<refineCount m

lemma coarseH_pos (j:ℕ):0<coarseH j:=by unfold coarseH;positivity
lemma refineCount_pos {j:ℕ} (m:ScaleLabel j):0<refineCount m:=by unfold refineCount;positivity
lemma refineCount_le {j:ℕ} (m:ScaleLabel j):refineCount m≤2^(j+1):=by
  unfold refineCount
  apply Nat.pow_le_pow_right (by norm_num)
  omega
lemma fineH_pos {j:ℕ} (m:ScaleLabel j):0<fineH m:=div_pos (coarseH_pos j) (by exact_mod_cast refineCount_pos m)
lemma fineH_eq {j:ℕ} (m:ScaleLabel j):fineH m=dyadicH (coarseH j) m.val:=by simp [fineH,dyadicH,dyadicD,refineCount]

lemma fine_index_div {j:ℕ} (m:ScaleLabel j) (i:FineLabel j) (hi:fineValid m i):
    fineIndex m i/refineCount m=i.1.val:=by
  have hD:=refineCount_pos m
  unfold fineIndex
  rw [Nat.mul_comm i.1.val, Nat.mul_add_div hD, Nat.div_eq_of_lt hi,add_zero]

lemma fine_index_inj {j:ℕ} (m:ScaleLabel j) (i k:FineLabel j) (hi:fineValid m i) (hk:fineValid m k)
    (h:fineIndex m i=fineIndex m k):i=k:=by
  have h1:fineIndex m i/refineCount m=fineIndex m k/refineCount m:=congrArg (fun a=>a/refineCount m) h
  rw [fine_index_div m i hi,fine_index_div m k hk] at h1
  apply Prod.ext (Fin.ext h1)
  apply Fin.ext
  unfold fineIndex at h
  rw [h1] at h;omega

lemma fine_cell_subset_coarse {j:ℕ} (m:ScaleLabel j) (i:FineLabel j) (hi:fineValid m i):
    gridCell (fineH m) (fineIndex m i)⊆gridCell (coarseH j) i.1.val:=by
  intro x hx
  have H:=grid_refine_cell (coarseH_pos j) (refineCount_pos m) hx
  rwa [fine_index_div m i hi] at H

def coarseSpectrum (s:Spectrum) (j:ℕ) (i:CoarseLabel j):Spectrum:=s.apply (gridSymbol (coarseH j) i.val)
def fineSpectrum (s:Spectrum) {j:ℕ} (m:ScaleLabel j) (i:FineLabel j):Spectrum:=
  if fineValid m i then s.apply (gridSymbol (fineH m) (fineIndex m i)) else zeroSpectrum

lemma coarse_grid_coverage {j:ℕ} {x:ℝ} (hx:-1<x) (hx':x≤1):
    ∃ i:CoarseLabel j,x∈gridCell (coarseH j) i.val:=by
  apply grid_exists (coarseH_pos j) hx
  have H:(2^(j+1):ℝ)*coarseH j=2:=by unfold coarseH;field_simp
  have H':((2^(j+1):ℕ):ℝ)=2^(j+1):=by norm_num
  rw [H',H];linarith

lemma fine_coverage {j:ℕ} (m:ScaleLabel j) {x:ℝ} (hx:-1<x) (hx':x≤1):
    ∃ i:FineLabel j,fineValid m i∧x∈gridCell (fineH m) (fineIndex m i):=by
  let D:=refineCount m
  let K:=2^(j+1)
  have hD:0<D:=refineCount_pos m
  have hK:0<K:=pow_pos (by norm_num) _
  have H:(K:ℝ)*(D:ℝ)*fineH m=2:=by
    unfold K D fineH coarseH
    norm_num [Nat.cast_pow]
    field_simp [show (refineCount m:ℝ)≠0 by exact_mod_cast hD.ne']
  obtain ⟨i,hi⟩:=grid_exists (fineH_pos m) hx (M:=K*D) (by rw [Nat.cast_mul,H];linarith)
  let k:CoarseLabel j:=⟨i.val/D,(Nat.div_lt_iff_lt_mul hD).mpr i.isLt⟩
  let l:Fin (2^(j+1)):=⟨i.val%D,(Nat.mod_lt _ hD).trans_le (refineCount_le m)⟩
  have he:fineIndex m (k,l)=i.val:=by
    unfold fineIndex k l
    change i.val/D*D+i.val%D=i.val
    rw [Nat.mul_comm,add_comm,Nat.mod_add_div]
  exact ⟨(k,l),Nat.mod_lt _ hD,by rwa [he]⟩

lemma coarse_spectrum_sum (s:Spectrum) (j:ℕ) (hs:∀ ξ, s ξ≠0→ -1<ξ 0∧ξ 0≤1):
    (sumSpectrum (coarseSpectrum s j)).inverse=s.inverse:=by
  apply Spectrum.inverse_eq_ae _ _
  apply Eventually.of_forall
  intro ξ
  change (∑ i:CoarseLabel j,gridSymbol (coarseH j) i.val ξ*s ξ)=s ξ
  rw [←sum_mul]
  by_cases h:s ξ=0
  · rw [h,mul_zero]
  have H:=hs ξ h
  rw [grid_sum_one (coarseH_pos j) H.1 (M:=2^(j+1)) (by
    have hC:((2^(j+1):ℕ):ℝ)*coarseH j=2:=by unfold coarseH;norm_num [Nat.cast_pow];field_simp
    rw [hC];linarith [H.2]),one_mul]

lemma fine_spectrum_refines (s:Spectrum) {j:ℕ} (hs:∀ ξ, s ξ≠0→ -1<ξ 0∧ξ 0≤1)
    (m:ScaleLabel j) (k:CoarseLabel j) (x:Plane):
    ∑ i∈univ.filter (fun i:FineLabel j=>i.1=k),(fineSpectrum s m i).inverse x=(coarseSpectrum s j k).inverse x:=by
  let F0:FineLabel j→Spectrum:=fun i=>if i.1=k then fineSpectrum s m i else zeroSpectrum
  have H:(sumSpectrum F0).inverse=(coarseSpectrum s j k).inverse:=by
    apply Spectrum.inverse_eq_ae _ _
    apply Eventually.of_forall
    intro ξ
    change (∑ i,F0 i ξ)=gridSymbol (coarseH j) k.val ξ*s ξ
    by_cases hz:s ξ=0
    · have HF:∀ i,F0 i ξ=0:=by intro i;unfold F0 fineSpectrum;split_ifs <;> simp [zeroSpectrum,hz,Spectrum.apply]
      simp [HF,hz]
    have hr:=hs ξ hz
    by_cases hc:ξ 0∈gridCell (coarseH j) k.val
    · obtain ⟨i,hi,hic⟩:=fine_coverage m hr.1 hr.2
      have hCoarse:=fine_cell_subset_coarse m i hi hic
      have hEq:i.1=k:=by
        by_contra hn
        exact Set.disjoint_left.mp (gridCell_disjoint (coarseH_pos j) (fun H=>hn (Fin.ext H))) hCoarse hc
      have HF:F0 i ξ=s ξ:=by
        unfold F0 fineSpectrum
        rw [if_pos hEq,if_pos hi]
        change gridSymbol (fineH m) (fineIndex m i) ξ*s ξ=s ξ
        rw [grid_symbol_value,if_pos hic,one_mul]
      rw [sum_eq_single i]
      · rw [HF,grid_symbol_value,if_pos hc,one_mul]
      · intro l hl hne
        unfold F0 fineSpectrum
        split_ifs with h1 h2
        · change gridSymbol (fineH m) (fineIndex m l) ξ*s ξ=0
          rw [grid_symbol_value,if_neg,zero_mul]
          intro hlc
          have hne':fineIndex m l≠fineIndex m i:=fun H=>hne (fine_index_inj m l i h2 hi H)
          exact Set.disjoint_left.mp (gridCell_disjoint (fineH_pos m) hne') hlc hic
        all_goals rfl
      · simp
    · have HF:∀ i,F0 i ξ=0:=by
        intro i
        unfold F0 fineSpectrum
        split_ifs with hi hv
        · change gridSymbol (fineH m) (fineIndex m i) ξ*s ξ=0
          rw [grid_symbol_value,if_neg,zero_mul]
          intro h
          have HH:=fine_cell_subset_coarse m i hv h
          rw [hi] at HH;exact hc HH
        all_goals rfl
      simp [HF,grid_symbol_value,hc]
  rw [←H,sumSpectrum_inverse,sum_filter]
  apply sum_congr rfl
  intro i hi
  unfold F0
  split_ifs <;> simp [zeroSpectrum_inverse]

end
end R210.Actual
