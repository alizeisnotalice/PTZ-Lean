import Caloric.ActualSpatialCounting
import Caloric.ActualRenewalPhysicalCantor
import Caloric.ActualSelectionBoxMeasure

/-! Literal physical groups meeting each source spatial bin. Choose
one actual intersection point per intersected group (only for the
finite counting argument). The already proved stronger normalized
counting bound gives the paper's weaker linear 8R/(bλ) estimate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Finset Real MeasureTheory Function
set_option maxHeartbeats 1000000

def actualSelectionPhysicalGroups {k:ℕ}(ρ R:ℝ)(u:ℤ):Finset (Fin k→Bool):=
  Finset.univ.filter (fun i=>(renewalPhysicalCantorGroup ρ i∩
    {x:Spatial 1|⌊x 0/R⌋=u}).Nonempty)

lemma actualSelectionPhysicalGroups_mem {k:ℕ}{ρ R:ℝ}{x:Spatial 1}{i:Fin k→Bool}
    (hx:x∈renewalPhysicalCantorGroup ρ i):
    i∈actualSelectionPhysicalGroups ρ R ⌊x 0/R⌋:=by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨x,hx,rfl⟩⟩

theorem actualSelectionPhysicalGroups_card {k:ℕ}(hk:0<k){ρ R:ℝ}
    (hρ:0<ρ)(hρs:ρ≤(1/2:ℝ)^8)(hR:ρ^(k-1)≤R)(u:ℤ):
    ((actualSelectionPhysicalGroups (k:=k) ρ R u).card:ℝ)≤
      8*R/(((1/2:ℝ)^18)*ρ^(k-1)):=by
  let b:ℝ:=(1/2:ℝ)^18
  let ell:=ρ^(k-1)
  have hell:0<ell:=pow_pos hρ _
  have hR0:0<R:=hell.trans_le hR
  have hρ1:ρ<1:=by norm_num at hρs;linarith
  let S:=actualSelectionPhysicalGroups (k:=k) ρ R u
  let V(i:Fin k→Bool):Spatial 1:=if h:i∈S then
    ((Finset.mem_filter.mp h).2).choose else (renewalPhysicalCantorGroup_nonempty ρ i).choose
  have hV(i:Fin k→Bool):V i∈renewalPhysicalCantorGroup ρ i:=by
    unfold V
    split
    · exact ((Finset.mem_filter.mp ‹i∈S›).2).choose_spec.1
    · exact (renewalPhysicalCantorGroup_nonempty ρ i).choose_spec
  let x(i:Fin k→Bool):ℝ:=V i 0/ell
  have hx(i:Fin k→Bool):x i∈rescaledCantorPiece b ρ i:=by
    have h0:V i 0∈cantorPiece b ρ i:=
      (renewalScalarPoint_image_coord _ _).mp (hV i)
    exact ⟨V i 0,h0,rfl⟩
  let T:=R/ell
  let y:ℝ:=(u:ℝ)*T
  have hT:1≤T:=(le_div_iff₀ hell).2 (by simpa [ell] using hR)
  have hMem:∀i∈S,x i∈Icc (y-T) (y+T):=by
    intro i hi
    have hF:⌊V i 0/R⌋=u:=by unfold V;rw [dif_pos hi];exact ((Finset.mem_filter.mp hi).2).choose_spec.2
    have hB:=Int.floor_eq_iff.mp hF
    have hL:(u:ℝ)*R≤V i 0:=(le_div_iff₀ hR0).mp hB.1
    have hU:V i 0<((u:ℝ)+1)*R:=(div_lt_iff₀ hR0).mp hB.2
    have hL':y≤x i:=by unfold y T x;apply (le_div_iff₀ hell).2;field_simp [hell.ne'];nlinarith
    have hU':x i≤y+T:=by unfold y T x;apply (div_le_iff₀ hell).2;field_simp [hell.ne'];nlinarith
    exact ⟨by linarith,hU'⟩
  have hCard:((S.card:ℕ):ℝ)≤64*T^(1/8:ℝ):=by
    have hSub:S⊆Finset.univ.filter (fun i=>x i∈Icc (y-T) (y+T)):=by
      intro i hi;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hMem i hi⟩
    exact (by exact_mod_cast Finset.card_le_card hSub : (S.card:ℝ)≤_).trans
      (actual_spatial_group_count hρ hρs hk x hx y T hT)
  have hPow:T^(1/8:ℝ)≤T:=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT (by norm_num:1/8≤(1:ℝ))
  calc
    _≤64*T:=hCard.trans (mul_le_mul_of_nonneg_left hPow (by norm_num))
    _≤(8/b)*T:=mul_le_mul_of_nonneg_right (by unfold b;norm_num) (by linarith)
    _=8*R/(b*ell):=by unfold T;field_simp [show b≠0 by unfold b;norm_num,hell.ne']

/-- Integer budget exactly below the real source estimate. -/
theorem actualSelectionPhysicalGroups_card_floor {k:ℕ}(hk:0<k){ρ R:ℝ}
    (hρ:0<ρ)(hρs:ρ≤(1/2:ℝ)^8)(hR:ρ^(k-1)≤R)(u:ℤ):
    (actualSelectionPhysicalGroups (k:=k) ρ R u).card≤
      ⌊8*R/(((1/2:ℝ)^18)*ρ^(k-1))⌋₊:=
  Nat.le_floor (actualSelectionPhysicalGroups_card hk hρ hρs hR u)

end Caloric.Actual
