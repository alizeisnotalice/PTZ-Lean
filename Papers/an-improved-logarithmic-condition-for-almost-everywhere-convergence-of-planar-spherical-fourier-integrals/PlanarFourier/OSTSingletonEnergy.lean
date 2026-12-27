import PlanarFourier.OSTDensityEnergyDefs
import PlanarFourier.OSTEnergyPackets
namespace PlanarFourier.OST
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

def singletonTop {ρ:TreeClass}(P:MultiTile ρ):TreeTop:=⟨P.time,P.lowerCenter⟩

lemma singletonTop_rad {ρ:TreeClass}(P:MultiTile ρ):(singletonTop P).rad=P.freq.len/2:=by
  unfold singletonTop TreeTop.rad TreeTop.len
  rw [P.freq_len];ring

lemma singletonTop_band {ρ:TreeClass}(P:MultiTile ρ):
    (singletonTop P).band=P.lowerBand:=by
  unfold TreeTop.band
  rw [singletonTop_rad]
  change Ico (P.lowerCenter-P.freq.len/2) (P.lowerCenter+P.freq.len/2)=P.lowerCell.cell
  unfold MultiTile.lowerCenter Dyadic.center Dyadic.cell
  have hlen:P.lowerCell.len=P.freq.len:=Dyadic.translate_len _ _
  rw [hlen,P.lowerCell.hi_eq_lo_add,hlen]
  congr 1 <;> ring

lemma singletonTop_mem {ρ:TreeClass}(P:MultiTile ρ):
    treeMember P (singletonTop P)∧lOverlaps P (singletonTop P):=by
  constructor
  · refine ⟨Subset.rfl,?_⟩
    rw [singletonTop_band]
    change P.lowerCell.cell⊆P.middle
    refine Set.Subset.trans ?_ P.middle_contains_lower
    rw [P.lowerDouble_eq]
    intro x hx
    have hlen:P.lowerCell.len=P.freq.len:=Dyadic.translate_len _ _
    change P.lowerCell.lo≤x∧x<P.lowerCell.hi at hx
    rw [Dyadic.hi_eq_lo_add,hlen] at hx
    unfold MultiTile.lowerCenter Dyadic.center
    rw [hlen]
    constructor <;> linarith [hx.1,hx.2,P.freq.len_pos]
  · unfold lOverlaps singletonTop
    rw [P.lowerDouble_eq]
    constructor <;> linarith [P.freq.len_pos]

lemma singletonTop_admissible {ρ:TreeClass}{P:MultiTile ρ}{M:ℤ}(hP:P.bounded M):
    (singletonTop P).admissible M:=by
  refine ⟨hP.1,?_,?_⟩
  · have h:=tile_middle_bound hP ((singletonTop_mem P).1.2 (singletonTop P).freq_mem_band)
    exact h.trans (by rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)];norm_num;linarith [show 0≤(2:ℝ)^M by positivity])
  · have hs:=Dyadic.bounded_scale hP.1
    have hscale:-M-2≤P.freq.scale:=by linarith [P.scale_eq]
    let d:ℕ:=(P.freq.scale+M+9).toNat
    have hd:(d:ℤ)=P.freq.scale+M+9:=Int.toNat_of_nonneg (by omega)
    refine ⟨(2*P.lowerCell.index+1)*(2^d:ℕ),?_⟩
    change P.lowerCenter=(((2*P.lowerCell.index+1)*(2^d:ℕ):ℤ):ℝ)*TreeTop.freqStep M
    unfold MultiTile.lowerCenter Dyadic.center Dyadic.lo
    have hlen:P.lowerCell.len=P.freq.len:=Dyadic.translate_len _ _
    rw [hlen]
    push_cast
    have hpow:(2:ℝ)^d*TreeTop.freqStep M=P.freq.len/2:=by
      rw [TreeTop.freqStep,←zpow_natCast,←zpow_add₀ (by norm_num:(2:ℝ)≠0),hd,
        show P.freq.scale+M+9+(-M-10)=P.freq.scale-1 by ring,
        sub_eq_add_neg,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_neg,zpow_one,Dyadic.len]
      ring
    rw [mul_assoc,hpow]
    ring

lemma singleton_coeff_sq {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    (hE:energyBound S M c e)(hc:∀ P,0≤c P){P:MultiTile ρ}(hP:P∈S)(hB:P.bounded M):
    c P≤e^2*P.time.len:=by
  have hT:=singletonTop_admissible hB
  have hP':P∈lTree S (singletonTop P):=mem_lTree.mpr ⟨hP,singletonTop_mem P⟩
  exact (Finset.single_le_sum (fun Q _=>hc Q) hP').trans (hE _ hT)

lemma singleton_coeff_abs {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    (he:0≤e)(hE:energyBound S M (fun P=>‖packetCoefficient f P‖^2) e)
    {P:MultiTile ρ}(hP:P∈S)(hB:P.bounded M):
    ‖packetCoefficient f P‖≤e*Real.sqrt P.time.len:=by
  have h:=singleton_coeff_sq hE (fun _=>by positivity) hP hB
  rw [←Real.sq_sqrt P.time.len_pos.le,←mul_pow] at h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h

end
end PlanarFourier.OST
