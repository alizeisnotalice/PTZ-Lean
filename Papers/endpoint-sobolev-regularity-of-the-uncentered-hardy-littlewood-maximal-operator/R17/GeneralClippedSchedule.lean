import R17.GeneralSmoothVariation
namespace R17
open MeasureTheory Set Real Metric Finset Filter
open scoped ENNReal NNReal BigOperators Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1700000

lemma interval_dyadic_number {a b:ℝ} (ha:0<a) (hab:a≤b):
    ∃N:ℕ,dyadicRadius (6*a) N 6 0≤b ∧ b≤2*dyadicRadius (6*a) N 6 0:=by
  have H:∃N:ℕ,b≤2*(a*(2:ℝ)^N):=by
    obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ)<2)
    exact ⟨n,by nlinarith [(div_lt_iff₀ ha).mp hn,show 0≤a*(2:ℝ)^n by positivity]⟩
  let N:=Nat.find H
  have hu:=Nat.find_spec H
  have hlo:a*(2:ℝ)^N≤b:=by
    by_cases hz:N=0
    · simpa [hz] using hab
    · have hh:=Nat.find_min H (show N-1<N by omega)
      have hh':b>2*(a*(2:ℝ)^(N-1)):=lt_of_not_ge hh
      have he:N=N-1+1:=by omega
      conv_lhs => rw [he,pow_succ]
      linarith
  have he:dyadicRadius (6*a) N 6 0=a*(2:ℝ)^N:=by unfold dyadicRadius forwardScale;simp;ring
  exact ⟨N,he.symm ▸ hlo,by rw [he];exact hu⟩

/-- Literal clipped bands for a compact positive interval. Outside the
finite iteration horizon use the full dyadic bands, only to keep all
auxiliary sequences well-defined. -/
def clippedGeneralBandSchedule {a b:ℝ} (ha:0<a) (hab:a≤b) (N:ℕ)
    (hlo:dyadicRadius (6*a) N 6 0≤b):
    GeneralBandSchedule (6*a) N 6:=by
  let s:=6*a
  let r:=dyadicRadius s N 6
  have hs:0<s:=by positivity
  have hL:0<(6:ℝ):=by norm_num
  have hr:∀k,0<r k:=dyadicRadius_pos hs hL N
  have hmono:Antitone r:=fun i j hij=>dyadicRadius_mono hs hL N hij
  have hlast:r N=a:=by unfold r s dyadicRadius forwardScale;field_simp <;> ring
  have h0:r 0≤b:=hlo
  have hlow:∀k≤N,a≤r k:=fun k hk=>hlast ▸ hmono hk
  have hhigh:∀k,r k≤b:=fun k=>(hmono (Nat.zero_le k)).trans h0
  let J:=fun k=>if k≤N then dyadicBand s N 6 k ∩ Set.Icc a b else dyadicBand s N 6 k
  let w:=fun k=>if k=0 then r 0 else 2*r k
  have hJsub:∀k,J k⊆dyadicBand s N 6 k:=by intro k;dsimp [J];split_ifs;exact inter_subset_left;exact subset_rfl
  have hcomp:∀k,IsCompact (J k):=by
    intro k
    unfold J
    split_ifs
    · exact isCompact_Icc.inter isCompact_Icc
    · exact isCompact_Icc
  have hnon:∀k,(J k).Nonempty:=by
    intro k
    by_cases hk:k≤N
    · rw [show J k=dyadicBand s N 6 k∩Set.Icc a b by simp [J,hk]]
      refine ⟨r k,⟨le_rfl,by linarith [hr k]⟩,hlow k hk,hhigh k⟩
    · simpa [J,hk] using dyadicBand_nonempty hs hL N k
  have hhalf:∀k>0,2*r k=r (k-1):=by
    intro k hk
    have H:=dyadicRadius_half s N 6 (k-1)
    rw [show k-1+1=k by omega] at H
    change 2*r k=r (k-1)
    linarith
  have hcurrent:∀k,w k∈J k:=by
    intro k
    by_cases hk:k≤N
    · rw [show J k=dyadicBand s N 6 k∩Set.Icc a b by simp [J,hk]]
      by_cases hz:k=0
      · subst k
        simpa only [w,if_pos rfl] using
          (show r 0∈dyadicBand s N 6 0∩Set.Icc a b from
            ⟨⟨le_rfl,by linarith [hr 0]⟩,hlow 0 (Nat.zero_le _),h0⟩)
      · have hp:0<k:=Nat.pos_of_ne_zero hz
        rw [show w k=2*r k by simp [w,hz]]
        refine ⟨⟨by linarith [hr k],le_rfl⟩,?_,?_⟩
        · linarith [hlow k hk,hr k]
        · rw [hhalf k hp]
          exact hhigh _
    · have hz:k≠0:=by omega
      simp only [J,w,if_neg hk,if_neg hz]
      exact ⟨by linarith [hr k],le_rfl⟩
  have hprev:∀k,0<k→k≤N→w k∈J (k-1):=by
    intro k hk hkN
    have hk':k-1≤N:=by omega
    rw [show J (k-1)=dyadicBand s N 6 (k-1)∩Set.Icc a b by simp [J,hk'],
      show w k=2*r k by simp [w,Nat.ne_of_gt hk],hhalf k hk]
    exact ⟨⟨le_rfl,by linarith [hr (k-1)]⟩,hlow _ hk',hhigh _⟩
  exact ⟨J,w,hcomp,hnon,hJsub,hcurrent,hprev⟩

lemma clippedGeneralBandSchedule_cover {a b:ℝ} (ha:0<a) (hab:a≤b) (N:ℕ)
    (hlo:dyadicRadius (6*a) N 6 0≤b) (hhi:b≤2*dyadicRadius (6*a) N 6 0):
    (⋃k∈(Finset.range (N+1):Set ℕ),(clippedGeneralBandSchedule ha hab N hlo).J k)=Set.Icc a b:=by
  have hs:0<6*a:=by positivity
  have hL:0<(6:ℝ):=by norm_num
  have hlast:dyadicRadius (6*a) N 6 N=a:=by unfold dyadicRadius forwardScale;field_simp <;> ring
  have hCover:=dyadicBand_cover hs hL N N
  rw [hlast] at hCover
  ext r
  constructor
  · intro hr
    obtain ⟨k,hk,hr⟩:=Set.mem_iUnion₂.mp hr
    have hk':k≤N:=by have h:=Finset.mem_range.mp hk;omega
    change r∈(if k≤N then dyadicBand (6*a) N 6 k∩Set.Icc a b else _) at hr
    rw [if_pos hk'] at hr
    exact hr.2
  · intro hr
    have hr':r∈Set.Icc a (2*dyadicRadius (6*a) N 6 0):=⟨hr.1,hr.2.trans hhi⟩
    rw [←hCover] at hr'
    obtain ⟨k,hk,hr'⟩:=Set.mem_iUnion₂.mp hr'
    have hk':k≤N:=by have h:=Finset.mem_range.mp hk;omega
    apply Set.mem_iUnion₂.mpr
    refine ⟨k,hk,?_⟩
    change r∈(if k≤N then dyadicBand (6*a) N 6 k∩Set.Icc a b else _)
    rw [if_pos hk']
    exact ⟨hr',hr⟩

/-- Actual full smooth variation on every compact positive interval. -/
theorem general_smooth_compact_interval_variation (n:ℕ) (hd:2≤n+1) {B0 ρ δ:ℝ}
    (hB0:0≤B0) (hρ:0<ρ) (hδ:0<δ):
    ∃C:ℝ,0<C ∧ ∀ {I0:Type} [Fintype I0] [Nonempty I0] [DecidableEq I0]
      (F0:I0→GeneralPair (n+1) B0 ρ δ) (g:X (n+1)→ℝ),ContDiff ℝ 1 g→HasCompactSupport g→
      ∀a b:ℝ,0<a→a≤b→
      (∫x,‖gradient (generalFiniteBand F0 g (Set.Icc a b)) x‖ ∂volume)≤
        C*(∫x,‖gradient g x‖ ∂volume):=by
  obtain ⟨C,hC,H⟩:=general_smooth_dyadic_variation n hd hB0 hρ hδ
  refine ⟨C,hC,?_⟩
  intro I0 _ _ _ F0 g hg hgc a b ha hab
  obtain ⟨N,hlo,hhi⟩:=interval_dyadic_number ha hab
  let sch:=clippedGeneralBandSchedule ha hab N hlo
  have hCove:=clippedGeneralBandSchedule_cover ha hab N hlo hhi
  have hB:=H F0 g hg hgc (6*a) (by positivity) N sch
  rw [generalDyadicG_fullBand F0 hρ.le sch hg.continuous isCompact_Icc ⟨a,le_rfl,hab⟩ hCove] at hB
  exact hB
end
end R17
