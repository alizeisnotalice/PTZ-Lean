import R17.GeneralAverages
namespace R17
open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]
lemma kernelAvg_dilate (k:GeneralDensity d B) (g:X d→ℝ) (s r:ℝ) (c:X d):
    kernelAvg k (dilateInput s g) c r=kernelAvg k g (s • c) (s*r):=by
  unfold kernelAvg dilateInput
  apply integral_congr_ae (Eventually.of_forall _)
  intro u
  rw [smul_add,smul_smul]
lemma generalFiniteBand_dilate (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) {s:ℝ} (hs:0<s)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) (x:X d):
    generalFiniteBand F (dilateInput s g) ((fun q=>q/s) '' J) x=
      generalFiniteBand F g J (s • x):=by
  let J':=(fun q:ℝ=>q/s) '' J
  have hJ':IsCompact J':=hJ.image (continuous_id.div_const s)
  have hJn':J'.Nonempty:=hJn.image _
  have hgc:Continuous (dilateInput s g):=hg.comp (continuous_const.smul continuous_id)
  apply le_antisymm
  · obtain ⟨i,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hgc hJ' hJn' x
    obtain ⟨q,hq,hqr⟩:=hp.1
    have H:=generalFiniteBand_ge_value F hg hJ i (s • x) (p:=(q,b)) ⟨hq,hp.2⟩
    rw [he]
    simp only [pairValue,Prod.fst,Prod.snd,kernelAvg_dilate,smul_sub,smul_smul]
    have hh:s*r=q:=by
      change q/s=r at hqr
      rw [←hqr];field_simp [hs.ne']
    rwa [hh]
  · obtain ⟨i,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn (s • x)
    have H:=generalFiniteBand_ge_value F hgc hJ' i x (p:=(r/s,b)) ⟨⟨r,hp.1,rfl⟩,hp.2⟩
    rw [he]
    simp only [pairValue,Prod.fst,Prod.snd,kernelAvg_dilate,smul_sub,smul_smul] at H
    have hh:s*(r/s)=r:=by field_simp [hs.ne']
    rw [hh] at H
    exact H
end
end R17
