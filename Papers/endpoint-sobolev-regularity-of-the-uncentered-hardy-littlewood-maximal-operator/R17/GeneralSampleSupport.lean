import R17.GeneralSampleGeometry
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

theorem generalFiniteBand_coordinate_support (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ) {g:X d→ℝ} (hg:Continuous g)
    {R s L:ℝ} (hS:Function.support g⊆coordinateBox d R)
    (hLp:0 < L) (hL:6 ≤ L) (hs:0 < s)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJr:∀r∈J,0 < r∧r ≤ 2*s/L):
    Function.support (generalFiniteBand F g J)⊆coordinateBox d (R+s):=by
  intro x hx
  by_contra hbad
  have H:∃i:Fin d,R+s < |x i|:=by
    by_contra! H
    exact hbad H
  obtain ⟨i,hi⟩:=H
  obtain ⟨idx,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  have hr:0 < p.1:=(hJr p.1 hp.1).1
  have hb:‖p.2‖ ≤ 1:=by simpa using (F idx).L.bounded_body hp.2
  have hR:2*p.1 ≤ s:=by
    calc
      _ ≤ 2*(2*s/L):=mul_le_mul (by linarith) (hJr p.1 hp.1).2 hr.le (by linarith)
      _ ≤ s:=by rw [←mul_div_assoc];apply (div_le_iff₀ hLp).mpr;nlinarith [mul_le_mul_of_nonneg_right hL hs.le]
  have hzero:∀ᵐ z∂densityLaw (F idx).κ,g (x-p.1 • p.2+p.1 • z)=0:=by
    filter_upwards [densityLaw_ae_support (F idx).κ] with z hz
    by_contra hn
    have hcoord:=hS hn i
    have hz':‖z‖≤1:=by simpa using hz
    have hB:|p.2 i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hb
    have hZ:|z i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hz'
    have h1:=abs_sub_le (x i) ((x-p.1 • p.2+p.1 • z) i) 0
    have h2:|x i-((x-p.1 • p.2+p.1 • z) i)| ≤ p.1*2:=by
      change |x i-(x i-p.1*p.2 i+p.1*z i)| ≤ _
      rw [show x i-(x i-p.1*p.2 i+p.1*z i)=p.1*(p.2 i-z i) by ring,
        abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [add_le_add hB hZ])) hr.le
    rw [sub_zero,sub_zero] at h1
    change |((x-p.1 • p.2+p.1 • z) i)| ≤ R at hcoord
    linarith only [h1,h2,hcoord,hR,hi,mul_comm p.1 2]
  apply hx
  rw [he,pairValue]
  exact integral_eq_zero_of_ae hzero

lemma generalFiniteBand_compactSupport (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) (hgc:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) {Rmax:ℝ} (hRmax:0<Rmax)
    (hsub:J⊆Ioc 0 Rmax):
    HasCompactSupport (generalFiniteBand F g J):=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hgc.isBounded
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) (R+2*Rmax))
  intro x hx
  by_contra hfar
  have hxR:R+2*Rmax<‖x‖:=by simpa using hfar
  obtain ⟨idx,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  have hr:0<r:=(hsub hp.1).1
  have hr':r≤Rmax:=(hsub hp.1).2
  have hb:‖b‖≤1:=by simpa using (F idx).L.bounded_body hp.2
  have hzero:∀ᵐ z∂densityLaw (F idx).κ,g (x-r • b+r • z)=0:=by
    filter_upwards [densityLaw_ae_support (F idx).κ] with z hz
    have hz':‖z‖≤1:=by simpa using hz
    by_contra hn
    have hN:‖x-r • b+r • z‖≤R:=by simpa using hR (subset_tsupport _ hn)
    have htri:‖x‖≤‖x-r • b+r • z‖+‖r • (b-z)‖:=by
      have H:=norm_add_le (x-r • b+r • z) (r • (b-z))
      rw [show (x-r • b+r • z)+r • (b-z)=x by module] at H
      exact H
    rw [norm_smul,Real.norm_of_nonneg hr.le] at htri
    have hbz:‖b-z‖≤2:=(norm_sub_le _ _).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_left hbz hr.le]
  apply hx
  rw [he,pairValue]
  exact integral_eq_zero_of_ae hzero
end
end R17
