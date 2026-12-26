import Directional.ActualStrongToWeak
namespace Directional
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

lemma rank_one_dim_ratio (h l:Form (EVec 1)) {x y:EVec 1}
    (hx:h x≠0) (hy:h y≠0):l x/h x=l y/h y:=by
  let e:EVec 1:=EuclideanSpace.single 0 1
  have hrepr (z:EVec 1):z=z 0•e:=by
    ext i
    have hi:i=0:=Fin.eq_zero i
    subst i
    simp [e]
  have Hrepr (z:EVec 1):h z=z 0*h e:=by
    calc
      h z=h (z 0•e):=congrArg h (hrepr z)
      _=_:=by simp
  have Lrepr (z:EVec 1):l z=z 0*l e:=by
    calc
      l z=l (z 0•e):=congrArg l (hrepr z)
      _=_:=by simp
  have hE:h e≠0:=by
    intro he
    exact hx (by rw [Hrepr,he,mul_zero])
  have hx0:x 0≠0:=by intro he;exact hx (by rw [Hrepr,he,zero_mul])
  have hy0:y 0≠0:=by intro he;exact hy (by rw [Hrepr,he,zero_mul])
  rw [Hrepr x,Hrepr y,Lrepr x,Lrepr y]
  field_simp [hx0,hy0,hE] <;> ring

/-- There is at most one projective axis in ambient dimensions 0 or 1,
so there cannot be a depth-one tree for disjoint bands. -/
theorem actual_smallDim_rank {D:ℕ} (hD:D<2) (S:Set (EVec D)) {η:ℝ} (hη1:η<1/2):
    adaptiveWeight η S≤(1:ℕ∞):=by
  apply adaptiveWeight_le_iff.mpr
  intro h ht
  obtain ⟨l,⟨x,hx,hxn⟩,⟨y,hy,hyn⟩⟩:=ht
  have he:D=0∨D=1:=by omega
  rcases he with rfl|rfl
  · have hz:x=0:=Subsingleton.elim _ _
    exact hxn (by rw [hz,map_zero])
  · have hq:=rank_one_dim_ratio h l hxn hyn
    have Hx:=abs_le.mp hx.2.2
    have Hy:=abs_le.mp hy.2.2
    linarith [Hx.2,Hy.1]

theorem smallDim_finiteRank {D:ℕ} (hD:D<2) (S:Set (EVec D)) {η:ℝ}
    (hη1:η<1/2):HasFiniteRank η S:=
  ne_top_of_le_ne_top (by norm_num) (actual_smallDim_rank hD S hη1)

/-- Literal implication (2)⇒(1) in every finite ambient dimension. -/
theorem actual_weak_implies_rank_allDim {D:ℕ} (S:Set (EVec D))
    {η p C:ℝ} (hη:0<η) (hη1:η<1/2) (hp:1≤p) (hC:0≤C)
    (hweak:UniformWeakLine volume S p C∨UniformWeakTube volume S p C):
    HasFiniteRank η S:=by
  by_cases hd:2≤D
  · exact actual_weak_implies_finiteRank hd S hη hη1 hp hC hweak
  · exact smallDim_finiteRank (by omega) S hη1

theorem actual_noKakeya_implies_rank_allDim {D:ℕ} (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hK:¬HasKakeyaType volume S):
    HasFiniteRank η S:=by
  by_cases hd:2≤D
  · exact actual_noKakeya_implies_finiteRank hd S hη hη1 hK
  · exact smallDim_finiteRank (by omega) S hη1

theorem actual_weak_excludes_Kakeya_allDim {D:ℕ} (S:Set (EVec D))
    (hS:∀ u∈S,‖u‖=1) {η p C:ℝ} (hη:0<η) (hη1:η<1/2)
    (hp:1≤p) (hC:0≤C)
    (hweak:UniformWeakLine volume S p C∨UniformWeakTube volume S p C):
    ¬HasKakeyaType volume S:=by
  intro hK
  have hc:=finiteRank_sphere_countable hη S hS (actual_weak_implies_rank_allDim S hη hη1 hp hC hweak)
  obtain ⟨A,δ,T,hA,hδ,hanti,hzero,hT,hvol,hlim⟩:=hK
  obtain ⟨n,hn⟩:=(hlim (((A+2)*C)^p+1)).exists
  have hP:∀ P∈T n,tubeProper P∧axisAllowed S P.displacement:=by
    intro P hP
    obtain ⟨hadm,hax⟩:=hT n P hP
    exact ⟨⟨by linarith [hadm.1],hadm.2.1,hadm.2.2.2⟩,hax⟩
  obtain ⟨hF,hb⟩:=actual_countable_union_weak_gain volume hc (T n) hA hp hC hP
    (hvol n).1 (hvol n).2.2.1 (hvol n).2.2.2 hweak
  have hEf:volume (allTubeUnion (T n) 1)≠⊤:=(hvol n).2.2.2
  have hEp:0<volume.real (allTubeUnion (T n) 1):=
    ENNReal.toReal_pos (hvol n).2.2.1.ne' hEf
  rw [←ENNReal.ofReal_toReal hF,←ENNReal.ofReal_toReal hEf,
    ←ENNReal.ofReal_div_of_pos (show 0<(volume (allTubeUnion (T n) 1)).toReal from hEp)] at hn
  have hh:0≤((A+2)*C)^p:=Real.rpow_nonneg (by positivity) _
  have H:=hn.trans (ENNReal.ofReal_le_ofReal hb)
  have H':=ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  simp only [ENNReal.toReal_ofReal hh,ENNReal.toReal_ofReal (by linarith:0≤((A+2)*C)^p+1)] at H'
  linarith

/-- Items (1),(2),(3),(4) of the paper; exactly the implications not
requiring the pending analytic-estimate direction (1)⇒(3). -/
theorem actual_characterization_obstruction_allDim {D:ℕ} (S:Set (EVec D))
    (hS:∀ u∈S,‖u‖=1) {η:ℝ} (hη:0<η) (hη1:η<1/2):
    ((∃ p C:ℝ,1≤p∧0≤C∧(UniformWeakLine volume S p C∨UniformWeakTube volume S p C))→HasFiniteRank η S) ∧
    ((∀ p:ℝ,1<p→∃ C:ℝ,0≤C∧UniformStrongLine volume S p C∧UniformStrongTube volume S p C)→
      (∃ p C:ℝ,1≤p∧0≤C∧(UniformWeakLine volume S p C∨UniformWeakTube volume S p C))) ∧
    ((∃ p C:ℝ,1≤p∧0≤C∧(UniformWeakLine volume S p C∨UniformWeakTube volume S p C))→¬HasKakeyaType volume S) ∧
    ((¬HasKakeyaType volume S)→HasFiniteRank η S):=by
  refine ⟨?_,?_,?_,actual_noKakeya_implies_rank_allDim S hη hη1⟩
  · rintro ⟨p,C,hp,hC,hw⟩
    exact actual_weak_implies_rank_allDim S hη hη1 hp hC hw
  · intro hs
    obtain ⟨C,hC,hL,hT⟩:=hs 2 (by norm_num)
    exact ⟨2,C,by norm_num,hC,Or.inl (actual_strongLine_implies_weak volume S (by norm_num) hC hL)⟩
  · rintro ⟨p,C,hp,hC,hw⟩
    exact actual_weak_excludes_Kakeya_allDim S hS hη hη1 hp hC hw
end
end Directional
