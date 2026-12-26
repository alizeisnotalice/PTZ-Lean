import R339.CSWZStickyScale
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def highFiberSet {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(r R M:ℝ):Finset (Param (k+m)):=
  P.filter fun p=> M ≤ (fiberCount P θ p r R:ℝ)
lemma highFiberSet_mem {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{r R M:ℝ}{p:Param (k+m)}:
    p∈highFiberSet P θ r R M↔p∈P∧M ≤ (fiberCount P θ p r R:ℝ):=Finset.mem_filter

lemma fiberCandidate_mono {k m:ℕ}{P Q:Finset (Param (k+m))}(hPQ:P⊆Q)(θ:Param (k*m))(p:Param (k+m))
    {r r' R R':ℝ}(hr:r=r')(hR:R ≤ R'):
    fiberCandidate P θ p r R⊆fiberCandidate Q θ p r' R':=by
  intro q hq
  obtain ⟨hq,h1,h2⟩:=fiberCandidate_mem.mp hq
  exact fiberCandidate_mem.mpr ⟨hPQ hq,hr ▸ h1,h2.trans hR⟩

lemma fiberCount_mono_R {k m:ℕ}{P Q:Finset (Param (k+m))}(hPQ:P⊆Q)(θ:Param (k*m))(p:Param (k+m))
    {r R R':ℝ}(hR:R ≤ R'):
    fiberCount P θ p r R ≤ fiberCount Q θ p r R':=
  Finset.card_le_card (Finset.image_subset_image (fiberCandidate_mono hPQ θ p rfl hR))

def windowScale (L R:ℝ):ℝ:=(2*L*R)⁻¹
def windowTranslation {d:ℕ}(L R:ℝ)(c:Param d):Param d:=(fun _=> 1/2)-windowScale L R • c
def windowSupport {d:ℕ}(P:Finset (Param d))(L R:ℝ)(c:Param d):Finset (Param d):=
  (closedPart P c (L*R)).image (affineGridMap (windowScale L R) (windowTranslation L R c))

lemma window_scale_pos {L R:ℝ}(hL:0 < L)(hR:0 < R):0 < windowScale L R:=by unfold windowScale;positivity

lemma window_box {d:ℕ}(P:Finset (Param d)){L R:ℝ}(hL:0 < L)(hR:0 < R)(c:Param d):
    ∀x∈windowSupport P L R c,x∈unitCube d:=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  have hD:dist p c ≤ L*R:=(closedPart_mem.mp hp).2
  have ha:=window_scale_pos hL hR
  intro i
  have H:= (dist_le_pi_dist p c i).trans hD
  rw [Real.dist_eq] at H
  have hA:windowScale L R*(L*R)=1/2:=by unfold windowScale;field_simp [hL.ne',hR.ne'] <;> ring
  change 0 ≤ windowScale L R*p i+(1/2-windowScale L R*c i)∧windowScale L R*p i+(1/2-windowScale L R*c i) ≤ 1
  obtain ⟨h1,h2⟩:=abs_le.mp H
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1 ha.le,hA]
  · nlinarith only [mul_le_mul_of_nonneg_left h2 ha.le,hA]

/-- A local high approximate fiber belongs to the actual scaled
window's global high fiber. All witnesses map from the local support;
the only loss is the verified fixed 7^m cover comparison. -/
theorem local_high_to_window {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {r R L M:ℝ}(hr:0 < r)(hR:r ≤ R)(hL:(m:ℝ)+3 ≤ L)(u:Actual.Lattice (k+m))(p:Param (k+m))
    (hp:p∈P)(hpCell:gridIndex R p=u)(hM:M ≤ (fiberCount P θ p r R:ℝ)):
    let c:=gridCenter R u
    let a:=windowScale L R
    affineGridMap a (windowTranslation L R c) p∈highFiberSet (windowSupport P L R c) θ (a*r) 1 (M/(7:ℝ)^m):=by
  let c:=gridCenter R u
  let a:=windowScale L R
  let Q:=closedPart P c (L*R)
  have hL0:0 < L:=by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hR0:=hr.trans_le hR
  have ha:=window_scale_pos hL0 hR0
  have hD:dist p c ≤ R:=grid_dist_center hR0 ((gridCell_iff hR0 _ _).mpr hpCell)
  have hpQ:p∈Q:=closedPart_mem.mpr ⟨hp,hD.trans (by nlinarith only [hL,hR0,Nat.cast_nonneg (α:=ℝ) m,mul_nonneg (show 0 ≤ L-1 by linarith [Nat.cast_nonneg (α:=ℝ) m]) hR0.le])⟩
  have hSub:fiberCandidate P θ p r R⊆Q:=by
    intro q hq
    have hd:=fiberCandidate_located hθ hr.le hR hq
    have H:=dist_triangle q p c
    have hD':dist q c ≤ L*R:=by
      have HH:=mul_le_mul_of_nonneg_right hL hR0.le
      linarith only [H,hd,hD,HH]
    exact closedPart_mem.mpr ⟨(fiberCandidate_mem.mp hq).1,hD'⟩
  have hEq:fiberCandidate Q θ p r R=fiberCandidate P θ p r R:=by
    ext q
    constructor
    · intro hq
      obtain ⟨hq,h1,h2⟩:=fiberCandidate_mem.mp hq
      exact fiberCandidate_mem.mpr ⟨(closedPart_mem.mp hq).1,h1,h2⟩
    · intro hq
      exact fiberCandidate_mem.mpr ⟨hSub hq,(fiberCandidate_mem.mp hq).2⟩
  have hCount:fiberCount Q θ p r R=fiberCount P θ p r R:=by unfold fiberCount fiberCode;rw [hEq]
  have hAf:=affine_fiberCount_lower ha hr Q θ (windowTranslation L R c) p R
  rw [hCount] at hAf
  have haR:a*R ≤ 1:=by
    have he:a*R=(2*L)⁻¹:=by unfold a windowScale;field_simp [hL0.ne',hR0.ne'] <;> ring
    rw [he]
    apply inv_le_one_of_one_le₀
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hMon:=fiberCount_mono_R (fun _ h=> h) θ (affineGridMap a (windowTranslation L R c) p)
    (r:=a*r) (P:=windowSupport P L R c) (Q:=windowSupport P L R c) haR
  refine highFiberSet_mem.mpr ⟨Finset.mem_image_of_mem _ hpQ,?_⟩
  apply (div_le_iff₀ (by positivity:0 < (7:ℝ)^m)).mpr
  have H:(fiberCount P θ p r R:ℝ) ≤ (fiberCount (windowSupport P L R c) θ (affineGridMap a (windowTranslation L R c) p) (a*r) (a*R):ℝ)*(7:ℝ)^m:=by
    exact_mod_cast hAf
  exact hM.trans (H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMon) (by positivity)))

end
end R339.CSWZ
