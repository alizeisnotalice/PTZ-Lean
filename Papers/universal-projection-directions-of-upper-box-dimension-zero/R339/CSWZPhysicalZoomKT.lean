import R339.CSWZFurstLocalBranchGain
import R339.CSWZUniformZoom
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Actual physical zoom inside an occupied dyadic cube preserves strict
half-open coordinates. -/
lemma zoomMap_half {d n:ℕ}{p q:Param d}(hq:snap (dyScale n) p=q):
    ∀i,0≤zoomMap n q p i∧zoomMap n q p i<1:=by
  subst q
  intro i
  let Δ:=dyScale n
  have hΔ:=dyScale_pos n
  have hp:=((gridCell_iff hΔ p (gridIndex Δ p)).mpr rfl) i
  have hLo:0≤p i-snap Δ p i:=sub_nonneg.mpr hp.1
  have hHi:p i-snap Δ p i<Δ:=by change p i-(gridIndex Δ p i:ℝ)*Δ<Δ;linarith only [hp.2]
  change 0≤Δ⁻¹*(p i-snap Δ p i)∧Δ⁻¹*(p i-snap Δ p i)<1
  exact ⟨mul_nonneg (inv_nonneg.mpr hΔ.le) hLo,(mul_lt_mul_of_pos_left hHi (inv_pos.mpr hΔ)).trans_eq (inv_mul_cancel₀ hΔ.ne')⟩

/-- Exact literal KT nonconcentration under an arbitrary physical-depth
spatial zoom, not just a macro-grid depth. The same constant suffices:
a nonempty local grid cell maps into ONE aligned original dyadic cell. -/
theorem actual_zoom_literal_KT {d j n:ℕ}(hn:n≤j){P W:Finset (Param d)}(hPg:GridPoints (dyScale j) P)
    (hW:W⊆P)(q:Param d)(hq:∀p∈W,snap (dyScale n) p=q)
    {t C:ℝ}(hC:0≤C)(H:LiteralGridKatzTao (dyScale j) t C j P):
    LiteralGridKatzTao (dyScale (j-n)) t C (j-n) (zoomPoints n q W):=by
  let Z:=zoomPoints n q W
  have hZG:GridPoints (dyScale (j-n)) Z:=zoomPoints_grid hn W (gridPoint_subset hPg hW) q hq
  intro i hi v
  let A:=Z.filter fun z=>z∈gridCell (dyScale i) v
  rw [gridPoint_card (dyScale_pos _) (gridPoint_subset hZG (Finset.filter_subset _ _))]
  change (A.card:ℝ)≤_
  by_cases ha:A.Nonempty
  · obtain ⟨z,hz⟩:=ha
    obtain ⟨p,hp,hpz⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hz).1
    let u:=gridIndex (dyScale (n+i)) p
    have hni:n≤n+i:=by omega
    have hin:n+i≤j:=by omega
    have hCell: snap (dyScale i) (zoomMap n q p)=gridCenter (dyScale i) v:=by
      change gridCenter (dyScale i) (gridIndex (dyScale i) (zoomMap n q p))=_
      rw [hpz,(gridCell_iff (dyScale_pos i) z v).mp (Finset.mem_filter.mp hz).2]
    have hSub:A⊆(P.filter fun x=>x∈gridCell (dyScale (n+i)) u).image (zoomMap n q):=by
      intro x hx
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).1
      have hyC:snap (dyScale i) (zoomMap n q y)=gridCenter (dyScale i) v:=
        congrArg (gridCenter (dyScale i)) ((gridCell_iff (dyScale_pos i) _ _).mp (Finset.mem_filter.mp hx).2)
      have HE:snap (dyScale i) (zoomMap n q y)=snap (dyScale i) (zoomMap n q p):=hyC.trans hCell.symm
      have h1:=snap_zoomMap hni y q (hq y hy)
      have h2:=snap_zoomMap hni p q (hq p hp)
      rw [show n+i-n=i by omega] at h1 h2
      rw [h1,h2] at HE
      have hFine:=zoomMap_injective n q HE
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hW hy,(gridCell_iff (dyScale_pos (n+i)) _ _).mpr
        (gridCenter_injective (dyScale_pos _) hFine)⟩,rfl⟩
    have HH:=H (n+i) hin u
    rw [gridPoint_card (dyScale_pos j) (gridPoint_subset hPg (Finset.filter_subset _ _))] at HH
    have hRatio:dyScale (n+i)/dyScale j=dyScale i/dyScale (j-n):=by
      have E:dyScale j=dyScale n*dyScale (j-n):=by
        calc
          dyScale j=dyScale (n+(j-n)):=congrArg dyScale (by omega)
          _=_:=dyScale_add_nat _ _
      rw [dyScale_add_nat,E]
      field_simp [(dyScale_pos n).ne',(dyScale_pos (j-n)).ne'] <;> ring
    rw [hRatio] at HH
    exact (show (A.card:ℝ)≤((P.filter fun x=>x∈gridCell (dyScale (n+i)) u).card:ℝ) by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le).trans HH
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg (dyScale_pos _).le (dyScale_pos _).le) _)

/-- Actual physical cell contribution to the larger-drop global count
(3.37). The previous actual KT estimate is applied to a genuine aligned
zoom set. Every selected normalized direction cell carries at least H
distinct original fine directions; the exact affine recovery is the
previously kernel-checked affine_zoom_local_lower. -/
theorem actual_physical_zoom_KT_gain {k m j n:ℕ}(hn:n≤j){P W:Finset (Param (k+m))}
    (hPg:GridPoints (dyScale j) P)(hW:W⊆P)(hWn:W.Nonempty)(q:Param (k+m))(hq:∀p∈W,snap (dyScale n) p=q)
    {s e loss C:ℝ}(hC:0≤C)(hCbar:C≤(dyScale (j-n))^(-e))
    (hP:LiteralGridKatzTao (dyScale j) (k:ℝ) C j P)
    (hK:PositiveKTAt 1 k m (j-n) s e loss)
    (S T:Param (k+m)→Finset (Lattice (k*m)))(M H:ℕ)(hM:0<M)
    (hCard:∀p∈W,(T p).card=M)(hDir:∀p∈W,∀g∈T p,StrictGridDirection (j-n) g)
    (hSp:∀p∈W,directionGridSpread (j-n) (T p) s ((dyScale (j-n))^(-e)))
    (hChild:∀p∈W,∀g∈T p,H≤((S p).filter fun v=>directionParent j (j-n) v=g).card):
    dyScale (j-n)^loss*(W.card:ℝ)*(M:ℝ)*(H:ℝ) ≤ ((2*m+5:ℕ)^k:ℝ)*(affineGridFamily j W S).card:=by
  let Z:=zoomPoints n q W
  unfold PositiveKTAt at hK
  simp only [baseScale,one_mul] at hK
  let V:=zoomShadings n q T
  have hZn:Z.Nonempty:=hWn.image _
  have hZG:=zoomPoints_grid hn W (gridPoint_subset hPg hW) q hq
  have hHalf:∀x∈Z,∀i,0≤x i∧x i<1:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact zoomMap_half (hq p hp)
  have hZ0:=actual_zoom_literal_KT hn hPg hW q hq hC hP
  have hZKT:LiteralGridKatzTao (dyScale (j-n)) (k:ℝ) ((dyScale (j-n))^(-e)) (j-n) Z:=fun i hi v=>
    (hZ0 i hi v).trans (mul_le_mul_of_nonneg_right hCbar (Real.rpow_nonneg (div_nonneg (dyScale_pos _).le (dyScale_pos _).le) _))
  have hRep:∀x∈Z,q+dyScale n • x∈W:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    rwa [zoomMap_inv]
  have HH:dyScale (j-n)^loss*(Z.card:ℝ)*(M:ℝ)≤(affineGridFamily (j-n) Z V).card:=by
    simpa only [baseScale,one_mul] using hK Z hZn hHalf hZG hZKT M hM V
      (fun x hx=>hCard _ (hRep x hx)) (fun x hx g hg=>hDir _ (hRep x hx) g hg) (fun x hx=>hSp _ (hRep x hx))
  rw [show Z.card=W.card from zoomPoints_card _ _ _] at HH
  have HA:((affineGridFamily (j-n) Z V).card:ℝ)*(H:ℝ) ≤ ((2*m+5:ℕ)^k:ℝ)*(affineGridFamily j W S).card:=by
    have E:=affine_zoom_local_lower hn q W hq S T H hChild
    exact_mod_cast (E.trans_eq (mul_comm _ _))
  exact (mul_le_mul_of_nonneg_right HH (Nat.cast_nonneg _)).trans HA
end
end R339.CSWZ
