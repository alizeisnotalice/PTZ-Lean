import R339.CSWZFurstRegularGeometry
import R339.CSWZFurstRecursiveScalar
import R339.CSWZGridDirectionStrict
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def depthFiberBound (d j n:ℕ):ℕ:=2^((j-n+2)*d)

lemma depthFiberBound_pos (d j n:ℕ):0 < depthFiberBound d j n:=by unfold depthFiberBound;positivity

/-- Actual occupancy in a coarse point cell is bounded by the
dyadic refinement depth, uniformly for arbitrary finite subsets of
the physical fine grid. No global positioning assumption. -/
theorem point_depth_fiber_bound {d j n:ℕ}(hn:n ≤ j)
    (P:Finset (Param d))(hPg:GridPoints (dyScale j) P)(q:Param d):
    ((P.filter fun p=>snap (dyScale n) p=q).card) ≤ depthFiberBound d j n:=by
  let W:=P.filter fun p=>snap (dyScale n) p=q
  let V:=zoomPoints n q W
  have hG:GridPoints (dyScale (j-n)) V:=zoomPoints_grid hn W (gridPoint_subset hPg (Finset.filter_subset _ _)) q (fun p hp=>(Finset.mem_filter.mp hp).2)
  have hBox:∀p∈V,p∈unitCube d:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    have H:=zoom_point_unit (j:=j) (n:=n) x
    change zoomMap n q x∈unitCube d
    rw [←(Finset.mem_filter.mp hx).2]
    exact H
  rw [←zoomPoints_card n q W]
  exact unit_grid_card_closed V hG hBox

/-- Actual coarse direction fibers have the same geometric
finite-cardinality bound. -/
theorem direction_depth_fiber_bound {d j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice d))(u:Lattice d):
    (S.filter fun g=>directionParent j n g=u).card ≤ depthFiberBound d j n:=by
  let P:=S.image (gridCenter (dyScale j))
  let W:=S.filter fun g=>directionParent j n g=u
  have hPg:GridPoints (dyScale j) P:=by
    intro p hp
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hp
    exact ⟨g,rfl⟩
  have HE:W.image (gridCenter (dyScale j))=P.filter fun p=>snap (dyScale n) p=gridCenter (dyScale n) u:=by
    ext p
    constructor
    · intro hp
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hg).1,?_⟩
      exact congrArg (gridCenter (dyScale n)) (Finset.mem_filter.mp hg).2
    · intro hp
      obtain ⟨hpP,hpU⟩:=Finset.mem_filter.mp hp
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hpP
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,gridCenter_injective (dyScale_pos n) hpU⟩,rfl⟩
  rw [←Finset.card_image_of_injective _ (gridCenter_injective (dyScale_pos j)),HE]
  exact point_depth_fiber_bound hn P hPg _

lemma point_depth_parent_card {d j n:ℕ}(hn:n ≤ j)(P:Finset (Param d))
    (hPg:GridPoints (dyScale j) P):
    P.card ≤ depthFiberBound d j n*(P.image (snap (dyScale n))).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (fun p hp=>Finset.mem_image_of_mem (snap (dyScale n)) hp)]
  calc
    _ ≤ ∑_q∈P.image (snap (dyScale n)),depthFiberBound d j n:=Finset.sum_le_sum fun q _=>point_depth_fiber_bound hn P hPg q
    _=_:=by simp;ring

lemma direction_depth_parent_card {d j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice d)):
    S.card ≤ depthFiberBound d j n*(S.image (directionParent j n)).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (fun g hg=>Finset.mem_image_of_mem (directionParent j n) hg)]
  calc
    _ ≤ ∑_q∈S.image (directionParent j n),depthFiberBound d j n:=Finset.sum_le_sum fun q _=>direction_depth_fiber_bound hn S q
    _=_:=by simp;ring

/-- Exact coarse Frostman point transfer. The dependence on the
last (possibly non-macro) depth gap is explicit and dimensional. -/
theorem actual_depth_frostman {d j n:ℕ}(hn:n ≤ j){P:Finset (Param d)}(hG:GridPoints (dyScale j) P)
    {t C:ℝ}(hC:0 ≤ C)(H:LiteralGridFrostman (dyScale j) t C j P):
    LiteralGridFrostman (dyScale n) t ((depthFiberBound d j n:ℝ)*C) n (P.image (snap (dyScale n))):=by
  let Q:=P.image (snap (dyScale n))
  have hQG:GridPoints (dyScale n) Q:=by intro q hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq;exact ⟨gridIndex _ p,rfl⟩
  intro i hi v
  have hSub:Q.filter (fun q=>q∈gridCell (dyScale i) v)⊆
      (P.filter (fun p=>p∈gridCell (dyScale i) v)).image (snap (dyScale n)):=by
    intro q hq
    obtain ⟨hqQ,hqC⟩:=Finset.mem_filter.mp hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hqQ
    have HC:=congrArg (gridCenter (dyScale i)) ((gridCell_iff (dyScale_pos i) _ _).mp hqC)
    change snap (dyScale i) (snap (dyScale n) p)=gridCenter (dyScale i) v at HC
    rw [snap_nested hi] at HC
    have hpC: p∈gridCell (dyScale i) v:=(gridCell_iff (dyScale_pos i) _ _).mpr (gridCenter_injective (dyScale_pos i) HC)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpC⟩,rfl⟩
  have hCard:((Q.filter fun q=>q∈gridCell (dyScale i) v).card:ℝ) ≤ ((P.filter fun p=>p∈gridCell (dyScale i) v).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  have hPCard:(P.card:ℝ) ≤ (depthFiberBound d j n:ℝ)*Q.card:=by exact_mod_cast point_depth_parent_card hn P hG
  have H0:=H i (hi.trans hn) v
  rw [gridPoint_card (dyScale_pos j) (gridPoint_subset hG (Finset.filter_subset _ _)),gridPoint_card (dyScale_pos j) hG] at H0
  rw [gridPoint_card (dyScale_pos n) (gridPoint_subset hQG (Finset.filter_subset _ _)),gridPoint_card (dyScale_pos n) hQG]
  exact hCard.trans (H0.trans ((mul_le_mul_of_nonneg_left hPCard (mul_nonneg hC (Real.rpow_nonneg (dyScale_pos i).le _))).trans_eq (by ring)))

/-- Exact all-coarse-cell KT transfer, with the last-depth ratio explicit. -/
theorem actual_depth_KT {d j n:ℕ}(hn:n ≤ j){P:Finset (Param d)}(hG:GridPoints (dyScale j) P)
    {t C:ℝ}(hC:0 ≤ C)(H:LiteralGridKatzTao (dyScale j) t C j P):
    LiteralGridKatzTao (dyScale n) t (C*(dyScale n/dyScale j)^t) n (P.image (snap (dyScale n))):=by
  let Q:=P.image (snap (dyScale n))
  have hQG:GridPoints (dyScale n) Q:=by intro q hq;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq;exact ⟨gridIndex _ p,rfl⟩
  intro i hi v
  have hSub:Q.filter (fun q=>q∈gridCell (dyScale i) v)⊆
      (P.filter (fun p=>p∈gridCell (dyScale i) v)).image (snap (dyScale n)):=by
    intro q hq
    obtain ⟨hqQ,hqC⟩:=Finset.mem_filter.mp hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hqQ
    have HC:=congrArg (gridCenter (dyScale i)) ((gridCell_iff (dyScale_pos i) _ _).mp hqC)
    change snap (dyScale i) (snap (dyScale n) p)=gridCenter (dyScale i) v at HC
    rw [snap_nested hi] at HC
    have hpC: p∈gridCell (dyScale i) v:=(gridCell_iff (dyScale_pos i) _ _).mpr (gridCenter_injective (dyScale_pos i) HC)
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpC⟩,rfl⟩
  have hCard:((Q.filter fun q=>q∈gridCell (dyScale i) v).card:ℝ) ≤ ((P.filter fun p=>p∈gridCell (dyScale i) v).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  have H0:=H i (hi.trans hn) v
  rw [gridPoint_card (dyScale_pos j) (gridPoint_subset hG (Finset.filter_subset _ _))] at H0
  rw [gridPoint_card (dyScale_pos n) (gridPoint_subset hQG (Finset.filter_subset _ _))]
  refine hCard.trans (H0.trans_eq ?_)
  rw [mul_assoc,←Real.mul_rpow (div_nonneg (dyScale_pos n).le (dyScale_pos j).le)
    (div_nonneg (dyScale_pos i).le (dyScale_pos n).le)]
  congr 2
  field_simp [(dyScale_pos n).ne',(dyScale_pos j).ne']
  ring

/-- Coarse direction spread, without any uniformity of child counts:
every selected parent has at least one child and at most the true
depth fiber bound. -/
theorem actual_depth_direction_spread {k m j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice (k*m)))
    {γ C:ℝ}(hC:0 ≤ C)(H:directionGridSpread j S γ C):
    directionGridSpread n (S.image (directionParent j n)) γ ((depthFiberBound (k*m) j n:ℝ)*C):=by
  let P:Finset Unit:={()}
  let K:ℝ:=depthFiberBound (k*m) j n
  have hK:0 < K:=by unfold K;exact_mod_cast depthFiberBound_pos (k*m) j n
  have hMass:(K⁻¹)*(∑p∈P,S.card:ℝ) ≤ (1:ℕ)*(S.image (directionParent j n)).card:=by
    simp only [P,Finset.sum_singleton,Nat.cast_one,one_mul]
    rw [mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ hK).mpr
    have H:=direction_depth_parent_card hn S
    unfold K
    exact_mod_cast (show S.card ≤ (S.image (directionParent j n)).card*depthFiberBound (k*m) j n by simpa only [mul_comm] using H)
  have H0:=direction_almost_cover_spread hn P (fun _=>S) (S.image (directionParent j n)) 1 (by norm_num)
    γ C K⁻¹ (inv_pos.mpr hK) hC (fun _ _=>H)
    (fun g hg=>by
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hg
      simp only [P,Finset.sum_singleton,Nat.one_le_iff_ne_zero]
      exact (Finset.card_pos.mpr (show (S.filter fun u=>directionParent j n u=directionParent j n v).Nonempty from ⟨v,Finset.mem_filter.mpr ⟨hv,rfl⟩⟩)).ne') hMass
  simpa only [div_inv_eq_mul,mul_comm] using H0
end
end R339.CSWZ
