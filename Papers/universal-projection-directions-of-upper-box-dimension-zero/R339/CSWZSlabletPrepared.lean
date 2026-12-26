import R339.CSWZSlabletRegularization
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual two distinct sparse trees, protected physical points and
point/slab labels, with spread preserved on every actual normalized
direction family. This is the quantitative combinatorial core of
CSWZ II Prop. 3.13. -/
theorem actual_slablet_joint_regularize {k m j n:ℕ}
    (I:Finset (ActualIncidence k m))(hI:I.Nonempty)(J:ℕ)
    {γ CP CF:ℝ}(hCP:0 ≤ CP)(hCF:0 ≤ CF)
    (hPS:∀p∈I.image Prod.fst,directionGridSpread j (incidencePointDirections I p) γ CP)
    (hFS:∀p F,(p,F)∈I.image (pointSlabLabel j n)→
      directionGridSpread (j-n) (localSlabDirections j n I p F) γ CF):
    let L:ℝ:=(Nat.log 2 I.card+1:ℕ)
    let κ:ℝ:=1/(2*((3*(J+1):ℕ):ℝ)*L^(3*(J+1)))
    let E:ℝ:=2*Real.log (2/κ)/Real.log 2
    ∃T⊆I,T.Nonempty∧(I.card:ℝ)/(2*L^(3*(J+1))) ≤ T.card∧
      Protected I T (Prod.fst:ActualIncidence k m→Param (k+m)) κ∧
      Protected I T (pointSlabLabel j n) κ∧
      (∀p∈T.image Prod.fst,directionGridSpread j (incidencePointDirections T p) γ (κ⁻¹*CP))∧
      (∀p F,(p,F)∈T.image (pointSlabLabel j n)→
        directionGridSpread (j-n) (localSlabDirections j n T p F) γ (κ⁻¹*CF))∧
      (∀p∈T.image Prod.fst,∀q∈T.image Prod.fst,
        ((incidencePointDirections T p).card:ℝ) ≤ (2/κ)*(incidencePointDirections T q).card)∧
      (∀p F,(p,F)∈T.image (pointSlabLabel j n)→∀q G,(q,G)∈T.image (pointSlabLabel j n)→
        ((localSlabDirections j n T p F).card:ℝ) ≤ (2/κ)*(localSlabDirections j n T q G).card)∧
      (∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀a b:ℕ,a ≤ b→b ≤ J→∀w∈T.image (slabPointTree j n J a),
        |Real.log ((descSet T (slabPointTree j n J) a b w).card:ℝ)/Real.log 2-(g b-g a)| ≤ E)∧
      (∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀a b:ℕ,a ≤ b→b ≤ J→∀w∈T.image (slabDirectionTree j n J a),
        |Real.log ((descSet T (slabDirectionTree j n J) a b w).card:ℝ)/Real.log 2-(g b-g a)| ≤ E):=by
  let L:ℝ:=(Nat.log 2 I.card+1:ℕ)
  let κ:ℝ:=1/(2*((3*(J+1):ℕ):ℝ)*L^(3*(J+1)))
  have hκ:0 < κ:=by unfold κ L;positivity
  obtain ⟨T,hTI,hTN,hRet,hP,hX,hY,hPC,hXC,hYC,hBX,hBY⟩:=
    actual_two_tree_protected_refinement I hI (slabPointTree j n J) (slabDirectionTree j n J) Prod.fst
      (slabPointTree_nested j n J) (slabDirectionTree_nested j n J) J (L:=2) (by norm_num)
  have hY0:=hY 0 (Nat.zero_le J)
  have hYC0:=hYC 0 (Nat.zero_le J)
  rw [slabDirectionTree_zero] at hY0 hYC0
  have hPF:=protected_comp_extract I T (pointSlabLabel j n) slabRootEmbed slabRootEmbed_injective κ hY0
  have hFC:=comparable_comp_extract T (pointSlabLabel j n) slabRootEmbed slabRootEmbed_injective (2/κ) hYC0
  refine ⟨T,hTI,hTN,hRet,hP,hPF,protected_pointDirections_spread hTI hκ hCP hP hPS,
    protected_localSlab_spread hTI hκ hCF hPF hFS,?_,?_,?_,?_⟩
  · intro p hp q hq
    rw [incidencePointDirections_card,incidencePointDirections_card]
    exact hPC p (mem_image_actual.mpr (mem_image_actual.mp hp)) q (mem_image_actual.mpr (mem_image_actual.mp hq))
  · intro p F hp q G hq
    rw [localSlabDirections_card,localSlabDirections_card]
    exact hFC (p,F) (mem_image_actual.mpr (mem_image_actual.mp hp)) (q,G) (mem_image_actual.mpr (mem_image_actual.mp hq))
  · obtain ⟨g,hMon,hg0,H⟩:=hBX
    exact ⟨g,hMon,hg0,fun a b hab hb w hw=>H a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))⟩
  · obtain ⟨g,hMon,hg0,H⟩:=hBY
    exact ⟨g,hMon,hg0,fun a b hab hb w hw=>H a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))⟩

def pointSlabLabels {k m:ℕ}(j n:ℕ)(I:Finset (ActualIncidence k m))(p:Param (k+m)):Finset (AffineGridCode k m):=
  (fiberSet I Prod.fst p).image (coarseAffineForPair j n)

lemma pointSlabLabels_mem {k m j n:ℕ}{I:Finset (ActualIncidence k m)}{p:Param (k+m)}{F:AffineGridCode k m}:
    F∈pointSlabLabels j n I p↔(p,F)∈I.image (pointSlabLabel j n):=by
  constructor
  · intro h
    obtain ⟨z,hz,hF⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,Prod.ext (mem_fiberSet_actual.mp hz).2 hF⟩
  · intro h
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩

lemma pointSlabLabels_card_sum {k m j n:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):
    (incidencePointDirections I p).card=∑F∈pointSlabLabels j n I p,(localSlabDirections j n I p F).card:=by
  rw [incidencePointDirections_card]
  let W:=fiberSet I Prod.fst p
  rw [Finset.card_eq_sum_card_fiberwise (fun z hz=>Finset.mem_image_of_mem (coarseAffineForPair j n) hz)]
  apply Finset.sum_congr rfl
  intro F hF
  rw [localSlabDirections_card]
  have HE:W.filter (fun z=>coarseAffineForPair j n z=F)=fiberSet I (pointSlabLabel j n) (p,F):=by
    ext z
    simp only [W,fiberSet,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hz,hp⟩,hF⟩
      exact ⟨hz,Prod.ext hp hF⟩
    · rintro ⟨hz,he⟩
      exact ⟨⟨hz,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩
  rw [HE]

/-- Exact count comparison using both protected regularizations:
coarse slab counts across points are comparable by the product of
the two actual fiber comparability factors, not their square. -/
theorem pointSlabLabels_comparable {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    {K L:ℝ}(hK:0 ≤ K)(hL:0 ≤ L)
    (hPC:∀p∈I.image Prod.fst,∀q∈I.image Prod.fst,
      ((incidencePointDirections I p).card:ℝ) ≤ K*(incidencePointDirections I q).card)
    (hFC:∀p F,(p,F)∈I.image (pointSlabLabel j n)→∀q G,(q,G)∈I.image (pointSlabLabel j n)→
      ((localSlabDirections j n I p F).card:ℝ) ≤ L*(localSlabDirections j n I q G).card):
    ∀p∈I.image Prod.fst,∀q∈I.image Prod.fst,
      ((pointSlabLabels j n I p).card:ℝ) ≤ K*L*(pointSlabLabels j n I q).card:=by
  intro p hp q hq
  let A:=pointSlabLabels j n I p
  let B:=pointSlabLabels j n I q
  let w:=fun p F=>((localSlabDirections j n I p F).card:ℝ)
  let M:=fun p=>((incidencePointDirections I p).card:ℝ)
  have hSum:∀p,M p=∑F∈pointSlabLabels j n I p,w p F:=fun p=>by unfold M w;exact_mod_cast pointSlabLabels_card_sum (j:=j) (n:=n) I p
  have hDouble:(A.card:ℝ)*M q ≤ L*(B.card:ℝ)*M p:=by
    rw [hSum p,hSum q]
    calc
      _=∑_F∈A,∑G∈B,w q G:=by simp [nsmul_eq_mul,B]
      _ ≤ ∑F∈A,∑_G∈B,L*w p F:=Finset.sum_le_sum fun F hF=>Finset.sum_le_sum fun G hG=>hFC q G (pointSlabLabels_mem.mp hG) p F (pointSlabLabels_mem.mp hF)
      _=_:=by simp [nsmul_eq_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm,B,A]
  have hMp:0 < M q:=by
    unfold M
    rw [incidencePointDirections_card]
    exact_mod_cast fiberSet_pos I (Prod.fst:ActualIncidence k m→Param (k+m)) (mem_image_actual.mpr (mem_image_actual.mp hq))
  apply (mul_le_mul_right hMp).mp
  exact hDouble.trans ((mul_le_mul_of_nonneg_left (hPC p hp q hq) (mul_nonneg hL (Nat.cast_nonneg _))).trans_eq (by ring))
end
end R339.CSWZ
