import R339.FrostmanChoquetCapacity
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def BaireDomain {n:ℕ}(w:Fin n→ℕ):Set (ℕ→ℕ):=
  {α|∀i:Fin n,α i.val≤w i}
lemma baireDomain_empty (w:Fin 0→ℕ):BaireDomain w=univ:=by ext α;simp [BaireDomain]
lemma baireDomain_snoc {n:ℕ}(w:Fin n→ℕ)(b:ℕ):
    BaireDomain (Fin.snoc w b)=BaireDomain w∩{α:ℕ→ℕ|α n≤b}:=by
  ext α
  simp only [BaireDomain,Set.mem_setOf_eq,Set.mem_inter_iff,Fin.lastCases]
  constructor
  · intro h
    exact ⟨fun i=>by simpa only [Fin.coe_castSucc,Fin.snoc_castSucc] using h i.castSucc,
      by simpa only [Fin.val_last,Fin.snoc_last] using h (Fin.last n)⟩
  · intro h i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa [Fin.snoc_last] using h.2
    · simpa only [Fin.coe_castSucc,Fin.snoc_castSucc] using h.1 j
lemma baireDomain_snoc_mono {n:ℕ}(w:Fin n→ℕ):Monotone fun b=>BaireDomain (Fin.snoc w b):=by
  intro a b hab
  change BaireDomain (Fin.snoc w a)⊆BaireDomain (Fin.snoc w b)
  rw [baireDomain_snoc,baireDomain_snoc]
  exact inter_subset_inter_right _ (fun α h=>h.trans hab)
lemma baireDomain_iUnion_snoc {n:ℕ}(w:Fin n→ℕ):
    (⋃b:ℕ,BaireDomain (Fin.snoc w b))=BaireDomain w:=by
  simp_rw [baireDomain_snoc]
  ext α
  simp only [mem_iUnion,mem_inter_iff,mem_setOf_eq]
  exact ⟨fun ⟨_,h,_⟩=>h,fun h=>⟨α n,h,le_rfl⟩⟩

structure PrunedStage {D:ℕ}(q a:ℝ≥0∞)(f:(ℕ→ℕ)→Paths D)(n:ℕ) where
  bound:Fin n→ℕ
  good:a<capacity q (f '' BaireDomain bound)

lemma has_pruned_next {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)
    (f:(ℕ→ℕ)→Paths D){n:ℕ}(s:PrunedStage q a f n):
    ∃b:ℕ,a<capacity q (f '' BaireDomain (Fin.snoc s.bound b)):=by
  have H:=capacity_increasing hq (fun b=>f '' BaireDomain (Fin.snoc s.bound b))
    (fun i j h=>Set.image_mono (baireDomain_snoc_mono s.bound h))
  rw [←Set.image_iUnion,baireDomain_iUnion_snoc] at H
  have h:=s.good
  rw [H] at h
  simpa only [lt_iSup_iff] using h
def prunedNext {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q){f:(ℕ→ℕ)→Paths D}
    {n:ℕ}(s:PrunedStage q a f n):PrunedStage q a f (n+1):=
    ⟨Fin.snoc s.bound (has_pruned_next hq f s).choose,(has_pruned_next hq f s).choose_spec⟩
def prunedStages {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f)):∀n,PrunedStage q a f n
  | 0 =>⟨Fin.elim0,by simpa only [baireDomain_empty,image_univ] using hGood⟩
  | n+1=>prunedNext hq (prunedStages hq f hGood n)

lemma prunedStages_coherent {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f))(n:ℕ)(i:Fin n):
    (prunedStages hq f hGood (n+1)).bound i.castSucc=(prunedStages hq f hGood n).bound i:=by
  simp [prunedStages,prunedNext,Fin.snoc_castSucc]
lemma prunedStages_domain_antitone {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f)):
    Antitone (fun n=>BaireDomain (prunedStages hq f hGood n).bound):=by
  apply antitone_nat_of_succ_le
  intro n
  change BaireDomain (Fin.snoc (prunedStages hq f hGood n).bound
    (has_pruned_next hq f (prunedStages hq f hGood n)).choose)⊆_
  rw [baireDomain_snoc]
  exact inter_subset_left

def infiniteBounds {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f))(i:ℕ):ℕ:=(prunedStages hq f hGood (i+1)).bound (Fin.last i)

lemma infiniteBounds_agreement {D:ℕ}{q a:ℝ≥0∞}(hq:uniformWeight D≤q)(f:(ℕ→ℕ)→Paths D)
    (hGood:a<capacity q (range f))(n:ℕ)(i:Fin n):
    (prunedStages hq f hGood n).bound i=infiniteBounds hq f hGood i.val:=by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rfl
    · rw [prunedStages_coherent]
      exact ih j

def baireCyl {n:ℕ}(w:Fin n→ℕ):Set (ℕ→ℕ):={α|∀i:Fin n,α i.val=w i}
def finiteBaireWords (B:ℕ→ℕ)(n:ℕ):Finset (Fin n→ℕ):=
  Finset.univ.image (fun w:(∀i:Fin n,Fin (B i.val+1))=>fun i=>(w i).val)
lemma finiteBaireWords_mem {B:ℕ→ℕ}{n:ℕ}{w:Fin n→ℕ}:
    w∈finiteBaireWords B n↔∀i:Fin n,w i≤B i.val:=by
  constructor
  · rintro h i
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact Nat.lt_succ_iff.mp (v i).isLt
  · intro h
    exact Finset.mem_image.mpr ⟨fun i=>⟨w i,Nat.lt_succ_iff.mpr (h i)⟩,Finset.mem_univ _,rfl⟩
lemma baireDomain_as_cylinders {B:ℕ→ℕ}(n:ℕ):
    BaireDomain (fun i:Fin n=>B i.val)=⋃w∈finiteBaireWords B n,baireCyl w:=by
  ext α
  constructor
  · intro h
    let w:Fin n→ℕ:=fun i=>α i.val
    exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨finiteBaireWords_mem.mpr h,fun _=>rfl⟩⟩
  · intro h i
    obtain ⟨w,hw⟩:=mem_iUnion.mp h
    obtain ⟨hwF,hwα⟩:=mem_iUnion.mp hw
    exact (hwα i).trans_le (finiteBaireWords_mem.mp hwF i)

end
end R339.Frostman
