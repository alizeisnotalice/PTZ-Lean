import Gilbert.LadderStar
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Signs
def fullBit {k:ℕ} (w:Word k) (i:Fin k) := if h:i∈w.1 then w.2 ⟨i,h⟩ else false
def liftWord {k N:ℕ}(e:Fin k ↪ Fin N)(inv:Fin N→Fin k)(w:Word k) : Word N :=
  ⟨w.1.map e,fun j=>fullBit w (inv j.val)⟩
theorem lift_coeff {k N:ℕ}(e:Fin k ↪ Fin N)(inv:Fin N→Fin k)(left:Function.LeftInverse inv e)(w:Word k)(i:Fin k):
    wordCoeff (liftWord e inv w) (e i)=wordCoeff w i := by
  by_cases h:i∈w.1 <;> simp [wordCoeff,liftWord,fullBit,left i,h]
theorem word_subset {k q:ℕ} (w:Word k)(E:Fin k→Space q) :
    ∑ i,wordCoeff w i • E i=∑ i∈w.1,wordCoeff w i • E i := by
  apply (Finset.sum_subset (Finset.subset_univ _) _).symm
  intro i _ hi;simp [wordCoeff,hi]
theorem lift_sum {k N q:ℕ}(e:Fin k ↪ Fin N)(inv:Fin N→Fin k)(left:Function.LeftInverse inv e)(w:Word k)(E:Fin N→Space q) :
    ∑ i,wordCoeff (liftWord e inv w) i • E i=∑ j,wordCoeff w j • E (e j) := by
  rw [word_subset,word_subset w]
  change (∑ i∈w.1.map e,_) = _
  rw [Finset.sum_map];simp [lift_coeff e inv left]
end GS.Signs
namespace GS.Multiscale
open GS.Signs GS.EqualLadder GS.Levels
/-- Realize all transverse vectors on different mass scales by one rectangular
sign matrix. Different masses cannot use the same column. -/
theorem scale_frames {k q n:ℕ} {x μ:ℝ} (xp:0<x)(k0:0<k)(q0:0<q)(n0:0<n)(μ0:0<μ)(μ1:μ≤1)
    (budget:4*((n:ℝ)*k)^2*Real.exp (-(q:ℝ)*μ^2/18)+((n:ℝ)*k)*Real.exp (-2*(q:ℝ))<1) :
    ∃ E:ℝ→Fin k→Space q,(∀ r∈ladder n x,∀ i,‖E r i‖=1) ∧
    (∀ {a b:ℝ×(Fin k×Bool)},a.1∈ladder n x → b.1∈ladder n x → a≠b →
      ⟪anti (E a.1) a.2,anti (E b.1) b.2⟫≤μ) ∧
    ∀ r∈ladder n x,∀ w:Word k,‖∑ j,wordCoeff w j • E r j‖≤
      4*(Real.sqrt w.1.card+(w.1.card:ℝ)*Real.sqrt (1+Real.log ((2*k)/w.1.card))/Real.sqrt q) := by
  classical
  let S:Finset ℝ:=(ladder n x).toFinset
  let idx:S≃Fin n:=S.equivFinOfCardEq ((List.toFinset_card_of_nodup (ladder_nodup n xp)).trans (ladder_card _ _))
  let z:Fin n×Fin k≃Fin (n*k):= finProdFinEquiv
  let B (r:Fin n):Fin k ↪ Fin (n*k):=⟨fun i=>z (r,i),fun i j e=>congrArg Prod.snd (z.injective e)⟩
  let inv:Fin (n*k)→Fin k:=fun i=>(z.symm i).2
  have left r:Function.LeftInverse inv (B r):= fun i=>congrArg Prod.snd (z.symm_apply_apply (r,i))
  let blocks:=fun r=>Finset.univ.map (B r)
  have cardB r:(blocks r).card=k:=by simp [blocks]
  have bud : (4*((n*k:ℕ):ℝ)^2)*Real.exp (-(q:ℝ)*μ^2/18)+(∑ j:Fin n,(blocks j).card*Real.exp (-2*(q:ℝ)))<1 := by
    simpa [cardB,nsmul_eq_mul,mul_assoc] using budget
  obtain ⟨U,unit,coh,family⟩:=multi_scope_frame q0 blocks μ μ0 μ1 bud
  let sidx : ℝ→Fin n:=fun r=>if hr:r∈S then idx ⟨r,hr⟩ else ⟨0,n0⟩
  have eid (r:ℝ)(hr:r∈ladder n x):sidx r=idx ⟨r,List.mem_toFinset.mpr hr⟩:=by
    have hs:r∈S:=List.mem_toFinset.mpr hr
    simp [sidx,hs]
  let E:=fun r i=>U (B (sidx r) i)
  refine ⟨E,fun r _ i=>unit _,?_,?_⟩
  · intro a b ha hb ab
    let a':Fin (n*k)×Bool:=(B (sidx a.1) a.2.1,a.2.2)
    let b':Fin (n*k)×Bool:=(B (sidx b.1) b.2.1,b.2.2)
    have ne:a'≠b':=by
      intro eq;have e1:=z.injective (congrArg Prod.fst eq);have e2:=congrArg Prod.snd eq
      have reg:sidx a.1=sidx b.1:=congrArg Prod.fst e1
      rw [eid _ ha,eid _ hb] at reg
      apply ab;apply Prod.ext (congrArg Subtype.val (idx.injective reg))
      exact Prod.ext (congrArg Prod.snd e1) e2
    exact anti_cross U unit μ0.le (fun i j ne=>(coh i j ne).le) ne
  · intro r hr w
    let b:=B (sidx r); let W:=liftWord b inv w
    have sc:W.1.card=w.1.card:=Finset.card_map _
    have sub:W.1⊆blocks (sidx r):=Finset.map_subset_map.mpr (Finset.subset_univ _)
    have sum:=lift_sum b inv (left _) w U
    by_cases pos:w.1.Nonempty
    · have posW:W.1.Nonempty:=Finset.card_pos.mp (sc.symm ▸ Finset.card_pos.mpr pos)
      have S:=family (sidx r) W sub posW
      have put:=norm_threshold q0 (Finset.card_pos.mpr posW) (Finset.card_le_card sub) _ S.le
      rw [cardB,sc] at put
      rw [sum] at put
      apply put.trans
      have sp:(0:ℝ)<w.1.card:=Nat.cast_pos.mpr (Finset.card_pos.mpr pos)
      have kp:(0:ℝ)<k:=Nat.cast_pos.mpr k0
      have L:=Real.log_le_log (div_pos kp sp) (div_le_div_of_nonneg_right (by linarith : (k:ℝ)≤2*k) sp.le)
      gcongr
    · have e:=Finset.not_nonempty_iff_eq_empty.mp pos
      rw [word_subset,e];simp
end GS.Multiscale
