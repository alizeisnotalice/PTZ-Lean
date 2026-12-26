import R256.ActualBinaryTerminal

/-! A finite multiway probability tree encoded by fair-bit blocks.
The exact average identities are purely finite (no independence assumed
for the decoded labels). Each transition may depend on the entire
earlier decoded history. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {α:Type*} [Fintype α] [DecidableEq α]

theorem binaryVectorAverage_congr (n:ℕ) (F G:List Bool→H)
    (h:∀ p,p.length=n→F p=G p) : binaryVectorAverage n F=binaryVectorAverage n G := by
  induction n generalizing F G with
  |zero => exact h [] rfl
  |succ n ih =>
    simp only [binaryVectorAverage]
    rw [ih (fun p=>F (false::p)) (fun p=>G (false::p)) (fun p hp=>h _ (by simp [hp])),
      ih (fun p=>F (true::p)) (fun p=>G (true::p)) (fun p hp=>h _ (by simp [hp]))]

theorem binaryVectorAverage_add (n:ℕ) (F G:List Bool→H) :
    binaryVectorAverage n (fun p=>F p+G p)=binaryVectorAverage n F+binaryVectorAverage n G := by
  induction n generalizing F G with
  |zero => rfl
  |succ n ih =>
    simp only [binaryVectorAverage,ih,smul_add]
    abel

theorem binaryVectorAverage_zero (n:ℕ) :
    binaryVectorAverage n (fun _=>(0:H))=0 := by
  induction n with
  |zero=>rfl
  |succ n ih=>simp [binaryVectorAverage,ih]

theorem binaryVectorAverage_sum {ι:Type*} (n:ℕ) (s:Finset ι) (F:ι→List Bool→H) :
    binaryVectorAverage n (fun p=>∑ i∈s,F i p)=∑ i∈s,binaryVectorAverage n (F i) := by
  classical
  induction s using Finset.induction with
  |empty=>simp [binaryVectorAverage_zero]
  |insert i s hi ih=>simp only [Finset.sum_insert hi,binaryVectorAverage_add,ih]

theorem binaryVectorAverage_indicator (n:ℕ) (P:List Bool→Prop) (x:H) :
    binaryVectorAverage n (fun p=>if P p then x else 0)=binaryProbability n P•x := by
  induction n generalizing P with
  |zero=>simp only [binaryVectorAverage,binaryProbability,binaryAverage]; split <;> simp
  |succ n ih =>
    rw [binaryProbability_succ]
    simp only [binaryVectorAverage,ih]
    module

theorem binaryVectorAverage_real (n:ℕ) (F:List Bool→ℝ) :
    binaryVectorAverage n F=binaryAverage n F := by
  induction n generalizing F with
  |zero=>rfl
  |succ n ih=>simp only [binaryVectorAverage,binaryAverage,ih,smul_eq_mul]; ring

theorem binaryVectorAverage_block (a b:ℕ) (F:List Bool→H) :
    binaryVectorAverage (a+b) F=
      binaryVectorAverage a (fun p=>binaryVectorAverage b (fun q=>F (p++q))) := by
  induction a generalizing F with
  |zero=>simp [binaryVectorAverage]
  |succ a ih =>
    rw [Nat.succ_add]
    simp only [binaryVectorAverage,ih,List.cons_append]

def binaryKernel (L:ℕ) (d:List α→List Bool→α) (w:List α) (a:α) : ℝ :=
  binaryProbability L (fun p=>d w p=a)

theorem binaryVectorAverage_decode (L:ℕ) (d:List α→List Bool→α) (w:List α) (g:α→H) :
    binaryVectorAverage L (fun p=>g (d w p))=∑ a:α,binaryKernel L d w a•g a := by
  have he : (fun p=>g (d w p))=(fun p=>∑ a:α,if d w p=a then g a else 0) := by
    funext p
    simp [eq_comm]
  rw [he,binaryVectorAverage_sum]
  unfold binaryKernel
  apply Finset.sum_congr rfl
  intro a ha
  exact (binaryVectorAverage_congr L _ _ (fun p hp=>by by_cases h:d w p=a <;> simp [h])).trans
    (binaryVectorAverage_indicator L (fun p=>d w p=a) (g a))

def kernelAverage (q:List α→α→ℝ) : ℕ→List α→(List α→H)→H
  | 0, w, F => F w
  | n+1, w, F => ∑ a:α,q w a•kernelAverage q n (w++[a]) F

def decodeBlocks (L:ℕ) (d:List α→List Bool→α) : ℕ→List α→List Bool→List α
  | 0, w, _ => w
  | n+1, w, p => decodeBlocks L d n (w++[d w (p.take L)]) (p.drop L)

theorem decodeBlocks_append (L:ℕ) (d:List α→List Bool→α) (n:ℕ) (w:List α) (p:List Bool) :
    ∃ a:List α,decodeBlocks L d n w p=w++a ∧ a.length=n := by
  induction n generalizing w p with
  |zero=>exact ⟨[],by simp [decodeBlocks]⟩
  |succ n ih =>
    obtain ⟨a,ha,hen⟩ := ih (w++[d w (p.take L)]) (p.drop L)
    exact ⟨d w (p.take L)::a,by simp [decodeBlocks,ha,List.append_assoc,hen]⟩

theorem decodeBlocks_length (L:ℕ) (d:List α→List Bool→α) (n:ℕ) (w:List α) (p:List Bool) :
    (decodeBlocks L d n w p).length=w.length+n := by
  obtain ⟨a,ha,hen⟩ := decodeBlocks_append L d n w p
  simp [ha,hen]

theorem decodeBlocks_concat (L:ℕ) (d:List α→List Bool→α) (n m:ℕ) (w:List α)
    (a b:List Bool) (ha:a.length=n*L) :
    decodeBlocks L d (n+m) w (a++b)=decodeBlocks L d m (decodeBlocks L d n w a) b := by
  induction n generalizing w a with
  |zero =>
    simp only [Nat.zero_mul] at ha
    have he:=List.length_eq_zero_iff.mp ha
    simp [he,decodeBlocks]
  |succ n ih=>
    have hL : L≤a.length := by rw [ha,Nat.succ_mul]; omega
    have hdrop : (a.drop L).length=n*L := by rw [List.length_drop,ha,Nat.succ_mul]; omega
    simp only [Nat.succ_add,decodeBlocks,List.take_append_of_le_length hL,List.drop_append_of_le_length hL]
    exact ih _ _ hdrop

theorem kernelAverage_binary_blocks (L:ℕ) (d:List α→List Bool→α)
    (n:ℕ) (w:List α) (F:List α→H) :
    binaryVectorAverage (n*L) (fun p=>F (decodeBlocks L d n w p))=
      kernelAverage (binaryKernel L d) n w F := by
  induction n generalizing w with
  |zero=>simp [binaryVectorAverage,kernelAverage,decodeBlocks]
  |succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm,binaryVectorAverage_block]
    have hh : (binaryVectorAverage L
      (fun p=>binaryVectorAverage (n*L) (fun q=>F (decodeBlocks L d (n+1) w (p++q)))))=
      binaryVectorAverage L (fun p=>kernelAverage (binaryKernel L d) n (w++[d w p]) F) := by
      apply binaryVectorAverage_congr
      intro p hp
      rw [←ih (w++[d w p])]
      apply binaryVectorAverage_congr
      intro q hq
      simp [decodeBlocks,hp,List.take_append,List.drop_append]
    rw [hh,binaryVectorAverage_decode L d w (fun a=>kernelAverage (binaryKernel L d) n (w++[a]) F)]
    rfl

end
end R256.Actual
