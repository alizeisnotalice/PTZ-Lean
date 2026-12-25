import Gilbert.FullSubset
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
theorem distinct_of_test {α:Type*} {d:ℕ} {p:ℝ} (p1:p<1) (s:Finset α) (m:α→ℝ)(e:α→Space d)
    (pos:∀ i∈s,0 < m i) (unit:∀ i∈s,‖e i‖=1)
    (test:∀ t⊆s,‖∑ i∈t,(m i)^p • e i‖≤(∑ i∈t,m i)^p) :
    Set.InjOn e (s:Set α) := by
  classical
  intro i hi j hj eq; by_contra ij
  have b:=test {i,j} (Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj))
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr ij), Finset.sum_singleton,eq,
    ←add_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (add_pos (Real.rpow_pos_of_pos (pos i hi) _) (Real.rpow_pos_of_pos (pos j hj) _)),unit j hj,mul_one] at b
  exact (not_lt.mpr b) (strict_mass_sum (pos _ hi) (pos _ hj) p1)

/-- A finite weighted family produces an actual global optimal network, with
the requested multiplicity and relative-range restrictions at its free vertex. -/
theorem realize_weighted {α:Type*} {d:ℕ} {p:ℝ} (pp:0<p)(p1:p<1)
    (s:Finset α)(m:α→ℝ)(e:α→Space d)(u:Space d)(size:2≤s.card)
    (pos:∀ i∈s,0 < m i)(unit:∀ i∈s,‖e i‖=1)(uu:‖u‖=1)(sep:∀ i∈s,e i≠-u)
    (test:∀ t⊆s,‖∑ i∈t,(m i)^p • e i‖≤(∑ i∈t,m i)^p)
    (bal:∑ i∈s,(m i)^p • e i=(∑ i∈s,m i)^p • u)
    (H:Option ℕ)(R:Option ℝ)(hc:∀ h∈H,(s.image m).card≤h)
    (rc:∀ r∈R,∀ i∈s,∀ j∈s,m i ≤ r*m j) : s.card∈starSinkCounts d p H R := by
  classical
  let f:Fin s.card ≃ s := (s.equivFinOfCardEq rfl).symm
  let emb:Fin s.card ↪ α := f.toEmbedding.trans (Function.Embedding.subtype _)
  let M:=fun i=>m (emb i); let E:=fun i=>e (emb i)
  have mem (i:Fin s.card):emb i∈s:=(f i).2
  have valid (I:Finset (Fin s.card)) : I.map emb⊆s := by intro j hj;obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hj;exact mem i
  have full:Finset.univ.map emb=s := by
    apply Finset.Subset.antisymm (valid _);intro i hi
    let j:s:=⟨i,hi⟩
    exact Finset.mem_map.mpr ⟨f.symm j,Finset.mem_univ _,congrArg Subtype.val (f.apply_symm_apply j)⟩
  have img:Finset.univ.image M=s.image m:=by
    ext b
    constructor
    · intro hb;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨emb i,mem i,rfl⟩
    · intro hb;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb
      let j':s:=⟨j,hj⟩
      exact Finset.mem_image.mpr ⟨f.symm j',Finset.mem_univ _,congrArg (fun x:s=>m x.val) (f.apply_symm_apply j')⟩
  have t (I:Finset (Fin s.card)) : ‖∑ i∈I,(M i)^p • E i‖≤(∑ i∈I,M i)^p := by simpa only [Finset.sum_map,M,E] using test _ (valid I)
  have b : ∑ i,(M i)^p • E i=(∑ i,M i)^p • u := by rw [←full] at bal;simpa only [Finset.sum_map,M,E] using bal
  have inj:=distinct_of_test p1 s m e pos unit test
  obtain ⟨G,j,opt,_,_,_,_,_,deg,ms,st⟩:=centralStar_optimal E M u (fun i=>pos _ (mem i)) (fun i=>unit _ (mem i))
    (fun i j eq=>emb.injective (inj (mem i) (mem j) eq)) uu (fun i=>sep _ (mem i)) (by omega) pp p1 b t
  refine ⟨G,-u,0,opt,st size,?_,deg⟩
  unfold Network.restricted;rw [ms,img]
  exact ⟨hc,fun r hr a ha b hb=>by
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp ha;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hb;exact rc r hr i hi j hj⟩
end GS.Multiscale
