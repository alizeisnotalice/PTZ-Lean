import Gilbert.Stars
import Gilbert.UniformFinite
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
theorem equal_mass_of_vectors {d k : ℕ} (e : Fin k → Space d) (u : Space d) (hk : 2≤k)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) (hu : ‖u‖=1) (sep : ∀ i,e i≠-u)
    {p : ℝ} (hp : 0<p) (hp' : p<1) (bal : ∑ i,e i=(k:ℝ)^p • u)
    (test : ∀ I : Finset (Fin k), ‖∑ i ∈ I,e i‖ ≤ (I.card:ℝ)^p) :
    k ∈ equalMassCounts d p := by
  classical
  obtain ⟨G,j,opt,_,_,_,_,_,deg,masses,star⟩ := centralStar_optimal e (fun _ => 1) u
    (fun _ => by norm_num) unit inj hu sep (by omega) hp hp'
    (by simpa using bal) (by simpa using test)
  refine ⟨G,-u,0,opt,star hk,?_,deg⟩
  have nonempty : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have eq : G.outgoingMasses 0={1} := by rw [masses,Finset.image_const nonempty]
  constructor
  · intro h hh; simp only [Option.mem_def,Option.some.injEq] at hh; simp [eq,←hh]
  · intro r hr v hv w hw; simp only [Option.mem_def,Option.some.injEq] at hr
    simp only [eq,Finset.mem_singleton] at hv hw
    rw [←hr,hv,hw]; norm_num

/-- The two-sink equal-mass free branching star, in every ambient dimension at least two. -/
theorem pair_realized (d : ℕ) (hd : 2≤d) {p : ℝ} (hp : 0<p) (hp' : p<1) :
    2 ∈ equalMassCounts d p := by
  classical
  let a : Fin d := ⟨0,by omega⟩
  let c : Fin d := ⟨1,by omega⟩
  have ac : a≠c := by intro h; have := congrArg Fin.val h; simp [a,c] at this
  let u : Space d := EuclideanSpace.single a 1
  let v : Space d := EuclideanSpace.single c 1
  have U : ‖u‖=1 := by simp [u,EuclideanSpace.norm_single]
  have V : ‖v‖=1 := by simp [v,EuclideanSpace.norm_single]
  have orth : ⟪u,v⟫=0 := by simp [u,v,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,ac]
  let b := (2:ℝ)^(p-1)
  let h := Real.sqrt (1-b^2)
  have bp : 0<b := Real.rpow_pos_of_pos (by norm_num) _
  have bl : b<1 := by simpa only [Real.rpow_zero] using
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : 1<(2:ℝ)) (show p-1<0 by linarith)
  have hsq : h^2=1-b^2 := Real.sq_sqrt (by nlinarith)
  have hpos : 0<h := Real.sqrt_pos.2 (by nlinarith)
  let x := b • u+h • v
  let y := b • u-h • v
  have cross : ⟪b • u,h • v⟫=0 := by rw [real_inner_smul_left,real_inner_smul_right,orth,mul_zero,mul_zero]
  have unitX : ‖x‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [show x=b • u+h • v from rfl,norm_add_sq_real,cross,norm_smul,norm_smul,U,V]
    simp only [Real.norm_eq_abs,abs_of_pos bp,abs_of_pos hpos,mul_one]; nlinarith
  have unitY : ‖y‖=1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [show y=b • u-h • v from rfl,norm_sub_sq_real,cross,norm_smul,norm_smul,U,V]
    simp only [Real.norm_eq_abs,abs_of_pos bp,abs_of_pos hpos,mul_one]; nlinarith
  have xy : x≠y := by
    intro eq
    have E := congrArg (fun q : Space d => ⟪v,q⟫) eq
    simp only [x,y,inner_add_right,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,V,one_pow,mul_one] at E
    linarith
  have xu : x≠ -u := by
    intro eq; have E := congrArg (fun q : Space d => ⟪u,q⟫) eq
    simp only [x,inner_add_right,real_inner_smul_right,orth,real_inner_self_eq_norm_sq,U,one_pow,mul_one,mul_zero,
      add_zero,inner_neg_right] at E; linarith
  have yu : y≠ -u := by
    intro eq; have E := congrArg (fun q : Space d => ⟪u,q⟫) eq
    simp only [y,inner_sub_right,real_inner_smul_right,orth,real_inner_self_eq_norm_sq,U,one_pow,mul_one,mul_zero,
      sub_zero,inner_neg_right] at E; linarith
  let e : Fin 2 → Space d := ![x,y]
  have twice : b+b=(2:ℝ)^p := by dsimp only [b]; rw [Real.rpow_sub_one (by norm_num)]; ring
  have bal : (∑ i,e i)=(2:ℝ)^p • u := by
    rw [Fin.sum_univ_two,←twice,add_smul]
    change (b • u+h • v)+(b • u-h • v)=b • u+b • u
    abel
  have E0 : e 0=x := rfl
  have E1 : e 1=y := rfl
  apply equal_mass_of_vectors e u (by decide) (fun i => by fin_cases i <;> first | exact unitX | exact unitY)
    (fun i j => by fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun h => (xy h).elim | exact fun h => (xy h.symm).elim)
    U (fun i => by fin_cases i <;> first | exact xu | exact yu) hp hp'
    (by simpa using bal)
  intro I
  have casesI : I=∅ ∨ I={0} ∨ I={1} ∨ I=Finset.univ := by decide +revert
  rcases casesI with rfl|rfl|rfl|rfl
  · simp [Real.zero_rpow hp.ne']
  · simp [E0,unitX]
  · simp [E1,unitY]
  · simp [bal,norm_smul,U,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) p)]

/-- Greatest integer is attained, separately at fixed p and jointly over p in each fixed dimension. -/
theorem attained_maxima : ∃ N : ℕ → ℝ → ℕ,
    (∀ d ≥ 2, ∀ p ∈ Set.Ioo (1/2:ℝ) 1, IsGreatest (equalMassCounts d p) (N d p)) ∧
    ∀ d ≥ 2, ∃ D : ℕ, IsGreatest ((N d) '' Set.Ioo (1/2:ℝ) 1) D := by
  let N : ℕ → ℝ → ℕ := fun d p => sSup (equalMassCounts d p)
  have point (d : ℕ) (hd : 2≤d) {p : ℝ} (hp : p ∈ Set.Ioo (1/2:ℝ) 1) :
      IsGreatest (equalMassCounts d p) (N d p) := by
    obtain ⟨M,H⟩ := equal_mass_counts_uniformly_bounded d
    have B : BddAbove (equalMassCounts d p) := ⟨M,fun _ hn => H _ hp _ hn⟩
    have ne : (equalMassCounts d p).Nonempty := ⟨2,pair_realized _ hd (by linarith [hp.1]) hp.2⟩
    exact ⟨Nat.sSup_mem ne B,fun _ h => le_csSup B h⟩
  refine ⟨N,fun d hd _ hp => point d hd hp,?_⟩
  intro d hd
  obtain ⟨M,H⟩ := equal_mass_counts_uniformly_bounded d
  let s := (N d) '' Set.Ioo (1/2:ℝ) 1
  have B : BddAbove s := by
    refine ⟨M,?_⟩; rintro _ ⟨p,hp,rfl⟩
    exact H _ hp _ (point d hd hp).1
  have ne : s.Nonempty := ⟨_,(Set.mem_image_of_mem _ (show (3/4:ℝ) ∈ Set.Ioo (1/2:ℝ) 1 by constructor <;> norm_num))⟩
  exact ⟨sSup s,Nat.sSup_mem ne B,fun _ h => le_csSup B h⟩
end GS
