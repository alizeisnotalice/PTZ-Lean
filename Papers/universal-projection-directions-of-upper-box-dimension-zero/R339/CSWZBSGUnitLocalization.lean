import R339.CSWZTranslateAsymptotic
import R339.CSWZCentralTranslation
import R339.CSWZCubeUniform
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma unit_grid_card {d j:ℕ}{A:Finset (Param d)}(hg:GridPoints (dyScale j) A)
    (hA:∀x∈A,∀i,0≤x i∧x i<1):
    (A.card:ℝ)≤dyScale j^(-(d:ℝ)):=by
  let S:Finset (TreeWords (CubeAlphabet j d) 1):=Finset.univ
  have H:A⊆S.image (cubePoint 1):=by
    intro x hx
    obtain ⟨w,hw⟩:=cubePoint_surj (B:=j) 1 x (by simpa [baseScale] using hg x hx) (hA x hx)
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,hw⟩
  have hC:A.card≤(2^j)^d:=by
    refine (Finset.card_le_card H).trans ?_
    rw [Finset.card_image_of_injective _ (cubePoint_inj _)]
    simp [S, TreeWords, CubeAlphabet,Fintype.card_fun]
  rw [←dyScale_nat_rpow]
  exact_mod_cast hC

lemma gridCenter_sub {d:ℕ}(h:ℝ)(u v:Lattice d):
    gridCenter h u-gridCenter h v=gridCenter h (u-v):=by
  funext i
  simp [gridCenter,sub_mul]

lemma gridCenter_neg {d:ℕ}(h:ℝ)(u:Lattice d):
    -gridCenter h u=gridCenter h (-u):=by
  funext i
  simp [gridCenter]

lemma grid_difference {d:ℕ}{δ:ℝ}{P Q:Finset (Param d)}(hP:GridPoints δ P)(hQ:GridPoints δ Q):
    GridPoints δ (P-Q):=by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hx
  obtain ⟨u,rfl⟩:=hP a ha
  obtain ⟨v,rfl⟩:=hQ b hb
  exact ⟨u-v,gridCenter_sub _ _ _⟩

lemma gridCenter_one_dyadic {d:ℕ}(j:ℕ)(u:Lattice d):
    gridCenter 1 u=gridCenter (dyScale j) (fun i=>u i*(2:ℤ)^j):=by
  funext i
  simp only [gridCenter,mul_one,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [mul_assoc,←dyScale_inv_nat,inv_mul_cancel₀ (dyScale_pos j).ne',mul_one]

lemma grid_translate {d:ℕ}{δ:ℝ}{P:Finset (Param d)}(hP:GridPoints δ P){t:Param d}
    (ht:∃v:Lattice d,t=gridCenter δ v):GridPoints δ (t+ᵥP):=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_vadd_finset.mp hx
  obtain ⟨v,rfl⟩:=ht
  obtain ⟨u,rfl⟩:=hP y hy
  exact ⟨v+u,gridCenter_add _ _ _⟩

lemma translated_sum_card {G:Type*}[AddCommGroup G][DecidableEq G](S T:Finset G)(a b:G):
    ((a+ᵥS)+(b+ᵥT)).card=(S+T).card:=by
  have h:(a+ᵥS)+(b+ᵥT)=(a+b)+ᵥ(S+T):=by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp hx
      obtain ⟨s,hs,rfl⟩:=Finset.mem_vadd_finset.mp hu
      obtain ⟨t,ht,rfl⟩:=Finset.mem_vadd_finset.mp hv
      exact Finset.mem_vadd_finset.mpr ⟨s+t,Finset.mem_add.mpr ⟨s,hs,t,ht,rfl⟩,by simp only [vadd_eq_add];abel⟩
    · intro hx
      obtain ⟨u,hu,rfl⟩:=Finset.mem_vadd_finset.mp hx
      obtain ⟨s,hs,t,ht,rfl⟩:=Finset.mem_add.mp hu
      exact Finset.mem_add.mpr ⟨a+ᵥs,Finset.mem_vadd_finset.mpr ⟨s,hs,rfl⟩,b+ᵥt,Finset.mem_vadd_finset.mpr ⟨t,ht,rfl⟩,by simp only [vadd_eq_add];abel⟩
  rw [h]
  simp

lemma translated_sum_card_left {G:Type*}[AddCommGroup G][DecidableEq G](S T:Finset G)(b:G):
    (S+(b+ᵥT)).card=(S+T).card:=by
  simpa using translated_sum_card S T 0 b

lemma translated_sum_card_mono {G:Type*}[AddCommGroup G][DecidableEq G]{S T U V:Finset G}
    {a b:G}(hS:S⊆a+ᵥU)(hT:T⊆b+ᵥV):(S+T).card≤(U+V).card:=by
  have H:S+T⊆(a+ᵥU)+(b+ᵥV):=add_subset_add hS hT
  exact (Finset.card_le_card H).trans_eq (translated_sum_card U V a b)

/-- A localized BSG set anchored at a genuine point of B is
itself on the same fine lattice. Its diameter is bounded
coordinatewise independently of the scale and translation. -/
theorem localized_H_grid_diameter {d:ℕ}{δ:ℝ}{A B H:Finset (Param d)}
    (hAg:GridPoints δ A)(hBg:GridPoints δ B)(hA:∀x∈A,∀i,0≤x i∧x i<1)
    (hBH:(B∩H).Nonempty)(hLoc:∃u:Param d,H⊆u+ᵥ((A-A)-(A-A))):
    GridPoints δ H∧∃z∈B∩H,∀x∈H,∀i,|x i-z i|≤4:=by
  obtain ⟨z,hz⟩:=hBH
  have hzB: z∈B:=(Finset.mem_inter.mp hz).1
  have hzH: z∈H:=(Finset.mem_inter.mp hz).2
  obtain ⟨u,hu⟩:=hLoc
  let D:=(A-A)-(A-A)
  have hDg:GridPoints δ D:=grid_difference (grid_difference hAg hAg) (grid_difference hAg hAg)
  have hDb:∀x∈D,∀i,|x i|≤2:=by
    intro x hx i
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hx
    obtain ⟨a1,ha1,a2,ha2,rfl⟩:=Finset.mem_sub.mp ha
    obtain ⟨b1,hb1,b2,hb2,rfl⟩:=Finset.mem_sub.mp hb
    change |a1 i-a2 i-(b1 i-b2 i)|≤2
    apply abs_le.mpr
    constructor <;> linarith [(hA a1 ha1 i).1,(hA a1 ha1 i).2,(hA a2 ha2 i).1,(hA a2 ha2 i).2,
      (hA b1 hb1 i).1,(hA b1 hb1 i).2,(hA b2 hb2 i).1,(hA b2 hb2 i).2]
  have hzD: z-u∈D:=by
    obtain ⟨w,hw,he⟩:=Finset.mem_vadd_finset.mp (hu hzH)
    have he':u+w=z:=he
    have H:z-u=w:=by rw [←he'];abel
    rwa [H]
  have hxD:∀x∈H,x-u∈D:=by
    intro x hx
    obtain ⟨w,hw,he⟩:=Finset.mem_vadd_finset.mp (hu hx)
    have he':u+w=x:=he
    have H:x-u=w:=by rw [←he'];abel
    rwa [H]
  have hzG:=hBg z hzB
  refine ⟨?_,z,hz,?_⟩
  · intro x hx
    obtain ⟨v,hv⟩:=hDg (x-u) (hxD x hx)
    obtain ⟨w,hw⟩:=hDg (z-u) hzD
    obtain ⟨a,ha⟩:=hzG
    refine ⟨a+(v-w),?_⟩
    rw [←gridCenter_add,←gridCenter_sub,←ha,←hv,←hw]
    abel
  · intro x hx i
    have H1:=hDb (x-u) (hxD x hx) i
    have H2:=hDb (z-u) hzD i
    change |x i-u i|≤2 at H1
    change |z i-u i|≤2 at H2
    rw [abs_le] at H1 H2 ⊢
    constructor <;> linarith

/-- Pigeonhole into unit cubes, with a witnessed dyadic
translation and only dimension-dependent cardinality loss. -/
theorem localized_H_unit {d j:ℕ}{H:Finset (Param d)}(hH:H.Nonempty)(hHg:GridPoints (dyScale j) H)
    (z:Param d)(hz:∀x∈H,∀i,|x i-z i|≤4):
    ∃Q⊆H,∃t:Param d,Q.Nonempty∧H.card≤(11:ℕ)^d*Q.card∧
      (∃v:Lattice d,t=gridCenter (dyScale j) v)∧
      GridPoints (dyScale j) (t+ᵥQ)∧(∀x∈t+ᵥQ,∀i,0≤x i∧x i<1):=by
  let k:=gridIndex 1 z
  let c:=fun x:Param d=>gridIndex 1 x-k
  have hc:∀x∈H,c x∈latticeBox d 5:=by
    intro x hx
    apply latticeBox_mem.mpr
    intro i
    have H':dist x z≤4:=(dist_pi_le_iff (by norm_num:0≤(4:ℝ))).mpr (fun a=>by rw [Real.dist_eq];exact hz x hx a)
    have hN:=gridIndex_near (show (0:ℝ)<1 by norm_num) x z 4 (by simpa using H') i
    change -5≤c x i∧c x i≤5
    exact abs_le.mp (by simpa [c,k] using hN)
  let U:=H.image c
  let P:=fun u:Lattice d=>H.filter fun x=>c x=u
  have hU:U.Nonempty:=hH.image _
  obtain ⟨u,hu,hMax⟩:=Finset.exists_max_image U (fun u=>(P u).card) hU
  have hUc:U.card≤11^d:=by
    have H':U⊆latticeBox d 5:=by intro x hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx;exact hc y hy
    have H'':=(Finset.card_le_card H')
    rw [latticeBox_card (by norm_num:0≤(5:ℤ))] at H''
    exact H''
  have hQ:(P u).Nonempty:=by obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hu;exact ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩
  have hLoss:H.card≤11^d*(P u).card:=by
    calc
      _=∑v∈U,(P v).card:=Finset.card_eq_sum_card_fiberwise (t:=U) (fun x hx=>Finset.mem_image.mpr ⟨x,hx,rfl⟩)
      _≤∑v∈U,(P u).card:=Finset.sum_le_sum fun v hv=>hMax v hv
      _=U.card*(P u).card:=by simp
      _≤_:=Nat.mul_le_mul_right _ hUc
  let t:=-gridCenter 1 (u+k)
  have ht:∃v:Lattice d,t=gridCenter (dyScale j) v:=by
    unfold t
    rw [gridCenter_neg,gridCenter_one_dyadic j]
    exact ⟨_,rfl⟩
  refine ⟨P u,Finset.filter_subset _ _,t,hQ,hLoss,ht,grid_translate (gridPoint_subset hHg (Finset.filter_subset _ _)) ht,?_⟩
  intro x hx i
  obtain ⟨y,hy,rfl⟩:=Finset.mem_vadd_finset.mp hx
  have hY:= (Finset.mem_filter.mp hy).2
  have hIdx:gridIndex 1 y=u+k:=by
    change gridIndex 1 y-k=u at hY
    exact (sub_eq_iff_eq_add.mp hY)
  have hYcell: y∈gridCell 1 (u+k):=(gridCell_iff (by norm_num:0<(1:ℝ)) _ _).mpr hIdx
  have H:=hYcell i
  change ((u+k) i:ℝ)*1≤y i ∧y i<(((u+k) i:ℝ)+1)*1 at H
  change 0≤-(gridCenter 1 (u+k) i)+y i ∧-(gridCenter 1 (u+k) i)+y i<1
  unfold gridCenter
  constructor <;> linarith
end
end R339.CSWZ
