import R339.CSWZCubeEncoding
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def cubeParent {d:ℕ}(B n:ℕ)(P:Finset (Param d)):Finset (Param d):=P.image (snap (baseScale B n))
def cubeChildren {d:ℕ}(B n:ℕ)(P:Finset (Param d))(u:Param d):Finset (Param d):=P.filter fun x=>snap (baseScale B n) x=u

def CubeUniform {d:ℕ}(B:ℕ):(n:ℕ)→Finset (Param d)→Prop
  | 0,P => P.Nonempty
  | n+1,P => ∃b:ℕ,0<b∧CubeUniform B n (cubeParent B n P)∧∀u∈cubeParent B n P,(cubeChildren B n P u).card=b
lemma cubeParent_image_eq {B d n:ℕ}(P:Finset (TreeWords (CubeAlphabet B d) (n+1))):
    cubeParent B n (P.image (cubePoint (n+1)))=(parentWords P).image (cubePoint n):=by
  unfold cubeParent parentWords
  rw [Finset.image_image,Finset.image_image]
  exact Finset.image_congr (fun w _=>cubePoint_grid_parent n w)
lemma cubeChildren_image_eq {B d n:ℕ}(P:Finset (TreeWords (CubeAlphabet B d) (n+1)))(u:TreeWords (CubeAlphabet B d) n):
    cubeChildren B n (P.image (cubePoint (n+1))) (cubePoint n u)=(wordFiber P u).image (cubePoint (n+1)):=by
  unfold cubeChildren wordFiber
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨w,hw,rfl⟩,h⟩
    refine ⟨w,⟨hw,?_⟩,rfl⟩
    apply cubePoint_inj n
    rwa [cubePoint_grid_parent] at h
  · rintro ⟨w,⟨hw,hw'⟩,rfl⟩
    exact ⟨⟨w,hw,rfl⟩,by rw [cubePoint_grid_parent,hw']⟩
lemma cubeUniform_of_uniformTree {B d n:ℕ}{P:Finset (TreeWords (CubeAlphabet B d) n)}
    (hP:UniformTree n P):CubeUniform B n (P.image (cubePoint n)):=by
  induction n with
  |zero=>exact (uniformTree_nonempty hP).image _
  |succ n ih=>
    obtain ⟨b,hb,hParent,hFib⟩:=hP
    refine ⟨b,hb,?_,?_⟩
    · rw [cubeParent_image_eq]
      exact ih hParent
    · rw [cubeParent_image_eq]
      intro x hx
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
      rw [cubeChildren_image_eq,Finset.card_image_of_injective _ (cubePoint_inj _),hFib u hu]

/-- Actual dyadic uniform extraction for Euclidean grid sets in
[0,1)^d, with explicit loss at most 2(dB+1) per block and all occupied
parent-cube branching counts uniform. This instantiates the finite
rooted-tree extraction with real b-adic grid geometry, not abstract
branching data alone. -/
theorem cube_uniform_extract {B d:ℕ}(n:ℕ)(P:Finset (Param d))(hP:P.Nonempty)
    (hPg:GridPoints (baseScale B n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    ∃Q⊆P,CubeUniform B n Q∧P.card≤(2*(B*d+1))^n*Q.card:=by
  let W:Finset (TreeWords (CubeAlphabet B d) n):=Finset.univ.filter fun w=>cubePoint n w∈P
  have hW:W.image (cubePoint n)=P:=by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw⟩:=cubePoint_surj n x (hPg x hx) (hHalf x hx)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw ▸ hx⟩,hw⟩
  have hWn:W.Nonempty:=by apply Finset.Nonempty.of_image (f:=cubePoint n);rwa [hW]
  have hWcard:W.card=P.card:=by rw [←hW,Finset.card_image_of_injective _ (cubePoint_inj n)]
  obtain ⟨V,hV,hVunif,hVcard⟩:=uniform_tree_extract n W hWn
  let Q:=V.image (cubePoint n)
  refine ⟨Q,?_,cubeUniform_of_uniformTree hVunif,?_⟩
  · rw [←hW]
    exact Finset.image_subset_image hV
  · have hAlphabet:Fintype.card (CubeAlphabet B d)=(2:ℕ)^(B*d):=by simp [CubeAlphabet,Fintype.card_fun,←pow_mul]
    have hConst:Nat.log 2 (Fintype.card (CubeAlphabet B d))=B*d:=by rw [hAlphabet,Nat.log_pow (by norm_num)]
    rw [hConst,hWcard] at hVcard
    change P.card≤_* (V.image (cubePoint n)).card
    rwa [Finset.card_image_of_injective _ (cubePoint_inj n)]
end
end R339.CSWZ
