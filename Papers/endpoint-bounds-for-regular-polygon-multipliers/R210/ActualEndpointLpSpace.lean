import R210.ActualPolygonMain
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2800000
abbrev PLp (p:ℝ≥0∞):=Lp ℂ p (volume:Measure Plane)

/-- Genuine common L²/Lp domain embedded in the actual Mathlib Lp space. -/
def endpointCore (p:ℝ≥0∞):Submodule ℂ (PLp p) where
  carrier:={f|MemLp (⇑f) 2 volume}
  zero_mem':=by
    exact (MemLp.zero : MemLp (0:Plane→ℂ) 2 volume).ae_eq (Lp.coeFn_zero _ _ _).symm
  add_mem':=by
    intro f g hf hg
    exact (hf.add hg).ae_eq (Lp.coeFn_add f g).symm
  smul_mem':=by
    intro c f hf
    exact (hf.const_smul c).ae_eq (Lp.coeFn_smul c f).symm

lemma endpointCore_dense (p:ℝ≥0∞) [Fact (1≤p)] (hp:p≠⊤):
    DenseRange (endpointCore p).subtypeL:=by
  rw [Metric.denseRange_iff]
  intro X ε hε
  have hε2:0<ε/2:=by positivity
  obtain ⟨g,hcs,hd,hcont,hmem⟩:=(Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le hp (ENNReal.ofReal_ne_zero_iff.mpr hε2)
  let G:=hmem.toLp g
  have hG:MemLp G 2 volume:=(hcont.memLp_of_hasCompactSupport (μ:=volume) hcs).ae_eq hmem.coeFn_toLp.symm
  refine ⟨⟨G,hG⟩,?_⟩
  change dist X G<ε
  have H:edist X G≤ENNReal.ofReal (ε/2):=by
    rw [←Lp.toLp_coeFn X (Lp.memLp X),Lp.edist_toLp_toLp]
    exact hd
  have H':edist X G<ENNReal.ofReal ε:=H.trans_lt (ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith))
  rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff hε] at H'

def coreL2 (p:ℝ≥0∞) (f:endpointCore p):L2:=
  f.property.toLp (⇑(f.val))

lemma coreL2_ae (p:ℝ≥0∞) (f:endpointCore p):coreL2 p f=ᵐ[volume] f.val:=
  f.property.coeFn_toLp

def coreL2Linear (p:ℝ≥0∞):endpointCore p→ₗ[ℂ]L2 where
  toFun:=coreL2 p
  map_add':=by
    intro f g
    apply Lp.ext
    filter_upwards [coreL2_ae p (f+g),coreL2_ae p f,coreL2_ae p g,Lp.coeFn_add f.val g.val,Lp.coeFn_add (coreL2 p f) (coreL2 p g)] with x h1 h2 h3 h4 h5
    rw [h1,h5]
    change (f.val+g.val) x=(⇑(coreL2 p f)+⇑(coreL2 p g)) x
    rw [h4,Pi.add_apply,Pi.add_apply,h2,h3]
  map_smul':=by
    intro c f
    apply Lp.ext
    filter_upwards [coreL2_ae p (c•f),coreL2_ae p f,Lp.coeFn_smul c f.val,Lp.coeFn_smul c (coreL2 p f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4]
    change (c•f.val) x=(c•⇑(coreL2 p f)) x
    rw [h3,Pi.smul_apply,Pi.smul_apply,h2]

lemma coreL2_mem_p (p:ℝ≥0∞) (f:endpointCore p):MemLp (coreL2 p f) p volume:=
  (Lp.memLp f.val).ae_eq (coreL2_ae p f).symm

lemma endpointCoreOutput_mem (m:Symbol) {p K:ℝ} (H:EndpointBound m p (ENNReal.ofReal K))
    (f:endpointCore (ENNReal.ofReal p)):
    MemLp (T m (coreL2 (ENNReal.ofReal p) f)) (ENNReal.ofReal p) volume:=by
  refine ⟨Lp.aestronglyMeasurable _,lt_top_iff_ne_top.mpr ?_⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (coreL2_mem_p _ f).eLpNorm_ne_top)
    (H _ (coreL2_mem_p _ f))

def endpointCoreMap (m:Symbol) {p K:ℝ} (H:EndpointBound m p (ENNReal.ofReal K))
    (f:endpointCore (ENNReal.ofReal p)):PLp (ENNReal.ofReal p):=
  (endpointCoreOutput_mem m H f).toLp (T m (coreL2 _ f))

lemma endpointCoreMap_ae (m:Symbol) {p K:ℝ} (H:EndpointBound m p (ENNReal.ofReal K))
    (f:endpointCore (ENNReal.ofReal p)):
    endpointCoreMap m H f=ᵐ[volume] T m (coreL2 _ f):=(endpointCoreOutput_mem m H f).coeFn_toLp

def endpointCoreLinear (m:Symbol) {p K:ℝ} (H:EndpointBound m p (ENNReal.ofReal K)):
    endpointCore (ENNReal.ofReal p)→ₗ[ℂ] PLp (ENNReal.ofReal p) where
  toFun:=endpointCoreMap m H
  map_add':=by
    intro f g
    apply Lp.ext
    have HE:coreL2 (ENNReal.ofReal p) (f+g)=coreL2 _ f+coreL2 _ g:=(coreL2Linear _).map_add f g
    filter_upwards [endpointCoreMap_ae m H (f+g),endpointCoreMap_ae m H f,endpointCoreMap_ae m H g,
      Lp.coeFn_add (T m (coreL2 _ f)) (T m (coreL2 _ g)),Lp.coeFn_add (endpointCoreMap m H f) (endpointCoreMap m H g)] with x h1 h2 h3 h4 h5
    rw [h1,h5,HE,T_add,h4,Pi.add_apply,Pi.add_apply,h2,h3]
  map_smul':=by
    intro c f
    apply Lp.ext
    have HE:coreL2 (ENNReal.ofReal p) (c•f)=c•coreL2 _ f:=(coreL2Linear _).map_smul c f
    have HE':T m (c•coreL2 _ f)=c•T m (coreL2 _ f):=(TLinear m).map_smul c _
    filter_upwards [endpointCoreMap_ae m H (c•f),endpointCoreMap_ae m H f,
      Lp.coeFn_smul c (T m (coreL2 _ f)),Lp.coeFn_smul c (endpointCoreMap m H f)] with x h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1,h4,HE,HE',h3,Pi.smul_apply,Pi.smul_apply,h2]

lemma endpointCoreMap_norm (m:Symbol) {p K:ℝ} [Fact (1≤ENNReal.ofReal p)]
    (hK:0≤K) (H:EndpointBound m p (ENNReal.ofReal K)) (f:endpointCore (ENNReal.ofReal p)):
    ‖endpointCoreMap m H f‖≤K*‖f‖:=by
  unfold endpointCoreMap
  rw [Lp.norm_toLp]
  have HH:=H (coreL2 _ f) (coreL2_mem_p _ f)
  have HH':=(ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (coreL2_mem_p _ f).eLpNorm_ne_top) HH)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hK,eLpNorm_congr_ae (coreL2_ae _ f)] at HH'
  change _≤K*‖f.val‖
  rwa [Lp.norm_def]

def endpointCoreCLM (m:Symbol) {p K:ℝ} [Fact (1≤ENNReal.ofReal p)]
    (hK:0≤K) (H:EndpointBound m p (ENNReal.ofReal K)):
    endpointCore (ENNReal.ofReal p)→L[ℂ] PLp (ENNReal.ofReal p):=
  (endpointCoreLinear m H).mkContinuous K (endpointCoreMap_norm m hK H)

/-- Unique continuous extension of the genuine L² Fourier multiplier from
the dense common domain to the full actual Lp space. -/
def actualEndpointOperator (m:Symbol) {p K:ℝ} [Fact (1≤ENNReal.ofReal p)]
    (hK:0≤K) (H:EndpointBound m p (ENNReal.ofReal K)):
    PLp (ENNReal.ofReal p)→L[ℂ] PLp (ENNReal.ofReal p):=
  (endpointCoreCLM m hK H).extend (endpointCore (ENNReal.ofReal p)).subtypeL
    (endpointCore_dense _ ENNReal.ofReal_ne_top) (show Isometry (endpointCore (ENNReal.ofReal p)).subtypeL from fun _ _=>rfl).isUniformInducing

lemma actualEndpointOperator_on_core (m:Symbol) {p K:ℝ} [Fact (1≤ENNReal.ofReal p)]
    (hK:0≤K) (H:EndpointBound m p (ENNReal.ofReal K)) (f:endpointCore (ENNReal.ofReal p)):
    actualEndpointOperator m hK H f.val=endpointCoreMap m H f:=
  ContinuousLinearMap.extend_eq _ _ _ _ f

lemma actualEndpointOperator_on_L2 (m:Symbol) {p K:ℝ} [Fact (1≤ENNReal.ofReal p)]
    (hK:0≤K) (H:EndpointBound m p (ENNReal.ofReal K)) (f:L2) (hf:MemLp f (ENNReal.ofReal p) volume):
    actualEndpointOperator m hK H (hf.toLp f)=ᵐ[volume] T m f:=by
  let G:=hf.toLp f
  have hG:MemLp G 2 volume:=(Lp.memLp f).ae_eq hf.coeFn_toLp.symm
  let g:endpointCore (ENNReal.ofReal p):=⟨G,hG⟩
  have Hg:coreL2 _ g=f:=by
    apply Lp.ext
    exact (coreL2_ae _ g).trans hf.coeFn_toLp
  rw [show hf.toLp f=g.val from rfl,actualEndpointOperator_on_core]
  exact (endpointCoreMap_ae m H g).trans (Eventually.of_forall fun x=>by rw [Hg])

lemma actualEndpointOperator_norm_upper (m:Symbol) {p K L:ℝ} [Fact (1≤ENNReal.ofReal p)]
    (hK:0≤K) (H:EndpointBound m p (ENNReal.ofReal K)) (hL:0≤L) (HL:EndpointBound m p (ENNReal.ofReal L)):
    ‖actualEndpointOperator m hK H‖≤L:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hL
  intro f
  refine (endpointCore_dense (ENNReal.ofReal p) ENNReal.ofReal_ne_top).induction_on f
    (isClosed_le ((actualEndpointOperator m hK H).continuous.norm) (continuous_const.mul continuous_norm)) ?_
  intro g
  change ‖actualEndpointOperator m hK H g.val‖≤L*‖g.val‖
  rw [actualEndpointOperator_on_core]
  have he:endpointCoreMap m H g=endpointCoreMap m HL g:=by
    apply Lp.ext
    exact (endpointCoreMap_ae m H g).trans (endpointCoreMap_ae m HL g).symm
  rw [he]
  exact endpointCoreMap_norm m hL HL g

lemma actualEndpointOperator_bound (m:Symbol) {p K:ℝ} [Fact (1≤ENNReal.ofReal p)]
    (hK:0≤K) (H:EndpointBound m p (ENNReal.ofReal K)):
    EndpointBound m p (ENNReal.ofReal ‖actualEndpointOperator m hK H‖):=by
  intro f hf
  let A:=actualEndpointOperator m hK H
  have H1:=A.le_opNorm (hf.toLp f)
  rw [Lp.norm_toLp] at H1
  have H2:=ENNReal.ofReal_le_ofReal H1
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.memLp (A (hf.toLp f))).eLpNorm_ne_top,
    ENNReal.ofReal_mul (norm_nonneg A),ENNReal.ofReal_toReal hf.eLpNorm_ne_top] at H2
  rw [eLpNorm_congr_ae (actualEndpointOperator_on_L2 m hK H f hf)] at H2
  exact H2

theorem endpointNorm_eq_actual (m:Symbol) {p K:ℝ} [Fact (1≤ENNReal.ofReal p)]
    (hK:0≤K) (H:EndpointBound m p (ENNReal.ofReal K)):
    endpointNorm m p=‖actualEndpointOperator m hK H‖:=by
  have hB:‖actualEndpointOperator m hK H‖∈endpointConstants m p:=⟨norm_nonneg _,actualEndpointOperator_bound m hK H⟩
  apply le_antisymm
  · exact csInf_le (endpointConstants_bddBelow m p) hB
  · exact le_csInf ⟨K,hK,H⟩ (fun L hL=>actualEndpointOperator_norm_upper m hK H hL.1 hL.2)

end
end R210.Actual
