import Gilbert.NearRadius
import Gilbert.JointRates
import Gilbert.Attainment
noncomputable section
open Filter Set
open scoped Topology
namespace GS.JointRate
/-- Quantified lower half, formulated as *actual witnesses* and not as an
assumption that a maximum or its asymptotic exists. -/
def jointLowerWitnesses:Prop:= ∀ (d:ℕ→ℕ)(p:ℕ→ℝ),Tendsto d atTop atTop →
    (∀ i,p i∈Ioo (1/2:ℝ) 1) → Tendsto p atTop (𝓝 1) → ∀ ε:ℝ,0<ε →
    ∀ᶠ i in atTop,∃ n∈equalMassCounts (d i) (p i),1-ε≤((n:ℝ)^(2*(1-p i))-1)/((1-p i)*(d i:ℝ))
/-- Pure assembly of the analytic consequences and sharp uniform suprema
once the separate joint lower construction is supplied. -/
theorem assemble (lower:jointLowerWitnesses) : jointTarget := by
  classical
  obtain ⟨N,point,great⟩:=attained_maxima
  have main (d:ℕ→ℕ)(p:ℕ→ℝ)(hd:Tendsto d atTop atTop)(hp:∀ i,p i∈Ioo (1/2:ℝ) 1)
      (hp1:Tendsto p atTop (𝓝 1)):
      Tendsto (fun i=>((N (d i) (p i):ℝ)^(2*(1-p i))-1)/((1-p i)*(d i:ℝ))) atTop (𝓝 1):=by
    let d':=fun i=>max 2 (d i)
    have dg:∀ᶠ i in atTop,2≤d i:=hd.eventually (eventually_ge_atTop 2)
    have de:∀ᶠ i in atTop,d' i=d i:=dg.mono fun i H=>max_eq_right H
    have hdd:Tendsto d' atTop atTop:=hd.congr' (de.mono fun _ h=>h.symm)
    have U:=GS.JointUpper.actual_joint_upper d' (fun i=>N (d' i) (p i)) p hdd hp hp1 (fun i=>(point _ (le_max_left _ _) _ (hp i)).1)
    apply tendsto_order.2;constructor
    · intro r hr
      have εp:0<(1-r)/2:=by linarith
      filter_upwards [lower d p hd hp hp1 _ εp,dg] with i low hd2
      obtain ⟨n,mem,lo⟩:=low
      have le: (n:ℝ)≤(N (d i) (p i):ℝ):=by exact_mod_cast (point _ hd2 _ (hp i)).2 mem
      have ap:0<1-p i:=sub_pos.mpr (hp i).2
      have e:=div_le_div_of_nonneg_right (sub_le_sub_right (Real.rpow_le_rpow (Nat.cast_nonneg _) le (show 0≤2*(1-p i) by positivity)) 1) (mul_nonneg ap.le (Nat.cast_nonneg (d i)))
      linarith only [lo,e,hr]
    · intro r hr
      filter_upwards [U ((r-1)/2) (by linarith),de] with i lim eq
      rw [eq] at lim;linarith only [lim,hr]
  let D:=fun d=>sSup ((N d) '' Ioo (1/2:ℝ) 1)
  have gr (d:ℕ)(hd:2≤d):IsGreatest ((N d) '' Ioo (1/2:ℝ) 1) (D d):=by
    obtain ⟨u,h⟩:=great d hd
    rw [show D d=u from h.csSup_eq];exact h
  have rates (d:ℕ→ℕ)(p:ℕ→ℝ)(hd:Tendsto d atTop atTop)(hp:∀ i,p i∈Ioo (1/2:ℝ) 1)
      (hp1:Tendsto p atTop (𝓝 1)):= fun (c:ℝ)(c0:0≤c) (cv:Tendsto (fun i=>(1-p i)*(d i:ℝ)) atTop (𝓝 c)) =>
    log_corollary hd (fun i=>(hp i).2) (n:=fun i=>N (d i) (p i)) (by
      filter_upwards [hd.eventually (eventually_ge_atTop 2)] with i hi
      have h:2≤N (d i) (p i):=(point _ hi _ (hp i)).2 (pair_realized _ hi (by linarith [(hp i).1]) (hp i).2)
      omega) (main d p hd hp hp1) c0 cv
  refine ⟨N,point,fun d p hd hp hp1=>⟨main d p hd hp hp1,rates d p hd hp hp1⟩,D,gr,?_⟩
  let A:=fun d:ℕ=>(max 2 d:ℕ)
  let P:=fun d:ℕ=>1-((A d:ℝ)⁻¹)^2
  have A2 (d:ℕ): (2:ℝ)≤A d:=by exact_mod_cast le_max_left 2 d
  have ap(d:ℕ):0<(A d:ℝ):=by linarith only [A2 d]
  have hp(d:ℕ):P d∈Ioo (1/2:ℝ) 1:=by
    have ip:=inv_pos.mpr (ap d)
    have iu:(A d:ℝ)⁻¹≤(2:ℝ)⁻¹:=(inv_le_inv₀ (ap d) (by norm_num)).mpr (A2 d)
    have sq:=pow_le_pow_left₀ ip.le iu 2
    change 1/2<1-_ ∧ 1-_<1
    have su:((A d:ℝ)⁻¹)^2≤1/4:=sq.trans (by norm_num)
    constructor <;> linarith only [su,sq_pos_of_pos ip]
  have idT:Tendsto (fun d:ℕ=>d) atTop atTop:=tendsto_id
  have ae:∀ᶠ d:ℕ in atTop,A d=d:=(eventually_ge_atTop (2:ℕ)).mono fun _ h=>max_eq_right h
  have Ainv:Tendsto (fun d:ℕ=>(A d:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (idT.congr' (ae.mono fun _ e=>e.symm)))
  have P1:Tendsto P atTop (𝓝 1):=by simpa [P] using (tendsto_const_nhds (x:=(1:ℝ))).sub (Ainv.pow 2)
  have cv:Tendsto (fun j:ℕ=>(1-P j)*(j:ℝ)) atTop (𝓝 0):=by
    apply Ainv.congr'
    filter_upwards [ae] with d e
    change (A d:ℝ)⁻¹=(1-(1-((A d:ℝ)⁻¹)^2))*(d:ℝ)
    have dp:0<(d:ℝ):=by simpa only [e] using ap d
    rw [e];field_simp [dp.ne'] <;> ring
  have lows:=rates id P idT hp P1 0 (by norm_num) cv
  simp only [if_pos rfl,Function.id_def] at lows
  apply tendsto_order.2;constructor
  · intro r hr
    filter_upwards [(tendsto_order.mp lows).1 r hr,eventually_ge_atTop (2:ℕ)] with d H hd
    have mem:=Set.mem_image_of_mem (N d) (hp d)
    have up: N d (P d)≤D d:=(gr _ hd).2 mem
    have pos:0<(N d (P d):ℝ):=by
      have two:2≤N d (P d):=(point _ hd _ (hp d)).2 (pair_realized _ hd ((by norm_num : (0:ℝ)<1/2).trans (hp d).1) (hp d).2);exact_mod_cast (by omega:0<N d (P d))
    exact H.trans_le (div_le_div_of_nonneg_right (Real.log_le_log pos (by exact_mod_cast up)) (Nat.cast_nonneg _))
  · intro r hr
    filter_upwards [uniform_log_upper (ε:=(r-1/2)/2) (by linarith),eventually_ge_atTop (2:ℕ)] with d U hd
    obtain ⟨p,hp,h⟩:=(gr _ hd).1
    have H:=U _ hp.1 hp.2 _ (point _ hd _ hp).1
    rw [h] at H;linarith only [H,hr]
end GS.JointRate
