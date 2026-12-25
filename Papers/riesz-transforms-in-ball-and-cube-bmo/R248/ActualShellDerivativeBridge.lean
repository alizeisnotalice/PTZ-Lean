import R248.ActualShellPolar
import R248.ActualSpherePotentialLine
import R248.ActualSphereCutoff

/-! Direct equality of the shell's Cartesian Riesz kernel with the
actual potential derivative on the genuine Haar probability sphere. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000

def angularShellResponse {d:ℕ} (wfreq ρ:ℝ) (v:UnitSphere d) (i j:Fin d):ℝ:=
    ∫ u:UnitSphere d,Real.cos (wfreq*Real.sqrt d*u.1 i)*
         ⟪sphereAxis j,sphereDerivativeKernel ρ u v⟫_ℝ ∂sphereProb d

theorem normalizedShellAngular_derivative {n:ℕ} (hn:0<n) (wfreq s r:ℝ)
    (v:UnitSphere (n+1)) (i:Fin (n+1)):
    normalizedShellAngular wfreq s v i r=
      -((((n+1:ℕ):ℝ)-1)⁻¹)*(1/r)*angularShellResponse wfreq (s/r) v 0 i:=by
  let d:=n+1
  have hd:((d:ℕ):ℝ)-1≠0:=by
    have H:0<(n:ℝ):=by exact_mod_cast hn
    unfold d
    push_cast
    linarith
  unfold normalizedShellAngular angularShellResponse
  have he:∀ u:UnitSphere d,(((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0)) =
       -(((d:ℝ)-1)⁻¹)*(Real.cos (wfreq*Real.sqrt d*u.1 0)*⟪sphereAxis i,sphereDerivativeKernel (s/r) u v⟫_ℝ):=by
    intro u
    have H:⟪sphereAxis i,sphereDerivativeKernel (s/r) u v⟫_ℝ=
        (((d:ℝ)-1)*(D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-((d:ℝ)+1)/2))*(u.1 i-(s/r)*v.1 i):=by
      rw [real_inner_comm (sphereDerivativeKernel (s/r) u v) (sphereAxis i),sphereAxis_inner]
      unfold sphereDerivativeKernel
      rw [PiLp.smul_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul]
    rw [H]
    have hExp: -(((d:ℝ)+1)/2)= -((d:ℝ)+1)/2:=by ring
    rw [hExp]
    field_simp [hd]
    ring
  have hI:(∫ u:UnitSphere d,((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0) ∂sphereProb d)=
       -(((d:ℝ)-1)⁻¹)*(∫ u:UnitSphere d,Real.cos (wfreq*Real.sqrt d*u.1 0)*⟪sphereAxis i,sphereDerivativeKernel (s/r) u v⟫_ℝ ∂sphereProb d):=by
    rw [←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall he)
  change (1/r)*(∫ u:UnitSphere d,((s/r)*v.1 i-u.1 i)*
          (D_rho (s/r) ⟪u.1,v.1⟫_ℝ)^(-(((d:ℝ)+1)/2))*
          Real.cos (wfreq*Real.sqrt d*u.1 0) ∂sphereProb d)=
     -(((d:ℝ)-1)⁻¹)*(1/r)*(∫ u:UnitSphere d,Real.cos (wfreq*Real.sqrt d*u.1 0)*⟪sphereAxis i,sphereDerivativeKernel (s/r) u v⟫_ℝ ∂sphereProb d)
  rw [hI]
  ring

theorem actual_shell_convolution_derivative {n:ℕ} (hn:0<n) (b:GeometricBasis) (K:ℕ) {r₀ s L:ℝ}
    (hr:0<r₀) (hs:0≤s) (hL:0<L) (hfreq:∀ k∈range K,shellFrequency b k≤L)
    (hsep:s<1+(1/1000:ℝ)/L^2) (v:UnitSphere (n+1)) (i:Fin (n+1)):
    convolution (classicalKernel i) (shellTest b r₀ K) ((r₀*s) • v.1)=
      ((-sphereRieszConstant (n+1))*∑ k∈range K,
        ∫ r in shellInterval (shellFrequency b k),(1/r)*angularShellResponse (shellFrequency b k) (s/r) v 0 i:ℝ):=by
  let d:=n+1
  rw [actual_shell_convolution_polar b K hr hs hL hfreq hsep v i]
  congr 1
  simp_rw [normalizedShellAngular_derivative hn,mul_assoc,integral_const_mul]
  rw [←Finset.mul_sum]
  unfold sphereRieszConstant
  ring

end
end R248.Actual
