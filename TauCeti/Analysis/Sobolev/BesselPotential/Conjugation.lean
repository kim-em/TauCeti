/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Conjugation
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import Mathlib.Analysis.RCLike.Extend
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugation on the Bessel-potential spaces

A continuous conjugate-linear map $`L`, conjugate-linear from $`F` to $`G`,, for instance complex
conjugation on $`\mathbb{C}` or componentwise conjugation on $`\mathbb{C}^r`, acts on $`F`-valued
tempered distributions by $`(L(u))(\varphi) = L(u(\operatorname{conj}(\varphi)))`
({name}`TemperedDistribution.conjPostcompCLM`). Its symbol $`\langle\xi\rangle^s` being real and
even, the Bessel potential $`J^s` commutes with this action, and on $`L^p` functions the action is
$`f \mapsto L \circ f`. Hence $`L` induces a bounded conjugate-linear operator

$`H^{s,p}(E, F) \to H^{s,p}(E, G)`, $`u \mapsto L u`, with $`J^s(L u) = L \circ J^s u`,

on Mathlib's Bessel-potential spaces, for every real order $`s`, including negative orders, and
every $`1 \le p \le \infty` ({forward}`BesselPotentialSpace.conjPostcomp`). On Schwartz functions it
is $`u \mapsto L \circ u`. If $`L` preserves norms, so does the induced operator, since the
$`H^{s,p}` norm of $`u` is the $`L^p` norm of $`J^s u`. A conjugate-linear isometric equivalence
$`L` from $`F` to $`G` therefore induces a conjugate-linear isometric equivalence of the
Bessel-potential spaces ({forward}`BesselPotentialSpace.conjPostcompₗᵢ`). In particular complex
conjugation is a conjugate-linear isometric involution of $`H^{s,p}(E)` for every real $`s`.

It is the input for describing the Sobolev spaces of real-valued functions, and of sections of real
vector bundles, as the fixed points of conjugation on the complex ones.

## Main declarations

* {forward}`BesselPotentialSpace.conjPostcomp`: the bounded conjugate-linear operator
  $`H^{s,p}(E, F) \to H^{s,p}(E, G)` induced by $`L`, conjugate-linear from $`F` to $`G`,.
* {forward}`BesselPotentialSpace.norm_conjPostcomp_apply`: it preserves norms when $`L` does.
* {forward}`BesselPotentialSpace.conjPostcomp_conjPostcomp`: two conjugations compose to the
  complex-linear operator {name}`BesselPotentialSpace.postcomp` of the composite.
* {forward}`BesselPotentialSpace.conjPostcompₗᵢ`: the conjugate-linear isometric equivalence induced
  by $`L` from $`F` to $`G`.
* {forward}`SchwartzMap.toBesselPotentialSpaceCLM_conjPostcompCLM`: on Schwartz functions the
  operator is $`u \mapsto L \circ u`.
* {forward}`SchwartzMap.norm_toBesselPotentialSpaceCLM_postcompCLM_re_le`: the real part
  $`(u + \operatorname{conj}(u)) / 2` of a complex Schwartz function has $`H^{s,p}` norm at most
  that of $`u`.
* {forward}`BesselPotentialSpace.ofRealReCLM`: the real part
  $`u \mapsto (u + \operatorname{conj}(u)) / 2` on $`H^{s,p}(E)`, as a real-linear operator, with
  {forward}`BesselPotentialSpace.ofRealReCLM_toBesselPotentialSpaceCLM`.
* {forward}`TemperedDistribution.MemSobolev.conjPostcompCLM`: $`L` preserves $`H^{s,p}` tempered
  distributions.
* {forward}`TemperedDistribution.MemSobolev.compLp_conj`: applying $`L` to the values of an $`L^p`
  function in $`H^{s,p}` gives an $`L^p` function in $`H^{s,p}`.
* {forward}`TemperedDistribution.MemSobolev.of_ae_eq_conj` and
  {forward}`TemperedDistribution.MemSobolev.norm_toBesselPotentialSpace_of_ae_eq_conj`: complex
  conjugation preserves $`H^s` membership and the $`H^s` norm of an $`L^2` function.
* {forward}`TemperedDistribution.MemSobolev.ofReal_compLp`: so does a real-linear functional
  $`\mathcal{l}`, read as a complex-valued function: $`\mathcal{l}` is the real part of the
  complex-linear functional {name}`StrongDual.extendRCLike` of $`\mathcal{l}`, and the real part
  of $`z` is $`(z + \operatorname{conj}(z)) / 2`.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution
open scoped ENNReal SchwartzMap BesselPotentialSpace ComplexConjugate

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

namespace BesselPotentialSpace

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable (E s p) in
/-- The bounded conjugate-linear operator $`H^{s,p}(E, F) \to H^{s,p}(E, G)` induced by a continuous
conjugate-linear map {lean}`L : F →L⋆[ℂ] G`. It sends the tempered distribution $`u` to
$`\varphi \mapsto L(u(\operatorname{conj}(\varphi)))` and its $`L^p` part $`J^s u` to
$`L \circ J^s u`. -/
def conjPostcomp (L : F →L⋆[ℂ] G) : H^{s, p}(E, F) →L⋆[ℂ] H^{s, p}(E, G) :=
  LinearMap.mkContinuous
    { toFun f :=
        { toDistr := conjPostcompCLM L f.toDistr
          toLp := L.compLp f.toLp
          bessel_toDistr_eq_toLp := by
            rw [besselPotential_conjPostcompCLM, f.bessel_toDistr_eq_toLp,
              conjPostcompCLM_toTemperedDistribution_eq] }
      map_add' f g := ext (map_add (conjPostcompCLM L) f.toDistr g.toDistr)
      map_smul' c f := ext (map_smulₛₗ (conjPostcompCLM L) c f.toDistr) }
    ‖L‖ fun f ↦ by
      rw [← norm_toLp_eq, ← norm_toLp_eq]
      exact L.norm_compLp_le f.toLp

@[simp]
theorem toDistr_conjPostcomp (L : F →L⋆[ℂ] G) (f : H^{s, p}(E, F)) :
    (conjPostcomp E s p L f).toDistr = conjPostcompCLM L f.toDistr :=
  (rfl)

theorem toDistr_conjPostcomp_apply (L : F →L⋆[ℂ] G) (f : H^{s, p}(E, F)) (φ : 𝓢(E, ℂ)) :
    (conjPostcomp E s p L f).toDistr φ = L (f.toDistr (SchwartzMap.conjCLM φ)) :=
  conjPostcompCLM_apply_apply L f.toDistr φ

@[simp]
theorem toLp_conjPostcomp (L : F →L⋆[ℂ] G) (f : H^{s, p}(E, F)) :
    (conjPostcomp E s p L f).toLp = L.compLp f.toLp :=
  (rfl)

/-- The operator induced by {lean}`L` has norm at most $`\|L\|`. -/
theorem norm_conjPostcomp_apply_le (L : F →L⋆[ℂ] G) (f : H^{s, p}(E, F)) :
    ‖conjPostcomp E s p L f‖ ≤ ‖L‖ * ‖f‖ := by
  rw [← norm_toLp_eq, ← norm_toLp_eq, toLp_conjPostcomp]
  exact L.norm_compLp_le f.toLp

/-- *Conjugation is isometric on $`H^{s,p}`.* If {lean}`L` preserves norms, so does the operator it
induces on $`H^{s,p}`, for every real {lean}`s`. -/
theorem norm_conjPostcomp_apply (L : F →L⋆[ℂ] G) (hL : ∀ x, ‖L x‖ = ‖x‖)
    (f : H^{s, p}(E, F)) : ‖conjPostcomp E s p L f‖ = ‖f‖ := by
  rw [← norm_toLp_eq, ← norm_toLp_eq, toLp_conjPostcomp, Lp.norm_def, Lp.norm_def]
  congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _)
    ((L.coeFn_compLp f.toLp).mono fun x hx ↦ by rw [hx, hL])

/-- Two conjugations compose to the complex-linear operator induced by the composite. -/
@[simp]
theorem conjPostcomp_conjPostcomp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] (L' : G →L⋆[ℂ] H) (L : F →L⋆[ℂ] G) (f : H^{s, p}(E, F)) :
    conjPostcomp E s p L' (conjPostcomp E s p L f) = postcomp E s p (L'.comp L) f := by
  ext φ
  rw [toDistr_conjPostcomp_apply, toDistr_conjPostcomp_apply, toDistr_postcomp_apply]
  simp

variable (E s p) in
/-- The conjugate-linear isometric equivalence $`H^{s,p}(E, F) \simeq H^{s,p}(E, G)` induced by a
conjugate-linear isometric equivalence {lean}`L : F ≃ₗᵢ⋆[ℂ] G`. For complex conjugation on
$`\mathbb{C}` this is complex conjugation of $`H^{s,p}(E)`, an isometric involution. -/
def conjPostcompₗᵢ (L : F ≃ₗᵢ⋆[ℂ] G) : H^{s, p}(E, F) ≃ₗᵢ⋆[ℂ] H^{s, p}(E, G) where
  toFun := conjPostcomp E s p (L : F →L⋆[ℂ] G)
  invFun := conjPostcomp E s p (L.symm : G →L⋆[ℂ] F)
  map_add' := map_add _
  map_smul' := map_smulₛₗ _
  left_inv f := by
    ext φ
    rw [conjPostcomp_conjPostcomp, toDistr_postcomp_apply]
    simp
  right_inv f := by
    ext φ
    rw [conjPostcomp_conjPostcomp, toDistr_postcomp_apply]
    simp
  norm_map' := norm_conjPostcomp_apply _ L.norm_map

@[simp]
theorem conjPostcompₗᵢ_apply (L : F ≃ₗᵢ⋆[ℂ] G) (f : H^{s, p}(E, F)) :
    conjPostcompₗᵢ E s p L f = conjPostcomp E s p (L : F →L⋆[ℂ] G) f :=
  (rfl)

@[simp]
theorem conjPostcompₗᵢ_symm (L : F ≃ₗᵢ⋆[ℂ] G) :
    (conjPostcompₗᵢ E s p L).symm = conjPostcompₗᵢ E s p L.symm :=
  (rfl)

end BesselPotentialSpace

/-- On Schwartz functions, the operator induced by a conjugate-linear map {lean}`L` on $`H^{s,p}` is
$`u \mapsto L \circ u`. -/
theorem SchwartzMap.toBesselPotentialSpaceCLM_conjPostcompCLM {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (L : F →L⋆[ℂ] G) (u : 𝓢(E, F)) :
    toBesselPotentialSpaceCLM s p (conjPostcompCLM L u) =
      BesselPotentialSpace.conjPostcomp E s p L (toBesselPotentialSpaceCLM s p u) := by
  ext1
  rw [toDistr_toBesselPotentialSpaceCLM, BesselPotentialSpace.toDistr_conjPostcomp,
    toDistr_toBesselPotentialSpaceCLM, conjPostcompCLM_toTemperedDistributionCLM_eq]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
open Complex in
/-- The real part {lean}`fun x => (u x).re` of a complex Schwartz function {lean}`u`, as a complex
Schwartz function, is {forward_lean}`(u + conj u) / 2`. -/
theorem SchwartzMap.postcompCLM_ofRealCLM_comp_reCLM_eq_add_conjCLM (u : 𝓢(E, ℂ)) :
    postcompCLM (ofRealCLM ∘L reCLM) u = (2⁻¹ : ℂ) • (u + conjCLM u) := by
  ext1 x
  simp only [postcompCLM_apply, ContinuousLinearMap.comp_apply, reCLM_apply, ofRealCLM_apply,
    smul_apply, add_apply, conjCLM_apply, smul_eq_mul, add_conj]
  push_cast
  ring

open Complex in
/-- *The real part does not increase the $`H^{s,p}` norm.* For every real order {lean}`s` and
$`1 \le p \le \infty`, the real part {lean}`fun x => (u x).re` of a complex Schwartz function
{lean}`u`, as a complex Schwartz function, has $`H^{s,p}` norm at most that of {lean}`u`. -/
theorem SchwartzMap.norm_toBesselPotentialSpaceCLM_postcompCLM_re_le {s : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u : 𝓢(E, ℂ)) :
    ‖toBesselPotentialSpaceCLM s p (postcompCLM (ofRealCLM ∘L reCLM) u)‖ ≤
      ‖toBesselPotentialSpaceCLM s p u‖ := by
  -- The real part is `(u + conj u) / 2`, and conjugation is isometric on `H^{s,p}`.
  have hconj : ‖toBesselPotentialSpaceCLM s p (conjCLM u)‖ = ‖toBesselPotentialSpaceCLM s p u‖ := by
    rw [conjCLM_eq_conjPostcompCLM, toBesselPotentialSpaceCLM_conjPostcompCLM,
      BesselPotentialSpace.norm_conjPostcomp_apply _ fun z ↦ by simp]
  rw [postcompCLM_ofRealCLM_comp_reCLM_eq_add_conjCLM, map_smul, map_add, norm_smul]
  calc ‖(2⁻¹ : ℂ)‖ * ‖toBesselPotentialSpaceCLM s p u + toBesselPotentialSpaceCLM s p (conjCLM u)‖
      ≤ 2⁻¹ * (‖toBesselPotentialSpaceCLM s p u‖ +
          ‖toBesselPotentialSpaceCLM s p (conjCLM u)‖) := by
        rw [norm_inv, RCLike.norm_ofNat]
        gcongr
        exact norm_add_le _ _
    _ = ‖toBesselPotentialSpaceCLM s p u‖ := by
        rw [hconj]
        ring

namespace BesselPotentialSpace

variable (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The *real part* $`u \mapsto (u + \operatorname{conj}(u)) / 2` on the Bessel-potential space
$`H^{s,p}(E)`, for every real order {lean}`s`, as a real-linear endomorphism: the analogue of
{lean}`Complex.ofRealCLM ∘L Complex.reCLM` on $`\mathbb{C}`. On Schwartz functions it takes the real
part of the values ({forward}`BesselPotentialSpace.ofRealReCLM_toBesselPotentialSpaceCLM`). -/
def ofRealReCLM : H^{s, p}(E) →L[ℝ] H^{s, p}(E) where
  toFun u := (2⁻¹ : ℂ) • (u + conjPostcomp E s p (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap u)
  map_add' u v := by
    rw [map_add, ← smul_add]
    congr 1
    abel
  map_smul' a u := by
    rw [RingHom.id_apply, ← Complex.coe_smul, map_smulₛₗ, Complex.conj_ofReal, ← smul_add,
      ← Complex.coe_smul, smul_comm]
  cont := continuous_const_smul _ |>.comp (continuous_id.add (map_continuous _))

/-- The real part on $`H^{s,p}(E)` is {forward_lean}`(u + conj u) / 2`. -/
theorem ofRealReCLM_apply (u : H^{s, p}(E)) :
    ofRealReCLM s p u =
      (2⁻¹ : ℂ) • (u + conjPostcomp E s p (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap u) :=
  (rfl)

/-- On a Schwartz function {lean}`u`, the real part on $`H^{s,p}(E)` is the Schwartz function
{lean}`fun x => (u x).re`. -/
@[simp]
theorem ofRealReCLM_toBesselPotentialSpaceCLM (u : 𝓢(E, ℂ)) :
    ofRealReCLM s p (SchwartzMap.toBesselPotentialSpaceCLM s p u) =
      SchwartzMap.toBesselPotentialSpaceCLM s p
        (SchwartzMap.postcompCLM (Complex.ofRealCLM ∘L Complex.reCLM) u) := by
  rw [SchwartzMap.postcompCLM_ofRealCLM_comp_reCLM_eq_add_conjCLM, map_smul, map_add,
    SchwartzMap.conjCLM_eq_conjPostcompCLM, SchwartzMap.toBesselPotentialSpaceCLM_conjPostcompCLM,
    ofRealReCLM_apply]

end BesselPotentialSpace

namespace TemperedDistribution

variable {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : Lp F p (volume : Measure E)}

/-- *Conjugate-linear maps preserve $`H^{s,p}`.* If $`u \in H^{s,p}(E, F)`, then the tempered
distribution $`\varphi \mapsto L(u(\operatorname{conj}(\varphi)))` lies in $`H^{s,p}(E, G)`, for
every real {lean}`s`. -/
theorem MemSobolev.conjPostcompCLM {v : 𝓢'(E, F)} (hv : MemSobolev s p v) (L : F →L⋆[ℂ] G) :
    MemSobolev s p (TemperedDistribution.conjPostcompCLM L v) := by
  simpa using
    (BesselPotentialSpace.conjPostcomp E s p L hv.toBesselPotentialSpace).memSobolev_toDistr

/-- Applying a conjugate-linear map to the values of an $`L^p` function preserves $`H^{s,p}`. -/
theorem MemSobolev.compLp_conj (hu : MemSobolev s p (u : 𝓢'(E, F))) (L : F →L⋆[ℂ] G) :
    MemSobolev s p ((L.compLp u : Lp G p volume) : 𝓢'(E, G)) := by
  have h :=
    (BesselPotentialSpace.conjPostcomp E s p L hu.toBesselPotentialSpace).memSobolev_toDistr
  rwa [BesselPotentialSpace.toDistr_conjPostcomp, MemSobolev.toBesselPotentialSpace_toDistr,
    conjPostcompCLM_toTemperedDistribution_eq] at h

/-- Applying a real-linear functional to the values of an $`L^p` function preserves $`H^{s,p}`: the
complexification of {lean}`fun x => ℓ (u x)` lies in $`H^{s,p}(E, \mathbb{C})`. -/
theorem MemSobolev.ofReal_compLp (hu : MemSobolev s p (u : 𝓢'(E, F))) (ℓ : F →L[ℝ] ℝ) :
    MemSobolev s p
      ((Complex.ofRealCLM.compLp (ℓ.compLp u) : Lp ℂ p volume) : 𝓢'(E, ℂ)) := by
  set L : F →L[ℂ] ℂ := StrongDual.extendRCLike ℓ
  have hL := hu.compLp L
  have hc := hL.compLp_conj (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  rw [Lp.starL_compLp] at hc
  have heq : (Complex.ofRealCLM.compLp (ℓ.compLp u) : Lp ℂ p volume) =
      (2⁻¹ : ℂ) • (L.compLp u + star (L.compLp u)) := by
    refine Lp.ext ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (ℓ.compLp u), ℓ.coeFn_compLp u,
      Lp.coeFn_smul (2⁻¹ : ℂ) (L.compLp u + star (L.compLp u)),
      Lp.coeFn_add (L.compLp u) (star (L.compLp u)), Lp.coeFn_star (L.compLp u),
      L.coeFn_compLp u] with x h₁ h₂ h₃ h₄ h₅ h₆
    rw [h₁, h₂, h₃, Pi.smul_apply, h₄, Pi.add_apply, h₅, Pi.star_apply, h₆]
    simp only [Complex.ofRealCLM_apply, RCLike.star_def, Complex.add_conj, smul_eq_mul]
    have hre : (L (u x)).re = ℓ (u x) := StrongDual.re_extendRCLike_apply (𝕜 := ℂ) ℓ (u x)
    rw [hre]
    push_cast
    ring
  rw [heq, Lp.toTemperedDistribution_smul, Lp.toTemperedDistribution_add]
  exact (hL.add hc).smul _

/-- An $`L^2` function that agrees almost everywhere with $`\operatorname{conj}(u)` is
{lean}`star u` in {name}`Lp`. -/
private theorem eq_star_of_ae_eq_conj {u u' : Lp ℂ 2 (volume : Measure E)}
    (hu' : u' =ᵐ[volume] fun x ↦ conj (u x)) : u' = star u :=
  Lp.ext (hu'.trans (Lp.coeFn_star u).symm)

/-- *$`H^s` is closed under complex conjugation.* If an $`L^2` function {lean}`u` lies in $`H^s`, so
does every $`L^2` function agreeing almost everywhere with $`\operatorname{conj}(u)`. -/
theorem MemSobolev.of_ae_eq_conj {u u' : Lp ℂ 2 (volume : Measure E)}
    (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))) (hu' : u' =ᵐ[volume] fun x ↦ conj (u x)) :
    MemSobolev s 2 (u' : 𝓢'(E, ℂ)) := by
  have hc := hu.compLp_conj (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap
  rw [Lp.starL_compLp] at hc
  rwa [eq_star_of_ae_eq_conj hu']

/-- *Complex conjugation is an isometry of $`H^s`.* Let {lean}`u` be an $`L^2` function in $`H^s`,
and {lean}`u'` an $`L^2` function agreeing almost everywhere with $`\operatorname{conj}(u)`. Then
{lean}`u'` has the same $`H^s` norm as {lean}`u`. -/
theorem MemSobolev.norm_toBesselPotentialSpace_of_ae_eq_conj {u u' : Lp ℂ 2 (volume : Measure E)}
    (hu : MemSobolev s 2 (u : 𝓢'(E, ℂ))) (hu' : u' =ᵐ[volume] fun x ↦ conj (u x)) :
    ‖(hu.of_ae_eq_conj hu').toBesselPotentialSpace‖ = ‖hu.toBesselPotentialSpace‖ := by
  -- `u'` is the conjugate-linear postcomposition of `u` with `conj`.
  have h : (hu.of_ae_eq_conj hu').toBesselPotentialSpace = BesselPotentialSpace.conjPostcomp E s 2
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap hu.toBesselPotentialSpace := by
    ext1
    rw [(hu.of_ae_eq_conj hu').toBesselPotentialSpace_toDistr,
      BesselPotentialSpace.toDistr_conjPostcomp, hu.toBesselPotentialSpace_toDistr,
      conjPostcompCLM_toTemperedDistribution_eq, Lp.starL_compLp, eq_star_of_ae_eq_conj hu']
  rw [h, BesselPotentialSpace.norm_conjPostcomp_apply _ (fun x ↦ by simp)]

end TemperedDistribution
