/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Sobolev.GraphStep.TemperedDistribution
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Measure.Restrict
import scripts.DocRoles

set_option doc.verso true

/-!
# Banach-valued $`W^{2\mathcal{l},p}` embeds in $`H^{2\mathcal{l},p}`

Let $`E` be a finite-dimensional real inner product space, $`X` a complex Banach space and
$`1 \le p \le \infty`. A function on $`E` whose iterated weak derivatives of order at most
$`2\mathcal{l}` all lie in $`L^p(E; X)` defines a tempered distribution in Mathlib's
Bessel-potential space $`H^{2\mathcal{l},p}(E, X)` ({forward}`TauCeti.MemWkp.memSobolev_two_mul`).
The map from the weak-derivative Sobolev space, realized as the iterated weak-derivative graph
{name}`TauCeti.sobolevGraph`, is a continuous injective real-linear map

{forward}`TauCeti.sobolevGraphToBesselPotentialSpaceL` $`\mathcal{l}`, of type
$`W^{2\mathcal{l},p}(E; X) \to_{L[\mathbb{R}]} H^{2\mathcal{l},p}(E, X)`,

so $`\|u\|_{H^{2\ell,p}} \le C \|u\|_{W^{2\ell,p}}` with $`C` depending only on $`E`, $`X`,
$`\mathcal{l}` and $`p`.

No geometric assumption on $`X` is needed, and the endpoints $`p = 1` and $`p = \infty` are
included, because the Bessel potential of even order
$`J^{2\mathcal{l}} = (1 - (2\pi)^{-2} \Delta)^{\mathcal{l}}` is a differential operator:
$`J^{2\mathcal{l}} u` is a finite combination of the iterated weak derivatives of $`u`
({name}`TemperedDistribution.memSobolev_add_two_mul_of_forall_iteratedLineDerivOp`), which are its
iterated tempered derivatives
({name}`TauCeti.HasWeakIteratedLineDerivOn.iteratedLineDerivOp_toTemperedDistribution_eq`). In this
form, an $`L^p` function lies in $`W^{k,p}(E; X)` exactly when its iterated tempered derivatives of
order at most $`k` lie in $`H^{0,p}(E, X) = L^p(E; X)`
({name}`TauCeti.memWkp_iff_forall_memSobolev_zero_iteratedLineDerivOp`), for every order $`k`. At
order 1 and $`p \in \{1, \infty\}` the inclusion fails already for scalars on the line
({name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.ExponentOne")}`TauCeti.exists_wkp_value_ae_eq_and_not_memSobolev_one_one`,
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Infinity")}`TauCeti.exists_wkp_value_ae_eq_and_not_memSobolev_one_top`).
The reverse inclusion, and so the equivalence of the two norms for $`1 < p < \infty`, is a
multiplier estimate; for scalar functions it is Calderón's theorem
({name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.Basic")}`MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq`),
and for targets on which the line Hilbert transform is bounded it is
{name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Banach")}`TauCeti.memWkp_iff_memSobolev_of_hilbert`.

Continuity comes from the closed graph theorem
({name}`BesselPotentialSpace.continuous_of_continuous_toDistr`): both spaces embed continuously in
the tempered distributions, and the map is compatible with these embeddings.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, _Analysis in Banach Spaces, Volume I_,
  Section 5.6.
* E. M. Stein, _Singular Integrals and Differentiability Properties of Functions_, Chapter V, §3.
-/

public section

noncomputable section

open MeasureTheory TemperedDistribution TopologicalSpace
open scoped ENNReal SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- *$`W^{2\mathcal{l},p} \subseteq H^{2\mathcal{l},p}` for Banach-valued functions.* An $`L^p`
function on the whole space whose iterated weak derivatives of order at most $`2\mathcal{l}` lie in
$`L^p` is, as a tempered distribution, in the Bessel-potential space $`H^{2\mathcal{l},p}`, for
every complex Banach space {lean}`X` and $`1 \le p \le \infty`. -/
theorem MemWkp.memSobolev_two_mul {ℓ : ℕ} {f : Lp X p (volume : Measure E)}
    (hf : MemWkp (2 * ℓ) p ⊤ f) : MemSobolev (2 * ℓ) p (f : 𝓢'(E, X)) := by
  rw [← zero_add (2 * (ℓ : ℝ))]
  exact memSobolev_add_two_mul_of_forall_iteratedLineDerivOp
    (memWkp_iff_forall_memSobolev_zero_iteratedLineDerivOp.1 hf)

/-- The value of an element of the graph on the whole space, as an $`L^p` function for
{name}`volume`. -/
private def valueL (k : ℕ) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier →L[ℝ] Lp X p (volume : Measure E) :=
  (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).toContinuousLinearEquiv
    |>.toContinuousLinearMap.comp (sobolevGraph (volume : Measure E) ⊤ p X k).value

private theorem valueL_apply (k : ℕ) (u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier)
    (x : E) : valueL k u x = (sobolevGraph (volume : Measure E) ⊤ p X k).value u x := by
  simp only [valueL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact coeFn_castLpₗᵢ _ _ x

/-- The tempered distribution of the value of an element of the graph. -/
private def toDistrL (k : ℕ) :
    (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier →L[ℝ] 𝓢'(E, X) :=
  ((Lp.toTemperedDistributionCLM X volume p).restrictScalars ℝ).comp (valueL k)

private theorem toDistrL_apply (k : ℕ) (u : (sobolevGraph (volume : Measure E) ⊤ p X k).Carrier) :
    toDistrL k u = valueL k u := by
  simp only [toDistrL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    Lp.toTemperedDistributionCLM_apply]

private theorem memSobolev_valueL (ℓ : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier) :
    MemSobolev (2 * ℓ) p (valueL (2 * ℓ) u : 𝓢'(E, X)) :=
  ((memWkp_sobolevGraph_value u).congr_ae (.of_forall fun x ↦ (valueL_apply _ u x).symm))
    |>.memSobolev_two_mul

variable (X p) in
/-- *The inclusion $`W^{2\ell,p}(E; X) \subseteq H^{2\ell,p}(E, X)`.* For every complex Banach space
{lean}`X` and $`1 \le p \le \infty`, the map sending an element of the iterated weak-derivative
graph of order $`2\mathcal{l}` on the whole space to the tempered distribution of its value, as an
element of Mathlib's Bessel-potential space. It is continuous and injective
({forward}`TauCeti.sobolevGraphToBesselPotentialSpaceL_injective`), and $`u` is sent to the element
of $`H^{2\mathcal{l},p}` whose $`L^p` function is the value of $`u`
({forward}`TauCeti.sobolevGraphToBesselPotentialSpaceL_eq_iff`). -/
def sobolevGraphToBesselPotentialSpaceL (ℓ : ℕ) :
    (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier →L[ℝ] H^{2 * ℓ, p}(E, X) :=
  let L : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier →ₗ[ℝ] H^{2 * ℓ, p}(E, X) :=
    { toFun u := (memSobolev_valueL ℓ u).toBesselPotentialSpace
      map_add' u v := BesselPotentialSpace.ext <| by
        simpa only [BesselPotentialSpace.toDistr_add, MemSobolev.toBesselPotentialSpace_toDistr,
          toDistrL_apply] using map_add (toDistrL (2 * ℓ)) u v
      map_smul' c u := BesselPotentialSpace.ext <| by
        simpa only [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ) c,
          BesselPotentialSpace.toDistr_smul, MemSobolev.toBesselPotentialSpace_toDistr,
          toDistrL_apply] using map_smul (toDistrL (2 * ℓ)) c u }
  { L with
    cont := BesselPotentialSpace.continuous_of_continuous_toDistr L <|
      (toDistrL (E := E) (X := X) (p := p) (2 * ℓ)).continuous.congr fun u ↦ by
        rw [toDistrL_apply]
        exact (MemSobolev.toBesselPotentialSpace_toDistr _).symm }

private theorem toDistr_sobolevGraphToBesselPotentialSpaceL (ℓ : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier) :
    (sobolevGraphToBesselPotentialSpaceL X p ℓ u).toDistr = valueL (2 * ℓ) u :=
  MemSobolev.toBesselPotentialSpace_toDistr _

/-- The tempered distribution of {lean}`sobolevGraphToBesselPotentialSpaceL X p ℓ u` pairs a
Schwartz function {lean}`φ` with the value of {lean}`u` by integration: it is
$`\varphi \mapsto \int \varphi \cdot u`. -/
@[simp]
theorem toDistr_sobolevGraphToBesselPotentialSpaceL_apply (ℓ : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier) (φ : 𝓢(E, ℂ)) :
    (sobolevGraphToBesselPotentialSpaceL X p ℓ u).toDistr φ =
      ∫ x, φ x • (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).value u x := by
  simp only [toDistr_sobolevGraphToBesselPotentialSpaceL, Lp.toTemperedDistribution_apply,
    valueL_apply]

/-- The tempered distribution of {lean}`sobolevGraphToBesselPotentialSpaceL X p ℓ u` is that of any
$`L^q` function agreeing almost everywhere with the value of {lean}`u`, for any exponent
$`1 \le q \le \infty`. -/
theorem toDistr_sobolevGraphToBesselPotentialSpaceL_of_ae_eq {ℓ : ℕ}
    {u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {g : Lp X q (volume : Measure E)}
    (hg : ((sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).value u : E → X) =ᵐ[volume] g) :
    (sobolevGraphToBesselPotentialSpaceL X p ℓ u).toDistr = g := by
  ext φ
  rw [toDistr_sobolevGraphToBesselPotentialSpaceL_apply, Lp.toTemperedDistribution_apply]
  exact integral_congr_ae (hg.mono fun x hx ↦ by simp only [hx])

/-- The inclusion $`W^{2\ell,p}(E; X) \to H^{2\ell,p}(E, X)` is injective. -/
theorem sobolevGraphToBesselPotentialSpaceL_injective (ℓ : ℕ) :
    Function.Injective (sobolevGraphToBesselPotentialSpaceL (E := E) X p ℓ) := by
  intro u w huw
  have h := congrArg BesselPotentialSpace.toDistr huw
  rw [toDistr_sobolevGraphToBesselPotentialSpaceL,
    toDistr_sobolevGraphToBesselPotentialSpaceL] at h
  have hv := (castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_coe_opens_top (volume : Measure E))).injective
    (Lp.toTemperedDistribution_injective h)
  exact sobolevGraph_value_injective _ hv

/-- Through the inclusion $`H^{2\mathcal{l},p} \subseteq L^p`,
{lean}`sobolevGraphToBesselPotentialSpaceL X p ℓ u` is any $`L^p` function agreeing almost
everywhere with the value of {lean}`u`. -/
theorem inclusionLp_sobolevGraphToBesselPotentialSpaceL_of_ae_eq {ℓ : ℕ}
    {u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier}
    {g : Lp X p (volume : Measure E)}
    (hg : ((sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).value u : E → X) =ᵐ[volume] g) :
    BesselPotentialSpace.inclusionLp (by positivity) (sobolevGraphToBesselPotentialSpaceL X p ℓ u) =
      g :=
  (BesselPotentialSpace.inclusionLp_eq_iff _).2
    (toDistr_sobolevGraphToBesselPotentialSpaceL_of_ae_eq hg).symm

/-- Through the inclusion $`H^{2\mathcal{l},p} \subseteq L^p`,
{lean}`sobolevGraphToBesselPotentialSpaceL X p ℓ u` is almost everywhere the value of {lean}`u`. -/
theorem coeFn_inclusionLp_sobolevGraphToBesselPotentialSpaceL (ℓ : ℕ)
    (u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier) :
    BesselPotentialSpace.inclusionLp (by positivity) (sobolevGraphToBesselPotentialSpaceL X p ℓ u)
      =ᵐ[volume] (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).value u := by
  rw [inclusionLp_sobolevGraphToBesselPotentialSpaceL_of_ae_eq
    (g := valueL (2 * ℓ) u) (.of_forall fun x ↦ (valueL_apply _ u x).symm)]
  exact .of_forall (valueL_apply _ u)

/-- {lean}`sobolevGraphToBesselPotentialSpaceL X p ℓ u` is the only element of
$`H^{2\mathcal{l},p}(E, X)` whose $`L^p` function is almost everywhere the value of {lean}`u`. -/
theorem sobolevGraphToBesselPotentialSpaceL_eq_iff {ℓ : ℕ}
    {u : (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).Carrier} {h : H^{2 * ℓ, p}(E, X)} :
    sobolevGraphToBesselPotentialSpaceL X p ℓ u = h ↔
      BesselPotentialSpace.inclusionLp (by positivity) h
        =ᵐ[volume] (sobolevGraph (volume : Measure E) ⊤ p X (2 * ℓ)).value u := by
  refine ⟨fun hu ↦ hu ▸ coeFn_inclusionLp_sobolevGraphToBesselPotentialSpaceL ℓ u, fun hh ↦ ?_⟩
  exact BesselPotentialSpace.ext_of_ae_eq_inclusionLp _
    ((coeFn_inclusionLp_sobolevGraphToBesselPotentialSpaceL ℓ u).trans hh.symm)

end TauCeti
