/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.CylinderShear
public import TauCeti.Geometry.Manifold.DeRham.NormedSpace
public import TauCeti.Geometry.Manifold.DeRham.RealLine
public import TauCeti.Geometry.Symplectic.Flux.CompactSupport.Hamiltonian
public import TauCeti.Geometry.Symplectic.Manifold.Cylinder
import TauCeti.Geometry.Manifold.DeRham.Cylinder
import scripts.DocRoles

set_option doc.verso true

/-!
# Compactly supported flux on the cylinder

On the cylinder $`\mathbb{R} \times \operatorname{AddCircle}(p)`, with coordinates $`(r, \theta)`,
consider the area form

$`\omega = dr \wedge d\theta` ({name}`TauCeti.cylinderAreaForm` applied to $`p`),

which pairs $`v` and $`w` to $`v_1 w_2 - w_1 v_2`. For a smooth compactly supported function
$`g : \mathbb{R} \to \mathbb{R}`, the shear diffeotopy
$`\varphi_t (r, \theta) = (r, \theta + [t g(r)])` ({name}`TauCeti.cylinderShearDiffeotopy`) is the
identity outside the compact band $`\operatorname{tsupport}(g) \times \operatorname{AddCircle}(p)`,
and each $`\varphi_t` preserves $`\omega`, because its derivative is a unipotent shear matrix. Its
velocity is the vertical field $`g(r)\,\partial_\theta`, with contraction
$`\iota \omega = -g(r) dr`, and since $`\varphi_t` preserves $`r` its flux form is exactly

$`-g(r)\,dr` ({forward}`TauCeti.fluxForm_cylinderShearDiffeotopy_cylinderAreaForm`),

pulled back from the line along the proper projection
$`\operatorname{pr} : \mathbb{R} \times \operatorname{AddCircle}(p) \to \mathbb{R}`. For the shear
$`(r, \theta) \mapsto (r, \theta - t f(r - R))`, that is for $`g(r) = -f(r - R)`, this is
$`f(r - R)\,dr`.

This example separates the two fluxes of a compactly supported symplectic isotopy:

* Every closed one-form on $`\mathbb{R}` is exact, so the flux form is exact and the ordinary flux
  $`\operatorname{Flux}(\varphi) \in H^1_{dR}` vanishes for every $`g`
  ({forward}`TauCeti.flux_cylinderShearDiffeotopy`).
* The compactly supported flux $`\operatorname{Flux}_c(\varphi) \in H^1_c` is minus the pullback
  along $`\operatorname{pr}` of the class of $`g\,dr` in $`H^1_c(\mathbb{R})`
  ({forward}`TauCeti.compactFlux_cylinderShearDiffeotopy`). Integration identifies
  $`H^1_c(\mathbb{R})` with $`\mathbb{R}`, and pullback along $`\operatorname{pr}` is an isomorphism
  $`H^1_c(\mathbb{R}) \cong H^1_c(\mathbb{R} \times \operatorname{AddCircle}(p))`
  ({name}`TauCeti.compactlySupportedDeRhamCohomology.bijective_map_fst`). So the compactly supported
  flux depends exactly on $`\int g`: two shears have the same compactly supported flux exactly when
  the integrals of their functions agree
  ({forward}`TauCeti.compactFlux_cylinderShearDiffeotopy_eq_iff`), and it vanishes exactly when
  $`\int g = 0` ({forward}`TauCeti.compactFlux_cylinderShearDiffeotopy_eq_zero_iff`).

The same identification decides when the compactly supported flux of a diffeotopy of the cylinder
vanishes, not only for a shear, provided its final map preserves $`dr \wedge d\theta` and its flux
form is compactly supported: the compactly supported flux vanishes exactly when the flux form
integrates to zero along one line $`r \mapsto (r, \theta_0)`
({forward}`TauCeti.compactFlux_cylinderAreaClosedForm_eq_zero_iff_integral_fluxForm_eq_zero`).

In particular, for $`g(r) = -f(r - R)` with $`\int f = 1`, the compactly supported flux is nonzero
and does not depend on $`R`, although the band carrying the isotopy moves off to infinity as $`R`
grows. Vanishing of the ordinary flux is therefore a strictly weaker condition than vanishing of the
compactly supported flux.

On the other hand the area form is exact, $`dr \wedge d\theta = d(r\,d\theta)`
({name}`TauCeti.cylinderAreaForm_mem_exactForms`), so the compactly supported flux of a compactly
supported diffeotopy only depends on its final diffeomorphism. In particular every compactly
supported diffeotopy ending at the identity has zero compactly supported flux
({forward}`TauCeti.compactFlux_cylinderAreaClosedForm_eq_zero_of_final_eq_refl`): the loops
contribute nothing, and the compactly supported flux of a shear is an invariant of its final map.

The exactness of the area form also makes the compactly supported flux group of the cylinder
trivial, $`\Gamma_{\omega,c} = 0`
({forward}`TauCeti.compactFluxGroup_cylinderAreaClosedForm_eq_bot`). Since compactly supported
Hamiltonian diffeomorphisms have trivial compactly supported endpoint flux, the final map of a shear
with $`\int g \neq 0` does not lie in the compactly supported Hamiltonian group
$`\operatorname{Ham}_c`
({forward}`TauCeti.final_cylinderShearDiffeotopy_notMem_compactHamiltonianGroup`), although it is a
compactly supported area-preserving diffeomorphism with zero ordinary flux.

The same shears show that the compactly supported flux is not continuous in the endpoint for the
weak Whitney $`C^{\infty}` topology of the ambient map space. As $`R \to \infty` the final maps of
the shears along $`r \mapsto -f(r - R)` converge to the identity in that topology
({name}`TauCeti.tendsto_final_cylinderShearDiffeotopy_of_apply_eq_sub`), while their compactly
supported fluxes stay equal to one nonzero class. So, for any $`T_1` topology on $`H^1_c`, no
function of the endpoint which agrees with the compactly supported flux on these shears and vanishes
at the identity is continuous at the identity
({forward}`TauCeti.not_continuousWithinAt_of_eq_compactFlux_cylinderShearDiffeotopy`).

## Main results

* {forward}`TauCeti.fluxForm_cylinderShearDiffeotopy_cylinderAreaForm`: the flux form of the shear
  is $`-g(r)\,dr`.
* {forward}`TauCeti.timeSlice_cylinderShearDiffeotopy_mem_diffeomorphStabilizer`: every map of the
  shear preserves $`dr \wedge d\theta`.
* {forward}`TauCeti.flux_cylinderShearDiffeotopy`: the flux of the shear vanishes.
* {forward}`TauCeti.compactFlux_cylinderShearDiffeotopy`: its compactly supported flux is the
  pullback of $`-[g dr] \in H^1_c(\mathbb{R})`.
* {forward}`TauCeti.compactFlux_cylinderShearDiffeotopy_eq_iff`,
  {forward}`TauCeti.compactFlux_cylinderShearDiffeotopy_eq_zero_iff`: the compactly supported flux
  is determined by $`\int g`, and vanishes exactly when $`\int g = 0`.
* {forward}`TauCeti.compactFlux_cylinderAreaClosedForm_eq_zero_iff_integral_fluxForm_eq_zero`: the
  compactly supported flux of a diffeotopy vanishes exactly when its flux form integrates to zero
  along a line.
* {forward}`TauCeti.compactFlux_cylinderAreaClosedForm_eq_zero_of_final_eq_refl`: compactly
  supported diffeotopies ending at the identity have zero compactly supported flux.
* {forward}`TauCeti.compactFluxGroup_cylinderAreaClosedForm_eq_bot`,
  {forward}`TauCeti.final_cylinderShearDiffeotopy_notMem_compactHamiltonianGroup`:
  $`\Gamma_{\omega,c} = 0`, and a compactly supported shear with $`\int g \neq 0` does not lie in
  $`\operatorname{Ham}_c`.
* {forward}`TauCeti.not_continuousWithinAt_of_eq_compactFlux_cylinderShearDiffeotopy`: the compactly
  supported flux, read as a function of the endpoint, is not continuous at the identity for the
  weak Whitney $`C^{\infty}` topology.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford
  University Press, 2017, Section 10.2 (the flux homomorphism on open manifolds, with compactly
  supported isotopies).
-/

public section

noncomputable section

open Set MeasureTheory Topology
open scoped Manifold ContDiff

namespace TauCeti

variable (p : ℝ) [Fact (0 < p)]

/-! ### The shear diffeotopy preserves the area form -/

variable (g : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)

/-- *Shears are area preserving.* Every map $`(r, \theta) \mapsto (r, \theta + [t g(r)])` of the
shear diffeotopy preserves the area form $`dr \wedge d\theta`: its derivative is a unipotent shear
matrix. -/
theorem timeSlice_cylinderShearDiffeotopy_mem_diffeomorphStabilizer (t : unitInterval) :
    (cylinderShearDiffeotopy p g).timeSlice t ∈
      SmoothForm.diffeomorphStabilizer (cylinderAreaForm p) := by
  have hslice : ⇑((cylinderShearDiffeotopy p g).timeSlice t) =
      fun y : ℝ × AddCircle p ↦ (y.1, y.2 + (((t : ℝ) * g y.1 : ℝ) : AddCircle p)) :=
    funext fun y ↦ (Diffeotopy.timeSlice_apply _ t y).trans (cylinderShearDiffeotopy_apply p g _)
  refine SmoothForm.mem_diffeomorphStabilizer_iff_forall.2 fun y ↦
    ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [TauCeti.mpullback_apply, hslice, cylinderAreaForm_apply, cylinderAreaForm_apply]
  simp only [mfderiv_cylinderShear_apply p _
    (((g.contMDiff.contDiff.differentiable (by simp)) _).const_mul _)]
  ring

/-- The final map of the shear diffeotopy preserves the closed area form $`dr \wedge d\theta`. -/
theorem final_cylinderShearDiffeotopy_mem_diffeomorphStabilizer :
    (cylinderShearDiffeotopy p g).final ∈
      SmoothForm.diffeomorphStabilizer (cylinderAreaClosedForm p).val := by
  rw [coe_cylinderAreaClosedForm, Diffeotopy.final_def]
  exact timeSlice_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p g 1

/-! ### The flux form of a shear -/

/-- *The flux form of a shear.* For the area form $`dr \wedge d\theta`, the shear diffeotopy
$`(r, \theta) \mapsto (r, \theta + [t g(r)])` has flux form $`-g(r)\,dr`, pulled back from the line.
-/
theorem fluxForm_cylinderShearDiffeotopy_cylinderAreaForm :
    (cylinderShearDiffeotopy p g).fluxForm (cylinderAreaForm p) =
      -SmoothForm.mpullback Prod.fst contMDiff_fst
        (SmoothForm.funSMulₗ g SmoothForm.realLineCoordForm) := by
  refine Subtype.ext (funext fun y ↦ ?_)
  rw [Diffeotopy.fluxForm_apply]
  -- At every time the integrand is `-g(r) dr`: the velocity is `(0, g r)` and the spatial
  -- derivative preserves the `r`-component. The `show` states the type of the integrand, the
  -- alternating maps on the tangent space at `y`, which is by definition `ℝ × ℝ`.
  refine (intervalIntegral.integral_congr (g := fun _ ↦ show (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ from
      ((-SmoothForm.mpullback Prod.fst contMDiff_fst
        (SmoothForm.funSMulₗ g SmoothForm.realLineCoordForm) :
          SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) ℝ 1)).val y)
    fun t _ ↦ ContinuousAlternatingMap.ext fun v ↦ ?_).trans ?_
  · rw [Diffeotopy.curryLeft_mfderiv_cylinderMap_apply, cylinderAreaForm_apply]
    simp only [mfderiv_cylinderMap_cylinderShearDiffeotopy_apply_one,
      mfderiv_cylinderMap_cylinderShearDiffeotopy_space, Fin.isValue, Matrix.cons_val,
      zero_mul, zero_sub, NegMemClass.coe_neg, Pi.neg_apply]
    have hR : (SmoothForm.mpullback Prod.fst contMDiff_fst
        (SmoothForm.funSMulₗ g SmoothForm.realLineCoordForm) :
          SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) ℝ 1).val y v = g y.1 * (v 0).1 := by
      refine (SmoothForm.mpullback_fst_apply _ y v).trans ?_
      rw [SmoothForm.coe_funSMulₗ]
      simp only [FunLike.coe_smul, Pi.smul_apply,
        SmoothForm.realLineCoordForm_apply]
      -- The identification of the tangent space of the product with the product of the tangent
      -- spaces is the identity of `ℝ × ℝ`, and scalar multiplication on `ℝ` is multiplication.
      exact congrArg (fun a : ℝ × ℝ ↦ g y.1 * a.1)
        (Manifold.tangentSpaceProdEquiv_apply (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) y (v 0))
    -- Negation of forms and of alternating maps is pointwise.
    exact (congrArg Neg.neg (hR.trans (mul_comm _ _))).symm
  · rw [intervalIntegral.integral_const, sub_zero, one_smul]

/-! ### Supports -/

/-- For compactly supported {lean}`g`, the flux form of the shear is compactly supported. -/
theorem fluxForm_cylinderShearDiffeotopy_mem_compactlySupportedForms (hgc : HasCompactSupport g) :
    (cylinderShearDiffeotopy p g).fluxForm (cylinderAreaClosedForm p).val ∈
      compactlySupportedForms (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) 1 :=
  (cylinderShearDiffeotopy p g).fluxForm_mem_compactlySupportedForms _
    (hgc.isCompact.prod isCompact_univ) (cylinderShearDiffeotopy_eqOn_compl_tsupport p g)

/-! ### The two fluxes of a shear -/

/-- *The compactly supported flux of a shear.* For compactly supported {lean}`g`, the compactly
supported flux of the shear diffeotopy is minus the pullback along the projection to the line of
the class of $`g\,dr` in $`H^1_c(\mathbb{R})`. -/
theorem compactFlux_cylinderShearDiffeotopy (hgc : HasCompactSupport g) :
    (cylinderShearDiffeotopy p g).compactFlux (cylinderAreaClosedForm p)
        (final_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p g)
        (fluxForm_cylinderShearDiffeotopy_mem_compactlySupportedForms p g hgc) =
      -compactlySupportedDeRhamCohomology.map Prod.fst contMDiff_fst
        isProperMap_fst_of_compactSpace 1
        (compactlySupportedDeRhamCohomology.mk 𝓘(ℝ) 1
          ⟨_, funSMulₗ_realLineCoordForm_mem_compactlySupportedClosedForms hgc⟩) := by
  rw [Diffeotopy.compactFlux_def, compactlySupportedDeRhamCohomology.map_mk, ← map_neg]
  congr 1
  refine Subtype.ext ?_
  rw [Submodule.coe_neg, compactlySupportedClosedForms.coe_mpullback]
  simpa only [coe_cylinderAreaClosedForm] using
    fluxForm_cylinderShearDiffeotopy_cylinderAreaForm p g

/-- *The flux of a shear vanishes.* The ordinary flux of the shear diffeotopy in
$`H^1_{dR}(\mathbb{R} \times \operatorname{AddCircle}(p))` is zero: its flux form is pulled back
from the line, on which every closed one-form is exact. -/
theorem flux_cylinderShearDiffeotopy :
    (cylinderShearDiffeotopy p g).flux (cylinderAreaClosedForm p)
      (final_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p g) = 0 := by
  rw [Diffeotopy.flux_def, deRhamCohomology.mk_eq_zero_iff]
  -- The form `g dr` is exact, by the Poincaré lemma on the line.
  have hexact : SmoothForm.funSMulₗ g SmoothForm.realLineCoordForm ∈
      exactForms 𝓘(ℝ) ℝ 1 := by
    rw [exactForms_succ_eq_closedForms_normedSpace (E := ℝ) (k := 0)]
    exact mem_closedForms_of_finrank_le 𝓘(ℝ) (by simp) _
  have hpull := closedForms.mpullback_mem_exactForms (I := 𝓘(ℝ).prod 𝓘(ℝ))
    (M := ℝ × AddCircle p) Prod.fst contMDiff_fst 1
    ⟨_, mem_closedForms_of_finrank_le 𝓘(ℝ) (by simp) _⟩ hexact
  rw [closedForms.coe_mpullback] at hpull
  simpa only [coe_cylinderAreaClosedForm, fluxForm_cylinderShearDiffeotopy_cylinderAreaForm]
    using neg_mem hpull

/-- *The compactly supported flux of a shear is determined by $`\int g`.* For compactly supported
{lean}`g` and {lean}`g'`, the shear diffeotopies along {lean}`g` and {lean}`g'` have the same
compactly supported flux exactly when $`\int g = \int g'`. -/
theorem compactFlux_cylinderShearDiffeotopy_eq_iff (g' : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)
    (hgc : HasCompactSupport g) (hgc' : HasCompactSupport g') :
    (cylinderShearDiffeotopy p g).compactFlux (cylinderAreaClosedForm p)
        (final_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p g)
        (fluxForm_cylinderShearDiffeotopy_mem_compactlySupportedForms p g hgc) =
      (cylinderShearDiffeotopy p g').compactFlux (cylinderAreaClosedForm p)
        (final_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p g')
        (fluxForm_cylinderShearDiffeotopy_mem_compactlySupportedForms p g' hgc') ↔
      ∫ r, g r = ∫ r, g' r := by
  rw [compactFlux_cylinderShearDiffeotopy p g hgc, compactFlux_cylinderShearDiffeotopy p g' hgc',
    neg_inj, compactlySupportedDeRhamCohomology.bijective_map_fst.injective.eq_iff,
    (compactlySupportedDeRhamCohomology.bijective_integral_real
      Manifold.Orientation.real).injective.eq_iff.symm,
    compactlySupportedDeRhamCohomology.integral_mk_funSMulₗ_realLineCoordForm hgc,
    compactlySupportedDeRhamCohomology.integral_mk_funSMulₗ_realLineCoordForm hgc']

/-- *Nonvanishing of the compactly supported flux.* For compactly supported {lean}`g`, the shear
diffeotopy along {lean}`g` has zero compactly supported flux exactly when $`\int g = 0`, although
its ordinary flux always vanishes ({name}`TauCeti.flux_cylinderShearDiffeotopy`). -/
theorem compactFlux_cylinderShearDiffeotopy_eq_zero_iff (hgc : HasCompactSupport g) :
    (cylinderShearDiffeotopy p g).compactFlux (cylinderAreaClosedForm p)
        (final_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p g)
        (fluxForm_cylinderShearDiffeotopy_mem_compactlySupportedForms p g hgc) = 0 ↔
      ∫ r, g r = 0 := by
  rw [compactFlux_cylinderShearDiffeotopy p g hgc, neg_eq_zero,
    map_eq_zero_iff _ compactlySupportedDeRhamCohomology.bijective_map_fst.injective,
    ← map_eq_zero_iff _ (compactlySupportedDeRhamCohomology.bijective_integral_real
      Manifold.Orientation.real).injective,
    compactlySupportedDeRhamCohomology.integral_mk_funSMulₗ_realLineCoordForm hgc]

/-! ### Vanishing of the compactly supported flux by a line integral -/

/-- *Vanishing of the compactly supported flux of the cylinder by a line integral.* A diffeotopy of
the cylinder whose final map preserves $`dr \wedge d\theta` and whose flux form is compactly
supported has zero compactly supported flux exactly when its flux form integrates to zero along one
line $`r \mapsto (r, \theta_0)`. This is the identification
$`H^1_c(\mathbb{R} \times \operatorname{AddCircle}(p)) \cong H^1_c(\mathbb{R}) \cong \mathbb{R}` by
integration at a fixed angle
({name}`TauCeti.compactlySupportedDeRhamCohomology.mk_eq_zero_iff_integral_eq_zero`); for a shear it
is {name}`TauCeti.compactFlux_cylinderShearDiffeotopy_eq_zero_iff`. -/
theorem compactFlux_cylinderAreaClosedForm_eq_zero_iff_integral_fluxForm_eq_zero
    (Φ : Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × AddCircle p))
    (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer (cylinderAreaClosedForm p).val)
    (hc : Φ.fluxForm (cylinderAreaClosedForm p).val ∈
      compactlySupportedForms (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) 1) (θ₀ : AddCircle p) :
    Φ.compactFlux (cylinderAreaClosedForm p) hΦ hc = 0 ↔
      ∫ r, (Φ.fluxForm (cylinderAreaClosedForm p).val).val (r, θ₀)
        (fun _ ↦ ((1 : ℝ), (0 : ℝ))) = 0 := by
  rw [Diffeotopy.compactFlux_def]
  exact compactlySupportedDeRhamCohomology.mk_eq_zero_iff_integral_eq_zero _ θ₀

/-! ### Loops have zero compactly supported flux -/

/-- *Compactly supported loops of the cylinder have zero compactly supported flux.* The area form
$`dr \wedge d\theta = d(r\,d\theta)` is exact, so a diffeotopy of the cylinder which is the identity
outside a compact set and ends at the identity has zero compactly supported flux. Thus the compactly
supported fluxes of loops of compactly supported area-preserving diffeomorphisms of the cylinder all
vanish, while the shears along functions $`g` with $`\int g \neq 0`, which do not end at the
identity, have nonzero compactly supported flux. -/
theorem compactFlux_cylinderAreaClosedForm_eq_zero_of_final_eq_refl
    {Φ : Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (ℝ × AddCircle p)}
    (h : Φ.final = Diffeomorph.refl (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) ∞)
    (hΦ : Φ.final ∈ SmoothForm.diffeomorphStabilizer (cylinderAreaClosedForm p).val)
    (hc : Φ.fluxForm (cylinderAreaClosedForm p).val ∈
      compactlySupportedForms (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) 1)
    {K : Set (ℝ × AddCircle p)} (hK : IsCompact K) (hΦK : ∀ t, EqOn (fun x ↦ Φ (t, x)) id Kᶜ) :
    Φ.compactFlux (cylinderAreaClosedForm p) hΦ hc = 0 :=
  Φ.compactFlux_eq_zero_of_final_eq_refl _
    ((coe_cylinderAreaClosedForm p).symm ▸ cylinderAreaForm_mem_exactForms p) h hΦ hc hK hΦK

/-! ### Compactly supported Hamiltonian diffeomorphisms -/

section Hamiltonian

/-- *The compactly supported flux group of the cylinder is trivial*: $`\Gamma_{\sigma,c} = 0` for
the area form $`\sigma = dr \wedge d\theta = d(r\,d\theta)` of {lean}`ℝ × AddCircle p`, which is
exact. -/
theorem compactFluxGroup_cylinderAreaClosedForm_eq_bot :
    compactFluxGroup (cylinderAreaClosedForm p) = ⊥ :=
  compactFluxGroup_eq_bot_of_mem_exactForms
    ((coe_cylinderAreaClosedForm p).symm ▸ cylinderAreaForm_mem_exactForms p)

/-- *Compactly supported shears are not compactly supported Hamiltonian.* For a compactly supported
{lean}`g` with $`\int g \neq 0`, the final map of the shear diffeotopy
$`(r, \theta) \mapsto (r, \theta + t g(r))` of the cylinder does not lie in
$`\operatorname{Ham}_c(\mathbb{R} \times \operatorname{AddCircle}(p), dr \wedge d\theta)`, although
it is the endpoint of a compactly supported area-preserving isotopy with zero ordinary flux
({name}`TauCeti.flux_cylinderShearDiffeotopy`): its compactly supported flux is nonzero, and the
compactly supported flux group of the cylinder is trivial. -/
theorem final_cylinderShearDiffeotopy_notMem_compactHamiltonianGroup (g : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯)
    (hgc : HasCompactSupport g) (hg : ∫ r, g r ≠ 0) :
    (cylinderShearDiffeotopy p g).final ∉
      SmoothForm.compactHamiltonianGroup (cylinderAreaClosedForm p).val := by
  intro h
  have hK : IsCompact (tsupport g ×ˢ (univ : Set (AddCircle p))) :=
    hgc.isCompact.prod isCompact_univ
  have hΦK := cylinderShearDiffeotopy_eqOn_compl_tsupport p g
  have hΦ : ∀ t, (cylinderShearDiffeotopy p g).timeSlice t ∈
      SmoothForm.diffeomorphStabilizer (cylinderAreaClosedForm p).val := by
    rw [coe_cylinderAreaClosedForm]
    exact timeSlice_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p g
  exact hg ((compactFlux_cylinderShearDiffeotopy_eq_zero_iff p g hgc).1
    (Diffeotopy.compactFlux_eq_zero_of_final_mem_compactHamiltonianGroup
      ((coe_cylinderAreaClosedForm p).symm ▸ cylinderAreaForm_mem_exactForms p) hK hΦK hΦ h _ _))

end Hamiltonian

/-! ### The compactly supported flux is not continuous in the endpoint -/

section Discontinuity

open Filter Topology
open scoped TauCeti.ManifoldWeakWhitney

/-- *The endpoint compactly supported flux is not weakly continuous.* Let $`G(i)` be smooth
compactly supported functions with the same nonzero integral {lean}`c` which eventually vanish on
each bounded subset of $`\mathbb{R}`, for instance the translates $`r \mapsto g (r - R)` of a
compactly supported $`g` with $`\int g \neq 0`, as $`R \to \infty`. The final maps $`\varphi_i` of
the shear diffeotopies along $`G(i)` converge to the identity in the weak Whitney $`C^{\infty}`
topology ({name}`TauCeti.tendsto_timeSlice_cylinderShearDiffeotopy`), but their compactly supported
fluxes are all equal and nonzero. Hence, for any $`T_1` topology on
$`H^1_c(\mathbb{R} \times \operatorname{AddCircle}(p))`, a function {lean}`F` of the endpoint which
agrees with the compactly supported flux at every $`\varphi_i` and vanishes at the identity is not
continuous at the identity, even within the set of the $`\varphi_i`.
-/
theorem not_continuousWithinAt_of_eq_compactFlux_cylinderShearDiffeotopy {ι : Type*}
    {l : Filter ι} [l.NeBot] {G : ι → C^∞⟮𝓘(ℝ), ℝ; ℝ⟯} (hGc : ∀ i, HasCompactSupport (G i))
    (hG : ∀ A : Set ℝ, Bornology.IsBounded A → ∀ᶠ i in l, ∀ r ∈ A, G i r = 0) {c : ℝ}
    (hc : c ≠ 0) (hint : ∀ i, ∫ r, G i r = c)
    [TopologicalSpace (compactlySupportedDeRhamCohomology (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) 1)]
    [T1Space (compactlySupportedDeRhamCohomology (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) 1)]
    (F : C^∞⟮𝓘(ℝ).prod 𝓘(ℝ), ℝ × AddCircle p; 𝓘(ℝ).prod 𝓘(ℝ), ℝ × AddCircle p⟯ →
      compactlySupportedDeRhamCohomology (𝓘(ℝ).prod 𝓘(ℝ)) (ℝ × AddCircle p) 1)
    (hF : ∀ i, F (cylinderShearDiffeotopy p (G i)).final.toContMDiffMap =
      (cylinderShearDiffeotopy p (G i)).compactFlux (cylinderAreaClosedForm p)
        (final_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p (G i))
        (fluxForm_cylinderShearDiffeotopy_mem_compactlySupportedForms p (G i) (hGc i)))
    (hF₀ : F ContMDiffMap.id = 0) :
    ¬ ContinuousWithinAt F
      (range fun i ↦ (cylinderShearDiffeotopy p (G i)).final.toContMDiffMap) ContMDiffMap.id := by
  intro hF_cont
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  -- The endpoints converge to the identity from within their range.
  have hφ : Tendsto (fun i ↦ (cylinderShearDiffeotopy p (G i)).final.toContMDiffMap) l
      (𝓝[range fun i ↦ (cylinderShearDiffeotopy p (G i)).final.toContMDiffMap]
        ContMDiffMap.id) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun i ↦ mem_range_self i⟩
    simpa only [Diffeotopy.final_def] using tendsto_timeSlice_cylinderShearDiffeotopy p hG 1
  -- Equal integrals give equal compactly supported fluxes, so `F` is constant on the endpoints.
  have hconst : ∀ i, (F ∘ fun i ↦ (cylinderShearDiffeotopy p (G i)).final.toContMDiffMap) i =
      (cylinderShearDiffeotopy p (G i₀)).compactFlux (cylinderAreaClosedForm p)
        (final_cylinderShearDiffeotopy_mem_diffeomorphStabilizer p (G i₀))
        (fluxForm_cylinderShearDiffeotopy_mem_compactlySupportedForms p (G i₀) (hGc i₀)) :=
    fun i ↦ (hF i).trans ((compactFlux_cylinderShearDiffeotopy_eq_iff p (G i) (G i₀) (hGc i)
      (hGc i₀)).2 ((hint i).trans (hint i₀).symm))
  have h := hF_cont.tendsto.comp hφ
  rw [hF₀] at h
  exact hc ((hint i₀).symm.trans ((compactFlux_cylinderShearDiffeotopy_eq_zero_iff p (G i₀)
    (hGc i₀)).1 (tendsto_const_nhds_iff.1 (h.congr hconst))))

end Discontinuity

end TauCeti
