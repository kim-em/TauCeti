/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Coadjoint.Orbit

import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.RegularLevel
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kirillov–Kostant–Souriau form and the Lie–Poisson structure

Let $`G` be a real Lie group with finite-dimensional boundaryless model and Lie algebra
$`\mathfrak{g}` = {name}`GroupLieAlgebra` of $`I` and $`G`, fix $`\nu \in \mathfrak{g}^*`, and let
$`O = G / G_{\nu}` be its coadjoint orbit, with the Kirillov–Kostant–Souriau form $`\omega_{\nu}`
({name}`Module.Dual.coadjointOrbitForm`) and the injective immersion
$`\iota : O \to \mathfrak{g}^*`, $`[g] \mapsto \operatorname{Ad}^*_g \nu`
({name}`Representation.orbitMap` of the coadjoint representation). Write
$`d\iota_x : T_x O \to \mathfrak{g}^*` for its differential at $`x`
({name}`TauCeti.SmoothTwoForm.IsMomentMap.differential` of the moment map $`\iota`).

The dual space $`\mathfrak{g}^*` carries the positive Lie–Poisson structure
$`\{\ell_{\alpha}, \ell_{\beta}\} = \ell_{[\alpha, \beta]}`, where
$`\mathcal{l}_{\alpha}(\mu) = \mu \alpha` is the linear function of $`\alpha \in \mathfrak{g}`.
Covectors at $`\mu \in \mathfrak{g}^*` are elements of $`(\mathfrak{g}^*)^* = \mathfrak{g}`, the
tensor is $`\pi_{\mu}(\alpha, \beta) = \mu [\alpha, \beta]`, which is the Kirillov form of $`\mu`
({name}`Module.Dual.kirillovForm`), and its sharp map, defined by
$`\beta(\pi^{\sharp}_{\mu} \alpha) = \pi_{\mu}(\alpha, \beta)`, is
$`\alpha \mapsto \operatorname{kirillovForm}_{\mu}(\alpha)`. This file proves that, at every point
of the orbit, $`\omega_{\nu}` inverts the Lie–Poisson tensor on the tangent image of the orbit, with
these signs.

* *Derivative formula.* The generator $`\xi_O` of $`\xi \in \mathfrak{g}` satisfies
  $`d\iota_x(\xi_O(x)) = -\pi^{\sharp}_{\mu} \xi`, the coadjoint action $`[\xi, \mu]` of $`\xi` on
  $`\mu = \iota x`
  ({forward}`Module.Dual.differential_orbitMap_coadjointRepresentation_fundamentalVectorField`).
  Since $`d\iota_x` is injective, the vector of $`T_x O` lifting $`\pi^{\sharp}_{\mu} \alpha` is
  $`(-\alpha)_O(x)`
  ({forward}`Module.Dual.differential_orbitMap_coadjointRepresentation_eq_kirillovForm_iff`). In
  particular every sharp image $`\pi^{\sharp}_{\mu} \alpha` is tangent to the orbit, and its lift is
  unique.
* *The tangent image is the sharp image.* Conversely, every tangent vector of the orbit is a
  generator, so the differential of the orbit map carries $`T_x O` onto
  $`\pi^{\sharp}_{\mu}(\mathfrak{g})`
  ({forward}`Module.Dual.range_differential_orbitMap_coadjointRepresentation`). This image is the
  annihilator $`\mathfrak{g}_{\mu}^0` of the coadjoint stabilizer
  ({forward}`Module.Dual.range_differential_orbitMap_coadjointRepresentation_eq_dualAnnihilator`),
  and the rank of the Lie–Poisson tensor at every point of the orbit is the orbit dimension
  ({forward}`Module.Dual.finrank_range_kirillovForm_orbitMap_coadjointRepresentation`).
* *The KKS/sharp identity.* For $`\alpha, \beta \in \mathfrak{g}`,
  $`\omega_{\nu}((d\iota_x)^{-1} \pi^{\sharp}_{\mu} \alpha, (d\iota_x)^{-1} \pi^{\sharp}_{\mu} \beta) = \pi_{\mu}(\alpha, \beta)`,
  stated as: if $`d\iota_x v = \pi^{\sharp}_{\mu} \alpha` and
  $`d\iota_x w = \pi^{\sharp}_{\mu} \beta` then $`\omega_{\nu}(v, w) = \mu [\alpha, \beta]`
  ({forward}`Module.Dual.eval₂_coadjointOrbitForm_eq_kirillovForm`). Equivalently, after applying
  $`d\iota_x` to the second argument only,
  $`\omega_{\nu}(v, w) = -\langle d\iota_x w, \alpha \rangle` for every $`w`
  ({forward}`Module.Dual.eval₂_coadjointOrbitForm_eq_neg_differential_of_eq_kirillovForm`).
* *The positive Lie–Poisson convention.* With the conventions $`\iota_{X_f} \omega = df` and
  $`\{f, g\} = \omega(X_f, X_g)`, the restrictions of linear functions satisfy
  $`\{\ell_{\xi} \circ \iota, \ell_{\eta} \circ \iota\} = \ell_{[\xi, \eta]} \circ \iota`
  ({forward}`Module.Dual.poissonBracket_orbitMap_coadjointRepresentation_apply`). More generally the
  orbit map, like every moment map whose cocycle vanishes, is a Poisson map: restrictions
  $`F \circ \iota` and $`G \circ \iota` of functions with derivatives $`\alpha` and $`\beta` at
  $`\mu` have Poisson bracket $`\pi_{\mu}(\alpha, \beta)` at $`x`
  ({name}`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_apply_lie_of_mvfderiv_eq`).

These are pointwise statements about the orbit through $`\nu`: they identify the tangent image
$`T_{\mu}(G \cdot \nu)` with the sharp image $`\pi^{\sharp}_{\mu}(T^*_{\mu} \mathfrak{g}^*)`, but
they do not identify the symplectic leaves of the Lie–Poisson structure with the coadjoint orbits.
The algebraic counterpart on the tangent model $`\mathfrak{g} / \mathfrak{g}_{\nu}` is
{name}`Module.Dual.kksForm_eq_kirillovForm_of_coadjointTangentMap_eq`.

## Main results

* {forward}`Module.Dual.differential_orbitMap_coadjointRepresentation_eq_kirillovForm_iff`: the
  Lie–Poisson sharp image $`\pi^{\sharp}_{\mu} \alpha` is tangent to the orbit, with lift
  $`(-\alpha)_O`.
* {forward}`Module.Dual.range_differential_orbitMap_coadjointRepresentation`: the tangent image of
  the orbit is the Lie–Poisson sharp image $`\pi^{\sharp}_{\mu}(\mathfrak{g})`.
* {forward}`Module.Dual.range_mfderiv_orbitMap_coadjointRepresentation_components`: the same tangent
  image, read in a basis of $`\mathfrak{g}`, as the coordinates of $`\{[\xi, \mu]\}`.
* {forward}`Module.Dual.range_differential_orbitMap_coadjointRepresentation_eq_dualAnnihilator`: the
  tangent image of the orbit is $`\mathfrak{g}_{\mu}^0`.
* {forward}`Module.Dual.finrank_range_kirillovForm_orbitMap_coadjointRepresentation`: the rank of
  the Lie–Poisson tensor along the orbit is the orbit dimension.
* {forward}`Module.Dual.eval₂_coadjointOrbitForm_eq_kirillovForm`: the KKS form inverts the
  Lie–Poisson sharp map.
* {forward}`Module.Dual.poissonBracket_orbitMap_coadjointRepresentation_apply`: the restrictions of
  linear functions obey the positive Lie–Poisson convention.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* J. E. Marsden, T. S. Ratiu, _Introduction to Mechanics and Symmetry_, 2nd ed., Texts in Applied
  Mathematics 17, Springer, 1999, Sections 10.1 and 14.3 (the Lie–Poisson bracket, and the
  coadjoint orbit symplectic structure as the symplectic structure of its leaves).
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ν : Module.Dual ℝ (GroupLieAlgebra I G)}

/-! ### The differential of the orbit map and the sharp map -/

/-- *The derivative formula for the orbit map.* At a point {lean}`x` of the coadjoint orbit with
image $`\mu = \iota x`, the differential of the orbit map carries the generator $`\xi_O(x)` to the
coadjoint action $`[\xi, \mu] = -\pi^{\sharp}_{\mu} \xi`, the negative of the Lie–Poisson sharp
image {name}`Module.Dual.kirillovForm` of $`μ` applied to $`ξ`.
-/
theorem differential_orbitMap_coadjointRepresentation_fundamentalVectorField
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) (ξ : GroupLieAlgebra I G) :
    ν.isEquivariantMomentMap_coadjointOrbitForm.differential x
        (fundamentalVectorField
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) ξ x) =
      -((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm ξ := by
  have h := ν.isEquivariantMomentMap_coadjointOrbitForm
  rw [← InfinitesimalAction.fundamental_apply,
    h.differential_apply_of_momentCocycle_eq_zero (h.momentCocycle_eq_zero x)]
  ext η
  rw [LinearMap.neg_apply, kirillovForm_eq_neg_lie_apply, neg_neg]

/-- *The lift of a sharp image.* A tangent vector {lean}`v` of the coadjoint orbit at {lean}`x` is
carried by the differential of the orbit map to the Lie–Poisson sharp image
$`\pi^{\sharp}_{\mu} \alpha = \operatorname{kirillovForm}_{\mu}(\alpha)` of
$`\alpha \in \mathfrak{g}` at $`\mu = \iota x` exactly when {lean}`v` is the generator
$`(-\alpha)_O(x)`. -/
theorem differential_orbitMap_coadjointRepresentation_eq_kirillovForm_iff
    {x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν}
    {v : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x}
    {α : GroupLieAlgebra I G} :
    ν.isEquivariantMomentMap_coadjointOrbitForm.differential x v =
        ((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm α ↔
      v = fundamentalVectorField
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        (-α) x := by
  rw [← (ν.injective_differential_orbitMap_coadjointRepresentation x).eq_iff,
    differential_orbitMap_coadjointRepresentation_fundamentalVectorField, map_neg, neg_neg]

/-! ### The tangent image is the sharp image -/

/-- *The tangent spaces of a coadjoint orbit are the Lie–Poisson sharp images.* At a point {lean}`x`
of the coadjoint orbit with image $`\mu = \iota x`, the differential of the orbit map carries
$`T_x O` onto the image
$`\pi^{\sharp}_{\mu}(\mathfrak{g}) = \{\operatorname{kirillovForm}_{\mu}(\alpha)\}` of the
Lie–Poisson sharp map: every tangent vector is a generator $`\xi_O(x)`, which is carried to
$`\pi^{\sharp}_{\mu}(-\xi)`. -/
theorem range_differential_orbitMap_coadjointRepresentation
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    LinearMap.range (ν.isEquivariantMomentMap_coadjointOrbitForm.differential x) =
      LinearMap.range ((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm := by
  refine le_antisymm ?_ fun _ ⟨α, hα⟩ ↦
    ⟨_, (differential_orbitMap_coadjointRepresentation_eq_kirillovForm_iff.2 rfl).trans hα⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨ξ, rfl⟩ := Subgroup.surjective_fundamentalVectorField (I := I)
    (isClosed_stabilizer_coadjointRepresentation I ν) x v
  exact ⟨-ξ, by rw [differential_orbitMap_coadjointRepresentation_fundamentalVectorField, map_neg]⟩

/-- *The tangent images of the orbit map, in coordinates.* Read in a basis {lean}`b` of
$`\mathfrak{g}`, the differential of the orbit map $`\iota : [g] \mapsto \operatorname{Ad}^*_g \nu`
at {lean}`x` has as image the coordinates of the tangent space $`\{[\xi, \mu]\}` of the coadjoint
orbit of $`\mu = \iota x` in $`\mathfrak{g}^*`. This is
{name}`Module.Dual.range_differential_orbitMap_coadjointRepresentation` read in coordinates, since
$`[\xi, \mu] = \pi^{\sharp}_{\mu}(-\xi)`. -/
theorem range_mfderiv_orbitMap_coadjointRepresentation_components {κ : Type*} [Fintype κ]
    (b : Basis κ ℝ (GroupLieAlgebra I G))
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    Set.range (mfderiv
        𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
        𝓘(ℝ, κ → ℝ) (fun y i ↦ (coadjointRepresentation ℝ I G).orbitMap ν y (b i)) x) =
      Set.range fun ξ : GroupLieAlgebra I G ↦
        fun i ↦ (⁅ξ, (coadjointRepresentation ℝ I G).orbitMap ν x⁆ : Dual ℝ _) (b i) := by
  have h := ν.isEquivariantMomentMap_coadjointOrbitForm.toIsMomentMap
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨α, hα⟩ : h.differential x v ∈
        LinearMap.range ((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm :=
      range_differential_orbitMap_coadjointRepresentation x ▸ LinearMap.mem_range_self _ v
    refine ⟨-α, funext fun i ↦ ?_⟩
    dsimp only
    rw [h.mfderiv_components_apply, ← hα, kirillovForm_eq_neg_lie_apply, neg_lie,
      LinearMap.neg_apply]
  · rintro ⟨ξ, rfl⟩
    refine ⟨fundamentalVectorField _ ξ x, funext fun i ↦ ?_⟩
    rw [h.mfderiv_components_apply,
      differential_orbitMap_coadjointRepresentation_fundamentalVectorField, LinearMap.neg_apply,
      kirillovForm_eq_neg_lie_apply, neg_neg]

/-- *The tangent image of a coadjoint orbit is the annihilator of the stabilizer.* At a point
{lean}`x` of the coadjoint orbit with image $`\mu = \iota x`, the image of the differential of the
orbit map is $`\mathfrak{g}_{\mu}^0`, the covectors vanishing on the coadjoint stabilizer
$`\mathfrak{g}_{\mu} = \{\xi \mid [\xi, \mu] = 0\}`. -/
theorem range_differential_orbitMap_coadjointRepresentation_eq_dualAnnihilator
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    LinearMap.range (ν.isEquivariantMomentMap_coadjointOrbitForm.differential x) =
      (lieAnnihilator ℝ (GroupLieAlgebra I G)
        ((coadjointRepresentation ℝ I G).orbitMap ν x)).toSubmodule.dualAnnihilator := by
  rw [range_differential_orbitMap_coadjointRepresentation, range_kirillovForm]

/-- *The rank of the Lie–Poisson tensor along a coadjoint orbit is the orbit dimension.* At every
point $`\mu = \iota x` of the orbit, the image of the Lie–Poisson sharp map $`\pi^{\sharp}_{\mu}`
has the dimension of the orbit $`G / G_{\nu}`. -/
theorem finrank_range_kirillovForm_orbitMap_coadjointRepresentation
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    finrank ℝ (LinearMap.range ((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm) =
      finrank ℝ (Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) := by
  rw [← range_differential_orbitMap_coadjointRepresentation,
    LinearMap.finrank_range_of_inj (ν.injective_differential_orbitMap_coadjointRepresentation x),
    TauCeti.finrank_tangentSpace]

/-! ### The KKS form inverts the sharp map -/

/-- *The KKS/sharp identity, after applying the differential of the orbit map.* If the differential
of the orbit map carries {lean}`v` to the Lie–Poisson sharp image $`\pi^{\sharp}_{\mu} \alpha` at
$`\mu = \iota x`, then $`\omega_{\nu}(v, w) = -\langle d\iota_x w, \alpha \rangle` for every tangent
vector {lean}`w`. -/
theorem eval₂_coadjointOrbitForm_eq_neg_differential_of_eq_kirillovForm
    {x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν}
    {v : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x}
    {α : GroupLieAlgebra I G}
    (hv : ν.isEquivariantMomentMap_coadjointOrbitForm.differential x v =
      ((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm α)
    (w : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x) :
    SmoothBundleForm.eval₂ ν.coadjointOrbitForm x v w =
      -ν.isEquivariantMomentMap_coadjointOrbitForm.differential x w α := by
  rw [differential_orbitMap_coadjointRepresentation_eq_kirillovForm_iff.1 hv,
    ← InfinitesimalAction.fundamental_apply,
    ← ν.isEquivariantMomentMap_coadjointOrbitForm.differential_apply_eq_eval₂, map_neg]

/-- *The Kirillov–Kostant–Souriau form inverts the Lie–Poisson sharp map.* At a point {lean}`x` of
the coadjoint orbit with image $`\mu = \iota x`, if the differential of the orbit map carries
{lean}`v` and {lean}`w` to the Lie–Poisson sharp images $`\pi^{\sharp}_{\mu} \alpha` and
$`\pi^{\sharp}_{\mu} \beta`, then
$`\omega_{\nu}(v, w) = \pi_{\mu}(\alpha, \beta) = \mu [\alpha, \beta]`. That is,
$`\omega_{\nu}((d\iota_x)^{-1} \pi^{\sharp}_{\mu} \alpha, (d\iota_x)^{-1} \pi^{\sharp}_{\mu} \beta) = \pi_{\mu}(\alpha, \beta)`;
every sharp image has a unique lift to the tangent space of the orbit
({name}`Module.Dual.differential_orbitMap_coadjointRepresentation_eq_kirillovForm_iff`). -/
theorem eval₂_coadjointOrbitForm_eq_kirillovForm
    {x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν}
    {v w : TangentSpace
      𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν)) x}
    {α β : GroupLieAlgebra I G}
    (hv : ν.isEquivariantMomentMap_coadjointOrbitForm.differential x v =
      ((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm α)
    (hw : ν.isEquivariantMomentMap_coadjointOrbitForm.differential x w =
      ((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm β) :
    SmoothBundleForm.eval₂ ν.coadjointOrbitForm x v w =
      ((coadjointRepresentation ℝ I G).orbitMap ν x).kirillovForm α β := by
  rw [differential_orbitMap_coadjointRepresentation_eq_kirillovForm_iff.1 hv,
    differential_orbitMap_coadjointRepresentation_eq_kirillovForm_iff.1 hw,
    eval₂_coadjointOrbitForm_fundamentalVectorField, kirillovForm_apply, neg_lie, lie_neg, neg_neg]

/-! ### The positive Lie–Poisson convention -/

/-- *The positive Lie–Poisson convention on a coadjoint orbit.* The restrictions to the orbit of the
linear functions $`\mathcal{l}_{\xi}(\mu) = \mu \xi` on $`\mathfrak{g}^*` satisfy
$`\{\ell_{\xi} \circ \iota, \ell_{\eta} \circ \iota\} = \ell_{[\xi, \eta]} \circ \iota` for the KKS
form. More generally the orbit map is a Poisson map
({name}`TauCeti.SmoothTwoForm.IsMomentMap.poissonBracket_eq_apply_lie_of_mvfderiv_eq`). -/
theorem poissonBracket_orbitMap_coadjointRepresentation_apply (ξ η : GroupLieAlgebra I G)
    (x : G ⧸ (coadjointRepresentation ℝ I G).stabilizer ν) :
    ν.coadjointOrbitForm.poissonBracket (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y ξ)
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y η) x =
      (coadjointRepresentation ℝ I G).orbitMap ν x ⁅ξ, η⁆ :=
  have h := ν.isEquivariantMomentMap_coadjointOrbitForm
  h.poissonBracket_eq_apply_lie_of_mvfderiv_eq ν.isSymplectic_coadjointOrbitForm.isNondegenerate
    (h.momentCocycle_eq_zero x) (fun v ↦ (h.differential_apply x v ξ).symm)
    (fun v ↦ (h.differential_apply x v η).symm)

end Module.Dual
