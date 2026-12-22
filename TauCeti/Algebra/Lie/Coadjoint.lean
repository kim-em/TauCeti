/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import TauCeti.Algebra.Lie.Basic
public import TauCeti.LinearAlgebra.Quotient.Prod

import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Algebra.Lie.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# The Kirillov–Kostant–Souriau form on a coadjoint tangent space

A Lie algebra $`L` over a commutative ring $`R` acts on its dual $`L^*`
({name}`Module.Dual` applied to R and L) by the coadjoint action
$`[\xi, \nu] = -\nu \circ \operatorname{ad}(\xi)` (Mathlib's {name}`Module.Dual.instLieRingModule`).
Fix $`\nu \in L^*` and let $`L_{\nu} = \{\xi \mid [\xi, \nu] = 0\}` be its stabilizer
({name}`TauCeti.lieAnnihilator` applied to R, L and ν). Everything in this file is linear algebra:
the quotient $`L / L_{\nu}` is the *algebraic tangent model* of the coadjoint orbit through
$`\nu`, and the injective map $`[\xi] \mapsto [\xi, \nu]` from $`L / L_{\nu}` onto
$`L \cdot \nu \subseteq L^*` ({forward}`Module.Dual.coadjointTangentMap` $`\nu`) is its algebraic
orbit derivative.

These names carry their geometric meaning only when $`L` is the Lie algebra of a Lie group $`G`
whose coadjoint orbit through $`\nu` is a smooth homogeneous space $`G / G_{\nu}` (for instance a
real finite-dimensional Lie group). In that case the coadjoint action is the derivative of
$`\nu \mapsto \nu \circ \operatorname{Ad}_{g^{-1}}`, the derivative at the identity of the orbit map
$`g \mapsto g \cdot \nu` is $`\xi \mapsto [\xi, \nu]` on $`L` with kernel $`L_{\nu}`, the tangent
space of the orbit at $`\nu` is $`L / L_{\nu}`, and
{forward}`Module.Dual.coadjointTangentMap` $`\nu` is the map induced on this quotient: the
derivative at the identity coset of the map $`G / G_{\nu} \to L^*`, $`[g] \mapsto g \cdot \nu`.

The *Kirillov form* $`B_{\nu}(\xi, \eta) = \nu([\xi, \eta])` on $`L`
({forward}`Module.Dual.kirillovForm` $`\nu`) is alternating, and its kernel is exactly the
stabilizer $`L_{\nu}` ({forward}`Module.Dual.ker_kirillovForm`). It therefore descends to the
*Kirillov–Kostant–Souriau form*

$`\omega_{\nu}([\xi], [\eta]) = \nu([\xi, \eta])`

on $`L / L_{\nu}` ({forward}`Module.Dual.kksForm` $`\nu`), which is alternating and nondegenerate.
This holds over an arbitrary commutative ring and with no finiteness assumption, so the algebraic
tangent model at every $`\nu` carries a nondegenerate alternating bilinear form. With trivial
coefficients the Kirillov form is minus the Chevalley–Eilenberg coboundary of $`\nu` (compare
Mathlib's {name (scope := "Mathlib.Algebra.Lie.Cochain")}`LieModule.Cohomology.d₁₂`); it is stated
directly here because $`R` carries no trivial $`L`-module instance.

Two identities of $`\omega_{\nu}` are, under the geometric hypotheses above, the pointwise content
of the facts that the coadjoint orbit is a Hamiltonian space with closed form:

* contraction of $`\omega_{\nu}` with the generator $`[\xi]` is evaluation at $`\xi` after the orbit
  derivative ({forward}`Module.Dual.kksForm_mk_left`): this is the moment map equation
  $`\iota_{\xi_O} \omega = d\langle\iota, \xi\rangle` at $`\nu` for the inclusion $`\iota` of the
  orbit into $`L^*`;
* the cyclic sum of $`\omega_{\nu}([[\xi, \eta]], [\zeta])` vanishes
  ({forward}`Module.Dual.kksForm_jacobi`), which is the Jacobi identity and gives closedness of the
  invariant form on the orbit.

The construction is natural. A surjective Lie algebra map $`f : L \to L'` with $`\nu = \nu' \circ f`
pulls the stabilizer back, $`L_{\nu} = f^{-1}(L'_{\nu'})`, and induces the equivalence
$`[\xi] \mapsto [f \xi]` of algebraic tangent models carrying $`\omega_{\nu}'` to $`\omega_{\nu}`
and intertwining the orbit derivatives through the dual map $`f^*`. This covers Lie algebra
automorphisms, such as the adjoint maps of a Lie group, which act on coadjoint orbits by
symplectomorphisms, as well as the isomorphism of Lie algebras induced by a covering homomorphism
and quotients by central ideals. For a product $`L_1 \times L_2` and the functional
$`(\eta_1, \eta_2) \mapsto \nu_1 \eta_1 + \nu_2 \eta_2`, the stabilizer is the product of the
stabilizers and the KKS form is the sum of the two factor forms.

An invariant form $`B` on $`L`, with $`B([\xi, \mu], \eta) = -B(\mu, [\xi, \eta])`, is a map of Lie
modules $`\mu \mapsto B \mu` from $`L` to $`L^*`
({name}`LinearMap.BilinForm.map_lie_of_lieInvariant`). So when $`B` has trivial left radical the
stabilizer of the covector $`B \mu` is the centralizer $`\{\xi \mid [\xi, \mu] = 0\}` of $`\mu`
({forward}`TauCeti.lieAnnihilator_bilinForm_apply_eq_of_lieInvariant`).

Finally, the positive Lie–Poisson tensor of $`L^*` at $`\nu`,
$`\{\ell_{\alpha}, \ell_{\beta}\}(\nu) = \nu([\alpha, \beta])`, is the Kirillov form on covectors
$`\alpha, \beta \in L`, with sharp map $`\beta(\pi^\sharp \alpha) = \pi(\alpha, \beta)`. Its sharp
image $`\pi^\sharp \alpha = -[\alpha, \nu]` is the orbit derivative of $`[-\alpha]`, and the KKS
form evaluated on the preimages of $`\pi^\sharp \alpha` and $`\pi^\sharp \beta` is
$`\pi_{\nu}(\alpha, \beta)`. This fixes the signs relating the KKS form to the Lie–Poisson
structure. The sharp map and the orbit derivative have the same image $`L \cdot \nu`, whose rank is
that of $`L / L_{\nu}`. For a finite-dimensional Lie algebra over a field this image is the
annihilator of the stabilizer $`L_{\nu}`, the kernel of the alternating form
{forward}`Module.Dual.kirillovForm` $`\nu`.

## Main definitions

* {forward}`Module.Dual.kirillovForm` $`\nu`: the bilinear form $`\nu([\xi, \eta])` on $`L`.
* {forward}`Module.Dual.coadjointTangentMap` $`\nu`: the injection $`[\xi] \mapsto [\xi, \nu]` of
  $`L / L_{\nu}` into $`L^*`.
* {forward}`Module.Dual.kksForm` $`\nu`: the Kirillov–Kostant–Souriau form on $`L / L_{\nu}`.
* {forward}`Module.Dual.quotientLieAnnihilatorEquiv`: the equivalence
  $`L / L_{\nu} \simeq L' / L'_{\nu'}` induced by a surjective Lie algebra map $`f` with
  $`\nu = \nu' \circ f`.
* {forward}`Module.Dual.quotientLieAnnihilatorProdEquiv`: the equivalence of the tangent model of a
  product functional on $`L_1 \times L_2` with the product of the tangent models.

## Main results

* {forward}`Module.Dual.lie_apply_eq_apply_lie`: the coadjoint action is
  $`[\xi, \nu](\eta) = \nu([\eta, \xi])`.
* {forward}`Module.Dual.ker_kirillovForm`: the kernel of the Kirillov form is the stabilizer
  $`L_{\nu}`.
* {forward}`Module.Dual.forall_kirillovForm_add_eq_zero_iff`: when $`\pi : L \to P` maps $`L_{\nu}`
  onto $`P` and $`\beta` has trivial left radical, the left radical of the Marle–Guillemin–Sternberg
  tensor $`b(\pi(\xi)) - a(\pi(\zeta)) + \nu([\xi, \zeta]) + \beta(v, w)` on
  $`L \times P^* \times V` is $`(L_{\nu} \cap \ker \pi) \times 0 \times 0`.
* {forward}`Module.Dual.coadjointTangentMap_injective`: the orbit derivative is injective.
* {forward}`Module.Dual.isAlt_kksForm`, {forward}`Module.Dual.kksForm_nondegenerate`:
  $`\omega_{\nu}` is alternating and nondegenerate.
* {forward}`Module.Dual.lieAnnihilator_eq_comap`: stabilizers pull back along surjective Lie algebra
  maps.
* {forward}`Module.Dual.kksForm_quotientLieAnnihilatorEquiv`: naturality of the KKS form.
* {forward}`Module.Dual.toSubmodule_lieAnnihilator_coprod`, {forward}`Module.Dual.kksForm_coprod`:
  the stabilizer and the KKS form of a product functional.
* {forward}`Module.Dual.finrank_quotient_lieAnnihilator_coprod`: the dimensions of the tangent
  models add over products.
* {forward}`Module.Dual.kirillovForm_eq_coadjointTangentMap_mk_neg`: the Lie–Poisson sharp image
  $`\pi^\sharp \alpha` is the orbit derivative of $`[-\alpha]`.
* {forward}`Module.Dual.kksForm_eq_kirillovForm_of_coadjointTangentMap_eq`: the KKS form inverts the
  Lie–Poisson sharp map.
* {forward}`Module.Dual.range_coadjointTangentMap`: the orbit derivative and the sharp map have the
  same image.
* {forward}`Module.Dual.range_kirillovForm`: the image of the sharp map is the annihilator of
  $`L_{\nu}`.
* {forward}`Module.Dual.finrank_range_kirillovForm`: the rank of the Lie–Poisson tensor at $`\nu` is
  the dimension of $`L / L_{\nu}`.
* {forward}`TauCeti.lieAnnihilator_bilinForm_apply_eq_of_lieInvariant`: for an invariant form $`B`
  with trivial left radical on a Lie module, the annihilator of $`B m` is that of $`m`; on $`L`
  itself, the stabilizer of $`B \mu` is the centralizer of $`\mu`.

## References

* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 22.
* Jerrold Marsden and Tudor Ratiu, _Introduction to Mechanics and Symmetry_, second edition,
  §§10.1 and 14.3 (the Lie–Poisson bracket and the coadjoint orbit symplectic structure).
-/

public section

open Module TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Module.Dual

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (ν : Dual R L)

/-- The *Kirillov form* $`B_{\nu}(\xi, \eta) = \nu([\xi, \eta])` of a linear functional {lean}`ν` on
a Lie algebra. Its kernel is the coadjoint stabilizer of {lean}`ν`
({forward}`Module.Dual.ker_kirillovForm`). -/
def kirillovForm : LinearMap.BilinForm R L :=
  (LieAlgebra.ad R L).toLinearMap.compr₂ ν

@[simp]
theorem kirillovForm_apply (ξ η : L) : ν.kirillovForm ξ η = ν ⁅ξ, η⁆ :=
  (rfl)

/-- The Kirillov form is alternating. -/
theorem isAlt_kirillovForm : ν.kirillovForm.IsAlt := fun ξ ↦ by
  rw [kirillovForm_apply, lie_self, map_zero]

/-- The Kirillov form of {lean}`ν` pairs {lean}`ξ` with {lean}`η` to {lean}`-⁅ξ, ν⁆ η`. -/
theorem kirillovForm_eq_neg_lie_apply (ξ η : L) : ν.kirillovForm ξ η = -(⁅ξ, ν⁆ : Dual R L) η := by
  rw [kirillovForm_apply, Dual.lie_apply, neg_neg]

/-- *The coadjoint action with the bracket reversed.* The coadjoint action
{lean}`⁅ξ, ν⁆ η = - ν ⁅ξ, η⁆` is {lean}`ν ⁅η, ξ⁆`. -/
theorem lie_apply_eq_apply_lie (ξ η : L) : (⁅ξ, ν⁆ : Dual R L) η = ν ⁅η, ξ⁆ := by
  rw [Dual.lie_apply, ← lie_skew, map_neg, neg_neg]

/-- The kernel of the Kirillov form $`\nu([\xi, \eta])` is the coadjoint stabilizer $`L_{\nu}` of
{lean}`ν`.
-/
theorem ker_kirillovForm :
    LinearMap.ker ν.kirillovForm = (lieAnnihilator R L ν).toSubmodule := by
  ext ξ
  simp only [LinearMap.mem_ker, LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator,
    LinearMap.ext_iff, kirillovForm_eq_neg_lie_apply, LinearMap.zero_apply, neg_eq_zero]

/-- An element {lean}`ξ` of the coadjoint stabilizer $`L_{\nu}` pairs to zero with every {lean}`η`
under the Kirillov form: {lean}`ν ⁅ξ, η⁆ = 0`. -/
theorem kirillovForm_apply_eq_zero_of_mem_lieAnnihilator_left {ξ : L}
    (hξ : ξ ∈ lieAnnihilator R L ν) (η : L) : ν.kirillovForm ξ η = 0 := by
  rw [← LieSubalgebra.mem_toSubmodule, ← ker_kirillovForm, LinearMap.mem_ker] at hξ
  rw [hξ, LinearMap.zero_apply]

/-- Every {lean}`ξ` pairs to zero with an element {lean}`η` of the coadjoint stabilizer $`L_{\nu}`
under the Kirillov form: {lean}`ν ⁅ξ, η⁆ = 0`. -/
theorem kirillovForm_apply_eq_zero_of_mem_lieAnnihilator_right (ξ : L) {η : L}
    (hη : η ∈ lieAnnihilator R L ν) : ν.kirillovForm ξ η = 0 := by
  rw [← ν.isAlt_kirillovForm.neg_eq, ν.kirillovForm_apply_eq_zero_of_mem_lieAnnihilator_left hη,
    neg_zero]

section Radical

variable {𝕜 L P V : Type*} [Field 𝕜] [LieRing L] [LieAlgebra 𝕜 L] [AddCommGroup P] [Module 𝕜 P]
  [AddCommGroup V] [Module 𝕜 V] (ν : Dual 𝕜 L) {π : L →ₗ[𝕜] P} {β : LinearMap.BilinForm 𝕜 V}

/-- *The radical of the Marle–Guillemin–Sternberg tensor.* Let $`\nu \in L^*`, let $`\pi : L \to P`
map the coadjoint stabilizer $`L_{\nu}` onto {lean}`P`, and let {lean}`β` be a bilinear form on
{lean}`V` with trivial left radical. Then $`(\xi, a, v) \in L \times P^* \times V` pairs to zero
with every $`(\zeta, b, w)` under

$`b(\pi(\xi)) - a(\pi(\zeta)) + \nu([\xi, \zeta]) + \beta(v, w)`

exactly when $`\xi \in L_{\nu}`, {lean}`π ξ = 0`, $`a = 0` and $`v = 0`. -/
theorem forall_kirillovForm_add_eq_zero_iff (hβ : β.SeparatingLeft)
    (hπ : (lieAnnihilator 𝕜 L ν).toSubmodule.map π = ⊤) (ξ : L) (a : Dual 𝕜 P) (v : V) :
    (∀ (ζ : L) (b : Dual 𝕜 P) (w : V),
        b (π ξ) - a (π ζ) + ν.kirillovForm ξ ζ + β v w = 0) ↔
      ξ ∈ lieAnnihilator 𝕜 L ν ∧ π ξ = 0 ∧ a = 0 ∧ v = 0 := by
  constructor
  · intro h
    have hv : v = 0 := hβ v fun w ↦ by simpa using h 0 0 w
    have hπξ : π ξ = 0 :=
      (forall_dual_apply_eq_zero_iff 𝕜 (π ξ)).1 fun b ↦ by simpa using h 0 b 0
    -- `a` vanishes on `π L_ν = P`, since `ν ⁅ξ, ζ⁆ = 0` for `ζ ∈ L_ν`.
    have ha : a = 0 := by
      refine LinearMap.ext fun p ↦ ?_
      obtain ⟨ζ, hζ, rfl⟩ : p ∈ (lieAnnihilator 𝕜 L ν).toSubmodule.map π := hπ ▸ Submodule.mem_top
      simpa [hπξ, hv, ν.kirillovForm_apply_eq_zero_of_mem_lieAnnihilator_right ξ hζ] using h ζ 0 0
    refine ⟨?_, hπξ, ha, hv⟩
    rw [← LieSubalgebra.mem_toSubmodule, ← ker_kirillovForm, LinearMap.mem_ker]
    exact LinearMap.ext fun ζ ↦ by simpa [hπξ, ha, hv] using h ζ 0 0
  · rintro ⟨hξ, hπξ, rfl, rfl⟩ ζ b w
    simp [hπξ, ν.kirillovForm_apply_eq_zero_of_mem_lieAnnihilator_left hξ ζ]

end Radical

/-- The algebraic orbit derivative $`[\xi] \mapsto [\xi, \nu]`, identifying the algebraic tangent
model $`L / L_{\nu}` with the subspace $`L \cdot \nu = \{[\xi, \nu]\}` of $`L^*`. When {lean}`L`
integrates to a Lie group $`G` whose coadjoint orbit through {lean}`ν` is a smooth homogeneous space
$`G / G_{\nu}`, this is the map induced on $`L / L_{\nu}` by the derivative
$`\xi \mapsto [\xi, \nu]` at the identity of the orbit map $`g \mapsto \operatorname{Ad}^*_g \nu`,
that is, the derivative at the identity coset of the map $`G / G_{\nu} \to L^*`,
$`[g] \mapsto \operatorname{Ad}^*_g \nu`. -/
def coadjointTangentMap : (L ⧸ (lieAnnihilator R L ν).toSubmodule) →ₗ[R] Dual R L :=
  (lieAnnihilator R L ν).toSubmodule.liftQ
    ((LieModule.toEnd R L (Dual R L)).toLinearMap.flip ν)
    fun _ hξ ↦ (mem_lieAnnihilator R L).mp hξ

@[simp]
theorem coadjointTangentMap_mk (ξ : L) :
    ν.coadjointTangentMap (Submodule.Quotient.mk ξ) = ⁅ξ, ν⁆ :=
  (rfl)

/-- The orbit derivative $`[\xi] \mapsto [\xi, \nu]` is injective: the map $`\xi \mapsto [\xi, \nu]`
on {lean}`L` has kernel the stabilizer $`L_{\nu}`, so the induced map on $`L / L_{\nu}` is
injective. -/
theorem coadjointTangentMap_injective : Function.Injective ν.coadjointTangentMap :=
  LinearMap.ker_eq_bot.mp <| Submodule.ker_liftQ_eq_bot _ _ _
    fun _ hξ ↦ (mem_lieAnnihilator R L).mpr hξ

/-- The *Kirillov–Kostant–Souriau form* on the algebraic tangent model $`L / L_{\nu}` of the
coadjoint orbit through {lean}`ν`, the descent of the Kirillov form:
$`\omega_{\nu}([\xi], [\eta]) = \nu([\xi, \eta])` ({forward}`Module.Dual.kksForm_mk`). -/
def kksForm : LinearMap.BilinForm R (L ⧸ (lieAnnihilator R L ν).toSubmodule) :=
  ν.isAlt_kirillovForm.isRefl.liftQ₂ ν.kirillovForm _ ν.ker_kirillovForm.ge

/-- The defining formula $`\omega_{\nu}([\xi], [\eta]) = \nu([\xi, \eta])` of the
Kirillov–Kostant–Souriau form. -/
@[simp]
theorem kksForm_mk (ξ η : L) :
    ν.kksForm (Submodule.Quotient.mk ξ) (Submodule.Quotient.mk η) = ν ⁅ξ, η⁆ :=
  (rfl)

/-- Contracting the Kirillov–Kostant–Souriau form with the generator $`[\xi]` is evaluation at
{lean}`ξ` after the algebraic orbit derivative. When the coadjoint orbit through {lean}`ν` is a
smooth homogeneous space of a Lie group integrating {lean}`L`, this is the moment map equation
$`\iota_{\xi_O} \omega = d\langle\iota, \xi\rangle` at {lean}`ν` for the inclusion $`\iota` of the
orbit into $`L^*`, whose derivative is {lean}`coadjointTangentMap ν`. -/
theorem kksForm_mk_left (ξ : L) (y : L ⧸ (lieAnnihilator R L ν).toSubmodule) :
    ν.kksForm (Submodule.Quotient.mk ξ) y = ν.coadjointTangentMap y ξ := by
  induction y using Submodule.Quotient.induction_on with
  | H η => rw [kksForm_mk, coadjointTangentMap_mk, Dual.lie_apply, ← lie_skew, map_neg]

/-- The Kirillov–Kostant–Souriau form is alternating. -/
theorem isAlt_kksForm : ν.kksForm.IsAlt := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H ξ => rw [kksForm_mk, ← kirillovForm_apply]; exact ν.isAlt_kirillovForm ξ

/-- The Kirillov–Kostant–Souriau form is nondegenerate, over any commutative ring and in any
dimension: if $`\nu([\xi, \eta]) = 0` for every $`\eta`, then $`\xi` stabilizes {lean}`ν`. -/
theorem kksForm_nondegenerate : ν.kksForm.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft ν.isAlt_kksForm.isRefl).mpr ?_
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H ξ =>
    rw [Submodule.Quotient.mk_eq_zero, ← ker_kirillovForm, LinearMap.mem_ker]
    ext η
    rw [kirillovForm_apply, LinearMap.zero_apply, ← kksForm_mk]
    exact hx (Submodule.Quotient.mk η)

/-- The cyclic sum of the Kirillov–Kostant–Souriau form on brackets of generators vanishes. This
is the Jacobi identity, and it is the algebraic input to closedness of the invariant form on the
coadjoint orbit when that orbit is a smooth homogeneous space. -/
theorem kksForm_jacobi (ξ η ζ : L) :
    ν.kksForm (Submodule.Quotient.mk ⁅ξ, η⁆) (Submodule.Quotient.mk ζ) +
      ν.kksForm (Submodule.Quotient.mk ⁅η, ζ⁆) (Submodule.Quotient.mk ξ) +
        ν.kksForm (Submodule.Quotient.mk ⁅ζ, ξ⁆) (Submodule.Quotient.mk η) = 0 := by
  have skew (a b c : L) : ν ⁅⁅a, b⁆, c⁆ = -ν ⁅c, ⁅a, b⁆⁆ := by
    rw [← lie_skew ⁅a, b⁆ c, map_neg]
  simp only [kksForm_mk, skew]
  convert congrArg (fun x : L => -ν x) (lie_jacobi ξ η ζ) using 1 <;>
    simp only [map_add, map_zero, neg_zero]
  abel

/-! ### Naturality under surjective Lie algebra maps -/

section Map

variable {L' : Type*} [LieRing L'] [LieAlgebra R L'] {ν} (ν' : Dual R L') {f : L →ₗ⁅R⁆ L'}

/-- Along a Lie algebra map $`f : L \to L'` with $`\nu = \nu' \circ f`, the dual map $`f^*`
intertwines the coadjoint actions: $`f^*[f(\xi), \nu'] = [\xi, \nu]`. -/
theorem lie_comp_of_comp_eq (hν : ν'.comp (f : L →ₗ[R] L') = ν) (ξ : L) :
    (⁅f ξ, ν'⁆ : Dual R L').comp (f : L →ₗ[R] L') = ⁅ξ, ν⁆ := by
  subst hν
  ext η
  simp

/-- Along a Lie algebra map $`f : L \to L'` with $`\nu = \nu' \circ f`, the Kirillov form of
{lean}`ν` is the pullback of that of {lean}`ν'`. -/
theorem kirillovForm_eq_of_comp_eq (hν : ν'.comp (f : L →ₗ[R] L') = ν) (ξ η : L) :
    ν.kirillovForm ξ η = ν'.kirillovForm (f ξ) (f η) := by
  subst hν
  simp

variable {ν'}

/-- *Coadjoint stabilizers pull back along surjective Lie algebra maps.* If $`f : L \to L'` is a
surjective Lie algebra map and $`\nu = \nu' \circ f`, then $`L_{\nu} = f^{-1}(L'_{\nu'})`. In
particular $`L_{\nu}` contains the kernel of {lean}`f`. -/
theorem lieAnnihilator_eq_comap (hf : Function.Surjective f)
    (hν : ν'.comp (f : L →ₗ[R] L') = ν) :
    lieAnnihilator R L ν = (lieAnnihilator R L' ν').comap f := by
  ext ξ
  rw [LieSubalgebra.mem_comap, mem_lieAnnihilator, mem_lieAnnihilator,
    ← lie_comp_of_comp_eq ν' hν]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, LinearMap.zero_comp]⟩
  ext η'
  obtain ⟨η, rfl⟩ := hf η'
  simpa using LinearMap.congr_fun h η

/-- The submodule form of {name}`Module.Dual.lieAnnihilator_eq_comap`, the hypothesis of
{name}`Submodule.mapQ`. -/
private theorem toSubmodule_lieAnnihilator_eq_comap (hf : Function.Surjective f)
    (hν : ν'.comp (f : L →ₗ[R] L') = ν) :
    (lieAnnihilator R L ν).toSubmodule =
      (lieAnnihilator R L' ν').toSubmodule.comap (f : L →ₗ[R] L') := by
  ext ξ
  rw [LieSubalgebra.mem_toSubmodule, lieAnnihilator_eq_comap hf hν, LieSubalgebra.mem_comap,
    Submodule.mem_comap, LieSubalgebra.mem_toSubmodule, LieHom.coe_toLinearMap]

variable (ν')

/-- A surjective Lie algebra map $`f : L \to L'` with $`\nu = \nu' \circ f` induces the linear
equivalence $`[\xi] \mapsto [f \xi]` ({forward}`Module.Dual.quotientLieAnnihilatorEquiv_mk`) from
the algebraic tangent model $`L / L_{\nu}` of the coadjoint orbit through {lean}`ν` onto that of
{lean}`ν'`. It carries the Kirillov–Kostant–Souriau form of {lean}`ν'` back to that of {lean}`ν`
({forward}`Module.Dual.kksForm_quotientLieAnnihilatorEquiv`). For a Lie algebra automorphism this is
the invariance of the KKS form; for the differential of a covering homomorphism of Lie groups it
identifies the coadjoint orbit models of the two groups. -/
noncomputable def quotientLieAnnihilatorEquiv (hf : Function.Surjective f)
    (hν : ν'.comp (f : L →ₗ[R] L') = ν) :
    (L ⧸ (lieAnnihilator R L ν).toSubmodule) ≃ₗ[R] L' ⧸ (lieAnnihilator R L' ν').toSubmodule :=
  LinearEquiv.ofBijective
    ((lieAnnihilator R L ν).toSubmodule.mapQ _ (f : L →ₗ[R] L')
      (toSubmodule_lieAnnihilator_eq_comap hf hν).le)
    ⟨LinearMap.ker_eq_bot.mp <| by
        rw [Submodule.ker_mapQ, ← toSubmodule_lieAnnihilator_eq_comap hf hν,
          Submodule.mkQ_map_self],
      fun y ↦ by
        induction y using Submodule.Quotient.induction_on with
        | H η' =>
          obtain ⟨η, rfl⟩ := hf η'
          exact ⟨Submodule.Quotient.mk η, rfl⟩⟩

variable (hf : Function.Surjective f) (hν : ν'.comp (f : L →ₗ[R] L') = ν)

@[simp]
theorem quotientLieAnnihilatorEquiv_mk (ξ : L) :
    quotientLieAnnihilatorEquiv ν' hf hν (Submodule.Quotient.mk ξ) =
      Submodule.Quotient.mk (f ξ) :=
  (rfl)

@[simp]
theorem quotientLieAnnihilatorEquiv_symm_mk (ξ : L) :
    (quotientLieAnnihilatorEquiv ν' hf hν).symm (Submodule.Quotient.mk (f ξ)) =
      Submodule.Quotient.mk ξ := by
  rw [LinearEquiv.symm_apply_eq, quotientLieAnnihilatorEquiv_mk]

/-- *Naturality of the Kirillov–Kostant–Souriau form.* Along a surjective Lie algebra map
$`f : L \to L'` with $`\nu = \nu' \circ f`, the equivalence $`[\xi] \mapsto [f \xi]` of algebraic
tangent models carries $`\omega_{\nu}'` to $`\omega_{\nu}`. -/
@[simp]
theorem kksForm_quotientLieAnnihilatorEquiv (x y : L ⧸ (lieAnnihilator R L ν).toSubmodule) :
    ν'.kksForm (quotientLieAnnihilatorEquiv ν' hf hν x)
        (quotientLieAnnihilatorEquiv ν' hf hν y) = ν.kksForm x y := by
  induction x using Submodule.Quotient.induction_on with
  | H ξ =>
    induction y using Submodule.Quotient.induction_on with
    | H η =>
      rw [quotientLieAnnihilatorEquiv_mk, quotientLieAnnihilatorEquiv_mk, kksForm_mk, kksForm_mk,
        ← kirillovForm_apply, ← kirillovForm_apply, kirillovForm_eq_of_comp_eq ν' hν]

/-- Along a surjective Lie algebra map $`f : L \to L'` with $`\nu = \nu' \circ f`, the orbit
derivatives correspond under the dual map $`f^*`: $`f^*(T_{\nu'}[f(\xi)]) = T_{\nu}[\xi]`. -/
@[simp]
theorem coadjointTangentMap_quotientLieAnnihilatorEquiv
    (x : L ⧸ (lieAnnihilator R L ν).toSubmodule) :
    (ν'.coadjointTangentMap (quotientLieAnnihilatorEquiv ν' hf hν x)).comp (f : L →ₗ[R] L') =
      ν.coadjointTangentMap x := by
  induction x using Submodule.Quotient.induction_on with
  | H ξ =>
    rw [quotientLieAnnihilatorEquiv_mk, coadjointTangentMap_mk, coadjointTangentMap_mk,
      lie_comp_of_comp_eq ν' hν]

end Map

/-! ### Products -/

section Prod

variable {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂] [LieAlgebra R L₂]
  (ν₁ : Dual R L₁) (ν₂ : Dual R L₂)

/-- The coadjoint action of $`L_1 \times L_2` on the functional
$`(\eta_1, \eta_2) \mapsto \nu_1 \eta_1 + \nu_2 \eta_2` is componentwise. -/
@[simp]
theorem lie_coprod (ξ : L₁ × L₂) :
    ⁅ξ, (ν₁.coprod ν₂ : Dual R (L₁ × L₂))⁆ = (⁅ξ.1, ν₁⁆ : Dual R L₁).coprod ⁅ξ.2, ν₂⁆ := by
  ext <;> simp

/-- *The coadjoint stabilizer of a product functional is the product of the stabilizers.* -/
theorem toSubmodule_lieAnnihilator_coprod :
    (lieAnnihilator R (L₁ × L₂) (ν₁.coprod ν₂)).toSubmodule =
      (lieAnnihilator R L₁ ν₁).toSubmodule.prod (lieAnnihilator R L₂ ν₂).toSubmodule := by
  ext ξ
  simp only [LieSubalgebra.mem_toSubmodule, mem_lieAnnihilator, Submodule.mem_prod, lie_coprod]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ by rw [h.1, h.2, LinearMap.coprod_zero_left,
    LinearMap.zero_comp]⟩
  · simpa using congrArg (fun g ↦ g.comp (LinearMap.inl R L₁ L₂)) h
  · simpa using congrArg (fun g ↦ g.comp (LinearMap.inr R L₁ L₂)) h

/-- The algebraic tangent model of the coadjoint orbit of
$`(\eta_1, \eta_2) \mapsto \nu_1 \eta_1 + \nu_2 \eta_2` in the product Lie algebra $`L_1 \times L_2`
is the product of those of {lean}`ν₁` and {lean}`ν₂`, by
$`[(\xi_1, \xi_2)] \mapsto ([\xi_1], [\xi_2])`
({forward}`Module.Dual.quotientLieAnnihilatorProdEquiv_mk`). It carries the Kirillov–Kostant–Souriau
form to the sum of the two factor forms ({forward}`Module.Dual.kksForm_coprod`). -/
noncomputable def quotientLieAnnihilatorProdEquiv :
    ((L₁ × L₂) ⧸ (lieAnnihilator R (L₁ × L₂) (ν₁.coprod ν₂)).toSubmodule) ≃ₗ[R]
      (L₁ ⧸ (lieAnnihilator R L₁ ν₁).toSubmodule) × (L₂ ⧸ (lieAnnihilator R L₂ ν₂).toSubmodule) :=
  (Submodule.quotEquivOfEq _ _ (toSubmodule_lieAnnihilator_coprod ν₁ ν₂)).trans
    (Submodule.quotientProdEquiv _ _)

@[simp]
theorem quotientLieAnnihilatorProdEquiv_mk (ξ : L₁ × L₂) :
    ν₁.quotientLieAnnihilatorProdEquiv ν₂ (Submodule.Quotient.mk ξ) =
      (Submodule.Quotient.mk ξ.1, Submodule.Quotient.mk ξ.2) := by
  simp [quotientLieAnnihilatorProdEquiv]

@[simp]
theorem quotientLieAnnihilatorProdEquiv_symm_mk (ξ₁ : L₁) (ξ₂ : L₂) :
    (ν₁.quotientLieAnnihilatorProdEquiv ν₂).symm
        (Submodule.Quotient.mk ξ₁, Submodule.Quotient.mk ξ₂) =
      Submodule.Quotient.mk (ξ₁, ξ₂) := by
  rw [LinearEquiv.symm_apply_eq, quotientLieAnnihilatorProdEquiv_mk]

/-- *The Kirillov–Kostant–Souriau form of a product is the sum of the factor forms.* Under
$`[(\xi_1, \xi_2)] \mapsto ([\xi_1], [\xi_2])`, the KKS form of
$`(\eta_1, \eta_2) \mapsto \nu_1 \eta_1 + \nu_2 \eta_2` on $`L_1 \times L_2` is
$`\omega_{\nu_1} + \omega_{\nu_2}`. -/
theorem kksForm_coprod
    (x y : (L₁ × L₂) ⧸ (lieAnnihilator R (L₁ × L₂) (ν₁.coprod ν₂)).toSubmodule) :
    kksForm (ν₁.coprod ν₂) x y =
      ν₁.kksForm (ν₁.quotientLieAnnihilatorProdEquiv ν₂ x).1
          (ν₁.quotientLieAnnihilatorProdEquiv ν₂ y).1 +
        ν₂.kksForm (ν₁.quotientLieAnnihilatorProdEquiv ν₂ x).2
          (ν₁.quotientLieAnnihilatorProdEquiv ν₂ y).2 := by
  induction x using Submodule.Quotient.induction_on with
  | H ξ =>
    induction y using Submodule.Quotient.induction_on with
    | H η => simp

/-- *Coadjoint orbit dimensions add over products.* When the algebraic tangent models of {lean}`ν₁`
and {lean}`ν₂` are free of finite rank, that of
$`(\eta_1, \eta_2) \mapsto \nu_1 \eta_1 + \nu_2 \eta_2` in $`L_1 \times L_2` has rank
$`\operatorname{rank}(L_1 / {L_1}_{\nu_1}) + \operatorname{rank}(L_2 / {L_2}_{\nu_2})`. -/
theorem finrank_quotient_lieAnnihilator_coprod [StrongRankCondition R]
    [Module.Free R (L₁ ⧸ (lieAnnihilator R L₁ ν₁).toSubmodule)]
    [Module.Free R (L₂ ⧸ (lieAnnihilator R L₂ ν₂).toSubmodule)]
    [Module.Finite R (L₁ ⧸ (lieAnnihilator R L₁ ν₁).toSubmodule)]
    [Module.Finite R (L₂ ⧸ (lieAnnihilator R L₂ ν₂).toSubmodule)] :
    finrank R ((L₁ × L₂) ⧸ (lieAnnihilator R (L₁ × L₂) (ν₁.coprod ν₂)).toSubmodule) =
      finrank R (L₁ ⧸ (lieAnnihilator R L₁ ν₁).toSubmodule) +
        finrank R (L₂ ⧸ (lieAnnihilator R L₂ ν₂).toSubmodule) := by
  rw [toSubmodule_lieAnnihilator_coprod, Submodule.finrank_quotient_prod]

end Prod

/-! ### The Lie–Poisson sharp map -/

/-- The Lie–Poisson sharp image $`\pi^\sharp \alpha` = {lean}`ν.kirillovForm α` = $`-[\alpha, \nu]`
is the orbit derivative of $`[-\alpha] \in L / L_{\nu}`. -/
theorem kirillovForm_eq_coadjointTangentMap_mk_neg (α : L) :
    ν.kirillovForm α = ν.coadjointTangentMap (Submodule.Quotient.mk (-α)) := by
  ext η
  rw [kirillovForm_eq_neg_lie_apply, coadjointTangentMap_mk, neg_lie, LinearMap.neg_apply]

/-- *The Kirillov–Kostant–Souriau form inverts the Lie–Poisson sharp map.* The positive Lie–Poisson
tensor of $`L^*` at {lean}`ν`, $`\{\ell_{\alpha}, \ell_{\beta}\}(\nu) = \nu([\alpha, \beta])`, is
the Kirillov form on covectors $`\alpha, \beta \in L \subseteq L\cdot\cdot`, and its sharp map
$`\beta(\pi^\sharp \alpha) = \pi(\alpha, \beta)` is {lean}`fun (α : L) => ν.kirillovForm α`. If the
orbit derivative carries $`x, y \in L / L_{\nu}` to $`\pi^\sharp \alpha` and $`\pi^\sharp \beta`,
then $`\omega_{\nu}(x, y) = \pi_{\nu}(\alpha, \beta)`. -/
theorem kksForm_eq_kirillovForm_of_coadjointTangentMap_eq {α β : L}
    {x y : L ⧸ (lieAnnihilator R L ν).toSubmodule}
    (hx : ν.coadjointTangentMap x = ν.kirillovForm α)
    (hy : ν.coadjointTangentMap y = ν.kirillovForm β) :
    ν.kksForm x y = ν.kirillovForm α β := by
  rw [kirillovForm_eq_coadjointTangentMap_mk_neg] at hx hy
  rw [ν.coadjointTangentMap_injective hx, ν.coadjointTangentMap_injective hy, kksForm_mk,
    kirillovForm_apply, neg_lie, lie_neg, neg_neg]

/-- *The orbit derivative and the Lie–Poisson sharp map have the same image*, the subspace
$`L \cdot \nu = \{[\xi, \nu]\}` of $`L^*`: the sharp image $`\pi^\sharp \alpha` =
{lean}`ν.kirillovForm` applied to $`\alpha` is the orbit derivative of $`[-\alpha]`. -/
theorem range_coadjointTangentMap :
    LinearMap.range ν.coadjointTangentMap = LinearMap.range ν.kirillovForm := by
  refine le_antisymm ?_ fun _ ⟨α, hα⟩ ↦
    ⟨_, (kirillovForm_eq_coadjointTangentMap_mk_neg ν α).symm.trans hα⟩
  rintro _ ⟨x, rfl⟩
  induction x using Submodule.Quotient.induction_on with
  | H ξ => exact ⟨-ξ, by rw [kirillovForm_eq_coadjointTangentMap_mk_neg, neg_neg]⟩

/-- *The rank of the Lie–Poisson tensor at {lean}`ν` is the dimension of the algebraic tangent
model* $`L / L_{\nu}` of the coadjoint orbit through {lean}`ν`, since the injective orbit derivative
has the same image as the sharp map. -/
theorem finrank_range_kirillovForm :
    finrank R (LinearMap.range ν.kirillovForm) =
      finrank R (L ⧸ (lieAnnihilator R L ν).toSubmodule) := by
  rw [← range_coadjointTangentMap, LinearMap.finrank_range_of_inj ν.coadjointTangentMap_injective]

end Module.Dual

namespace Module.Dual

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] (ν : Dual K L)

/-- *The image of the Lie–Poisson sharp map is the annihilator of the stabilizer.* For a
finite-dimensional Lie algebra over a field, the sharp images $`\pi^\sharp \alpha` =
{lean}`ν.kirillovForm` applied to $`\alpha` at {lean}`ν` are exactly the covectors vanishing on the
coadjoint stabilizer $`L_{\nu}`, the kernel of the alternating form {lean}`ν.kirillovForm`. -/
theorem range_kirillovForm [FiniteDimensional K L] :
    LinearMap.range ν.kirillovForm = (lieAnnihilator K L ν).toSubmodule.dualAnnihilator := by
  have h : LinearMap.flip ν.kirillovForm = -ν.kirillovForm := by
    ext ξ η
    exact (ν.isAlt_kirillovForm.neg_eq ξ η).symm
  rw [← ker_kirillovForm, LinearMap.dualAnnihilator_ker_eq_range_flip, h, LinearMap.range_neg]

end Module.Dual

/-! ### Covectors of an invariant form -/

namespace TauCeti

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {B : LinearMap.BilinForm R M}

/-- *Annihilators of invariant-form covectors.* For a bilinear form {lean}`B` on a Lie module
{lean}`M`, invariant under {lean}`L` and with trivial left radical, the annihilator in {lean}`L` of
the linear form $`B m = B(m, \cdot)` is the annihilator of {lean}`m`. For $`M = L` this says that
the infinitesimal coadjoint stabilizer of $`B \mu` is the centralizer $`\{\xi \mid [\xi, \mu] = 0\}`
of $`\mu`.
-/
theorem lieAnnihilator_bilinForm_apply_eq_of_lieInvariant (hB : B.lieInvariant L)
    (hB' : LinearMap.SeparatingLeft B) (m : M) :
    lieAnnihilator R L (B m) = lieAnnihilator R L m := by
  ext ξ
  rw [mem_lieAnnihilator, mem_lieAnnihilator, ← LinearMap.BilinForm.map_lie_of_lieInvariant hB]
  exact ⟨fun h ↦ hB' _ fun η ↦ by rw [h, LinearMap.zero_apply], fun h ↦ by rw [h, map_zero]⟩

end TauCeti
