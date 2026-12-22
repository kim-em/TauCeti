/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.MaurerCartanLift
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Infinitesimal
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Cotangent
public import TauCeti.RingTheory.LaurentSeries.Derivative
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The affine action of the formal loop group

Let $`G` be an affine group over a commutative ring $`R` with commutative coordinate Hopf algebra
$`H`, whose augmentation cotangent space is finite projective, so that its Lie algebra is
$`\mathfrak{g} = \operatorname{Dual}_R(\operatorname{CotangentSpace}_R(H))` ({name}`Module.Dual`,
{name (full := TauCeti.Bialgebra.CotangentSpace)}`Bialgebra.CotangentSpace`). A loop
$`g \in G(R(\!(t)\!))`, a point $`H \to R(\!(t)\!)` of $`R`-algebras, acts on the formal currents
$`\mathfrak{g}(\!(t)\!) = R(\!(t)\!) \otimes_R \mathfrak{g}` by its adjoint action
({forward}`TauCeti.CurrentAlgebra.loopAdjoint`, the Lie automorphism
{name}`Derivation.adjointLieEquiv`): the currents are the tangent vectors of $`G` with values in
$`R(\!(t)\!)` ({name}`Derivation.tangentScalarExtensionLieEquiv`), on which $`g` acts by convolution
conjugation ({name}`Derivation.adDerivation`). Its logarithmic derivative
$`\operatorname{dlog}(g) = (dg/dt)(g^{-1})` ({name}`Derivation.pointRightLogDeriv`) is a current
({forward}`TauCeti.CurrentAlgebra.loopLogDeriv`), and the two satisfy the Maurer–Cartan equation

$`\frac{d}{dt}(\operatorname{Ad}(g)(u)) = \operatorname{Ad}(g)(\frac{d}{dt} u) + [\operatorname{dlog}(g), \operatorname{Ad}(g)(u)]`

({forward}`TauCeti.CurrentAlgebra.vectorFieldDerivation_one_loopAdjoint`), the case $`A = 0` of the
gauge covariance of the adjoint connection ({name}`Derivation.tangentDeriv_adDerivation`). With the
crossed-homomorphism law
$`\operatorname{dlog}(g h) = \operatorname{dlog}(g) + \operatorname{Ad}(g)(\operatorname{dlog}(h))`
({forward}`TauCeti.CurrentAlgebra.loopLogDeriv_mul`) this makes
$`(\operatorname{Ad}(g), \operatorname{dlog}(g))` a Maurer–Cartan pair for every form $`\Phi` on
$`\mathfrak{g}` whose $`R(\!(t)\!)`-bilinear extension $`g` preserves
({forward}`TauCeti.CurrentAlgebra.isMaurerCartanPair_loopAdjoint`). Such loops form a subgroup
({forward}`TauCeti.CurrentAlgebra.loopFormStabilizer`), and for an invariant symmetric form $`\Phi`
it acts on the residue central extension $`\hat{\mathfrak{g}} = \mathfrak{g}(\!(t)\!) \oplus R K` by
Lie automorphisms

$`g \cdot (u + a K) = \operatorname{Ad}(g)(u) + (a - \operatorname{Res}\,\Phi(\operatorname{dlog}(g), \operatorname{Ad}(g)(u))) K`

({forward}`TauCeti.CurrentAlgebra.loopLift`, {forward}`TauCeti.CurrentAlgebra.loopLift_ofProd`), a
group homomorphism lying over $`\operatorname{Ad}(g)` and fixing $`K`. For the level
$`\kappa = -\Phi` the central correction is
$`\operatorname{Res}\,\kappa(\operatorname{dlog}(g), \operatorname{Ad}(g)(u)) = \operatorname{Res}\,\kappa(g^{-1}(dg), u)`,
where $`g^{-1}(dg) = -\operatorname{dlog}(g^{-1})` is the left logarithmic derivative
({forward}`TauCeti.CurrentAlgebra.residueProductPairing_loopLogDeriv_loopAdjoint`); this is the
affine action of the loop group on the affine Kac–Moody algebra.

The stabilizer condition is a genuine hypothesis: invariance of $`\Phi` under the Lie algebra does
not give invariance under a disconnected group, and over an arbitrary ring of coefficients
connectedness is not available. For instance the semidirect product of $`\mathbb{G}_a^2` with the
swap of its factors has abelian Lie algebra, so every form is invariant, while the swap does not
preserve $`\Phi(x, y) = x_1 y_1`. For a commutative group the adjoint action is trivial
({forward}`TauCeti.CurrentAlgebra.loopAdjoint_eq_one_of_isCocomm`), every loop preserves every form,
and the lift is the spectral flow
$`u + a K \mapsto u + (a - \operatorname{Res}\,\Phi(\operatorname{dlog}(g), u)) K`
({forward}`TauCeti.CurrentAlgebra.loopLift_ofProd_of_isCocomm`).

Nothing here needs $`R` to be a field or $`\Phi` to be nondegenerate.

## Main definitions

* {forward}`TauCeti.CurrentAlgebra.loopAdjoint` (of $`R` and $`H`): the adjoint action of
  $`G(R(\!(t)\!))` on $`\mathfrak{g}(\!(t)\!)`, as a group homomorphism into the Lie automorphisms.
* {forward}`TauCeti.CurrentAlgebra.loopLogDeriv` (of $`R`, $`H` and a loop $`g`): the logarithmic
  derivative of a loop, as a current.
* {forward}`TauCeti.CurrentAlgebra.loopFormStabilizer` (of $`R`, $`H` and a form $`\Phi`): the
  loops whose adjoint action preserves the $`R(\!(t)\!)`-bilinear extension of $`\Phi`.
* {forward}`TauCeti.CurrentAlgebra.loopLift`: the action of these loops on the residue central
  extension.

## Main results

* {forward}`TauCeti.CurrentAlgebra.vectorFieldDerivation_one_loopAdjoint`: the Maurer–Cartan
  equation.
* {forward}`TauCeti.CurrentAlgebra.isMaurerCartanPair_loopAdjoint`:
  $`(\operatorname{Ad}(g), \operatorname{dlog}(g))` is a Maurer–Cartan pair for every loop
  preserving $`\Phi`.
* {forward}`TauCeti.CurrentAlgebra.loopLift_ofProd`: the formula for the affine action.

## References

* E. Frenkel, _Langlands Correspondence for Loop Groups_, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, pp. 29–30, for the action of the loop group on the affine Kac–Moody algebra.
* V. G. Kac, _Infinite-Dimensional Lie Algebras_, 3rd ed., Chapter 7, for the affine Kac–Moody
  algebra as a central extension of the loop algebra.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open LieAlgebra LieModule.Cohomology WithConv
open LieAlgebra.ofTwoCocycle (centralElement)

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable (R H : Type*) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

local notation "𝔤" => Module.Dual R (Bialgebra.CotangentSpace R H)
local notation "C" => currentAlgebra R 𝔤
local notation "e" => Derivation.tangentScalarExtensionEquiv (R := R) (A := H) (B := R⸨X⸩)

/-! ### The adjoint action and the logarithmic derivative of a loop -/

/-- *The adjoint action of the formal loop group* $`G(R(\!(t)\!))` on the formal currents
$`\mathfrak{g}(\!(t)\!)` of the Lie algebra of $`G`: the Lie automorphism
{name}`Derivation.adjointLieEquiv` of $`R(\!(t)\!)`-valued points, with its scalars restricted to
{lean}`R`. -/
def loopAdjoint : WithConv (H →ₐ[R] R⸨X⸩) →* (C ≃ₗ⁅R⁆ C) where
  toFun g :=
    { (Derivation.adjointLieEquiv (CommAlgCat.of R R⸨X⸩) g).toLinearEquiv.restrictScalars R with
      map_lie' := (Derivation.adjointLieEquiv (CommAlgCat.of R R⸨X⸩) g).map_lie _ _ }
  map_one' := LieEquiv.ext fun u ↦
    congrArg (· u) (Derivation.adjointLieEquiv_one (H := H) (CommAlgCat.of R R⸨X⸩))
  map_mul' g h := LieEquiv.ext fun u ↦
    congrArg (· u) (Derivation.adjointLieEquiv_mul (CommAlgCat.of R R⸨X⸩) g h)

variable {R H}

/-- The adjoint action of a loop on currents is its adjoint Lie automorphism over $`R(\!(t)\!)`. -/
theorem loopAdjoint_apply (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H g u = Derivation.adjointLieEquiv (CommAlgCat.of R R⸨X⸩) g u :=
  (rfl)

/-- {name}`Derivation.tangentScalarExtensionEquiv` intertwines the adjoint actions of a loop. -/
@[simp]
theorem tangentScalarExtensionEquiv_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    e (loopAdjoint R H g u) =
      Derivation.adDerivation R⸨X⸩ ((Bialgebra.CounitAlgebra.pointsMulEquiv R H R⸨X⸩).symm g)
        (e u) := by
  rw [loopAdjoint_apply, Derivation.adjointLieEquiv_apply]
  exact (Derivation.tangentScalarExtensionEquiv_adjointActionHom (CommAlgCat.of R R⸨X⸩) g u).trans
    (by rw [Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm])

/-- The adjoint action of a loop is linear over the Laurent series. -/
theorem loopAdjoint_smul (g : WithConv (H →ₐ[R] R⸨X⸩)) (f : R⸨X⸩) (u : C) :
    loopAdjoint R H g (f • u) = f • loopAdjoint R H g u :=
  map_smul (Derivation.adjointLieEquiv (CommAlgCat.of R R⸨X⸩) g) f u

/-- The identity loop acts trivially on currents. -/
theorem loopAdjoint_one_apply (u : C) : loopAdjoint R H 1 u = u := by
  rw [map_one, LieEquiv.one_eq_refl, LieEquiv.refl_apply]

/-- The adjoint action of a product of loops is the composite of the adjoint actions. -/
theorem loopAdjoint_mul_apply (g h : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H (g * h) u = loopAdjoint R H g (loopAdjoint R H h u) := by
  rw [map_mul, mul_apply_eq_comp]

/-- The inverse loop undoes the adjoint action of a loop. -/
theorem loopAdjoint_inv_apply_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H g⁻¹ (loopAdjoint R H g u) = u := by
  rw [← loopAdjoint_mul_apply, inv_mul_cancel, loopAdjoint_one_apply]

/-- A loop undoes the adjoint action of its inverse. -/
theorem loopAdjoint_loopAdjoint_inv_apply (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    loopAdjoint R H g (loopAdjoint R H g⁻¹ u) = u := by
  rw [← loopAdjoint_mul_apply, mul_inv_cancel, loopAdjoint_one_apply]

/-- For a commutative group the adjoint action is trivial. -/
theorem loopAdjoint_eq_one_of_isCocomm [Coalgebra.IsCocomm R H] (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopAdjoint R H g = 1 :=
  LieEquiv.ext fun u ↦ (e).injective <| by
    rw [tangentScalarExtensionEquiv_loopAdjoint, Derivation.adDerivation_eq_self_of_isCocomm,
      LieEquiv.one_eq_refl, LieEquiv.refl_apply]

variable (R H) in
/-- *The logarithmic derivative of a loop* $`\operatorname{dlog}(g) = (dg/dt)(g^{-1})`, the right
logarithmic derivative {name}`Derivation.pointRightLogDeriv` along $`d/dt`, as a current. -/
def loopLogDeriv (g : WithConv (H →ₐ[R] R⸨X⸩)) : C :=
  (e).symm ((relativeLaurentSeriesDerivation R R).pointRightLogDeriv g)

/-- The logarithmic derivative of a loop is the right logarithmic derivative along $`d/dt`, read on
the currents. -/
@[simp]
theorem tangentScalarExtensionEquiv_loopLogDeriv (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    e (loopLogDeriv R H g) = (relativeLaurentSeriesDerivation R R).pointRightLogDeriv g :=
  LinearEquiv.apply_symm_apply _ _

/-- The identity loop has zero logarithmic derivative. -/
@[simp]
theorem loopLogDeriv_one : loopLogDeriv R H 1 = 0 := by
  rw [loopLogDeriv, Derivation.pointRightLogDeriv_one, map_zero]

/-- *The logarithmic derivative is a crossed homomorphism* for the adjoint action:
$`\operatorname{dlog}(g h) = \operatorname{dlog}(g) + \operatorname{Ad}(g)(\operatorname{dlog}(h))`.
-/
theorem loopLogDeriv_mul (g h : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopLogDeriv R H (g * h) = loopLogDeriv R H g + loopAdjoint R H g (loopLogDeriv R H h) := by
  apply (e).injective
  rw [map_add, tangentScalarExtensionEquiv_loopAdjoint, tangentScalarExtensionEquiv_loopLogDeriv,
    tangentScalarExtensionEquiv_loopLogDeriv, tangentScalarExtensionEquiv_loopLogDeriv,
    Derivation.pointRightLogDeriv_mul]

/-- The logarithmic derivative of an inverse:
$`\operatorname{dlog}(g^{-1}) = -\operatorname{Ad}(g^{-1})(\operatorname{dlog}(g))`. -/
theorem loopLogDeriv_inv (g : WithConv (H →ₐ[R] R⸨X⸩)) :
    loopLogDeriv R H g⁻¹ = -loopAdjoint R H g⁻¹ (loopLogDeriv R H g) := by
  apply (e).injective
  rw [map_neg, tangentScalarExtensionEquiv_loopAdjoint, tangentScalarExtensionEquiv_loopLogDeriv,
    tangentScalarExtensionEquiv_loopLogDeriv, Derivation.pointRightLogDeriv_inv]

/-! ### The Maurer–Cartan equation -/

/-- The derivative $`d/dt` of currents is the derivative of Laurent-valued tangent vectors. -/
@[simp]
theorem tangentScalarExtensionEquiv_vectorFieldDerivation_one (u : C) :
    e (vectorFieldDerivation R 𝔤 1 u) =
      (relativeLaurentSeriesDerivation R R).tangentDeriv (e u) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul f x =>
    -- The constant tangent vector `1 ⊗ x` has scalar values, which `d/dt` kills.
    have hx : (relativeLaurentSeriesDerivation R R).tangentDeriv
        (Derivation.mapValue (A := H) (Algebra.ofId R R⸨X⸩)
          (Derivation.cotangentLinearEquiv (R := R) (A := H) (B := R) x)) = 0 := by
      ext a
      apply (Bialgebra.CounitAlgebra.algEquivSelf R H R⸨X⸩).injective
      rw [Derivation.algEquivSelf_tangentDeriv_apply, ← Derivation.mapValueLinear_toLinearMap,
        Derivation.algEquivSelf_mapValueLinear_apply, AlgHom.toLinearMap_apply, Algebra.ofId_apply,
        Derivation.map_algebraMap, zero_apply, map_zero]
    rw [vectorFieldDerivation_tmul, one_mul, Derivation.tangentScalarExtensionEquiv_tmul,
      Derivation.tangentScalarExtensionEquiv_tmul, Derivation.tangentDeriv_smul, hx, smul_zero,
      add_zero, relativeLaurentSeriesDerivation_apply]

/-- *The Maurer–Cartan equation* for the adjoint action of a loop on currents:
$`\frac{d}{dt}(\operatorname{Ad}(g)(u)) = \operatorname{Ad}(g)(\frac{d}{dt} u) + [\operatorname{dlog}(g), \operatorname{Ad}(g)(u)]`.
-/
theorem vectorFieldDerivation_one_loopAdjoint (g : WithConv (H →ₐ[R] R⸨X⸩)) (u : C) :
    vectorFieldDerivation R 𝔤 1 (loopAdjoint R H g u) =
      loopAdjoint R H g (vectorFieldDerivation R 𝔤 1 u) +
        ⁅loopLogDeriv R H g, loopAdjoint R H g u⁆ := by
  apply (e).injective
  rw [tangentScalarExtensionEquiv_vectorFieldDerivation_one, map_add,
    Derivation.tangentScalarExtensionEquiv_bracket,
    tangentScalarExtensionEquiv_loopAdjoint, tangentScalarExtensionEquiv_loopAdjoint,
    tangentScalarExtensionEquiv_loopLogDeriv,
    tangentScalarExtensionEquiv_vectorFieldDerivation_one, Derivation.tangentDeriv_adDerivation]

/-! ### Loops preserving a form -/

variable (R H) in
/-- The loops $`g \in G(R(\!(t)\!))` whose adjoint action preserves the $`R(\!(t)\!)`-bilinear
extension of a bilinear form {lean}`Φ` on $`\mathfrak{g}`. -/
def loopFormStabilizer (Φ : LinearMap.BilinForm R 𝔤) : Subgroup (WithConv (H →ₐ[R] R⸨X⸩)) where
  carrier := {g | (LinearMap.BilinForm.baseChange R⸨X⸩ Φ).IsOrthogonal (loopAdjoint R H g)}
  one_mem' u v := by rw [loopAdjoint_one_apply, loopAdjoint_one_apply]
  mul_mem' {g h} hg hh u v := by
    rw [loopAdjoint_mul_apply, loopAdjoint_mul_apply]
    exact (hg _ _).trans (hh u v)
  inv_mem' {g} hg u v := by
    have h := hg (loopAdjoint R H g⁻¹ u) (loopAdjoint R H g⁻¹ v)
    rwa [loopAdjoint_loopAdjoint_inv_apply, loopAdjoint_loopAdjoint_inv_apply, eq_comm] at h

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
variable {Φ : LinearMap.BilinForm R (Module.Dual R (Bialgebra.CotangentSpace R H))}

/-- Membership in {name}`TauCeti.CurrentAlgebra.loopFormStabilizer`. -/
@[simp]
theorem mem_loopFormStabilizer_iff {g : WithConv (H →ₐ[R] R⸨X⸩)} :
    g ∈ loopFormStabilizer R H Φ ↔
      (LinearMap.BilinForm.baseChange R⸨X⸩ Φ).IsOrthogonal (loopAdjoint R H g) :=
  Iff.rfl

/-- For a commutative group every loop preserves every form. -/
@[simp]
theorem loopFormStabilizer_eq_top_of_isCocomm [Coalgebra.IsCocomm R H] :
    loopFormStabilizer R H Φ = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun g u v ↦ by
    rw [loopAdjoint_eq_one_of_isCocomm, LieEquiv.one_eq_refl, LieEquiv.refl_apply,
      LieEquiv.refl_apply]

/-- A loop preserving {lean}`Φ` preserves the residue product pairing. -/
theorem residueProductPairing_loopAdjoint {g : WithConv (H →ₐ[R] R⸨X⸩)}
    (hg : g ∈ loopFormStabilizer R H Φ) (u v : C) :
    residueProductPairing R 𝔤 Φ (loopAdjoint R H g u) (loopAdjoint R H g v) =
      residueProductPairing R 𝔤 Φ u v := by
  rw [residueProductPairing_apply_eq_coeff_baseChange,
    residueProductPairing_apply_eq_coeff_baseChange, mem_loopFormStabilizer_iff.1 hg u v]

/-- *Loops are Maurer–Cartan pairs.* The adjoint action of a loop preserving {lean}`Φ` and its
logarithmic derivative form a Maurer–Cartan pair for {lean}`Φ`. -/
theorem isMaurerCartanPair_loopAdjoint {g : WithConv (H →ₐ[R] R⸨X⸩)}
    (hg : g ∈ loopFormStabilizer R H Φ) :
    IsMaurerCartanPair Φ (loopAdjoint R H g) (loopLogDeriv R H g) where
  residueProductPairing_map_map := residueProductPairing_loopAdjoint hg
  vectorFieldDerivation_one_apply := vectorFieldDerivation_one_loopAdjoint g

/-- The central correction in terms of the left logarithmic derivative
$`g^{-1}(dg) = -\operatorname{dlog}(g^{-1})`:
$`\operatorname{Res}\,\Phi(\operatorname{dlog}(g), \operatorname{Ad}(g)(u)) = \operatorname{Res}\,\Phi(g^{-1}(dg), u)`.
-/
theorem residueProductPairing_loopLogDeriv_loopAdjoint {g : WithConv (H →ₐ[R] R⸨X⸩)}
    (hg : g ∈ loopFormStabilizer R H Φ) (u : C) :
    residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) (loopAdjoint R H g u) =
      residueProductPairing R 𝔤 Φ (-loopLogDeriv R H g⁻¹) u := by
  rw [loopLogDeriv_inv, neg_neg, ← residueProductPairing_loopAdjoint (inv_mem hg),
    loopAdjoint_inv_apply_loopAdjoint]

/-! ### The affine action on the residue central extension -/

variable (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R H))) (hΦs : Φ.IsSymm)

local notation "EΦ" => LieAlgebra.ofTwoCocycle (twoCocycleOfBilinear R 𝔤 Φ hΦ hΦs)

/-- *The affine action of the loop group.* A loop $`g` preserving an invariant symmetric form
{lean}`Φ` acts on the residue central extension
$`\hat{\mathfrak{g}} = \mathfrak{g}(\!(t)\!) \oplus R K` by the Lie automorphism
$`u + a K \mapsto \operatorname{Ad}(g)(u) + (a - \operatorname{Res}\,\Phi(\operatorname{dlog}(g), \operatorname{Ad}(g)(u))) K`,
the lift of the Maurer–Cartan pair $`(\operatorname{Ad}(g), \operatorname{dlog}(g))`. -/
def loopLift : loopFormStabilizer R H Φ →* (EΦ ≃ₗ⁅R⁆ EΦ) where
  toFun g := maurerCartanLiftEquiv hΦ hΦs (isMaurerCartanPair_loopAdjoint g.property)
  map_one' := (maurerCartanLiftEquiv_congr hΦ hΦs _ IsMaurerCartanPair.one (map_one _)
    loopLogDeriv_one).trans (maurerCartanLiftEquiv_one hΦ hΦs)
  map_mul' g h := (maurerCartanLiftEquiv_congr hΦ hΦs _
    ((isMaurerCartanPair_loopAdjoint g.property).mul (isMaurerCartanPair_loopAdjoint h.property))
    (map_mul _ _ _) (loopLogDeriv_mul _ _)).trans (maurerCartanLiftEquiv_mul hΦ hΦs _ _)

/-- The affine action of a loop is the lift of its Maurer–Cartan pair. -/
theorem loopLift_apply (g : loopFormStabilizer R H Φ) :
    loopLift hΦ hΦs g = maurerCartanLiftEquiv hΦ hΦs (isMaurerCartanPair_loopAdjoint g.property) :=
  (rfl)

/-- *The affine action in product coordinates*:
$`g \cdot (u + a K) = \operatorname{Ad}(g)(u) + (a - \operatorname{Res}\,\Phi(\operatorname{dlog}(g), \operatorname{Ad}(g)(u))) K`.
-/
@[simp]
theorem loopLift_ofProd (g : loopFormStabilizer R H Φ) (u : C) (a : TrivialLieModule R C R) :
    loopLift hΦ hΦs g (ofProd _ (u, a)) =
      ofProd _ (loopAdjoint R H g u, a + (TrivialLieModule.equiv R C R).symm
        (-residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) (loopAdjoint R H g u))) := by
  rw [loopLift_apply, maurerCartanLiftEquiv_ofProd]

/-- The affine action of a loop lies over its adjoint action on currents. -/
theorem proj_loopLift (g : loopFormStabilizer R H Φ) (v : EΦ) :
    ofTwoCocycle.proj _ (loopLift hΦ hΦs g v) = loopAdjoint R H g (ofTwoCocycle.proj _ v) :=
  proj_maurerCartanLiftEquiv ..

/-- The affine action of a loop fixes the central element $`K`. -/
@[simp]
theorem loopLift_centralElement (g : loopFormStabilizer R H Φ) :
    loopLift hΦ hΦs g (centralElement _) = centralElement _ :=
  maurerCartanLiftEquiv_centralElement ..

/-- *Spectral flow.* For a commutative group the affine action of a loop fixes the currents up to
the central shift
$`u + a K \mapsto u + (a - \operatorname{Res}\,\Phi(\operatorname{dlog}(g), u)) K`. -/
theorem loopLift_ofProd_of_isCocomm [Coalgebra.IsCocomm R H] (g : loopFormStabilizer R H Φ)
    (u : C) (a : TrivialLieModule R C R) :
    loopLift hΦ hΦs g (ofProd _ (u, a)) =
      ofProd _ (u, a + (TrivialLieModule.equiv R C R).symm
        (-residueProductPairing R 𝔤 Φ (loopLogDeriv R H g) u)) := by
  simp [loopAdjoint_eq_one_of_isCocomm, LieEquiv.one_eq_refl]

end TauCeti.CurrentAlgebra
