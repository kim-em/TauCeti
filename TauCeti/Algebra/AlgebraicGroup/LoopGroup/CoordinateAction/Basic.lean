/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.SemidirectProduct
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.Algebra.AlgebraicGroup.Trivial
import TauCeti.RingTheory.PowerSeries.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of formal coordinate changes on arcs

Let $`H` be an algebra over a commutative semiring $`k` and $`R` a commutative $`k`-algebra. When
$`H` is a commutative Hopf algebra, the convolution points
$`\operatorname{WithConv}(\operatorname{Hom}_{k\text{-alg}}(H, R[\![X]\!]))` are the arcs
$`G(R[\![X]\!])` of $`G = \operatorname{Spec} H`, the positive loop group $`L^+G(R)`. A formal
coordinate $`\varphi \in` {name}`TauCeti.FormalCoordinate` $`R` gives the substitution automorphism
$`\sigma_{\varphi} : f \mapsto f (\varphi)` of $`R[\![X]\!]`, and these compose contravariantly:
$`\sigma_{\varphi} \circ \sigma_{\psi} = \sigma_{\psi \circ \varphi}`. Substituting the inverse
coordinate turns this right action into a left one,

  $`\rho_{\varphi} (g) = \sigma_{\varphi^{-1}} \circ g`,

so that $`\rho_{\varphi \circ \psi} = \rho_{\varphi} \circ \rho_{\psi}` and $`\rho_X = id`. Since
$`\rho_{\varphi}` is post-composition with an algebra automorphism of the coefficients, it is
multiplicative for the convolution product when $`H` is a bialgebra. This file records $`\rho` as a
{name}`MulAction` of {name}`TauCeti.FormalCoordinate` $`R` on the convolution points, and for a
bialgebra as a {name}`MulDistribMulAction`, an action by monoid automorphisms of the convolution
monoid. When $`H` is a Hopf algebra the convolution monoid is a group, Mathlib's
{name}`MulDistribMulAction.toMulAut` makes each $`\rho_{\varphi}` a group automorphism, and the
semidirect product
$`\operatorname{WithConv}(\operatorname{Hom}_{k\text{-alg}}(H, R[\![X]\!])) \rtimes \operatorname{FormalCoordinate}(R)`,
the group $`G(R[\![X]\!]) \rtimes \operatorname{FormalCoordinate}(R)` for a commutative Hopf algebra
$`H`, has the multiplication $`(g, \varphi) (h, \psi) = (g \rho_{\varphi} (h), \varphi \circ \psi)`.

The action is natural in the coefficient algebra $`R`, along {name}`PowerSeries.mapAlgHom` $`f` on
arcs and {name}`TauCeti.FormalCoordinate.map` $`f` on coordinates, and in the bialgebra $`H`, along
pre-composition with bialgebra maps. Substitution of a series of zero constant coefficient preserves
divisibility by $`X^N`, so $`\rho_{\varphi}` maps each congruence subgroup
$`K_N(R) = \ker(G(R[\![X]\!]) \to G(R[\![X]\!] / (X^N)))` onto itself. Substitution is $`R`-linear,
so the constant arcs, the images of $`G(R)`, are fixed.

For the additive group $`\rho_{\varphi}` is $`f \mapsto f (\varphi^{-1})` on
$`\mathbb{G}_a(R[\![X]\!]) = R[\![X]\!]`, and for the multiplicative group it is the same
substitution on units. For instance the homothety $`\varphi = a X` sends the point $`1 + X` of
$`\mathbb{G}_m` to $`1 + a^{-1} X`.

## Main declarations

* {forward}`TauCeti.FormalCoordinate.instMulActionWithConv`: the action
  $`\varphi \cdot g = \sigma_{\varphi^{-1}} \circ g` of formal coordinates on convolution points
  $`\operatorname{WithConv}(\operatorname{Hom}_{k\text{-alg}}(H, R[\![X]\!]))` for any $`k`-algebra
  $`H`, with {forward}`TauCeti.FormalCoordinate.ofConv_smul_apply`.
* {forward}`TauCeti.FormalCoordinate.instMulDistribMulActionWithConv`: for a bialgebra the action is
  by monoid automorphisms, with {forward}`TauCeti.FormalCoordinate.smul_def`.
* {forward}`TauCeti.FormalCoordinate.mapValue_mapAlgHom_smul`: naturality in the coefficient
  algebra.
* {forward}`TauCeti.FormalCoordinate.mapDomain_smul`: naturality in the bialgebra.
* {forward}`TauCeti.FormalCoordinate.smul_mem_congruenceSubgroup_span_X_pow_iff` and
  {forward}`TauCeti.FormalCoordinate.smul_congruenceSubgroup_span_X_pow`: the action maps each
  congruence subgroup $`K_N(R)` onto itself.
* {forward}`TauCeti.FormalCoordinate.smul_toConv_toAlgHom_comp`: constant arcs are fixed.
* {forward}`TauCeti.FormalCoordinate.toAdd_gaPointsMulEquiv_smul` and
  {forward}`TauCeti.FormalCoordinate.pointsMulEquiv_smul`: the action for $`\mathbb{G}_a` and
  $`\mathbb{G}_m`.

## References

* E. Frenkel, _Langlands correspondence for loop groups_, Cambridge University Press (2007),
  §1.3.1 for the loop group and its congruence subgroups, §§3.5.3–3.5.4 for the group of
  coordinate changes.
-/

public section

open PowerSeries WithConv
open scoped Pointwise LaurentPolynomial

namespace TauCeti

namespace FormalCoordinate

variable {k H R : Type*} [CommSemiring k] [CommRing R] [Algebra k R]

section Algebra

variable [Semiring H] [Algebra k H]

/-- A formal coordinate $`\varphi` acts on the convolution points {lean}`WithConv (H →ₐ[k] R⟦X⟧)` by
post-composition with the substitution automorphism
$`\sigma_{\varphi^{-1}} : f \mapsto f (\varphi^{-1})` of the coefficients. -/
noncomputable instance instSMulWithConv : SMul (FormalCoordinate R) (WithConv (H →ₐ[k] R⟦X⟧)) where
  smul φ g := toConv ((φ⁻¹.substAlgEquiv.toAlgHom.restrictScalars k).comp g.ofConv)

/-- The point $`\varphi \cdot g` takes the value $`g (h) (\varphi^{-1})` at {lean}`h`. -/
@[simp]
theorem ofConv_smul_apply (φ : FormalCoordinate R) (g : WithConv (H →ₐ[k] R⟦X⟧)) (h : H) :
    (φ • g).ofConv h = (g.ofConv h).subst φ⁻¹.toPowerSeries :=
  substAlgEquiv_apply φ⁻¹ (g.ofConv h)

/-- Formal coordinates act on the convolution points {lean}`WithConv (H →ₐ[k] R⟦X⟧)` on the left:
$`\rho_{\varphi} (g) = \sigma_{\varphi^{-1}} \circ g` satisfies
$`\rho_{\varphi \circ \psi} = \rho_{\varphi} \circ \rho_{\psi}` because substitution reverses
composition. -/
noncomputable instance instMulActionWithConv :
    MulAction (FormalCoordinate R) (WithConv (H →ₐ[k] R⟦X⟧)) where
  one_smul g := ofConv_injective <| _root_.AlgHom.ext fun h ↦ by simp
  mul_smul φ ψ g := ofConv_injective <| _root_.AlgHom.ext fun h ↦ by
    rw [ofConv_smul_apply, ofConv_smul_apply, ofConv_smul_apply, subst_subst, mul_inv_rev]

/-- Coordinate changes fix the constant points, the composites $`H \to R \to R[\![X]\!]` of
$`k`-algebra maps, made of points {lean}`x : H →ₐ[k] R` with the inclusion of constant series.
The constant point is written as {lean}`toConv ((IsScalarTower.toAlgHom k R R⟦X⟧).comp x)`, the
simp-normal form of {name}`AlgHom.mapValue` applied to {lean}`IsScalarTower.toAlgHom k R R⟦X⟧`
and {lean}`toConv x` when {lean}`H` is a bialgebra. -/
@[simp]
theorem smul_toConv_toAlgHom_comp (φ : FormalCoordinate R) (x : H →ₐ[k] R) :
    φ • toConv ((IsScalarTower.toAlgHom k R R⟦X⟧).comp x) =
      toConv ((IsScalarTower.toAlgHom k R R⟦X⟧).comp x) := by
  refine ofConv_injective <| _root_.AlgHom.ext fun h ↦ ?_
  simp only [ofConv_smul_apply, _root_.AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    ← substAlgEquiv_apply, AlgEquiv.commutes]

end Algebra

section Bialgebra

variable [Semiring H] [Bialgebra k H]

/-- The action of {lean}`φ` on arcs is {name}`AlgHom.mapValue` of the substitution automorphism of
$`\varphi^{-1}`. -/
theorem smul_def (φ : FormalCoordinate R) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    φ • g = AlgHom.mapValue (φ⁻¹.substAlgEquiv.toAlgHom.restrictScalars k) g :=
  (AlgHom.mapValue_apply _ g).symm

/-- For a bialgebra {lean}`H`, formal coordinates act on the convolution monoid
{lean}`WithConv (H →ₐ[k] R⟦X⟧)` by monoid automorphisms, since each $`\rho_{\varphi}` is
{name}`AlgHom.mapValue` of an algebra automorphism. -/
noncomputable instance instMulDistribMulActionWithConv :
    MulDistribMulAction (FormalCoordinate R) (WithConv (H →ₐ[k] R⟦X⟧)) where
  smul_mul φ g g' := by simp only [smul_def, map_mul]
  smul_one φ := by simp only [smul_def, map_one]

/-- The action on arcs is natural in the coefficient algebra: changing coefficients along
{lean}`f : R →ₐ[k] S` carries $`\varphi \cdot g` to {lean}`map (f : R →+* S) φ` acting on $`g'`,
where $`g'` is the base-changed arc. -/
theorem mapValue_mapAlgHom_smul {S : Type*} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (φ : FormalCoordinate R) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    AlgHom.mapValue (mapAlgHom f) (φ • g) =
      map (f : R →+* S) φ • AlgHom.mapValue (mapAlgHom f) g := by
  refine ofConv_injective <| _root_.AlgHom.ext fun h ↦ ?_
  simp only [AlgHom.mapValue_apply, ofConv_toConv, _root_.AlgHom.comp_apply, mapAlgHom_apply,
    ofConv_smul_apply, ← map_inv, toPowerSeries_map]
  -- `PowerSeries.map` is by definition `MvPowerSeries.map` over `Unit`, the form in which
  -- Mathlib states `PowerSeries.map_subst`
  exact map_subst φ⁻¹.hasSubst _

/-- The action on arcs is natural in the bialgebra: pre-composition with a bialgebra map
commutes with every $`\rho_{\varphi}`. -/
theorem mapDomain_smul {H' : Type*} [Semiring H'] [Bialgebra k H'] (ψ : H' →ₐc[k] H)
    (φ : FormalCoordinate R) (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    BialgHom.mapDomain ψ (φ • g) = φ • BialgHom.mapDomain ψ g := by
  rw [smul_def, smul_def, ← MonoidHom.comp_apply, BialgHom.mapValue_mapDomain,
    MonoidHom.comp_apply]

end Bialgebra

section HopfAlgebra

variable [Semiring H] [HopfAlgebra k H]

/-- Coordinate changes preserve the congruence subgroups $`K_N(R)` of arcs trivial modulo
$`X^N`. -/
theorem smul_mem_congruenceSubgroup_span_X_pow {N : ℕ} (φ : FormalCoordinate R)
    {g : WithConv (H →ₐ[k] R⟦X⟧)}
    (hg : g ∈ HopfAlgebra.congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N})) :
    φ • g ∈ HopfAlgebra.congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N}) := by
  rw [smul_def]
  refine HopfAlgebra.congruenceSubgroup_le_comap_mapValue _ (fun f hf ↦ ?_) hg
  rw [Ideal.mem_span_singleton] at hf
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  simpa using X_pow_dvd_subst φ⁻¹.constantCoeff_toPowerSeries hf

/-- An arc lies in the congruence subgroup $`K_N(R)` exactly when its image under a coordinate
change does. -/
@[simp]
theorem smul_mem_congruenceSubgroup_span_X_pow_iff {N : ℕ} (φ : FormalCoordinate R)
    {g : WithConv (H →ₐ[k] R⟦X⟧)} :
    φ • g ∈ HopfAlgebra.congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N}) ↔
      g ∈ HopfAlgebra.congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N}) :=
  ⟨fun hg ↦ by simpa using smul_mem_congruenceSubgroup_span_X_pow φ⁻¹ hg,
    smul_mem_congruenceSubgroup_span_X_pow φ⟩

/-- Each coordinate change maps the congruence subgroup $`K_N(R)` onto itself. -/
@[simp]
theorem smul_congruenceSubgroup_span_X_pow (N : ℕ) (φ : FormalCoordinate R) :
    φ • HopfAlgebra.congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N}) =
      HopfAlgebra.congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N}) := by
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, smul_mem_congruenceSubgroup_span_X_pow_iff]

/-- In the semidirect product of the arcs by the coordinate changes, built from the action by
`MulDistribMulAction.toMulAut`, multiplication is `(g, φ) (h, ψ) = (g ρ_φ (h), φ ∘ ψ)`. -/
example (g h : WithConv (H →ₐ[k] R⟦X⟧)) (φ ψ : FormalCoordinate R) :
    (⟨g, φ⟩ * ⟨h, ψ⟩ :
        WithConv (H →ₐ[k] R⟦X⟧) ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate R) =
      ⟨g * φ • h, φ * ψ⟩ := by
  ext <;> simp

end HopfAlgebra

section Examples

/-- For the trivial group `Spec k` the action on arcs is trivial. -/
example (φ : FormalCoordinate R) (g : WithConv (k →ₐ[k] R⟦X⟧)) : φ • g = g :=
  (WithConv.convPoint_eq_one _).trans (WithConv.convPoint_eq_one g).symm

/-- For the additive group, $`\rho_{\varphi}` is the substitution $`f \mapsto f (\varphi^{-1})` on
$`\mathbb{G}_a(R[\![X]\!]) = R[\![X]\!]`. -/
theorem toAdd_gaPointsMulEquiv_smul (φ : FormalCoordinate R)
    (g : WithConv (SymmetricAlgebra k k →ₐ[k] R⟦X⟧)) :
    Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv (φ • g)) =
      (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv g)).subst φ⁻¹.toPowerSeries := by
  simp

/-- For the multiplicative group, $`\rho_{\varphi}` is the substitution
$`u \mapsto u (\varphi^{-1})` on $`\mathbb{G}_m(R[\![X]\!]) = R[\![X]\!]^{\times}`. -/
theorem pointsMulEquiv_smul (φ : FormalCoordinate R) (g : WithConv (k[T;T⁻¹] →ₐ[k] R⟦X⟧)) :
    (MultiplicativeGroup.pointsMulEquiv (φ • g) : R⟦X⟧) =
      (MultiplicativeGroup.pointsMulEquiv g : R⟦X⟧).subst φ⁻¹.toPowerSeries := by
  rw [smul_def, MultiplicativeGroup.pointsMulEquiv_mapValue, Units.coe_map]
  simp

/-- For the multiplicative group, the homothety `X ↦ a X` sends the point `1 + X` to
`1 + a⁻¹ X`. -/
example (a : Rˣ) (u : R⟦X⟧ˣ) (hu : (u : R⟦X⟧) = 1 + X) :
    (MultiplicativeGroup.pointsMulEquiv
        (homothety a • (MultiplicativeGroup.pointsMulEquiv (R := k)).symm u) : R⟦X⟧) =
      1 + (↑a⁻¹ : R) • X := by
  rw [pointsMulEquiv_smul, MulEquiv.apply_symm_apply, hu, ← map_inv, toPowerSeries_homothety,
    subst_add (HasSubst.smul_X' _), subst_X (HasSubst.smul_X' _), ← map_one (C (R := R)),
    subst_C]
  simp

end Examples

end FormalCoordinate

end TauCeti
