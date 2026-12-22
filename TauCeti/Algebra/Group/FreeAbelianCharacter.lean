/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.Int.Cast.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Characters of a free abelian group

The free abelian group on an index type $`\sigma` is modelled as
{forward_lean}`Multiplicative (σ →₀ ℤ)`: its underlying additive group {forward_lean}`σ →₀ ℤ` is the
free $`\mathbb{Z}`-module on $`\sigma`. This file records its universal property in the form most
useful for the functor of points of a split torus: a homomorphism from
{forward_lean}`Multiplicative (σ →₀ ℤ)` to a commutative group $`M` is the same data as a family
$`\sigma \to M`, naturally and multiplicatively.

The equivalence sends a homomorphism $`\chi` to its values
$`i \mapsto \chi(\operatorname{ofAdd}(\operatorname{single}(i, 1)))` on the standard generators, and
a family $`c : \sigma \to M` to the unique homomorphism extending it. This is the many-generator
version of Mathlib's
{lean}`(zpowersHom : (M : Type) → [Group M] → M ≃ (Multiplicative ℤ →* M))` (the case of one
generator).

## Main definitions

* {forward}`TauCeti.freeAbelianCharEquiv`: the multiplicative equivalence between homomorphisms from
  {forward_lean}`Multiplicative (σ →₀ ℤ)` to $`M` and families $`\sigma \to M`.

## References

The construction reuses Mathlib's group-algebra-free toolkit: the {name}`Finsupp.liftAddHom`
universal property of {forward_lean}`σ →₀ ℤ`, the $`\mathbb{Z}`-power homomorphism
{name}`zmultiplesHom`, and the type-tag adjunction {name}`AddMonoidHom.toMultiplicativeLeft` from
{module}`Mathlib.Algebra.Group.TypeTags.Hom`.

The additive shadow of this equivalence is the $`R = \mathbb{Z}` case of Mathlib's
{name (scope := "Mathlib.LinearAlgebra.Finsupp.LSum")}`Finsupp.lift`, the additive equivalence
$`(\sigma \to M) \simeq_{+} ((\sigma \to_0 \mathbb{Z}) \to_{\ell}[\mathbb{Z}] M)`, transported
across {name (scope := "Mathlib.Algebra.Module.Equiv.Basic")}`addMonoidHomLequivInt` and the
{name}`Multiplicative`/{name}`Additive` type-tag adjunctions. We build it directly from the same
underlying pieces ({name}`Finsupp.liftAddHom` and {name}`zmultiplesHom`) rather than transporting
that chain of isomorphisms so that the forward map is _definitionally_ generator evaluation
$`\chi \mapsto (i \mapsto \chi(\operatorname{ofAdd}(\operatorname{single}(i, 1))))`. That keeps
{forward (full := TauCeti.freeAbelianCharEquiv_apply)}`freeAbelianCharEquiv_apply`,
{name (full := MulEquiv.map_mul')}`map_mul'`, and
{forward (full := TauCeti.freeAbelianCharEquiv_comp)}`freeAbelianCharEquiv_comp` true by
{name}`rfl`; a transported equivalence would route every evaluation through the composite transport
maps and lose that defeq.
-/

public section

namespace MonoidHom

variable {σ : Type*}

/-- A homomorphism from finitely supported integer exponents is determined by its values on the
standard generators. -/
@[ext]
theorem ext_finsupp_mint {N : Type*} [Monoid N] ⦃f g : Multiplicative (σ →₀ ℤ) →* N⦄
    (h : ∀ i, f (Multiplicative.ofAdd (Finsupp.single i 1)) =
      g (Multiplicative.ofAdd (Finsupp.single i 1))) : f = g :=
  Finsupp.mulHom_ext' fun i => MonoidHom.ext_mint (h i)

/-- Replace the value of a free abelian character on the generator indexed by {lean}`i` with
{lean}`m`, leaving its other generator values unchanged. -/
noncomputable def updateFinsuppGenerator {M : Type*} [CommGroup M]
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) (m : M) :
    Multiplicative (σ →₀ ℤ) →* M :=
  χ.comp (Finsupp.eraseAddHom i).toMultiplicative *
    (zpowersHom M m).comp (FunLike.evalAddMonoidHom (σ →₀ ℤ) i).toMultiplicative

/-- Evaluate the updated character by separating the exponent of the changed generator. -/
@[simp]
theorem updateFinsuppGenerator_apply {M : Type*} [CommGroup M]
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) (m : M) (a : σ →₀ ℤ) :
    χ.updateFinsuppGenerator i m (Multiplicative.ofAdd a) =
      χ (Multiplicative.ofAdd (a.erase i)) * m ^ a i := by
  simp [updateFinsuppGenerator, zpowersHom_apply, Finsupp.eraseAddHom, FunLike.evalAddMonoidHom]

end MonoidHom

namespace TauCeti

variable {σ : Type*} {M : Type*} [CommGroup M]

/-- The universal property of the free abelian group {lean}`Multiplicative (σ →₀ ℤ)`: a homomorphism
to a commutative group {lean}`M` is the same data as a family $`\sigma \to M`. The forward map reads
off the values on the standard generators $`\operatorname{ofAdd}(\operatorname{single}(i, 1))`; the
inverse extends a family to the unique homomorphism through {name}`Finsupp.liftAddHom` and the
$`\mathbb{Z}`-power homomorphism. -/
noncomputable def freeAbelianCharEquiv : (Multiplicative (σ →₀ ℤ) →* M) ≃* (σ → M) where
  toFun χ i := χ (Multiplicative.ofAdd (Finsupp.single i 1))
  invFun c := AddMonoidHom.toMultiplicativeLeft
    (Finsupp.liftAddHom fun i => (zmultiplesHom (Additive M)) (Additive.ofMul (c i)))
  map_mul' _ _ := rfl
  right_inv c := by ext; simp
  left_inv χ := by ext; simp

/-- The forward direction of {name}`freeAbelianCharEquiv` evaluates a character on the standard
generator indexed by {lean}`i`. -/
@[simp]
theorem freeAbelianCharEquiv_apply (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) :
    freeAbelianCharEquiv χ i = χ (Multiplicative.ofAdd (Finsupp.single i 1)) :=
  (rfl)

/-- The inverse of {name}`freeAbelianCharEquiv` sends the standard generator indexed by {lean}`i` to
the chosen coordinate {lean}`c i`. -/
theorem freeAbelianCharEquiv_symm_apply_ofAdd_single (c : σ → M) (i : σ) :
    (freeAbelianCharEquiv (M := M)).symm c (Multiplicative.ofAdd (Finsupp.single i 1)) = c i := by
  rw [← freeAbelianCharEquiv_apply, MulEquiv.apply_symm_apply]

/-- The inverse of {name}`freeAbelianCharEquiv` evaluates an arbitrary finitely supported integer
combination as the corresponding product of powers of the chosen coordinates. -/
@[simp]
theorem freeAbelianCharEquiv_symm_apply_ofAdd (c : σ → M) (m : σ →₀ ℤ) :
    (freeAbelianCharEquiv (M := M)).symm c (Multiplicative.ofAdd m) =
      m.prod fun i n => c i ^ n := by
  simp [freeAbelianCharEquiv, Finsupp.prod, Finsupp.sum]

/-- Reading off generator values is natural in the target group: post-composing with a
homomorphism {lean}`ψ : M →* N` commutes with {name}`freeAbelianCharEquiv`. -/
theorem freeAbelianCharEquiv_comp {N : Type*} [CommGroup N] (ψ : M →* N)
    (χ : Multiplicative (σ →₀ ℤ) →* M) (i : σ) :
    freeAbelianCharEquiv (ψ.comp χ) i = ψ (freeAbelianCharEquiv χ i) :=
  (rfl)

end TauCeti
