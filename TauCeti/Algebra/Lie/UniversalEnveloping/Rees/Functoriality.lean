/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Functoriality
public import TauCeti.Algebra.Lie.UniversalEnveloping.Rees.Basic
import TauCeti.RingTheory.Ideal.Quotient.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Functoriality of the PBW Rees algebra

Every homomorphism $`f \colon L \to M` of Lie algebras over a commutative ring $`R` induces an
enveloping-algebra homomorphism {name}`TauCeti.UniversalEnvelopingAlgebra.map` applied to $`R` and
$`f` that preserves PBW filtration degree
({name (full := TauCeti.UniversalEnvelopingAlgebra.map_mem_pbwFiltration)}`map_mem_pbwFiltration`).
Coefficientwise application on $`U(L)[X]` therefore restricts to an $`R[X]`-algebra homomorphism

$`\operatorname{reesMap}(R, f)`, an $`R[X]`-algebra homomorphism from
$`\operatorname{reesAlgebra}(R, L)` to $`\operatorname{reesAlgebra}(R, M)`

fixing the central parameter
{forward_lean (ns := TauCeti.UniversalEnvelopingAlgebra)}`reesParameter` and sending
$`\operatorname{reesGenerator}(R, L, x)` to $`\operatorname{reesGenerator}(R, M, f(x))`. Because
{forward_lean (ns := TauCeti.UniversalEnvelopingAlgebra)}`reesParameter` and the range of
$`\operatorname{reesGenerator}(R, L)` generate $`\operatorname{reesAlgebra}(R, L)` over $`R`
({name (full := TauCeti.UniversalEnvelopingAlgebra.adjoin_reesParameter_union_range_reesGenerator)}`adjoin_reesParameter_union_range_reesGenerator`),
and the range of $`\operatorname{reesGenerator}(R, L)` alone generates it over $`R[X]`
({name (full := TauCeti.UniversalEnvelopingAlgebra.adjoin_range_reesGenerator)}`adjoin_range_reesGenerator`),
homomorphisms out of $`\operatorname{reesAlgebra}(R, L)` are determined by their values on these
generators.

From these extensionality principles follow functoriality
({forward (full := TauCeti.UniversalEnvelopingAlgebra.reesMap_id)}`reesMap_id`,
{forward (full := TauCeti.UniversalEnvelopingAlgebra.reesMap_comp)}`reesMap_comp`), the induced
equivalence {forward (full := TauCeti.UniversalEnvelopingAlgebra.reesMapEquiv)}`reesMapEquiv` for a
Lie isomorphism, induced maps on parameter-specialization quotients
{forward (full := TauCeti.UniversalEnvelopingAlgebra.reesQuotientMap)}`reesQuotientMap` modulo
$`t - a`, and compatibility with scalar evaluation
{name (full := TauCeti.coeffSubalgebra.eval)}`coeffSubalgebra.eval`.

## Main definitions

* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesMap`: the $`R[X]`-algebra homomorphism of PBW
  Rees algebras induced by a Lie algebra homomorphism.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesMapEquiv`: the $`R[X]`-algebra isomorphism
  induced by a Lie algebra equivalence.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesQuotientMap`: the $`R`-algebra homomorphism on
  quotients by $`\operatorname{reesParameter} - \operatorname{algebraMap}(a)` induced by a Lie
  algebra homomorphism.

## Main results

* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesMap_reesParameter`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesMap_reesGenerator`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesMap_id`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesMap_comp`.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.reesQuotientMap_mk`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesQuotientMap_id`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.reesQuotientMap_comp`: functoriality on parameter
  quotients.
* {forward}`TauCeti.UniversalEnvelopingAlgebra.eval_comp_reesMap`,
  {forward}`TauCeti.UniversalEnvelopingAlgebra.eval_reesMap`: naturality of scalar evaluations.

## References

* J. Dixmier, _Enveloping Algebras_, §2.3, for filtered homomorphisms of enveloping algebras and
  their Rees algebras.
-/

public section

open Polynomial

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w x

section Functoriality

variable (R : Type u) [CommRing R]
variable {L : Type v} {M : Type w} {N : Type x}
variable [LieRing L] [LieAlgebra R L]
variable [LieRing M] [LieAlgebra R M]
variable [LieRing N] [LieAlgebra R N]

/-- The $`R[X]`-algebra homomorphism of PBW Rees algebras induced by a Lie algebra homomorphism
{lean}`f : L →ₗ⁅R⁆ M`, acting coefficientwise via
{lean}`TauCeti.UniversalEnvelopingAlgebra.map R f`. -/
noncomputable def reesMap (f : L →ₗ⁅R⁆ M) : reesAlgebra R L →ₐ[R[X]] reesAlgebra R M :=
  coeffSubalgebra.mapPolynomialAlgHom (pbwFiltration R L) (pbwFiltration R M) (map R f)
    (fun _ _ hb ↦ map_mem_pbwFiltration R f hb)
    (one_mem_pbwFiltration R L 1) (one_mem_pbwFiltration R M 1)

@[simp]
theorem coe_reesMap (f : L →ₗ⁅R⁆ M) (p : reesAlgebra R L) :
    (reesMap R f p : Polynomial (_root_.UniversalEnvelopingAlgebra R M)) =
      (p : Polynomial (_root_.UniversalEnvelopingAlgebra R L)).map (map R f) := by
  simp [reesMap]

/-- {lean}`reesMap R f` fixes the central parameter {name}`reesParameter`. -/
@[simp]
theorem reesMap_reesParameter (f : L →ₗ⁅R⁆ M) :
    reesMap R f (reesParameter R L) = reesParameter R M := by
  simp [reesMap]

/-- {lean}`reesMap R f` maps {lean}`reesGenerator R L x` to {lean}`reesGenerator R M (f x)`. -/
@[simp]
theorem reesMap_reesGenerator (f : L →ₗ⁅R⁆ M) (x : L) :
    reesMap R f (reesGenerator R L x) = reesGenerator R M (f x) := by
  apply Subtype.ext
  simp

/-- {name (full := TauCeti.UniversalEnvelopingAlgebra.reesMap)}`reesMap` over $`R` sends the
identity Lie homomorphism to the identity $`R[X]`-algebra homomorphism. -/
@[simp]
theorem reesMap_id :
    reesMap R (LieHom.id : L →ₗ⁅R⁆ L) = AlgHom.id R[X] (reesAlgebra R L) := by
  rw [reesMap, ← coeffSubalgebra.mapPolynomialAlgHom_id (pbwFiltration R L)
    (fun _ _ hb ↦ hb) (one_mem_pbwFiltration R L 1)]
  exact coeffSubalgebra.mapPolynomialAlgHom_congr (map_id R) _ _ _ _

/-- {name (full := TauCeti.UniversalEnvelopingAlgebra.reesMap)}`reesMap` over $`R` preserves
composition of Lie homomorphisms. -/
@[simp]
theorem reesMap_comp (f : L →ₗ⁅R⁆ M) (g : M →ₗ⁅R⁆ N) :
    reesMap R (g.comp f) = (reesMap R g).comp (reesMap R f) := by
  rw [reesMap, reesMap, reesMap, coeffSubalgebra.mapPolynomialAlgHom_comp]
  exact coeffSubalgebra.mapPolynomialAlgHom_congr (map_comp R f g) _ _ _ _

/-- The $`R[X]`-algebra equivalence of PBW Rees algebras induced by a Lie algebra equivalence. -/
noncomputable def reesMapEquiv (e : L ≃ₗ⁅R⁆ M) : reesAlgebra R L ≃ₐ[R[X]] reesAlgebra R M :=
  AlgEquiv.ofAlgHom (reesMap R e.toLieHom) (reesMap R e.symm.toLieHom)
    (by rw [← reesMap_comp, LieEquiv.comp_symm, reesMap_id])
    (by rw [← reesMap_comp, LieEquiv.symm_comp, reesMap_id])

@[simp]
theorem reesMapEquiv_apply (e : L ≃ₗ⁅R⁆ M) (p : reesAlgebra R L) :
    reesMapEquiv R e p = reesMap R e.toLieHom p :=
  (rfl)

@[simp]
theorem reesMapEquiv_toAlgHom (e : L ≃ₗ⁅R⁆ M) :
    (reesMapEquiv R e : reesAlgebra R L →ₐ[R[X]] reesAlgebra R M) = reesMap R e.toLieHom :=
  (rfl)

@[simp]
theorem reesMapEquiv_symm (e : L ≃ₗ⁅R⁆ M) :
    (reesMapEquiv R e).symm = reesMapEquiv R e.symm :=
  (rfl)

@[simp]
theorem reesMapEquiv_refl :
    reesMapEquiv R (LieEquiv.refl : L ≃ₗ⁅R⁆ L) = AlgEquiv.refl :=
  AlgEquiv.ext fun p ↦ AlgHom.congr_fun (reesMap_id R) p

@[simp]
theorem reesMapEquiv_trans (e : L ≃ₗ⁅R⁆ M) (d : M ≃ₗ⁅R⁆ N) :
    (reesMapEquiv R e).trans (reesMapEquiv R d) = reesMapEquiv R (e.trans d) :=
  AlgEquiv.ext fun p ↦ (AlgHom.congr_fun (reesMap_comp R e.toLieHom d.toLieHom) p).symm

/-- Scalar evaluation at $`r : R` commutes with {name}`reesMap` and the induced enveloping-algebra
map. -/
theorem eval_comp_reesMap (f : L →ₗ⁅R⁆ M) (r : R) :
    (coeffSubalgebra.eval (pbwFiltration R M) r).comp ((reesMap R f).restrictScalars R) =
      (map R f).comp (coeffSubalgebra.eval (pbwFiltration R L) r) :=
  AlgHom.ext fun p ↦ by simp [reesMap]

@[simp]
theorem eval_reesMap (f : L →ₗ⁅R⁆ M) (r : R) (p : reesAlgebra R L) :
    coeffSubalgebra.eval (pbwFiltration R M) r (reesMap R f p) =
      map R f (coeffSubalgebra.eval (pbwFiltration R L) r p) :=
  AlgHom.congr_fun (eval_comp_reesMap R f r) p

/-- The {lean}`R`-algebra map on $`t = a` Rees quotients induced by a Lie algebra homomorphism,
requiring no freeness hypothesis on {lean}`L` or {lean}`M`. -/
noncomputable def reesQuotientMap (a : R) (f : L →ₗ⁅R⁆ M) :
    (reesAlgebra R L ⧸ Ideal.span {reesParameter R L - algebraMap R _ a}) →ₐ[R]
      (reesAlgebra R M ⧸ Ideal.span {reesParameter R M - algebraMap R _ a}) :=
  Ideal.quotientMapₐ (Ideal.span {reesParameter R M - algebraMap R _ a})
    ((reesMap R f).restrictScalars R) <|
    Ideal.span_le.mpr <| by
      rintro p (rfl : p = reesParameter R L - algebraMap R _ a)
      simp

/-- {name}`reesQuotientMap` sends the class of {lean}`p` to the class of {lean}`reesMap R f p`. -/
@[simp]
theorem reesQuotientMap_mk (a : R) (f : L →ₗ⁅R⁆ M) (p : reesAlgebra R L) :
    reesQuotientMap R a f (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (reesMap R f p) :=
  Ideal.quotient_map_mkₐ _ _ _

/-- {name}`reesQuotientMap` preserves the identity Lie homomorphism. -/
@[simp]
theorem reesQuotientMap_id (a : R) :
    reesQuotientMap R a (LieHom.id : L →ₗ⁅R⁆ L) =
      AlgHom.id R (reesAlgebra R L ⧸ Ideal.span {reesParameter R L - algebraMap R _ a}) := by
  refine Ideal.Quotient.algHom_ext R ?_
  ext p
  simp

/-- {name}`reesQuotientMap` preserves composition of Lie homomorphisms. -/
@[simp]
theorem reesQuotientMap_comp (a : R) (f : L →ₗ⁅R⁆ M) (g : M →ₗ⁅R⁆ N) :
    reesQuotientMap R a (g.comp f) =
      (reesQuotientMap R a g).comp (reesQuotientMap R a f) := by
  have hcomp : ((reesMap R g).comp (reesMap R f)).restrictScalars R =
      ((reesMap R g).restrictScalars R).comp ((reesMap R f).restrictScalars R) :=
    AlgHom.ext fun _ ↦ by simp
  simp only [reesQuotientMap, Ideal.quotientMapₐ_comp, reesMap_comp, hcomp]

end Functoriality

end TauCeti.UniversalEnvelopingAlgebra
