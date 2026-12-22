/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.FiniteLength
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.YonedaExt.BaerSum
import TauCeti.Algebra.Module.LinearMap.FiniteLength
import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Category.ModuleCat.Quotient
import TauCeti.Algebra.Module.Projective.FinitePresentation
import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Basic
import TauCeti.CategoryTheory.Exact.YonedaExt.Projective
import TauCeti.RingTheory.Artinian.FiniteLength
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite length of $`\operatorname{Ext}^1` of modules

Let $`A` be an algebra over a commutative ring $`R`, and $`f : P_1 \to P_0` a map of $`A`-modules
with $`P_0` projective. The presentation
$`\operatorname{range} f \longrightarrow P_0 \longrightarrow P_0 / \operatorname{range} f` makes
$`\operatorname{Ext}^1(P_0 / \operatorname{range} f, N)` a quotient of
$`\operatorname{Hom}_A(\operatorname{range} f, N)`, which embeds in $`\operatorname{Hom}_A(P_1, N)`.
Hence $`\operatorname{Ext}^1(P_0 / \operatorname{range} f, N)` has finite length over $`R` as soon
as $`P_1` is finitely generated over $`A` and $`N` has finite length over $`R`
({forward}`LinearMap.isFiniteLength_ext1_cokernel`). Neither $`f` nor $`P_1` need be injective or
projective, and $`A` need not be finitely generated over $`R`: for instance $`f` may be
multiplication by $`x` on $`k[x]`, with $`N = k`.

The same holds for Mathlib's derived $`\operatorname{Ext}^1`
({name (scope := "TauCeti.Algebra.Category.ModuleCat.HomCocycle")}`LinearMap.isFiniteLength_ext_cokernel`,
in {module -checked}`TauCeti.Algebra.Category.ModuleCat.HomCocycle`).

Over an Artin algebra, every finitely generated module has such a presentation, so
$`\operatorname{Ext}^1` between finitely generated modules has finite length over the base ring
({forward}`ModuleCat.isFiniteLength_ext1`).

Here $`\operatorname{Ext}^1` is the Yoneda $`\operatorname{Ext}^1` of the abelian exact structure on
{name}`ModuleCat` over $`A`, with the $`R`-linear structure given by the scoped instance
{name}`ModuleCat.Algebra.instLinear` and the other scoped instances of its namespace.

## References

* M. Auslander, I. Reiten, S. O. Smalø, _Representation Theory of Artin Algebras_, Cambridge
  University Press (1995), Section IV.2.
-/

public section

open CategoryTheory TauCeti TauCeti.ExactStructure
open scoped ModuleCat.Algebra

universe u v w t

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]

namespace LinearMap

variable {P₀ P₁ : Type t} [AddCommGroup P₀] [Module A P₀] [Module.Projective A P₀]
  [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]

/-- *$`\operatorname{Ext}^1` of a cokernel has finite length* over the base ring when the source of
the presenting map is finitely generated and the coefficients have finite length over the base ring:
for $`f : P_1 \to P_0` with {lean}`P₀` projective,
$`\operatorname{Ext}^1(P_0 / \operatorname{range} f, N)` is a quotient of
$`\operatorname{Hom}_A(\operatorname{range} f, N) \subseteq \operatorname{Hom}_A(P_1, N)`. -/
theorem isFiniteLength_ext1_cokernel (f : P₁ →ₗ[A] P₀) {N : ModuleCat.{t} A}
    (hN : IsFiniteLength R N) :
    IsFiniteLength R ((ExactStructure.abelian (ModuleCat.{t} A)).Ext1
      (ModuleCat.of A (P₀ ⧸ range f)) N) := by
  let S := (range f).quotientShortComplex
  let e : (ExactStructure.abelian (ModuleCat.{t} A)).Extension S.X₃ S.X₁ :=
    Extension.ofShortExact S (range f).shortExact_quotientShortComplex
  have hP : (ExactStructure.abelian _).isProjective e.obj := by
    simp only [e, Extension.ofShortExact_obj]
    exact (abelian_isProjective_iff _).mpr
      (ModuleCat.projective_of_categoryTheory_projective S.X₂)
  -- `Hom_A(range f, N)` embeds in `Hom_A(P₁, N)`.
  let ι : (S.X₁ ⟶ N) →ₗ[R] (P₁ →ₗ[A] N) :=
    f.rangeRestrict.lcomp R N ∘ₗ (ModuleCat.homLinearEquiv (S := R)).toLinearMap
  have hι : Function.Injective ι :=
    (LinearMap.lcomp_injective_of_surjective (S := R) (N := N) f.rangeRestrict
      f.surjective_rangeRestrict).comp ModuleCat.homLinearEquiv.injective
  exact e.isFiniteLength_ext1_of_isProjective hP R N
    ((isFiniteLength_linearMap P₁ N hN).of_injective hι)

end LinearMap

namespace ModuleCat

variable (R) [IsArtinianRing R] [Module.Finite R A]

/-- *$`\operatorname{Ext}^1` between finitely generated modules over an Artin algebra has finite
length* over the base ring. A finitely generated module is the cokernel of a map between finitely
generated projective modules, to which {name}`LinearMap.isFiniteLength_ext1_cokernel` applies. -/
theorem isFiniteLength_ext1 [Small.{w} A] (M N : ModuleCat.{w} A) [Module.Finite A M]
    [Module.Finite A N] :
    IsFiniteLength R ((ExactStructure.abelian (ModuleCat.{w} A)).Ext1 M N) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite R A
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  let P := FiniteProjectivePresentation.ofFinitePresentation (M := M)
  let c : M ≅ ModuleCat.of A (P.P₀ ⧸ LinearMap.range P.p) :=
    (P.exact.linearEquivOfSurjective P.surjective).toModuleIso.symm
  exact (Ext1.pullbackLinearEquiv R c).isFiniteLength
    (P.p.isFiniteLength_ext1_cokernel (isFiniteLength_of_finite_trans R A N))

end ModuleCat
