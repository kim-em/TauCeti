/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Equivalence
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Cokernel.Singularity
public import TauCeti.CategoryTheory.Triangulated.Equivalence
public import TauCeti.RingTheory.Flat.NonZeroDivisors
public import TauCeti.RingTheory.KrullDimension.FiniteType
import scripts.DocRoles

set_option doc.verso true

/-!
# Hypersurface singularity equivalences and Orlov's theorem for matrix factorizations

Let $`w` be a non-zero-divisor of a commutative Noetherian ring $`S` and put $`R = S/(w)`. Reducing
a finite-projective matrix factorization of $`w` modulo $`w` and placing the cokernel of its
even-to-odd differential in degree zero defines a fully faithful triangle functor
$`\operatorname{quotientSingularityCokernel} : \operatorname{HMF}(S,w) \to D_{sg}(\operatorname{mod}\text{-}R)`
factoring as
{name (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientGorensteinProjectiveStableCokernel)}`quotientGorensteinProjectiveStableCokernel`
followed by
{name (full := TauCeti.GorensteinProjectiveModuleCat.toSingularityCategory)}`GorensteinProjectiveModuleCat.toSingularityCategory`
for $`R`
({name (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientGorensteinProjectiveStableCokernel_comp_toSingularityCategory)}`HomotopyCategory.quotientGorensteinProjectiveStableCokernel_comp_toSingularityCategory`).

When $`S` has finite global dimension $`\le d`, every $`d`-th projective syzygy in
{name}`FGModuleCat` over $`R` restricts to an $`S`-module of projective dimension at most $`1`
({name}`ModuleCat.hasProjectiveDimensionLE_one_restrictScalars_of_isSyzygy`), hence is
Gorenstein-projective over $`R`
({forward}`FGModuleCat.isGorensteinProjective_quotient_of_isSyzygy`). By the Buchweitz–Chen density
criterion ({name}`CategoryTheory.GorensteinProjective.essSurj_toSingularityCategory_of_isSyzygy`),
Chen's functor
$`\operatorname{stable}(\operatorname{Gproj}\text{-}R) \to D_{sg}(\operatorname{mod}\text{-}R)` is a
triangulated equivalence
({forward}`TauCeti.GorensteinProjectiveModuleCat.singularityEquivalenceQuotient_isTriangulated`),
and so is the composite
$`\operatorname{quotientSingularityCokernel} : \operatorname{HMF}(S,w) \to D_{sg}(\operatorname{mod}\text{-}R)`
({forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientSingularityCokernelEquivalence_isTriangulated)}`HomotopyCategory.quotientSingularityCokernelEquivalence_isTriangulated`).

We specialize this general finite-global-dimension theorem to three distinct geometric and
ring-theoretic regimes without conflating their hypotheses:

1. *Regular local rings (Eisenbud–Buchweitz):* {name}`IsRegularLocalRing` $`S` and
   $`w \in \operatorname{nonZeroDivisors}(S)`
   ({forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientSingularityCokernel_isEquivalence_of_isRegularLocalRing)}`quotientSingularityCokernel_isEquivalence_of_isRegularLocalRing`
   and
   {forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientSingularityCokernelEquivalenceOfIsRegularLocalRing)}`quotientSingularityCokernelEquivalenceOfIsRegularLocalRing`).
2. *Regular rings of finite Krull dimension:* {name}`IsRegularRing` $`S`,
   $`\operatorname{ringKrullDim}(S) < \top`, and $`w \in \operatorname{nonZeroDivisors}(S)`
   ({forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientSingularityCokernel_isEquivalence_of_isRegularRing)}`quotientSingularityCokernel_isEquivalence_of_isRegularRing`
   and
   {forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientSingularityCokernelEquivalenceOfIsRegularRing)}`quotientSingularityCokernelEquivalenceOfIsRegularRing`).
3. *Orlov's affine Landau–Ginzburg theorem over a field* (Proposition 3.3 and Theorem 3.9 of Orlov
   (2004), without Karoubi completion):
   {name}`Field` $`k`, {name}`IsRegularRing` $`S`, {name}`Algebra` $`k` $`S`,
   {name}`Algebra.FiniteType` $`k` $`S`, and
   {name}`AlgHom.toRingHom` of {name}`Polynomial.aeval` (with $`R := k`) at $`w` is
   {name}`RingHom.Flat` (so $`\operatorname{Spec} S \to A^1_k` is flat, hence
   $`w \in \operatorname{nonZeroDivisors}(S)`), together with the companion form for a regular flat
   finite-type $`k[X]`-algebra with $`\operatorname{algebraMap}(k[X], S, X) = w`
   ({forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientSingularityCokernel_isEquivalence_of_flat_aeval)}`quotientSingularityCokernel_isEquivalence_of_flat_aeval`,
   {forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientSingularityCokernelEquivalenceOfFlatAeval)}`quotientSingularityCokernelEquivalenceOfFlatAeval`,
   and
   {forward (full := TauCeti.MatrixFactorization.HomotopyCategory.quotientSingularityCokernel_isEquivalence_of_flat_polynomial)}`quotientSingularityCokernel_isEquivalence_of_flat_polynomial`).

## References

* D. Eisenbud, *Homological algebra on a complete intersection, with an application to group
  representations*, Trans. Amer. Math. Soc. *260* (1980), Sections 5–6.
* R.-O. Buchweitz, _Maximal Cohen–Macaulay Modules and Tate Cohomology_, Mathematical Surveys
  and Monographs *262*, American Mathematical Society (2021), Theorem 4.4.1.
* D. Orlov, _Triangulated categories of singularities and D-branes in Landau–Ginzburg models_,
  Proc. Steklov Inst. Math. *246* (2004), 227–248, Proposition 3.3 and Theorem 3.9.
* Xiao-Wu Chen, _Relative singularity categories and Gorenstein-projective modules_,
  Math. Nachr. *284* (2011), 199–212.
-/

public section

noncomputable section

open CategoryTheory

universe u₀ v u

/-! ### High syzygies and Buchweitz–Chen equivalence over a hypersurface -/

namespace FGModuleCat

/-- Over a hypersurface $`S/(w)` in a Noetherian commutative ring {lean}`S` of global dimension at
most {lean}`d`, every {lean}`k`-th projective syzygy in {lean}`FGModuleCat (S ⧸ Ideal.span {w})`
with $`d \le k + 1` (in particular every {lean}`d`-th syzygy) is Gorenstein-projective. -/
theorem isGorensteinProjective_quotient_of_isSyzygy {S : Type u} [CommRing S] [IsNoetherianRing S]
    {w : S} (hw : w ∈ nonZeroDivisors S) {d k : ℕ} (hdk : d ≤ k + 1)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d)
    {M : FGModuleCat.{u} (S ⧸ Ideal.span {w})}
    (hM : (isProjective (FGModuleCat.{u} (S ⧸ Ideal.span {w}))).IsSyzygy k M) :
    isGorensteinProjective (FGModuleCat.{u} (S ⧸ Ideal.span {w})) M := by
  let U := forget₂ (FGModuleCat.{u} (S ⧸ Ideal.span {w})) (ModuleCat.{u} (S ⧸ Ideal.span {w}))
  have hM_mod : (isProjective (ModuleCat.{u} (S ⧸ Ideal.span {w}))).IsSyzygy k M.obj :=
    hM.map U (fun T hT ↦ hT.map_of_exact U) fun Q hQ ↦ by
      have : Projective Q := hQ
      have := FGModuleCat.moduleProjective_of_projective Q
      exact ModuleCat.projective_of_categoryTheory_projective Q.obj
  have hpd : HasProjectiveDimensionLE
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj M.obj) 1 :=
    ModuleCat.hasProjectiveDimensionLE_one_restrictScalars_of_isSyzygy hw hdk hM_mod hd
  have : Module.Finite S
      ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj M.obj) :=
    ((Ideal.Quotient.mk (Ideal.span {w})).finite_restrictScalars_iff
      Ideal.Quotient.mk_surjective M.obj).2 M.property
  have := Module.finitePresentation_of_finite S
    ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {w}))).obj M.obj)
  exact (FGModuleCat.isGorensteinProjective_iff M).2
    (TauCeti.MatrixFactorization.isGorensteinProjective_of_hasProjectiveDimensionLE hw M.obj hpd)

end FGModuleCat

namespace TauCeti.GorensteinProjectiveModuleCat

section Hypersurface

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {w : S}
  [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- Over a hypersurface $`S/(w)` in a Noetherian ring {lean}`S` of finite global dimension, Chen's
functor
{lean}`CategoryTheory.GorensteinProjective.toSingularityCategory (FGModuleCat (S ⧸ Ideal.span {w}))`
is essentially surjective: every object of $`D_{sg}(\operatorname{mod}\text{-}S/(w))` is isomorphic
to a shifted {lean}`d`-th syzygy, which is Gorenstein-projective. -/
theorem essSurj_fgModuleCat_toSingularityCategory_quotient (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (CategoryTheory.GorensteinProjective.toSingularityCategory
      (FGModuleCat.{u} (S ⧸ Ideal.span {w}))).EssSurj :=
  CategoryTheory.GorensteinProjective.essSurj_toSingularityCategory_of_isSyzygy d
    fun _ hM ↦ FGModuleCat.isGorensteinProjective_quotient_of_isSyzygy hw (Nat.le_succ d) hd hM

/-- *Buchweitz–Chen essential surjectivity* over a hypersurface in a Noetherian ring of finite
global dimension: Chen's functor
$`\operatorname{stable}(\operatorname{Gproj}\text{-}S/(w)) \to D_{sg}(\operatorname{mod}\text{-}S/(w))`
is essentially surjective. -/
theorem essSurj_toSingularityCategory_quotient (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (toSingularityCategory.{v, u} (S ⧸ Ideal.span {w})).EssSurj := by
  have := essSurj_fgModuleCat_toSingularityCategory_quotient.{v, u} hw d hd
  rw [toSingularityCategory_def]
  infer_instance

/-- *Buchweitz's theorem* over a hypersurface in a Noetherian ring of finite global dimension:
Chen's functor
$`\operatorname{stable}(\operatorname{Gproj}\text{-}S/(w)) \to D_{sg}(\operatorname{mod}\text{-}S/(w))`
is an equivalence of categories. -/
theorem isEquivalence_toSingularityCategory_quotient (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (toSingularityCategory.{v, u} (S ⧸ Ideal.span {w})).IsEquivalence :=
  have := essSurj_toSingularityCategory_quotient.{v, u} hw d hd
  { faithful := inferInstance
    full := inferInstance
    essSurj := inferInstance }

/-- *Buchweitz's equivalence*
$`\operatorname{stable}(\operatorname{Gproj}\text{-}S/(w)) \simeq D_{sg}(\operatorname{mod}\text{-}S/(w))`
over a hypersurface in a Noetherian ring {lean}`S` of finite global dimension. -/
def singularityEquivalenceQuotient (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (exactStructure.{u} (S ⧸ Ideal.span {w})).ProjectiveStableCategory ≌
      SingularityCategory (FGModuleCat.{u} (S ⧸ Ideal.span {w})) :=
  haveI := isEquivalence_toSingularityCategory_quotient.{v, u} hw d hd
  (toSingularityCategory.{v, u} (S ⧸ Ideal.span {w})).asEquivalence

/-- The forward functor of {name}`singularityEquivalenceQuotient` is {name}`toSingularityCategory`.
-/
@[simp]
theorem singularityEquivalenceQuotient_functor (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (singularityEquivalenceQuotient.{v, u} hw d hd).functor =
      toSingularityCategory.{v, u} (S ⧸ Ideal.span {w}) :=
  (rfl)

/-- *Buchweitz's equivalence is triangulated*, for Happel's triangulation of
$`\operatorname{stable}(\operatorname{Gproj}\text{-}S/(w))` and the Verdier-quotient triangulation
of $`D_{sg}(\operatorname{mod}\text{-}S/(w))`. -/
theorem singularityEquivalenceQuotient_isTriangulated (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    letI := (exactStructure_isFrobenius.{u, u} (A := S ⧸ Ideal.span {w})).stableHasShift
    letI :=
      (exactStructure_isFrobenius.{u, u} (A := S ⧸ Ideal.span {w})).stableShiftFunctor_additive
    letI := (exactStructure_isFrobenius.{u, u} (A := S ⧸ Ideal.span {w})).stablePretriangulated
    letI := toSingularityCategoryCommShift.{v, u} (S ⧸ Ideal.span {w})
    letI : (singularityEquivalenceQuotient.{v, u} hw d hd).functor.CommShift ℤ :=
      Functor.CommShift.ofIso
        (eqToIso (singularityEquivalenceQuotient_functor.{v, u} hw d hd).symm) ℤ
    letI := (singularityEquivalenceQuotient.{v, u} hw d hd).commShiftInverse ℤ
    letI := (singularityEquivalenceQuotient.{v, u} hw d hd).commShift_of_functor ℤ
    (singularityEquivalenceQuotient.{v, u} hw d hd).IsTriangulated := by
  have hE := exactStructure_isFrobenius.{u, u} (A := S ⧸ Ideal.span {w})
  let := hE.stableHasShift
  let := hE.stableShiftFunctor_additive
  let := hE.stablePretriangulated
  let := toSingularityCategoryCommShift.{v, u} (S ⧸ Ideal.span {w})
  let e := eqToIso (singularityEquivalenceQuotient_functor.{v, u} hw d hd).symm
  let : (singularityEquivalenceQuotient.{v, u} hw d hd).functor.CommShift ℤ :=
    Functor.CommShift.ofIso e ℤ
  let := (singularityEquivalenceQuotient.{v, u} hw d hd).commShiftInverse ℤ
  let := (singularityEquivalenceQuotient.{v, u} hw d hd).commShift_of_functor ℤ
  have := Functor.CommShift.ofIso_compatibility e ℤ
  have := toSingularityCategory_isTriangulated.{v, u} (S ⧸ Ideal.span {w})
  exact Equivalence.IsTriangulated.mk' _ (Functor.isTriangulated_of_iso e)

end Hypersurface

end TauCeti.GorensteinProjectiveModuleCat

/-! ### Singularity-category equivalences for matrix factorizations -/

namespace TauCeti.MatrixFactorization

namespace HomotopyCategory

section FiniteGlobalDimension

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {w : S}
  [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- Any equivalence $`E : \operatorname{HMF}(S, w) \simeq D_{sg}(\operatorname{mod}\text{-}S/(w))`
with {lean}`E.functor = quotientSingularityCokernel` is a triangulated equivalence. -/
theorem isTriangulated_of_functor_eq_quotientSingularityCokernel (hw : w ∈ nonZeroDivisors S)
    (E : HomotopyCategory (S := S) (w := w) ≌
      SingularityCategory (FGModuleCat.{u} (S ⧸ Ideal.span {w})))
    (hE : E.functor = quotientSingularityCokernel.{v, u} (S := S) (w := w)) :
    letI := quotientSingularityCokernelCommShift.{v, u} hw
    letI : E.functor.CommShift ℤ := Functor.CommShift.ofIso (eqToIso hE.symm) ℤ
    letI := E.commShiftInverse ℤ; letI := E.commShift_of_functor ℤ
    E.IsTriangulated := by
  let := quotientSingularityCokernelCommShift.{v, u} hw
  have := quotientSingularityCokernel_isTriangulated.{v, u} hw
  exact E.isTriangulated_of_functor_eq hE

/-- *Essential surjectivity of the singularity-category cokernel functor.* For a non-zero-divisor
{lean}`w` of a Noetherian ring {lean}`S` of finite global dimension,
{name}`quotientSingularityCokernel` is essentially surjective onto
$`D_{sg}(\operatorname{mod}\text{-}S/(w))`. -/
theorem quotientSingularityCokernel_essSurj (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (quotientSingularityCokernel (S := S) (w := w)).EssSurj := by
  have := quotientGorensteinProjectiveStableCokernel_essSurj hw d hd
  have := GorensteinProjectiveModuleCat.essSurj_toSingularityCategory_quotient.{v, u} hw d hd
  rw [← quotientGorensteinProjectiveStableCokernel_comp_toSingularityCategory hw]
  infer_instance

/-- *The singularity-category cokernel functor is an equivalence in finite global dimension.* For a
non-zero-divisor {lean}`w` of a Noetherian commutative ring {lean}`S` of finite global dimension,
$`\operatorname{quotientSingularityCokernel} : \operatorname{HMF}(S,w) \to D_{sg}(\operatorname{mod}\text{-}S/(w))`
is an equivalence of categories. -/
theorem quotientSingularityCokernel_isEquivalence (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (quotientSingularityCokernel (S := S) (w := w)).IsEquivalence where
  faithful := quotientSingularityCokernel_faithful hw
  full := quotientSingularityCokernel_full hw
  essSurj := quotientSingularityCokernel_essSurj hw d hd

/-- The equivalence $`\operatorname{HMF}(S,w) \simeq D_{sg}(\operatorname{mod}\text{-}S/(w))` given
by the reduced cokernel placed in degree zero, for a non-zero-divisor {lean}`w` of a Noetherian ring
{lean}`S` of finite global dimension. -/
def quotientSingularityCokernelEquivalence (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    HomotopyCategory (S := S) (w := w) ≌
      SingularityCategory (FGModuleCat.{u} (S ⧸ Ideal.span {w})) :=
  haveI := quotientSingularityCokernel_isEquivalence.{v, u} hw d hd
  (quotientSingularityCokernel (S := S) (w := w)).asEquivalence

/-- The forward functor of {name}`quotientSingularityCokernelEquivalence` is
{name}`quotientSingularityCokernel`. -/
@[simp]
theorem quotientSingularityCokernelEquivalence_functor (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    (quotientSingularityCokernelEquivalence.{v, u} hw d hd).functor =
      quotientSingularityCokernel (S := S) (w := w) :=
  (rfl)

/-- *The singularity-category cokernel equivalence is triangulated* in finite global dimension, for
the parity-shift triangulation of $`\operatorname{HMF}(S,w)` and the Verdier-quotient triangulation
of $`D_{sg}(\operatorname{mod}\text{-}S/(w))`. -/
theorem quotientSingularityCokernelEquivalence_isTriangulated (hw : w ∈ nonZeroDivisors S) (d : ℕ)
    (hd : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N d) :
    letI := quotientSingularityCokernelCommShift.{v, u} hw
    letI : (quotientSingularityCokernelEquivalence.{v, u} hw d hd).functor.CommShift ℤ :=
      Functor.CommShift.ofIso
        (eqToIso (quotientSingularityCokernelEquivalence_functor.{v, u} hw d hd).symm) ℤ
    letI := (quotientSingularityCokernelEquivalence.{v, u} hw d hd).commShiftInverse ℤ
    letI := (quotientSingularityCokernelEquivalence.{v, u} hw d hd).commShift_of_functor ℤ
    (quotientSingularityCokernelEquivalence.{v, u} hw d hd).IsTriangulated := by
  let := quotientSingularityCokernelCommShift.{v, u} hw
  let e := eqToIso (quotientSingularityCokernelEquivalence_functor.{v, u} hw d hd).symm
  let : (quotientSingularityCokernelEquivalence.{v, u} hw d hd).functor.CommShift ℤ :=
    Functor.CommShift.ofIso e ℤ
  let := (quotientSingularityCokernelEquivalence.{v, u} hw d hd).commShiftInverse ℤ
  let := (quotientSingularityCokernelEquivalence.{v, u} hw d hd).commShift_of_functor ℤ
  have := Functor.CommShift.ofIso_compatibility e ℤ
  have := quotientSingularityCokernel_isTriangulated.{v, u} hw
  exact Equivalence.IsTriangulated.mk' _ (Functor.isTriangulated_of_iso e)

end FiniteGlobalDimension

section RegularLocalRing

variable {S : Type u} [CommRing S] [IsRegularLocalRing S] {w : S}
  [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- *Eisenbud–Buchweitz singularity equivalence.* For a non-zero-divisor {lean}`w` of a regular
local ring {lean}`S`, the reduced-cokernel functor
$`\operatorname{HMF}(S,w) \to D_{sg}(\operatorname{mod}\text{-}S/(w))` is an equivalence of
categories. -/
theorem quotientSingularityCokernel_isEquivalence_of_isRegularLocalRing
    (hw : w ∈ nonZeroDivisors S) :
    (quotientSingularityCokernel (S := S) (w := w)).IsEquivalence :=
  quotientSingularityCokernel_isEquivalence hw _
    IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal

/-- *Eisenbud–Buchweitz equivalence*
$`\operatorname{HMF}(S,w) \simeq D_{sg}(\operatorname{mod}\text{-}S/(w))` for a non-zero-divisor
{lean}`w` of a regular local ring {lean}`S`. -/
def quotientSingularityCokernelEquivalenceOfIsRegularLocalRing (hw : w ∈ nonZeroDivisors S) :
    HomotopyCategory (S := S) (w := w) ≌
      SingularityCategory (FGModuleCat.{u} (S ⧸ Ideal.span {w})) :=
  quotientSingularityCokernelEquivalence hw _
    IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal

/-- The forward functor of {name}`quotientSingularityCokernelEquivalenceOfIsRegularLocalRing` is
{name}`quotientSingularityCokernel`. -/
@[simp]
theorem quotientSingularityCokernelEquivalenceOfIsRegularLocalRing_functor
    (hw : w ∈ nonZeroDivisors S) :
    (quotientSingularityCokernelEquivalenceOfIsRegularLocalRing.{v, u} hw).functor =
      quotientSingularityCokernel (S := S) (w := w) :=
  (rfl)

/-- *The Eisenbud–Buchweitz singularity equivalence is triangulated.* -/
theorem quotientSingularityCokernelEquivalenceOfIsRegularLocalRing_isTriangulated
    (hw : w ∈ nonZeroDivisors S) :
    letI := quotientSingularityCokernelCommShift.{v, u} hw
    letI :
      (quotientSingularityCokernelEquivalenceOfIsRegularLocalRing.{v, u} hw).functor.CommShift ℤ :=
        Functor.CommShift.ofIso (eqToIso
          (quotientSingularityCokernelEquivalenceOfIsRegularLocalRing_functor.{v, u} hw).symm) ℤ
    letI :=
      (quotientSingularityCokernelEquivalenceOfIsRegularLocalRing.{v, u} hw).commShiftInverse ℤ
    letI :=
      (quotientSingularityCokernelEquivalenceOfIsRegularLocalRing.{v, u} hw).commShift_of_functor ℤ
    (quotientSingularityCokernelEquivalenceOfIsRegularLocalRing.{v, u} hw).IsTriangulated :=
  quotientSingularityCokernelEquivalence_isTriangulated hw _
    IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal

end RegularLocalRing

section RegularRing

variable {S : Type u} [CommRing S] [IsRegularRing S] {w : S}
  [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))]

/-- For a non-zero-divisor {lean}`w` of a regular ring {lean}`S` of finite Krull dimension
({lean}`ringKrullDim S < ⊤`), the reduced-cokernel functor
$`\operatorname{HMF}(S,w) \to D_{sg}(\operatorname{mod}\text{-}S/(w))` is an equivalence of
categories. -/
theorem quotientSingularityCokernel_isEquivalence_of_isRegularRing
    (hdim : ringKrullDim S < ⊤) (hw : w ∈ nonZeroDivisors S) :
    (quotientSingularityCokernel (S := S) (w := w)).IsEquivalence :=
  let ⟨d, hd⟩ := IsRegularRing.exists_hasProjectiveDimensionLE.{u} hdim
  quotientSingularityCokernel_isEquivalence hw d hd

/-- Equivalence $`\operatorname{HMF}(S,w) \simeq D_{sg}(\operatorname{mod}\text{-}S/(w))` for a
non-zero-divisor {lean}`w` of a regular ring {lean}`S` of finite Krull dimension
({lean}`ringKrullDim S < ⊤`). -/
def quotientSingularityCokernelEquivalenceOfIsRegularRing
    (hdim : ringKrullDim S < ⊤) (hw : w ∈ nonZeroDivisors S) :
    HomotopyCategory (S := S) (w := w) ≌
      SingularityCategory (FGModuleCat.{u} (S ⧸ Ideal.span {w})) :=
  haveI := quotientSingularityCokernel_isEquivalence_of_isRegularRing.{v, u} hdim hw
  (quotientSingularityCokernel (S := S) (w := w)).asEquivalence

/-- The forward functor of {name}`quotientSingularityCokernelEquivalenceOfIsRegularRing` is
{name}`quotientSingularityCokernel`. -/
@[simp]
theorem quotientSingularityCokernelEquivalenceOfIsRegularRing_functor
    (hdim : ringKrullDim S < ⊤) (hw : w ∈ nonZeroDivisors S) :
    (quotientSingularityCokernelEquivalenceOfIsRegularRing.{v, u} hdim hw).functor =
      quotientSingularityCokernel (S := S) (w := w) :=
  (rfl)

/-- *The singularity-category cokernel equivalence over a regular ring of finite Krull dimension
is triangulated.* -/
theorem quotientSingularityCokernelEquivalenceOfIsRegularRing_isTriangulated
    (hdim : ringKrullDim S < ⊤) (hw : w ∈ nonZeroDivisors S) :
    letI := quotientSingularityCokernelCommShift.{v, u} hw
    letI :
      (quotientSingularityCokernelEquivalenceOfIsRegularRing.{v, u}
        hdim hw).functor.CommShift ℤ :=
        Functor.CommShift.ofIso (eqToIso
          (quotientSingularityCokernelEquivalenceOfIsRegularRing_functor.{v, u}
            hdim hw).symm) ℤ
    letI :=
      (quotientSingularityCokernelEquivalenceOfIsRegularRing.{v, u} hdim hw).commShiftInverse ℤ
    letI :=
      (quotientSingularityCokernelEquivalenceOfIsRegularRing.{v, u}
        hdim hw).commShift_of_functor ℤ
    (quotientSingularityCokernelEquivalenceOfIsRegularRing.{v, u} hdim hw).IsTriangulated := by
  obtain ⟨d, hd⟩ := IsRegularRing.exists_hasProjectiveDimensionLE.{u} hdim
  exact quotientSingularityCokernelEquivalence_isTriangulated hw d hd

end RegularRing

section Orlov

/-- *Orlov's affine Landau–Ginzburg theorem* (Orlov 2004, Proposition 3.3 and Theorem 3.9, without
Karoubi completion): for a regular finite-type algebra {lean}`S` over a field {lean}`k` and an
element $`w : S` whose evaluation map (a ring homomorphism from $`k[X]` to $`S`) is flat, the
reduced-cokernel functor $`\operatorname{HMF}(S,w) \to D_{sg}(\operatorname{mod}\text{-}S/(w))` is
an equivalence of categories. -/
theorem quotientSingularityCokernel_isEquivalence_of_flat_aeval
    {k : Type u₀} [Field k] {S : Type u} [CommRing S] [IsRegularRing S]
    [Algebra k S] [Algebra.FiniteType k S] {w : S}
    (hw : (Polynomial.aeval (R := k) w).toRingHom.Flat)
    [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))] :
    (quotientSingularityCokernel (S := S) (w := w)).IsEquivalence :=
  quotientSingularityCokernel_isEquivalence_of_isRegularRing
    (TauCeti.ringKrullDim_lt_top_of_finiteType k S) hw.mem_nonZeroDivisors_of_aeval

/-- *Orlov's equivalence* $`\operatorname{HMF}(S,w) \simeq D_{sg}(\operatorname{mod}\text{-}S/(w))`
for a regular finite-type {lean}`k`-algebra {lean}`S` and a flat potential $`w : S`
({lean}`(Polynomial.aeval (R := k) w).toRingHom.Flat`). -/
def quotientSingularityCokernelEquivalenceOfFlatAeval
    {k : Type u₀} [Field k] {S : Type u} [CommRing S] [IsRegularRing S]
    [Algebra k S] [Algebra.FiniteType k S] {w : S}
    (hw : (Polynomial.aeval (R := k) w).toRingHom.Flat)
    [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))] :
    HomotopyCategory (S := S) (w := w) ≌
      SingularityCategory (FGModuleCat.{u} (S ⧸ Ideal.span {w})) :=
  quotientSingularityCokernelEquivalenceOfIsRegularRing
    (TauCeti.ringKrullDim_lt_top_of_finiteType k S) hw.mem_nonZeroDivisors_of_aeval

/-- The forward functor of {name}`quotientSingularityCokernelEquivalenceOfFlatAeval` is
{name}`quotientSingularityCokernel`. -/
@[simp]
theorem quotientSingularityCokernelEquivalenceOfFlatAeval_functor
    {k : Type u₀} [Field k] {S : Type u} [CommRing S] [IsRegularRing S]
    [Algebra k S] [Algebra.FiniteType k S] {w : S}
    (hw : (Polynomial.aeval (R := k) w).toRingHom.Flat)
    [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))] :
    (quotientSingularityCokernelEquivalenceOfFlatAeval.{u₀, v, u} hw).functor =
      quotientSingularityCokernel (S := S) (w := w) :=
  (rfl)

/-- *Orlov's affine Landau–Ginzburg equivalence is triangulated*, for the parity-shift triangulation
of $`\operatorname{HMF}(S,w)` and the Verdier-quotient triangulation of
$`D_{sg}(\operatorname{mod}\text{-}S/(w))`. -/
theorem quotientSingularityCokernelEquivalenceOfFlatAeval_isTriangulated
    {k : Type u₀} [Field k] {S : Type u} [CommRing S] [IsRegularRing S]
    [Algebra k S] [Algebra.FiniteType k S] {w : S}
    (hw : (Polynomial.aeval (R := k) w).toRingHom.Flat)
    [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))] :
    letI := quotientSingularityCokernelCommShift.{v, u} (S := S) (w := w)
      hw.mem_nonZeroDivisors_of_aeval
    letI :
      (quotientSingularityCokernelEquivalenceOfFlatAeval.{u₀, v, u} hw).functor.CommShift ℤ :=
        Functor.CommShift.ofIso (eqToIso
          (quotientSingularityCokernelEquivalenceOfFlatAeval_functor.{u₀, v, u} hw).symm) ℤ
    letI :=
      (quotientSingularityCokernelEquivalenceOfFlatAeval.{u₀, v, u} hw).commShiftInverse ℤ
    letI :=
      (quotientSingularityCokernelEquivalenceOfFlatAeval.{u₀, v, u} hw).commShift_of_functor ℤ
    (quotientSingularityCokernelEquivalenceOfFlatAeval.{u₀, v, u} hw).IsTriangulated :=
  quotientSingularityCokernelEquivalenceOfIsRegularRing_isTriangulated
    (TauCeti.ringKrullDim_lt_top_of_finiteType k S) hw.mem_nonZeroDivisors_of_aeval

/-- Companion form of *Orlov's affine Landau–Ginzburg theorem* phrased directly over a flat
finite-type $`k[X]`-algebra {lean}`S` with {lean}`IsRegularRing S` and
{lean}`algebraMap (Polynomial k) S Polynomial.X = w`. -/
theorem quotientSingularityCokernel_isEquivalence_of_flat_polynomial
    {k : Type u₀} [Field k] {S : Type u} [CommRing S] [IsRegularRing S]
    [Algebra (Polynomial k) S] [Algebra.FiniteType (Polynomial k) S] [Module.Flat (Polynomial k) S]
    {w : S} (hw : algebraMap (Polynomial k) S Polynomial.X = w)
    [HasDerivedCategory.{v} (FGModuleCat.{u} (S ⧸ Ideal.span {w}))] :
    (quotientSingularityCokernel (S := S) (w := w)).IsEquivalence := by
  let : Algebra k S := ((algebraMap (Polynomial k) S).comp Polynomial.C).toAlgebra
  have : IsScalarTower k (Polynomial k) S := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.FiniteType k S :=
    Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance
  have haeval : (Polynomial.aeval (R := k) w).toRingHom = algebraMap (Polynomial k) S := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext c
      simp [RingHom.algebraMap_toAlgebra]
    · simpa using hw.symm
  have hflat : (Polynomial.aeval (R := k) w).toRingHom.Flat := by
    rw [haeval, RingHom.flat_algebraMap_iff]
    infer_instance
  exact quotientSingularityCokernel_isEquivalence_of_flat_aeval hflat

end Orlov

end HomotopyCategory

end TauCeti.MatrixFactorization
