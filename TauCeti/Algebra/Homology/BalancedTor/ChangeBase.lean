/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.Algebra.Homology.BalancedTor.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the ground ring of $`\operatorname{Tor}` over a ring

Let $`R \to R'` be a map of commutative rings and $`A` an $`R'`-algebra that is an $`R`-algebra
compatibly ({name}`IsScalarTower` for $`R`, $`R'` and $`A`). Then $`\operatorname{Tor}_n^A(M, N)`
can be formed as an $`R'`-module ({name}`TauCeti.BalancedTor` with $`R'`, $`A` and $`n`) or as an
$`R`-module ({name}`TauCeti.BalancedTor` with $`R`, $`A` and $`n`), and the second is the
restriction of scalars of the first, naturally in both modules
({forward}`TauCeti.balancedTorRestrictScalarsIso`). In particular,
for $`R = \mathbb{Z}`, $`\operatorname{Tor}_n^A(M, N)` formed over any $`R'` is, as a
$`\mathbb{Z}`-module, $`\operatorname{Tor}_n^A(M, N)` formed over $`\mathbb{Z}`
({forward}`TauCeti.nonempty_balancedTorIntIso`).

Both sides are left derived functors of the balanced tensor product in the left module. Over a
projective resolution, the comparison is the change of ground ring of the balanced tensor product
({name}`TauCeti.BalancedTensorProduct.functorRestrictScalarsIso`) applied termwise, and restriction
of scalars is exact, so it commutes with taking homology
({name}`CategoryTheory.Functor.leftDerivedCompIso`).

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Theorem 2.7.2, p. 58, where
  $`\operatorname{Tor}_n^R(A, B)` for a right $`R`-module $`A` and a left $`R`-module $`B` is
  $`L_n(A \otimes_R -)(B)`.
-/

public section

noncomputable section

open CategoryTheory

universe v u t t'

namespace TauCeti

variable (R : Type t) [CommRing R] (R' : Type t') [CommRing R'] [Algebra R R'] (A : Type u)
  [Ring A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A] [Small.{v} A]

/-- The component at a right module {lean}`M` of the change of ground ring of the balanced tensor
product, with its source written as a composite so that its additivity is found by instance
search. -/
private abbrev functorRestrictScalarsIsoApp (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (BalancedTensorProduct.functor R' A).obj M ⋙
        ModuleCat.restrictScalars.{v} (algebraMap R R') ≅
      (BalancedTensorProduct.functor R A).obj M :=
  (BalancedTensorProduct.functorRestrictScalarsIso R R').app M

/-- The component at a right module {lean}`M` of {forward}`balancedTorRestrictScalarsIso`. -/
private def balancedTorRestrictScalarsIsoApp (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (BalancedTor R' A n).obj M ⋙ ModuleCat.restrictScalars.{v} (algebraMap R R') ≅
      (BalancedTor R A n).obj M :=
  ((BalancedTensorProduct.functor R' A).obj M).leftDerivedCompIso _ _
    (functorRestrictScalarsIsoApp R R' A M) n

/-- *Change of the ground ring of $`\operatorname{Tor}`.* For a map $`R \to R'` of commutative rings
and an {lean}`R'`-algebra {lean}`A` that is an {lean}`R`-algebra compatibly, restricting the scalars
of $`\operatorname{Tor}_n^A(M, N)` formed over {lean}`R'` gives $`\operatorname{Tor}_n^A(M, N)`
formed over {lean}`R`, naturally in both modules. -/
def balancedTorRestrictScalarsIso (n : ℕ) :
    BalancedTor.{v} R' A n ⋙
        (Functor.whiskeringRight _ _ _).obj (ModuleCat.restrictScalars.{v} (algebraMap R R')) ≅
      BalancedTor.{v} R A n :=
  NatIso.ofComponents (balancedTorRestrictScalarsIsoApp R R' A n) fun f ↦
    Functor.leftDerivedCompIso_naturality _ (functorRestrictScalarsIsoApp R R' A _)
      (functorRestrictScalarsIsoApp R R' A _) ((BalancedTensorProduct.functor R' A).map f)
      ((BalancedTensorProduct.functor R A).map f)
      ((BalancedTensorProduct.functorRestrictScalarsIso R R').hom.naturality f) n

/-- The component of {name}`balancedTorRestrictScalarsIso` at a right module {lean}`M` is the
comparison of left derived functors induced by the change of ground ring of the balanced tensor
product. -/
@[simp]
theorem balancedTorRestrictScalarsIso_hom_app (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (balancedTorRestrictScalarsIso R R' A n).hom.app M =
      (((BalancedTensorProduct.functor R' A).obj M).leftDerivedCompIso _ _
        ((BalancedTensorProduct.functorRestrictScalarsIso R R').app M) n).hom :=
  (rfl)

variable {A} in
/-- For a map $`R \to R'` of commutative rings and an {lean}`R'`-algebra {lean}`A` that is an
{lean}`R`-algebra compatibly, the restriction of scalars of $`\operatorname{Tor}_n^A(M, N)` formed
over {lean}`R'` is $`\operatorname{Tor}_n^A(M, N)` formed over {lean}`R`. -/
theorem nonempty_balancedTorRestrictScalarsIso (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) :
    Nonempty ((ModuleCat.restrictScalars (algebraMap R R')).obj
        (((BalancedTor R' A n).obj M).obj N) ≅
      ((BalancedTor R A n).obj M).obj N) :=
  ⟨((balancedTorRestrictScalarsIso R R' A n).app M).app N⟩

variable {A} in
/-- As a $`\mathbb{Z}`-module, $`\operatorname{Tor}_n^A(M, N)` formed over {lean}`R` is
$`\operatorname{Tor}_n^A(M, N)` formed over $`\mathbb{Z}`. -/
theorem nonempty_balancedTorIntIso (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    Nonempty ((ModuleCat.restrictScalars (algebraMap ℤ R)).obj
        (((BalancedTor R A n).obj M).obj N) ≅
      ((BalancedTor ℤ A n).obj M).obj N) :=
  nonempty_balancedTorRestrictScalarsIso ℤ R n M N

end TauCeti
