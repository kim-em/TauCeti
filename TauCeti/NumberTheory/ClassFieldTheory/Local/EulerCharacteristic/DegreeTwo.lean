/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.FiniteQuotient
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.RepresentationTheory.Dual

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.DegreeTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# $`H^2` of an inflated representation by duality

Let $`F` be a nonarchimedean local field, $`V` an open normal subgroup of $`G_F` with finite
quotient $`G = G_F / V`, and $`\mathcal{l}` a prime invertible in $`F`. Suppose that $`V` acts
trivially on $`\mu_{\mathcal{l}}`, so that $`\mu_{\mathcal{l}}` is the inflation of a representation
$`M` of $`G`. For a finite-dimensional representation $`A` of $`G` over $`\mathbb{F}_{\mathcal{l}}`,
inflated to $`G_F` by {forward_lean (ns := TauCeti.ClassFieldTheory)}`fdGalRepOfQuotient`, this file
computes $`H^2(F, A)` in terms of the representation theory of the finite group $`G`:

```
#H²(F, A) = #H⁰(F, Hom(A, μ_ℓ)) = #Hom_{G_F}(A, μ_ℓ) = #Hom_G(A, M),
dim H²(F, A) = dim Hom_G(A, M) = dim Hom_G(M, A) = dim (M^∨ ⊗ A)^G  (ℓ ∤ #G).
```

The first line is local Tate duality in degrees $`(0, 2)` and the invariants of the Tate dual
({name (full := TauCeti.ClassFieldTheory.natCard_continuousCohomology_two_eq_natCard_hom)}`natCard_continuousCohomology_two_eq_natCard_hom`),
followed by the full faithfulness of inflation. In the second line, $`\ell \nmid \#G` makes
$`\mathbb{F}_{\mathcal{l}}[G]` semisimple, and the intertwiners in the two directions are then
equally many ({name}`FDRep.finrank_hom_comm`); the intertwiners $`M \to A` are the invariants of
$`M^\vee \otimes A` ({name}`FDRep.finrank_invariants_dual_tprod`).

Such an $`M` exists as soon as $`V` acts trivially on $`\mu_{\mathcal{l}}`
({name (full := TauCeti.ClassFieldTheory.exists_fdGalRepOfQuotient_iso_muNRep)}`exists_fdGalRepOfQuotient_iso_muNRep`).
In the dévissage proving Tate's local Euler characteristic formula, once the modular Artin theorem
has reduced to $`\ell \nmid \#G` and $`\mu_{\mathcal{l}}` has been adjoined to the fixed field of
$`V`, this expresses $`\dim H^2` through the invariants of a tensor product with
$`\mu_{\mathcal{l}}^{-1}`, the form in which $`\dim H^1` is also computed.

## Main results

* {forward}`TauCeti.ClassFieldTheory.natCard_continuousCohomology_two_fdGalRepOfQuotient`:
  $`\#H^2(F, A) = \#\operatorname{Hom}_G(A, M)`, for every $`n` invertible in $`F`.
* {forward}`TauCeti.ClassFieldTheory.finrank_continuousCohomology_two_fdGalRepOfQuotient`:
  $`\dim H^2(F, A) = \dim (M^\vee \otimes A)^G` for a prime $`\mathcal{l}` not dividing $`\#G`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., proof of (7.3.1).
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, proof of Theorem 2.8.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory Module

variable {n : ℕ} {F : Type} [Field F] {V : OpenNormalSubgroup (Field.absoluteGaloisGroup F)}

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- *$`\#H^2(F, A) = \#\operatorname{Hom}_G(A, \mu_n)` for an inflated representation.* Let
{lean}`n` be invertible in {lean}`F` and {lean}`M` a representation of $`G = G_F / V` inflating to
$`\mu_n`. For every finite-dimensional representation {lean}`A` of $`G`, the order of $`H^2(F, A)`
is the number of intertwiners $`A \to M`: local duality in degrees $`(0, 2)`
({name}`natCard_continuousCohomology_two_eq_natCard_hom`) counts the $`G_F`-equivariant maps
$`A \to \mu_n`, and inflation, being fully faithful, identifies them with the intertwiners
$`A \to M`. -/
theorem natCard_continuousCohomology_two_fdGalRepOfQuotient (hn : IsUnit (n : F))
    {M : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient n F V).obj M ≅ muNRep n F)
    (A : FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) :
    Nat.card (continuousCohomology 2 ((fdGalRepOfQuotient n F V).obj A)) = Nat.card (A ⟶ M) := by
  have : NeZero n := NeZero.of_neZero_natCast F (h := ⟨hn.ne_zero⟩)
  let forgetA := (forget₂ (FDRep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup))
    (Rep (ZMod n) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup))).obj A
  have : Finite forgetA.V := Module.finite_of_finite (ZMod n) (M := A)
  rw [fdGalRepOfQuotient_obj, natCard_continuousCohomology_two_eq_natCard_hom hn,
    ← Nat.card_congr (FDRep.forget₂HomLinearEquiv A M).toEquiv,
    Nat.card_congr ((Functor.FullyFaithful.ofFullyFaithful (galRepOfQuotient n F V)).homEquiv)]
  exact Nat.card_congr
    ((Iso.refl _).homCongr (eqToIso (fdGalRepOfQuotient_obj n F V M).symm ≪≫ e).symm)

/-- *$`\dim H^2(F, A) = \dim (\mu_{\mathcal{l}}^{-1} \otimes A)^G` for an inflated representation.*
Let {lean}`ℓ` be a prime invertible in {lean}`F`, {lean}`V` an open normal subgroup of $`G_F` of
index prime to {lean}`ℓ`, and {lean}`M` a representation of $`G = G_F / V` inflating to
$`\mu_{\mathcal{l}}`. For every finite-dimensional representation {lean}`A` of $`G` over
$`\mathbb{F}_{\mathcal{l}}`, $`\dim H^2(F, A) = \dim \operatorname{Hom}_G(A, M)`
({name}`natCard_continuousCohomology_two_fdGalRepOfQuotient`), which is
$`\dim \operatorname{Hom}_G(M, A)` because $`\ell \nmid \#G` ({name}`FDRep.finrank_hom_comm`), that
is $`\dim (M^\vee \otimes A)^G` ({name}`FDRep.finrank_invariants_dual_tprod`). -/
theorem finrank_continuousCohomology_two_fdGalRepOfQuotient {ℓ : ℕ} [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : F)) (hV : V.toSubgroup.index.Coprime ℓ)
    {M : FDRep (ZMod ℓ) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)}
    (e : (fdGalRepOfQuotient ℓ F V).obj M ≅ muNRep ℓ F)
    (A : FDRep (ZMod ℓ) (Field.absoluteGaloisGroup F ⧸ V.toSubgroup)) :
    finrank (ZMod ℓ) (continuousCohomology 2 ((fdGalRepOfQuotient ℓ F V).obj A)) =
      finrank (ZMod ℓ) (Representation.invariants
        (V := TensorProduct (ZMod ℓ) (Module.Dual (ZMod ℓ) M) A)
        (Representation.tprod (Representation.dual M.ρ) A.ρ)) := by
  have hℓp : ℓ.Prime := Fact.out
  have := V.toSubgroup.finiteIndex_of_index_coprime hℓp.ne_one hV
  have : Invertible (Nat.card (Field.absoluteGaloisGroup F ⧸ V.toSubgroup) : ZMod ℓ) :=
    invertibleOfNonzero <| by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact (Nat.Prime.coprime_iff_not_dvd hℓp).1 hV.symm
  have : Module.Finite (ZMod ℓ) (A ⟶ M) :=
    Module.Finite.equiv (Representation.linHom.invariantsEquivFDRepHom A M)
  have : Finite (A ⟶ M) := Module.finite_of_finite (ZMod ℓ)
  have : Finite (continuousCohomology 2 ((fdGalRepOfQuotient ℓ F V).obj A)) :=
    finite_H hℓ.ne_zero _ Fact.out le_rfl
  rw [FDRep.finrank_invariants_dual_tprod M A, ← FDRep.finrank_hom_comm A M]
  apply Nat.pow_right_injective hℓp.two_le
  dsimp only
  rw [FiniteField.pow_finrank_eq_natCard, FiniteField.pow_finrank_eq_natCard,
    natCard_continuousCohomology_two_fdGalRepOfQuotient hℓ e A]

end TauCeti.ClassFieldTheory
