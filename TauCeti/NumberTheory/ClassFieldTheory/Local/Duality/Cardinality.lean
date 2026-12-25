/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Perfect
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.FiniteModule

import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.RootsOfUnity
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.DegreeTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# The order of $`H^2` by local duality

Let $`F` be a nonarchimedean local field, $`n` invertible in $`F`, and $`A` a finite smooth discrete
{forward_lean}`ZMod n`-representation of $`G_F`, with Tate dual
$`A' = \operatorname{Hom}(A, \mu_n)`. The $`(0, 2)` case of local Tate duality
({name}`TauCeti.ClassFieldTheory.tateDualityPairing_perfect`) identifies $`H^0(F, A')` with the
{forward_lean}`ZMod n`-dual of $`H^2(F, A)`, and a finite group killed by $`n` has as many
characters with values in {forward_lean}`ZMod n` as elements. So $`\#H^2(F, A) = \#H^0(F, A')`.

The invariants of $`A'` are the $`G_F`-equivariant homomorphisms $`A \to \mu_n`
({name}`TauCeti.ClassFieldTheory.tateDualInvariantsEquivHom`), so
$`H^0(F, A') = \operatorname{Hom}_{G_F}(A, \mu_n)`, and
$`\#H^2(F, A) = \#\operatorname{Hom}_{G_F}(A, \mu_n)`. This is how the Euler characteristic computes
$`H^2` from equivariant homomorphisms into the roots of unity.

For an unbundled finite discrete $`G_F`-module $`M` killed by $`n`, the explicit-cohomology version
identifies the order of {name (full := TauCeti.ContCohomology.H2)}`ContCohomology.H2` with the order
of {name (full := TauCeti.ContCohomology.H0)}`ContCohomology.H0` of
$`\operatorname{InternalHom}(\operatorname{AbsoluteGaloisGroup}(F), M, \operatorname{KummerCoeff}(F, n))`,
again assuming $`n` invertible in $`F`.

## Main results

* {forward}`TauCeti.ClassFieldTheory.natCard_continuousCohomology_two_eq_zero_tateDual`:
  $`\#H^2(F, A) = \#H^0(F, \operatorname{Hom}(A, \mu_n))`.
* {forward}`TauCeti.ClassFieldTheory.natCard_continuousCohomology_zero_tateDual`:
  $`\#H^0(F, \operatorname{Hom}(A, \mu_n)) = \#\operatorname{Hom}_{G_F}(A, \mu_n)`, for every
  discrete $`A` and every field $`F`.
* {forward}`TauCeti.ClassFieldTheory.natCard_continuousCohomology_two_eq_natCard_hom`:
  $`\#H^2(F, A) = \#\operatorname{Hom}_{G_F}(A, \mu_n)`.
* {forward}`TauCeti.ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom`:
  $`\#H^2(G_F, M) = \#H^0(G_F, \operatorname{Hom}(M, \mu_n))` for an unbundled finite discrete
  module $`M` killed by $`n`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., proof of (7.3.1).
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I, proof of Theorem 2.8.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open CategoryTheory

universe u

variable {n : ℕ}

section DegreeZero

variable {F : Type u} [Field F]

/-- *$`\#H^0(F, \operatorname{Hom}(A, \mu_n)) = \#\operatorname{Hom}_{G_F}(A, \mu_n)`* for a
discrete Galois module {lean}`A`: Mathlib's {name}`ContinuousCohomology.zeroIso` identifies $`H^0`
with the invariants, and those are the equivariant homomorphisms
({name}`tateDualInvariantsEquivHom`). -/
theorem natCard_continuousCohomology_zero_tateDual (A : GalRep n F) [DiscreteTopology A.V] :
    Nat.card (_root_.continuousCohomology.{0, u, u} 0 (tateDual A)) =
      Nat.card (A ⟶ muNRep n F) :=
  Nat.card_congr <|
    (ContinuousCohomology.zeroIso (tateDual A)).toContinuousLinearEquiv.toEquiv.trans
      (tateDualInvariantsEquivHom A).toEquiv

end DegreeZero

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- *The order of $`H^2` by duality*: for {lean}`n` invertible in the local field {lean}`F` and
{lean}`A` finite smooth discrete, $`\#H^2(F, A) = \#H^0(F, \operatorname{Hom}(A, \mu_n))`. The
$`(0, 2)` case of {name}`tateDualityPairing_perfect` identifies
$`H^0(F, \operatorname{Hom}(A, \mu_n))` with the characters $`H^2(F, A) \to \operatorname{ZMod}(n)`,
which are as many as the elements of the finite group $`H^2(F, A)`, killed by {lean}`n`
({name}`natCard_addMonoidHom_zmod`). -/
theorem natCard_continuousCohomology_two_eq_zero_tateDual (hn : IsUnit (n : F)) (A : GalRep n F)
    [DiscreteTopology A.V] [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] :
    Nat.card (continuousCohomology 2 A) = Nat.card (continuousCohomology 0 (tateDual A)) := by
  have : NeZero n := NeZero.of_neZero_natCast F (h := ⟨hn.ne_zero⟩)
  have : Finite (continuousCohomology 2 A) := finite_H hn.ne_zero A Fact.out le_rfl
  let tr := h2MuEquivZMod F hn
  -- The pairing `H⁰(F, A') × H²(F, A) → ZMod n`, curried.
  let Φ : continuousCohomology 0 (tateDual A) →+ continuousCohomology 2 A →+ ZMod n :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (tateDualityPairing A tr 0 2 rfl x)
      (tateDualityPairing_add_right A tr 0 2 rfl x)) fun x x' =>
        AddMonoidHom.ext (tateDualityPairing_add_left A tr 0 2 rfl x x')
  obtain ⟨hsep, hrep⟩ := tateDualityPairing_perfect hn A tr 0 2 rfl
  have hΦ : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun x hx => hsep x fun y => ?_, fun ψ => ?_⟩
    · exact DFunLike.congr_fun hx y
    · obtain ⟨x, hx⟩ := hrep ψ
      exact ⟨x, AddMonoidHom.ext hx⟩
  rw [Nat.card_congr (Equiv.ofBijective Φ hΦ),
    natCard_addMonoidHom_zmod fun y => ZModModule.char_nsmul_eq_zero n y]

/-- *$`\#H^2(F, A) = \#\operatorname{Hom}_{G_F}(A, \mu_n)`* for {lean}`n` invertible in the local
field {lean}`F` and {lean}`A` finite smooth discrete: duality in degrees $`(0, 2)`
({name}`natCard_continuousCohomology_two_eq_zero_tateDual`) and the invariants of the Tate dual
({name}`natCard_continuousCohomology_zero_tateDual`). -/
theorem natCard_continuousCohomology_two_eq_natCard_hom (hn : IsUnit (n : F)) (A : GalRep n F)
    [DiscreteTopology A.V] [Finite A.V] [Fact (IsSmoothDiscrete (ZMod n) A)] :
    Nat.card (continuousCohomology 2 A) = Nat.card (A ⟶ muNRep n F) := by
  rw [natCard_continuousCohomology_two_eq_zero_tateDual hn A,
    natCard_continuousCohomology_zero_tateDual A]

/-- For {lean}`n` invertible in a nonarchimedean local field {lean}`F` and a finite discrete
$`G_F`-module {lean}`M` killed by {lean}`n`,
$`\#H^2(G_F, M) = \#H^0(G_F, \operatorname{Hom}(M, \mu_n))`, using explicit continuous cohomology.
-/
theorem natCard_H2_eq_natCard_H0_internalHom (hn : IsUnit (n : F))
    (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup F) M] [ContinuousSMul (AbsoluteGaloisGroup F) M]
    [Finite M] (hM : ∀ x : M, n • x = 0) :
    Nat.card (ContCohomology.H2 (AbsoluteGaloisGroup F) M) =
      Nat.card (ContCohomology.H0 (AbsoluteGaloisGroup F)
        (InternalHom (AbsoluteGaloisGroup F) M (KummerCoeff F n))) := by
  have : NeZero n := NeZero.of_neZero_natCast F (h := ⟨hn.ne_zero⟩)
  let e₂ := explicitH2MuEquivZMod F hn
  rw [Nat.card_congr (Equiv.ofBijective _ (dualityMap2_kummerCoeff_bijective hn M hM)),
    e₂.natCard_addMonoidHom_zmod]
  intro x
  apply Subtype.ext
  exact InternalHom.nsmul_eq_zero_of_domain hM x.val

end TauCeti.ClassFieldTheory
