/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Octonion.Automorphism
public import TauCeti.RepresentationTheory.Intertwining.Cancellation
public import TauCeti.RepresentationTheory.InvariantForm
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Subrepresentation.Semisimple
import scripts.DocRoles

set_option doc.verso true

/-!
# The octonion representation splits off a trivial line

Let $`\rho : \Gamma \to \operatorname{Aut}(\mathbb{O})` be a homomorphism from a monoid into the
automorphism group of the split octonions {forward_lean}`𝕆 = TauCeti.Octonion R`. Over a field of
characteristic zero $`\operatorname{Aut}(\mathbb{O})` is the group $`G_2`, and its seven-dimensional
representation $`v` is the action on the imaginary octonions {name}`TauCeti.Octonion.imaginary` of
$`R`. This file compares the representation $`\operatorname{octonionRep}(\rho)` of $`\Gamma` on
$`\mathbb{O}` with the representation $`\operatorname{imaginaryRep}(\rho)` on the imaginary
octonions, that is $`v \circ \rho`.

When $`2` is invertible, $`\mathbb{O} = R \cdot 1 \oplus \operatorname{imaginary}(R)` through
$`x \mapsto (\tfrac{1}{2}\operatorname{trace}(x), x - \tfrac{1}{2}\operatorname{trace}(x) \cdot 1)`
({name}`TauCeti.Octonion.linearEquivProdImaginary`, in {module}`TauCeti.Algebra.Octonion.Basic`).
Automorphisms fix $`1` and preserve the trace, so this is an equivalence of
$`\operatorname{octonionRep}(\rho)` with $`1 \oplus \operatorname{imaginaryRep}(\rho)`, where $`1`
is the trivial representation on $`R` ({forward}`TauCeti.Octonion.octonionRepEquivProd`).
Consequently, over a field in which $`2 \ne 0`:

* $`\operatorname{octonionRep}(\rho)` is semisimple exactly when
  $`\operatorname{imaginaryRep}(\rho)` is
  ({forward}`TauCeti.Octonion.isSemisimpleRepresentation_octonionRep_iff`);
* $`\operatorname{octonionRep}(\rho)` and $`\operatorname{octonionRep}(\rho')` are equivalent
  exactly when $`\operatorname{imaginaryRep}(\rho)` and $`\operatorname{imaginaryRep}(\rho')` are
  ({forward}`TauCeti.Octonion.nonempty_octonionRep_equiv_iff`), by cancelling the trivial line
  ({name}`Representation.nonempty_prod_equiv_prod_iff`).

So a statement about homomorphisms into $`G_2` phrased through their eight-dimensional octonion
representations, such as Griess's conjugacy theorem, is the same statement phrased through their
seven-dimensional representations $`v \circ \rho`.

## Main definitions

* {forward}`TauCeti.Octonion.imaginaryRep`: the representation $`v \circ \rho` on the imaginary
  octonions.
* {forward}`TauCeti.Octonion.octonionRepEquivProd`: the equivalence
  $`\operatorname{octonionRep}(\rho) \simeq 1 \oplus \operatorname{imaginaryRep}(\rho)`.

## Main results

* {forward}`TauCeti.Octonion.isSemisimpleRepresentation_octonionRep_iff`
* {forward}`TauCeti.Octonion.nonempty_octonionRep_equiv_iff`
* {forward}`TauCeti.Octonion.imaginaryRep_apply_eq_one_iff`: $`\operatorname{imaginaryRep}(\rho)` is
  a faithful image of $`\rho`.
* {forward}`TauCeti.Octonion.isInvariantForm_imaginaryRep_polarBilin_restrict`:
  $`\operatorname{imaginaryRep}(\rho)` preserves the polar form of the norm on the imaginary
  octonions.

## References

* R. L. Griess, Jr., _Basic conjugacy theorems for G₂_, Invent. Math. 121 (1995), 257–277,
  Theorem 1, for the conjugacy theorem phrased through the seven-dimensional representation.
* W. T. Gan and G. Savin, _The local Langlands conjecture for G₂_, Forum Math. Pi 11 (2023), e28,
  §3.4, for its use through $`v`.
-/

public section

namespace TauCeti

namespace Octonion

variable {R : Type*} [CommRing R]

section Representation

variable {Γ : Type*} [Monoid Γ]

/-- The representation $`v \circ \rho` of {lean}`Γ` on the imaginary octonions, for a homomorphism
{lean}`ρ` into the octonion automorphism group: $`\gamma` acts by the restriction of $`\rho \gamma`
({name}`TauCeti.Octonion.restrictImaginary`). Over $`\mathbb{C}` it is the seven-dimensional
representation of $`G_2` composed with {lean}`ρ`. -/
def imaginaryRep (ρ : Γ →* automorphismGroup R (Octonion R)) :
    Representation R Γ (imaginary R) :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (restrictImaginary.comp ρ)

/-- The action of {lean}`imaginaryRep ρ` at {lean}`γ` is the restriction of {lean}`ρ γ` to the
imaginary octonions. -/
theorem imaginaryRep_apply (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ) :
    imaginaryRep ρ γ = (restrictImaginary (ρ γ) : imaginary R ≃ₗ[R] imaginary R).toLinearMap :=
  (rfl)

/-- The action of {lean}`imaginaryRep ρ` at {lean}`γ` evaluates the automorphism {lean}`ρ γ`. -/
@[simp]
theorem coe_imaginaryRep_apply (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ)
    (x : imaginary R) : (imaginaryRep ρ γ x : Octonion R) = (ρ γ).val x := by
  simp [imaginaryRep]

/-- *{lean}`imaginaryRep ρ` is a faithful image of {lean}`ρ`*: {lean}`γ` acts trivially on the
imaginary octonions exactly when {lean}`ρ γ` is the identity, since an automorphism of $`\mathbb{O}`
is determined by its restriction to the imaginary octonions
({name}`TauCeti.Octonion.restrictImaginary_injective`). -/
theorem imaginaryRep_apply_eq_one_iff (ρ : Γ →* automorphismGroup R (Octonion R)) (γ : Γ) :
    imaginaryRep ρ γ = 1 ↔ ρ γ = 1 := by
  rw [← restrictImaginary_injective.eq_iff, map_one]
  refine ⟨fun h ↦ LinearEquiv.ext fun x ↦ Subtype.ext ?_,
    fun h ↦ LinearMap.ext fun x ↦ Subtype.ext ?_⟩
  · simpa using congrArg Subtype.val (LinearMap.congr_fun h x)
  · simpa using congrArg Subtype.val (LinearEquiv.congr_fun h x)

/-- *$`v \circ \rho` is orthogonal*: the representation {lean}`imaginaryRep ρ` preserves the polar
form of the norm restricted to the imaginary octonions. -/
theorem isInvariantForm_imaginaryRep_polarBilin_restrict
    (ρ : Γ →* automorphismGroup R (Octonion R)) :
    Representation.IsInvariantForm (imaginaryRep ρ)
      (LinearMap.BilinForm.restrict (QuadraticMap.polarBilin (normQuadraticForm R))
        (imaginary R)) :=
  Representation.isInvariantForm_iff.2 fun γ x y => by
    simp [polar_map_of_mem_automorphismGroup (ρ γ).property]

variable [Invertible (2 : R)]

/-- *The octonion representation is the trivial line plus the imaginary representation*: the
splitting {name}`TauCeti.Octonion.linearEquivProdImaginary` is an equivalence of
{lean}`octonionRep ρ` with $`1 \oplus \operatorname{imaginaryRep}(\rho)`, where $`1` is the trivial
representation of {lean}`Γ` on {lean}`R`. -/
noncomputable def octonionRepEquivProd (ρ : Γ →* automorphismGroup R (Octonion R)) :
    (octonionRep ρ).Equiv ((Representation.trivial R Γ R).prod (imaginaryRep ρ)) :=
  .mk linearEquivProdImaginary fun γ => LinearMap.ext fun x => by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp [trace_map_of_mem_automorphismGroup (ρ γ).property]
    · simp [trace_map_of_mem_automorphismGroup (ρ γ).property,
        map_one_of_mem_automorphismGroup (ρ γ).property]

/-- The equivalence {name}`TauCeti.Octonion.octonionRepEquivProd` evaluates the splitting. -/
@[simp]
theorem octonionRepEquivProd_apply (ρ : Γ →* automorphismGroup R (Octonion R))
    (x : Octonion R) : octonionRepEquivProd ρ x = linearEquivProdImaginary x :=
  (rfl)

/-- The linear equivalence underlying {name}`TauCeti.Octonion.octonionRepEquivProd` is the
splitting. -/
@[simp]
theorem toLinearEquiv_octonionRepEquivProd (ρ : Γ →* automorphismGroup R (Octonion R)) :
    (octonionRepEquivProd ρ).toLinearEquiv = linearEquivProdImaginary :=
  (rfl)

/-- The inverse of {name}`TauCeti.Octonion.octonionRepEquivProd` reassembles $`c \cdot 1 + y`. -/
@[simp]
theorem octonionRepEquivProd_symm_apply (ρ : Γ →* automorphismGroup R (Octonion R))
    (p : R × imaginary R) : (octonionRepEquivProd ρ).symm p = p.1 • (1 : Octonion R) + p.2 := by
  rw [← Representation.Equiv.coe_symm, toLinearEquiv_octonionRepEquivProd,
    linearEquivProdImaginary_symm_apply]

end Representation

section Field

variable {K Γ : Type*} [Field K] [NeZero (2 : K)] [Monoid Γ]

/-- *The octonion representation is semisimple exactly when $`v \circ \rho` is.* Over a field in
which $`2 \ne 0`, the representation of {lean}`Γ` on $`\mathbb{O}` through {lean}`ρ` is completely
reducible exactly when its representation on the imaginary octonions is. -/
theorem isSemisimpleRepresentation_octonionRep_iff (ρ : Γ →* automorphismGroup K (Octonion K)) :
    (octonionRep ρ).IsSemisimpleRepresentation ↔ (imaginaryRep ρ).IsSemisimpleRepresentation := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [(octonionRepEquivProd ρ).isSemisimpleRepresentation_iff,
    Representation.isSemisimpleRepresentation_prod_iff,
    and_iff_right Representation.isSemisimpleRepresentation_trivial]

/-- *The octonion representations of {lean}`ρ` and {lean}`ρ'` are equivalent exactly when
$`v \circ \rho` and $`v \circ \rho'` are.* Over a field in which $`2 \ne 0`, both octonion
representations are the trivial line plus the representation on the imaginary octonions, and the
trivial line cancels. -/
theorem nonempty_octonionRep_equiv_iff (ρ ρ' : Γ →* automorphismGroup K (Octonion K)) :
    Nonempty ((octonionRep ρ).Equiv (octonionRep ρ')) ↔
      Nonempty ((imaginaryRep ρ).Equiv (imaginaryRep ρ')) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  refine Iff.trans ?_ (Representation.nonempty_prod_equiv_prod_iff (Representation.trivial K Γ K))
  exact ⟨fun ⟨e⟩ => ⟨(octonionRepEquivProd ρ).symm.trans (e.trans (octonionRepEquivProd ρ'))⟩,
    fun ⟨e⟩ => ⟨(octonionRepEquivProd ρ).trans (e.trans (octonionRepEquivProd ρ').symm)⟩⟩

end Field

end Octonion

end TauCeti
