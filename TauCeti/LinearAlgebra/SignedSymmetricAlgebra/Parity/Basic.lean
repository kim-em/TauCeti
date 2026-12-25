/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Coarsen
import scripts.DocRoles

set_option doc.verso true

/-!
# Parity reduction of the signed symmetric algebra

Because {name}`TauCeti.SignedSym` is defined over any Koszul-signed degree semiring $`\iota`
(a type with {name}`CommSemiring` and {name}`DecidableEq` instances, over which
{lean}`Additive ℤˣ` is a {name}`Module`), taking {forward_lean}`ι = ZMod 2` constructs
the free supercommutative algebra directly from a parity-graded module
$`H : \operatorname{InternalGrading}(R, V, \operatorname{ZMod}(2))`, complete with its universal
property, native {lean}`ZMod 2`-grading $`\operatorname{signedSymPiece}(H)`, Koszul
supercommutativity, word-length grading, and odd derivations
{name (full := TauCeti.SignedSym.liftDerivation)}`liftDerivation`, without choosing an integer lift.

For an integer grading $`G : \operatorname{InternalGrading}(R, V, \mathbb{Z})`, specializing
{module}`TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Coarsen` to
{lean}`Int.castAddHom (ZMod 2) : ℤ →+ ZMod 2` identifies the integer-graded orbit algebra
$`\operatorname{SignedSym}(G)` with the parity-graded orbit algebra
$`\operatorname{SignedSym}(\operatorname{parity}(G))` built directly from parities
({forward}`TauCeti.SignedSym.parityEquiv`). Because {forward}`TauCeti.SignedSym.parityEquiv`,
{forward}`TauCeti.SignedSym.toParity`, and {forward}`TauCeti.SignedSym.ofParity` are
{lit}`abbrev`s for {name (full := TauCeti.SignedSym.coarsenEquiv)}`coarsenEquiv`,
{name (full := TauCeti.SignedSym.toCoarsen)}`toCoarsen`, and
{name (full := TauCeti.SignedSym.ofCoarsen)}`ofCoarsen` along {lean}`Int.castAddHom (ZMod 2)`
(matching {name}`TauCeti.InternalGrading.parity` and {name}`TauCeti.parityGrading`), all generator,
quotient, augmentation, word-length, graded-piece, naturality, homogeneity, Leibniz, and
derivation-transport lemmas from {module}`TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Coarsen`
apply directly to them.

For {name (full := TauCeti.IsDGAlgebra)}`IsDGAlgebra` differentials, conjugating a degree-one signed
derivation $`d` of {forward_lean (ns := TauCeti)}`SignedSym G` across
{forward (full := TauCeti.SignedSym.parityEquiv)}`parityEquiv` yields a parity-odd signed derivation
of $`\operatorname{SignedSym}(\operatorname{parity}(G))`, and $`d` defines a differential graded
algebra structure on $`\operatorname{SignedSym}(G)` if and only if its parity transport squares
to zero
({forward}`TauCeti.SignedSym.isDGAlgebra_iff_conj_parityEquiv_comp_self_eq_zero`). For derivations
built from a degree-one generator assignment $`\delta`, this reduces
{name (full := TauCeti.IsDGAlgebra)}`IsDGAlgebra` to the parity-reduced
{name (full := TauCeti.SignedSym.liftDerivation)}`liftDerivation` squaring to zero
({forward}`TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff_liftDerivation_parityEquiv_comp_self_eq_zero`).

## Main definitions

* {forward}`TauCeti.SignedSym.parityEquiv`: the canonical $`R`-algebra equivalence
  $`\operatorname{SignedSym}(G) \simeq_{R\text{-alg}} \operatorname{SignedSym}(\operatorname{parity}(G))`
  (an {lit}`abbrev` for {name (full := TauCeti.SignedSym.coarsenEquiv)}`coarsenEquiv` along
  {lean}`Int.castAddHom (ZMod 2)`).
* {forward}`TauCeti.SignedSym.toParity` and {forward}`TauCeti.SignedSym.ofParity`: the mutually
  inverse {lean}`ZMod 2`-graded algebra homomorphisms identifying
  $`\operatorname{parityGrading}(\operatorname{signedSymPiece}(G))` with
  $`\operatorname{signedSymPiece}(\operatorname{parity}(G))` ({lit}`abbrev`s for
  {name (full := TauCeti.SignedSym.toCoarsen)}`toCoarsen` and
  {name (full := TauCeti.SignedSym.ofCoarsen)}`ofCoarsen`).

## Main results

* {forward}`TauCeti.SignedSym.isDGAlgebra_iff_conj_parityEquiv_comp_self_eq_zero`: a degree-one
  signed Leibniz endomorphism of $`\operatorname{SignedSym}(G)` defines an
  {name (full := TauCeti.IsDGAlgebra)}`IsDGAlgebra` structure iff its
  {forward (full := TauCeti.SignedSym.parityEquiv)}`parityEquiv` conjugate squares to zero.
* {forward}`TauCeti.SignedSym.isDGAlgebra_liftDerivation_iff_liftDerivation_parityEquiv_comp_self_eq_zero`:
  an integer degree-one generator assignment induces an
  {name (full := TauCeti.IsDGAlgebra)}`IsDGAlgebra` structure on
  $`\operatorname{SignedSym}(G)` iff the parity-reduced
  {name (full := TauCeti.SignedSym.liftDerivation)}`liftDerivation` on
  $`\operatorname{SignedSym}(\operatorname{parity}(G))` squares to zero.

## References

* J. Pardon, _Contact homology and virtual fundamental cycles_, equation (1.1) and Definition 2.48,
  for the parity-graded orbit algebra and its comparison with an integer Conley–Zehnder lift.
* Y. Eliashberg, A. Givental, and H. Hofer, _Introduction to symplectic field theory_, Geom. Funct.
  Anal. (2000), 560–673, for $`\mathbb{Z}/2\mathbb{Z}`-graded SFT orbit algebras when integer
  gradings reduce modulo $`2`.
-/

public section

namespace TauCeti.SignedSym

universe u v

variable {R : Type u} [CommRing R]
variable {V : Type v} [AddCommGroup V] [Module R V]
variable (G : InternalGrading R V ℤ)

/-- *The parity-graded signed symmetric algebra {lean}`SignedSym G.parity` is canonically isomorphic
to the integer-graded {lean}`SignedSym G`.* -/
noncomputable abbrev parityEquiv : SignedSym G ≃ₐ[R] SignedSym G.parity :=
  coarsenEquiv G (f := Int.castAddHom (ZMod 2))
    (fun p ↦ by rw [Int.coe_castAddHom]; exact uzpow_intCast (-1) p)

/-- {name}`parityEquiv` as a {lean}`ZMod 2`-graded algebra homomorphism from
{lean}`parityGrading (signedSymPiece G)` to {lean}`signedSymPiece G.parity`. -/
noncomputable abbrev toParity :
    parityGrading (signedSymPiece G) →ₐᵍ[R] signedSymPiece G.parity :=
  toCoarsen G (f := Int.castAddHom (ZMod 2))
    (fun p ↦ by rw [Int.coe_castAddHom]; exact uzpow_intCast (-1) p)

/-- The inverse of {name}`parityEquiv` as a {lean}`ZMod 2`-graded algebra homomorphism from
{lean}`signedSymPiece G.parity` to {lean}`parityGrading (signedSymPiece G)`. -/
noncomputable abbrev ofParity :
    signedSymPiece G.parity →ₐᵍ[R] parityGrading (signedSymPiece G) :=
  ofCoarsen G (f := Int.castAddHom (ZMod 2))
    (fun p ↦ by rw [Int.coe_castAddHom]; exact uzpow_intCast (-1) p)

/-- A degree-$`1` signed Leibniz endomorphism of {lean}`SignedSym G` defines a differential graded
algebra structure if and only if its parity transport on {lean}`SignedSym G.parity` squares to zero.
-/
theorem isDGAlgebra_iff_conj_parityEquiv_comp_self_eq_zero {d : SignedSym G →ₗ[R] SignedSym G}
    (hdeg : LinearMap.IsHomogeneous d (signedSymPiece G) (signedSymPiece G) 1)
    (hleibniz : ∀ {p : ℤ} {a : SignedSym G}, a ∈ signedSymPiece G p → ∀ b : SignedSym G,
      d (a * b) = d a * b + p.negOnePow • (a * d b)) :
    IsDGAlgebra (signedSymPiece G) d ↔
      (parityEquiv G).toLinearEquiv.conj d ∘ₗ (parityEquiv G).toLinearEquiv.conj d = 0 := by
  rw [← LinearEquiv.conj_comp, LinearEquiv.map_eq_zero_iff]
  exact ⟨fun h ↦ LinearMap.ext h.sq_zero, fun h ↦
    { map_mem := fun ha ↦ hdeg.map_mem ha
      sq_zero := fun a ↦ LinearMap.congr_fun h a
      leibniz := fun ha b ↦ hleibniz ha b }⟩

/-- Extending an integer degree-$`1` generator assignment yields a differential graded algebra
structure on {lean}`SignedSym G` if and only if the parity-reduced odd derivation on
{lean}`SignedSym G.parity` squares to zero. -/
theorem isDGAlgebra_liftDerivation_iff_liftDerivation_parityEquiv_comp_self_eq_zero
    {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1)
    (hδ' : LinearMap.IsHomogeneous ((parityEquiv G).toLinearMap ∘ₗ δ)
      G.parity.piece (signedSymPiece G.parity) 1 :=
      LinearMap.isHomogeneous_def.2 fun _ _ hx ↦ by
        have h1 : Int.castAddHom (ZMod 2) 1 = 1 := Int.cast_one
        simpa only [h1] using
          (isHomogeneous_coarsenEquiv_comp G (f := Int.castAddHom (ZMod 2))
            (fun p ↦ by rw [Int.coe_castAddHom]; exact uzpow_intCast (-1) p) hδ).map_mem hx) :
    IsDGAlgebra (signedSymPiece G) (liftDerivation δ hδ) ↔
      liftDerivation ((parityEquiv G).toLinearMap ∘ₗ δ) hδ' ∘ₗ
        liftDerivation ((parityEquiv G).toLinearMap ∘ₗ δ) hδ' = 0 := by
  have hconj : (parityEquiv G).toLinearEquiv.conj (liftDerivation δ hδ) =
      liftDerivation ((parityEquiv G).toLinearMap ∘ₗ δ) hδ' := by
    rw [conj_coarsenEquiv_liftDerivation G (f := Int.castAddHom (ZMod 2)) _ _ (uzpow_one (-1))]
    exact eq_liftDerivation hδ' (liftDerivation_mul _) (liftDerivation_generator _)
  rw [isDGAlgebra_iff_conj_parityEquiv_comp_self_eq_zero G (isHomogeneous_liftDerivation hδ)
      (liftDerivation_mul_of_odd hδ (uzpow_one (-1))),
    hconj]

end TauCeti.SignedSym
