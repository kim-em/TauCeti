/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.ConjugatePow
public import TauCeti.LinearAlgebra.Matrix.Spanning
public import TauCeti.RepresentationTheory.Irreducible
import TauCeti.Algebra.Group.Semiconj
import scripts.DocRoles

set_option doc.verso true

/-!
# Irreducibility from an element conjugate to a power of itself

Let $`\rho` be a representation of a group $`G`, and let $`\tau, \varphi \in G` satisfy
$`\rho(\varphi \tau \varphi^{-1}) = \rho(\tau)^q`. If $`\rho \tau` has an eigenvalue $`\mu` whose
$`q`-power orbit $`\mu, \mu^q, \mu^{q^2}, \ldots` has the maximal length $`\dim V` (the
$`\mu^{q^i}`, $`i < \dim V`, are pairwise distinct), then the image of $`\rho` spans
$`\operatorname{End} V`, so $`\rho` is absolutely irreducible. The eigenvalues of $`\rho \tau` are
then exactly this orbit, permuted cyclically by conjugation with $`\varphi`, and no proper nonzero
subspace is stable under both.

This is the criterion of residual irreducibility for Galois representations in which $`\tau` is a
generator of tame inertia and $`\varphi` a Frobenius element at an auxiliary place, where
$`\varphi \tau \varphi^{-1} = \tau^q` with $`q` the order of the residue field. Its form over a
local coefficient ring $`R` is stronger: for a monoid homomorphism $`u` from $`G` to $`M_n(R)` with
$`u(\varphi \tau \varphi^{-1}) = u(\tau)^q` and an eigenvalue $`\mu` of the reduction of $`u \tau`
with $`n` pairwise distinct powers $`\mu^{q^i}` in the residue field, the image of $`u` spans
$`M_n(R)` itself, by Nakayama's lemma. Consequently, for $`n` nonempty, the reduction of $`u` along
any ring homomorphism to a field is absolutely irreducible
({name (scope := "TauCeti.RepresentationTheory.Irreducible.Spanning")}`MonoidHom.isIrreducible_map_of_span_range_eq_top`).
Also, a power of inverse Frobenius is scalar over $`R` exactly when the corresponding iterated
$`q`-power fixes the inertia matrix.

The hypothesis on $`\mu` holds when the characteristic polynomial of $`\rho \tau` is the product of
$`X - x` over the roots $`x` of a polynomial over $`\mathbb{F}_q` that is irreducible of degree
$`\dim V`: these roots form one orbit of $`x \mapsto x^q` of length $`\dim V`.

## Main results

* {forward}`Representation.span_range_eq_top_of_map_conj_eq_pow`: over a field, the image of $`\rho`
  spans $`\operatorname{End} V`.
* {forward}`Representation.isIrreducible_of_map_conj_eq_pow`: so $`\rho` is irreducible.
* {forward}`IsLocalRing.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow`: over a local ring, if
  $`A \cdot B = B \cdot A^q` with $`B` invertible and the reduction of $`A` has an eigenvalue with
  $`n` distinct powers $`\mu^{q^i}`, the $`B^a \cdot A^b`, $`a, b < n`, span $`M_n(R)`.
* {forward}`MonoidHom.span_range_eq_top_of_map_conj_eq_pow`: over a local ring, the image of
  a monoid homomorphism $`u` from $`G` to $`M_n(R)` spans $`M_n(R)`.
* {forward}`MonoidHom.map_inv_pow_mem_range_scalar_iff`: over the coefficient ring, an inverse
  Frobenius power is scalar exactly when the iterated power fixes the inertia matrix.

## Provenance

Adapted from the spanning theorem for lattices in
[src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean][Pseudorepresentations] of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), which states the
criterion for an $`O`-lattice in an $`\mathcal{l}`-adic representation with coefficients in a finite
extension $`O` of $`\mathbb{Z}_{\mathcal{l}}`; here the coefficients are an arbitrary local ring.
grh-lean calls the spanning statement "a case of Burnside's theorem, lifted to $`O` by Nakayama's
lemma". There the lift from the residue field is a determinant computation in a basis of matrix
units; here it is {name}`IsLocalRing.span_range_eq_top_of_span_range_map_residue_eq_top`. The scalar
conclusion at the rank is also in that theorem of grh-lean at revision [72fead1][grhlean-72fead1].

## References

* R. Taylor, _Galois representations associated to Siegel modular forms of low weight_, Duke
  Math. J. 63 (1991), 281–332 (for the role of spanning lattices and stable lattices).

[Pseudorepresentations]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Function Module Submodule

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {τ φ : G} {q : ℕ} {μ : k}

/-- *An element conjugate to its {lean}`q`-th power with a full eigenvalue orbit forces spanning.*
Let $`\rho(\varphi \tau \varphi^{-1}) = \rho(\tau)^q`, and let {lean}`ρ τ` have an eigenvalue
{lean}`μ` whose powers $`\mu^{q^i}`, $`i < \dim V`, are pairwise distinct. Then the image of
{lean}`ρ` spans {lean}`End V`: it contains the basis {lean}`fun a b : ℕ => ρ (φ⁻¹) ^ a * ρ τ ^ b`,
$`a, b < \dim V`, of {name}`Module.End.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow`. -/
theorem span_range_eq_top_of_map_conj_eq_pow [FiniteDimensional k V]
    (h : ρ (φ * τ * φ⁻¹) = ρ τ ^ q) (hμ : End.HasEigenvalue (ρ τ) μ)
    (hdist : Injective fun i : Fin (finrank k V) ↦ μ ^ q ^ (i : ℕ)) :
    span k (Set.range ρ) = ⊤ := by
  have hTF : ρ τ * ρ φ⁻¹ = ρ φ⁻¹ * ρ τ ^ q :=
    (MonoidHom.semiconjBy_map_inv_of_map_conj_eq_pow h).eq.symm
  have hF : Injective (ρ φ⁻¹) :=
    ((End.isUnit_iff _).mp ((Group.isUnit φ⁻¹).map ρ)).injective
  refine eq_top_mono (span_mono ?_)
    (End.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow hTF hF hμ hdist)
  rintro _ ⟨p, rfl⟩
  exact ⟨φ⁻¹ ^ (p.1 : ℕ) * τ ^ (p.2 : ℕ), by rw [map_mul, map_pow, map_pow]⟩

/-- *Irreducibility from an element conjugate to its {lean}`q`-th power.* Let
$`\rho(\varphi \tau \varphi^{-1}) = \rho(\tau)^q`, and let {lean}`ρ τ` have an eigenvalue {lean}`μ`
whose powers $`\mu^{q^i}`, $`i < \dim V`, are pairwise distinct. Then {lean}`ρ` is irreducible;
indeed its image spans {lean}`End V` ({name}`Representation.span_range_eq_top_of_map_conj_eq_pow`),
so it stays irreducible after any extension of scalars. -/
theorem isIrreducible_of_map_conj_eq_pow [FiniteDimensional k V]
    (h : ρ (φ * τ * φ⁻¹) = ρ τ ^ q) (hμ : End.HasEigenvalue (ρ τ) μ)
    (hdist : Injective fun i : Fin (finrank k V) ↦ μ ^ q ^ (i : ℕ)) :
    ρ.IsIrreducible := by
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have : Nontrivial V := nontrivial_of_ne v 0 hv.2
  have := (AlgHom.id k (End k V)).isIrreducible_toMonoidHom_comp_of_span_eq_top surjective_id ρ
    (span_range_eq_top_of_map_conj_eq_pow h hμ hdist)
  rwa [show (AlgHom.id k (End k V) : End k V →* End k V).comp ρ = ρ from
    MonoidHom.ext fun _ ↦ by simp] at this

end Representation

namespace IsLocalRing

variable {R n : Type*} [CommRing R] [IsLocalRing R]

/-- *A matrix conjugate to a power of itself, over a local ring.* Let $`A \cdot B = B \cdot A^q` in
$`M_n(R)` with {lean}`B` invertible, and let the reduction of {lean}`A` have an eigenvalue {lean}`μ`
in the residue field whose powers $`\mu^{q^i}`, $`i < n`, are pairwise distinct. Then the matrices
$`B^a \cdot A^b`, $`a, b < n`, span $`M_n(R)`: their reductions span over the residue field
({name}`Matrix.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow`), and Nakayama's lemma lifts this.
-/
theorem span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow [Fintype n] [DecidableEq n]
    {A B : Matrix n n R} {q : ℕ} (hAB : A * B = B * A ^ q) (hB : IsUnit B) {μ : ResidueField R}
    (hμ : (A.map (residue R)).charpoly.IsRoot μ)
    (hdist : Injective fun i : Fin (Fintype.card n) ↦ μ ^ q ^ (i : ℕ)) :
    span R (Set.range fun p : Fin (Fintype.card n) × Fin (Fintype.card n) ↦
      B ^ (p.1 : ℕ) * A ^ (p.2 : ℕ)) = ⊤ := by
  let f := (residue R).mapMatrix (m := n)
  have hAB' : f A * f B = f B * f A ^ q := by rw [← map_mul, ← map_pow, ← map_mul, hAB]
  refine span_range_eq_top_of_span_range_map_residue_eq_top ?_
  convert Matrix.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow hAB' (hB.map f) hμ hdist
    using 3 with p
  simp [f, ← RingHom.mapMatrix_apply]

end IsLocalRing

namespace MonoidHom

open IsLocalRing

variable {R G n : Type*} [CommRing R] [Group G] [Fintype n] [DecidableEq n]
  {u : G →* Matrix n n R} {τ φ : G} {q : ℕ}

/-- *Spanning over a local ring from an element conjugate to its {lean}`q`-th power.* Let {lean}`R`
be a local ring and a monoid homomorphism $`u` from $`G` to $`M_n(R)` with
$`u(\varphi \tau \varphi^{-1}) = u(\tau)^q`, and let the reduction of {lean}`u τ` have an eigenvalue
{lean}`μ` in the residue field whose powers $`\mu^{q^i}`, $`i < n`, are pairwise distinct. Then the
image of {lean}`u` spans $`M_n(R)`: it contains the matrices
{lean}`fun a b : ℕ => u (φ⁻¹) ^ a * u τ ^ b`, which span by
{name}`IsLocalRing.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow`. -/
theorem span_range_eq_top_of_map_conj_eq_pow [IsLocalRing R]
    (h : u (φ * τ * φ⁻¹) = u τ ^ q) {μ : ResidueField R}
    (hμ : ((u τ).map (residue R)).charpoly.IsRoot μ)
    (hdist : Injective fun i : Fin (Fintype.card n) ↦ μ ^ q ^ (i : ℕ)) :
    span R (Set.range u) = ⊤ := by
  refine eq_top_mono (span_mono ?_) (IsLocalRing.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow
    (semiconjBy_map_inv_of_map_conj_eq_pow h).eq.symm ((Group.isUnit φ⁻¹).map u) hμ hdist)
  rintro _ ⟨p, rfl⟩
  exact ⟨φ⁻¹ ^ (p.1 : ℕ) * τ ^ (p.2 : ℕ), by rw [map_mul, map_pow, map_pow]⟩

/-- If {lean}`φ` conjugates {lean}`τ` to its {lean}`q`-th power under {lean}`u`, and the reduction
of {lean}`u τ` has an eigenvalue with {lean}`Fintype.card n` distinct iterated {lean}`q`-powers,
then {lean}`u ((φ⁻¹)^k)` is scalar exactly when {lean}`(u τ)^(q^k) = u τ`. This detects a scalar
Frobenius power over the coefficient ring itself, not just over its residue field. -/
theorem map_inv_pow_mem_range_scalar_iff {R G n : Type*} [CommRing R] [IsLocalRing R]
    [Group G] [Fintype n] [DecidableEq n] (u : G →* Matrix n n R) {τ φ : G} {q : ℕ}
    (h : u (φ * τ * φ⁻¹) = u τ ^ q) {μ : ResidueField R}
    (hμ : ((u τ).map (residue R)).charpoly.IsRoot μ)
    (hdist : Injective fun i : Fin (Fintype.card n) ↦ μ ^ q ^ (i : ℕ)) (k : ℕ) :
    u (φ⁻¹ ^ k) ∈ Set.range (Matrix.scalar n) ↔ u τ ^ q ^ k = u τ := by
  rw [map_pow]
  have hAB := (semiconjBy_map_inv_of_map_conj_eq_pow h).eq.symm
  have hF := (Group.isUnit φ⁻¹).map u
  refine (u φ⁻¹).pow_mem_range_scalar_iff_of_mul_eq_mul_pow hAB hF ?_ k
  refine eq_top_mono (span_mono ?_)
    (IsLocalRing.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow hAB hF hμ hdist)
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact ⟨(a, b), rfl⟩

end MonoidHom
