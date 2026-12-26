/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.RingTheory.NovikovSeries.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# The chain-rank inequality over a Novikov field

Let $`\mathbb{k}` be a field and $`N \colon H \to \mathbb{R}` an injective additive period map, so
that the Novikov ring $`\Lambda = \operatorname{NovikovSeries}(\mathbb{k}, H, N)` is a field
({name}`TauCeti.NovikovSeries.isField_iff`): every nonzero series is its least-period monomial times
a unit $`1 - b` with $`b` of strictly positive support. Let
$`M = \operatorname{gradedMatrixComplex}(e, D)` be the complex of a graded matrix over
$`\mathbb{k}`, for instance a Morse complex, and $`M \otimes_{\mathbb{k}} \Lambda` its base change,
the complex of the matrix of constant series
$`\operatorname{map}(D, \operatorname{algebraMap}(\mathbb{k}, \Lambda))`. If the complex of a graded
matrix $`\delta` over $`\Lambda`, for instance a Floer complex with completed counts, is homotopy
equivalent to $`M \otimes_{\mathbb{k}} \Lambda`, then $`\delta` has at least as many generators as
the total dimension of the homology of $`M` over $`\mathbb{k}`, summed over any finite set of
degrees ({forward}`TauCeti.NovikovSeries.sum_finrank_homology_le_card_of_homotopyEquiv`).

The two inputs are the field structure of $`\Lambda` and the invariance of the dimension of homology
under the field extension $`\mathbb{k} \to \Lambda`
({name}`TauCeti.finrank_homology_gradedMatrixComplex_map`), which lets the chain-rank inequality
over $`\Lambda` ({name}`TauCeti.sum_finrank_homology_le_card_of_homotopyEquiv_map`) count the
homology of $`M` itself. No map from $`\Lambda` back to $`\mathbb{k}` is used: when the period map
is nonzero, $`1 - e^h` is a unit of $`\Lambda` for every period $`h` of nonzero value, so no unital
map from $`\Lambda` to $`\mathbb{k}` sends every monomial to $`1`. Injectivity of $`N` is needed,
since a nonzero period of value zero makes $`\Lambda` fail to be a field.

In Hamiltonian Floer theory on a closed symplectic manifold whose first Chern class vanishes on
spheres, the Floer complex of a nondegenerate Hamiltonian has the contractible periodic orbits as
generators and integer degrees, its coefficients are the Novikov ring of the period group of
spherical classes modulo the kernel of the area, on which the area is injective, and the
Piunikhin–Salamon–Schwarz maps compare it with the Morse complex over that ring. The inequality then
bounds the number of contractible periodic orbits below by the total Betti number over
$`\mathbb{k}`.

## Main results

* {forward}`TauCeti.NovikovSeries.sum_finrank_homology_le_card_of_homotopyEquiv`: the chain-rank
  inequality over a Novikov field.

## References

* H. Hofer and D. A. Salamon, _Floer homology and Novikov rings_, in *The Floer memorial
  volume*, Progr. Math. 133 (1995), 483–524.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_,
  IAS/Park City Math. Ser. 7 (1999), 143–229, on the rank inequality for the Arnold conjecture.
-/

public section

noncomputable section

open Module

namespace TauCeti.NovikovSeries

universe v

variable {𝕜 : Type*} [Field 𝕜] {H : Type*} [AddCommGroup H] {N : H →+ ℝ} {A : Type*}
  [AddRightCancelSemigroup A] [One A] [DecidableEq A] {ι₁ ι : Type v} [Fintype ι₁] [Fintype ι]
  {e₁ : ι₁ → A} {δ : Matrix ι₁ ι₁ (NovikovSeries 𝕜 H N)}
  {hδ : ∀ i k, δ i k ≠ 0 → e₁ k = e₁ i + 1} {hδδ : δ * δ = 0} {e : ι → A} {D : Matrix ι ι 𝕜}
  {hD : ∀ i k, D i k ≠ 0 → e k = e i + 1} {hDD : D * D = 0}

/-- *The chain-rank inequality over a Novikov field.* Over a field {lean}`𝕜` with an injective
period map {lean}`N`, if the complex of a graded matrix {lean}`δ` over the Novikov ring
$`\Lambda = \operatorname{NovikovSeries}(\mathbb{k}, H, N)` is homotopy equivalent to the base
change $`M \otimes_{\mathbb{k}} \Lambda` of $`M = \operatorname{gradedMatrixComplex}(e, D)`, then
{lean}`δ` has at least as many generators as the total dimension of the homology of $`M` over
{lean}`𝕜`, summed over any finite set of degrees.
-/
theorem sum_finrank_homology_le_card_of_homotopyEquiv (hN : Function.Injective N)
    (E : HomotopyEquiv (gradedMatrixComplex e₁ δ hδ hδδ)
      (gradedMatrixComplex e (D.map (algebraMap 𝕜 (NovikovSeries 𝕜 H N)))
        (gradedMatrix_degree_map hD (map_zero _)) (gradedMatrix_map_mul_map_eq_zero hDD _)))
    (S : Finset A) :
    ∑ a ∈ S, finrank 𝕜 ((gradedMatrixComplex e D hD hDD).homology a) ≤ Fintype.card ι₁ :=
  letI := (isField_iff.2 ⟨Field.toIsField 𝕜, hN⟩).toField
  TauCeti.sum_finrank_homology_le_card_of_homotopyEquiv_map (algebraMap 𝕜 _) E S

end TauCeti.NovikovSeries
