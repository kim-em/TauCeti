/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Periodic.Unfold
public import TauCeti.RingTheory.NovikovSeries.ParityComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The integer complex of an index-graded Novikov matrix

Let $`\psi` (an additive homomorphism from $`H` to $`\mathbb{Z}`) be an index character on the deck
group $`H` of an abelian covering, and let $`D`, a matrix indexed by $`\iota \times \iota` with
entries in $`\operatorname{Nov}(R, H, N)`, be a matrix whose entry $`D(i, k)` is homogeneous of
$`\psi`-degree $`\deg i + 1 - \deg k`, with $`D \cdot D = 0`: the differential of a Floer–Novikov
complex with finitely many generators $`\iota`, read on reference lifts of degrees $`\deg i`. Fix
$`g : H` whose index $`\psi g` divides every index, and write $`K = \ker \psi`.

Over the Novikov ring $`\operatorname{Nov}(R, K, N|_K)` of the kernel, the lifts of the generators
modulo $`K` are the $`e^{j g} \cdot i` for $`i : \iota` and $`j : \mathbb{Z}`, of degree
$`\deg i + j \psi g`. They span the *integer complex*, graded by these degrees. Its term of degree
$`n` is free on the lifts of degree $`n`, one for each generator $`i` with
$`\psi g \mid n - \deg i`, namely $`e^{((n - \deg i) / \psi g) g} \cdot i`
({forward}`TauCeti.NovikovSeries.integerComplexBasis`). By invariance under the deck
transformations, the coefficient of the lift of $`k` of degree $`n + 1` in the differential of the
lift of $`i` of degree $`n` counts the trajectories from $`i` to the lifts $`e^h \cdot k` with
$`h \in ((\deg i + 1 - \deg k) / \psi g) \cdot g + K`. So it is the entry $`D(i, k)` moved to degree
$`0` and restricted to $`K`, the entry of the parity matrix
{name}`TauCeti.NovikovSeries.parityMatrix`, whatever $`n` is
({forward}`TauCeti.NovikovSeries.integerComplex_d_basis`). In particular the integer complex is
periodic of period $`|\psi g|`; when $`\psi \ne 0` and there is a generator, it has infinitely many
nonzero terms, each of finite rank.

The integer complex is built as the unfolding ({name}`TauCeti.PeriodicComplex.unfoldFunctor`) of the
complex of the parity matrix with the degrees read modulo $`\psi g`, the *cyclic complex*
({forward}`TauCeti.NovikovSeries.cyclicComplex`). When $`\psi = 0`, reading modulo $`0` keeps the
integer degrees, and the integer complex is the complex of the parity matrix with its integer
degrees.

When every index is even, reading the degrees of the cyclic complex modulo two gives the finite
based parity complex {name}`TauCeti.NovikovSeries.parityComplex`, with the same generators and the
same matrix. Its term of each parity is the sum of the terms of the cyclic complex of the residues
of that parity, and its differential is the sum of their differentials. So the parity complex is
exact in a parity exactly when the integer complex is exact in every degree of that parity
({forward}`TauCeti.NovikovSeries.parityComplex_exactAt_iff`), and it is acyclic exactly when the
integer complex is ({forward}`TauCeti.NovikovSeries.parityComplex_acyclic_iff`). This is the
relation of the finite parity complex with the relative integer complex of the covering. For a
bounded integer-graded chain complex, the analogous relation with its parity fold is
{name (scope := "TauCeti.Algebra.Homology.Periodic.ParityFold")}`ChainComplex.parityFold_exactAt_iff`.

## Main definitions

* {forward}`TauCeti.NovikovSeries.cyclicComplex`: the complex of the parity matrix graded by the
  degrees modulo $`\psi g`.
* {forward}`TauCeti.NovikovSeries.integerComplex`: the integer-graded complex of the lifts of the
  generators over $`\operatorname{Nov}(R, K, N|_K)`.
* {forward}`TauCeti.NovikovSeries.integerComplexBasis`: the basis of its term of degree $`n` given
  by the lifts of degree $`n`.

## Main results

* {forward}`TauCeti.NovikovSeries.integerComplex_d_basis`: the differential of the integer complex
  is read by rows from the parity matrix.
* {forward}`TauCeti.NovikovSeries.parityComplex_exactAt_iff`: the parity complex is exact in a
  parity exactly when the integer complex is exact in every degree of that parity.
* {forward}`TauCeti.NovikovSeries.parityComplex_acyclic_iff`: the parity complex is acyclic exactly
  when the integer complex is.

## References

* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic
  tori, I*, J. Symplectic Geom. 3 (2005), §2.
* M. Hutchings, Y.-J. Lee, *Circle-valued Morse theory, Reidemeister torsion, and Seiberg–Witten
  invariants of 3-manifolds*, Topology 38 (1999), §2.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti

namespace NovikovSeries

universe v

variable {R H : Type*} [AddCommGroup H] {N : H →+ ℝ} (ψ : H →+ ℤ) [CommRing R] {ι : Type v}
  [Fintype ι] {g : H} {deg : ι → ℤ} {D : Matrix ι ι (NovikovSeries R H N)}
  (hg : ∀ h, ψ g ∣ ψ h) (hD : ∀ i k, D i k ∈ gradeBy R N ψ (deg i + 1 - deg k)) (hDD : D * D = 0)

variable (g deg D) in
/-- *The cyclic complex* of a matrix {lean}`D` of Novikov series on {lean}`H` whose entries are
homogeneous of degree $`\deg i + 1 - \deg k`, with $`D \cdot D = 0`: the complex of free modules
over the Novikov series on $`\ker \psi` on the generators graded by their degrees modulo
{lean}`ψ g`, with differential the parity matrix of {lean}`D`. Its unfolding is the integer complex
({forward}`integerComplex`). -/
abbrev cyclicComplex :
    HomologicalComplex (ModuleCat (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype)))
      (ComplexShape.up (ZMod (ψ g).natAbs)) :=
  gradedMatrixComplex (fun i ↦ (deg i : ZMod (ψ g).natAbs)) (parityMatrix ψ g deg D)
    (intCast_deg_eq_add_one_of_parityMatrix_ne_zero_of_dvd (fun h ↦ Int.natAbs_dvd.2 (hg h)) hD)
    (parityMatrix_mul_self_eq_zero hg hD hDD)

variable (g deg D) in
/-- *The integer complex* of a matrix {lean}`D` of Novikov series on {lean}`H` whose entries are
homogeneous of degree $`\deg i + 1 - \deg k`, with $`D \cdot D = 0`: the integer-graded complex over
the Novikov series on $`\ker \psi` of the lifts $`e^{j g} \cdot i` of the generators, of degrees
$`\deg i + j \psi g`. It is the unfolding of the cyclic complex; its term of degree $`n` has the
generators with a lift of degree $`n` as a basis ({forward}`integerComplexBasis`), and its
differential is read by rows from the parity matrix ({forward}`integerComplex_d_basis`). -/
abbrev integerComplex :
    CochainComplex (ModuleCat (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))) ℤ :=
  (PeriodicComplex.unfoldFunctor _ (ψ g).natAbs).obj (cyclicComplex ψ g deg D hg hD hDD)

/-- The basis of the term of degree {lean}`n` of the integer complex given by the lifts of degree
{lean}`n`: one lift $`e^{((n - \deg i) / \psi g) g} \cdot i` for each generator $`i` with
$`\psi g \mid n - \deg i`. -/
def integerComplexBasis (n : ℤ) :
    Module.Basis {i // ψ g ∣ n - deg i} (NovikovSeries R ψ.ker (N.comp ψ.ker.subtype))
      ((integerComplex ψ g deg D hg hD hDD).X n) :=
  (gradedMatrixComplexBasis _ _ _ _ (n : ZMod (ψ g).natAbs)).reindex
    (Equiv.subtypeEquivRight fun i ↦ by rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natAbs_dvd])

/-- *The differential of the integer complex* sends the lift of {lean}`i` of degree {lean}`n` to the
sum of the lifts of degree $`n + 1` of the generators $`k`, with the entries
$`\operatorname{parityMatrix}(i, k)` of the parity matrix as coefficients. -/
theorem integerComplex_d_basis (n : ℤ) (i : {i // ψ g ∣ n - deg i}) :
    ((integerComplex ψ g deg D hg hD hDD).d n (n + 1)).hom (integerComplexBasis ψ hg hD hDD n i) =
      ∑ k : {k // ψ g ∣ n + 1 - deg k},
        parityMatrix ψ g deg D i k • integerComplexBasis ψ hg hD hDD (n + 1) k := by
  rw [PeriodicComplex.unfoldFunctor_obj_d]
  simp only [integerComplexBasis, Module.Basis.reindex_apply]
  rw [gradedMatrixComplex_d_basis]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun k ↦ by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Int.natAbs_dvd]) _ _ fun k ↦ by simp

variable (hψ : ∀ h, Even (ψ h))

/-- *The parity complex and the integer complex.* If every index is even, the finite parity complex
is exact in the parity {lean}`p` exactly when the integer complex is exact in every degree of parity
{lean}`p`. -/
theorem parityComplex_exactAt_iff (p : ZMod 2) :
    (parityComplex ψ g deg D hg hψ hD hDD).ExactAt p ↔
      ∀ n : ℤ, (n : ZMod 2) = p → (integerComplex ψ g deg D hg hD hDD).ExactAt n := by
  have h2 : 2 ∣ (ψ g).natAbs := even_iff_two_dvd.1 (Int.natAbs_even.2 (hψ g))
  rw [gradedMatrixComplex_exactAt_iff_forall_of_map
    (hD := intCast_deg_eq_add_one_of_parityMatrix_ne_zero_of_dvd
      (fun h ↦ Int.natAbs_dvd.2 (hg h)) hD) (ZMod.castHom h2 (ZMod 2)).toAddMonoidHom
    (ZMod.castHom h2 (ZMod 2)).map_one (fun i ↦ by simp) p, ZMod.intCast_surjective.forall]
  simp

/-- *The parity complex and the integer complex*, acyclicity: if every index is even, the finite
parity complex is acyclic exactly when the integer complex is. -/
theorem parityComplex_acyclic_iff :
    (parityComplex ψ g deg D hg hψ hD hDD).Acyclic ↔
      (integerComplex ψ g deg D hg hD hDD).Acyclic := by
  have h2 : 2 ∣ (ψ g).natAbs := even_iff_two_dvd.1 (Int.natAbs_even.2 (hψ g))
  rw [PeriodicComplex.unfoldFunctor_acyclic_iff]
  exact gradedMatrixComplex_acyclic_iff_of_map (ZMod.castHom h2 (ZMod 2)).toAddMonoidHom
    (ZMod.castHom h2 (ZMod 2)).map_one fun i ↦ by simp

end NovikovSeries

end TauCeti
