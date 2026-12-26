/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BrauerCharacter.Multiplicity
public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Basic
import TauCeti.RepresentationTheory.OfModule
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective characters

Let $`k` be an algebraically closed field of characteristic $`p`, $`G` a finite group, and $`\tau` a
group isomorphism of the $`m`-th roots of unity of $`k` with those of a field $`L` of characteristic
zero. The *projective character* of a projective $`k[G]`-module is its Brauer character: for the
projective cover $`P_{\varphi}` of a simple module $`S_{\varphi}` this is the function
$`\Phi_{\varphi}` of Webb's §9.5 and §10.2 — under the admissibility condition that the order of
every $`p`-regular element divides $`m`. Under that condition, for a lift of $`P_{\varphi}` to a
$`p`-modular system whose comparison of roots of unity is the one fixed by $`\tau`, the ordinary
character of the lift agrees with the Brauer character of $`P_{\varphi}` on the $`p`-regular
elements
({name (scope := "TauCeti.RepresentationTheory.BrauerCharacter.Lattice")}`Representation.brauerCharacter_baseChange_eq_character`),
both vanish off them, and the values at the $`p`-regular elements are sums of roots of unity of $`L`
with no truncation ({name}`Representation.exists_brauerCharacter_eq_sum`, applied through
{forward}`TauCeti.projectiveCharacter_def`). For inadmissible $`m` the same formula still defines a
function, but eigenvalues outside the $`m`-th roots of unity are truncated by the lift along
$`\tau`, and the identification with ordinary characters of lifts can fail.

The main result is the expansion of a projective character in the irreducible Brauer
characters by the entries of the Cartan matrix: for a projective cover $`P(j)` of a simple
module $`S(j)`,

$`\Phi(j) = \sum_i C(i, j) \cdot \varphi(i)`,

where $`\varphi i` is the irreducible Brauer character of $`S(i)`. The proof applies the general
expansion of a Brauer character in the irreducible Brauer characters by Jordan–Hölder multiplicities
— {name}`Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity`, proved in
{module}`TauCeti.RepresentationTheory.BrauerCharacter.Multiplicity` and imported here only as an
ingredient — to the representation on the underlying module of $`P(j)`, and identifies the
multiplicity of $`S(i)` in the underlying module of $`P(j)` with the Cartan entry $`C(i, j)`. This
is the $`p`-regular shadow of the identity $`\Phi_{\varphi} = \sum_{\chi} d_{\chi\varphi} \chi` over
a $`p`-modular system: restricting it to the $`p`-regular elements and expanding each ordinary
character there gives the Cartan entries
$`\sum_{\chi} d_{\chi\varphi} d_{\chi\psi} = (D^T D)_{\psi\varphi}` — this reading of the entries as
a product $`D^T D` is for families indexed so that $`P(j)` is the projective cover of $`S(j)` for
each $`j`; for independently ordered families it holds after the corresponding reindexing of the
columns.

## Main definitions

* {forward}`TauCeti.projectiveCharacter`: the projective character $`\Phi` of a finite projective
  $`k[G]`-module, as a function $`G \to L`.

## Main results

* {forward}`TauCeti.projectiveCharacter_eq_sum_cartanMatrix_mul`: the expansion
  $`\Phi(j) = \sum_i C(i, j) \cdot \varphi(i)` of a projective character in the irreducible Brauer
  characters.
* {forward}`TauCeti.projectiveCharacter_of_not_coprime`: a projective character vanishes at the
  $`p`-singular elements.
* {forward}`TauCeti.projectiveCharacter_mem_classFunction`: a projective character is a class
  function.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, §9.5, pp. 157–160, §10.1,
  Proposition 10.1.3(5) and Example 10.1.4, and §10.2, pp. 174–178.
* J. M. Martínez, _Modular representation theory of finite groups_, course notes, Firenze 2024,
  Lecture 1, Proposition 1.12, p. 5.
-/

public section

open MonoidAlgebra Module

public section

namespace TauCeti

open CategoryTheory

universe u v

section ProjectiveCharacter

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {L : Type*} [CommRing L] {m : ℕ} [NeZero m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {G : Type u} [Monoid G] [Fintype G]
  (P : (finiteProjectiveModules (MonoidAlgebra k G)).FullSubcategory)
  [Module k ↥P.obj] [IsScalarTower k (MonoidAlgebra k G) ↥P.obj]
  [FiniteDimensional k ↥P.obj]

/-- *The projective character $`\Phi`.* The projective character of the finite projective
$`k[G]`-module {lean}`P` is its Brauer character: the function $`G \to L` recording the eigenvalue
data of the group elements, through the fixed identification {lean}`τ` of the prime-to-{lean}`p`
roots of unity. For the projective cover of a simple module this is the function $`\Phi_{\varphi}`
of Webb's §9.5 and §10.2: under the admissibility condition that the order of every
{lean}`p`-regular element divides {lean}`m`, it is the restriction to the {lean}`p`-regular elements
of the ordinary character of any lift of {lean}`P` to a {lean}`p`-modular system whose comparison of
roots of unity is the one fixed by {lean}`τ`; for inadmissible {lean}`m` the eigenvalues outside the
{lean}`m`-th roots of unity are truncated by the lift along {lean}`τ`. -/
noncomputable def projectiveCharacter : G → L :=
  (_root_.Representation.ofModule' (k := k) (G := G) ↥P.obj).brauerCharacter p τ

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- The projective character is the Brauer character of the projective module. -/
theorem projectiveCharacter_def :
    projectiveCharacter (p := p) τ P =
      (_root_.Representation.ofModule' (k := k) (G := G) ↥P.obj).brauerCharacter p τ := by
  simp [projectiveCharacter]

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- A projective character vanishes at the {lean}`p`-singular elements. -/
theorem projectiveCharacter_of_not_coprime {g : G} (hg : ¬ p.Coprime (orderOf g)) :
    projectiveCharacter (p := p) τ P g = 0 := by
  rw [projectiveCharacter_def]
  exact _root_.Representation.brauerCharacter_of_not_coprime p τ _ hg

end ProjectiveCharacter

section ProjectiveCharacterGroup

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {L : Type*} [CommRing L] {m : ℕ} [NeZero m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {G : Type u} [Group G] [Fintype G]
  (P : (finiteProjectiveModules (MonoidAlgebra k G)).FullSubcategory)
  [Module k ↥P.obj] [IsScalarTower k (MonoidAlgebra k G) ↥P.obj]
  [FiniteDimensional k ↥P.obj]

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- A projective character is a class function: it is constant on conjugacy classes. -/
theorem projectiveCharacter_mem_classFunction :
    projectiveCharacter (p := p) τ P ∈ ClassFunction L G := by
  rw [projectiveCharacter_def]
  exact _root_.Representation.brauerCharacter_mem_classFunction p τ _

end ProjectiveCharacterGroup

section ProjectiveCharacterExpansion

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p]
  {L : Type*} [CommRing L] {m : ℕ} [NeZero m] (τ : rootsOfUnity m k ≃* rootsOfUnity m L)
  {G : Type u} [Monoid G] [Fintype G] {I : Type v} [Fintype I]
  (P : I → (finiteProjectiveModules (MonoidAlgebra k G)).FullSubcategory)
  (S : I → FGModuleCat.{u} (MonoidAlgebra k G))
  [∀ i, IsSimpleModule (MonoidAlgebra k G) (S i)]
  [IsArtinianRing (MonoidAlgebra k G)]
  [∀ i, Module k ↥(P i).obj] [∀ i, Module k ↥(S i).obj]
  [∀ i, IsScalarTower k (MonoidAlgebra k G) ↥(P i).obj]
  [∀ i, IsScalarTower k (MonoidAlgebra k G) ↥(S i).obj]
  [∀ i, FiniteDimensional k ↥(P i).obj] [∀ i, FiniteDimensional k ↥(S i).obj]

omit [IsAlgClosed k] [Fact (Nat.Prime p)] [CharP k p] [Fintype G] in
/-- *Expansion of a projective character in the irreducible Brauer characters* (Webb, Example
10.1.4). The projective character of the projective cover {lean}`P j` is the sum over the simple
modules $`S(i)` of the Cartan matrix entry $`C(i, j)`, times the irreducible Brauer character of
$`S(i)`. This is the {lean}`p`-regular shadow of the identity
$`\Phi(j) = \sum_{\chi} d(\chi, j) \cdot \chi` over a {lean}`p`-modular system (under the
admissibility condition that the order of every {lean}`p`-regular element divides {lean}`m`):
expanding each ordinary character $`\chi` on the {lean}`p`-regular elements in the irreducible
Brauer characters turns the decomposition numbers $`d \chi j` into the Cartan entries
$`\sum_{\chi} d(\chi, i) \cdot d(\chi, j) = (D^T D)(i, j)`. The reading of the entries as the
product $`D^T D` is for the families as indexed here when {lean}`P j` is the projective cover of
{lean}`S j` for each {lean}`j`; the theorem itself is stated for the two independently given
families {lean}`P` and {lean}`S`, and for independently ordered families the $`D^T D` reading holds
after the corresponding reindexing of the columns. -/
theorem projectiveCharacter_eq_sum_cartanMatrix_mul
    (hind : ∀ i, IsIndecomposableModule (MonoidAlgebra k G) (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[MonoidAlgebra k G] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[MonoidAlgebra k G] (S j : Type u)))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (j : I) (g : G) :
    projectiveCharacter (p := p) τ (P j) g =
      ∑ i, (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j : L) *
        (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj).brauerCharacter p τ g := by
  have hpair : Pairwise fun i j ↦ IsEmpty ((_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj).Equiv (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S j).obj)) := by
    intro i j hij
    exact ⟨fun φ ↦ (hSnoniso hij).elim
      ((TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj).symm.trans
        ((TauCeti.Representation.asModuleLinearEquivOfEquiv φ).trans
          (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S j).obj)))⟩
  have hcomp : ∀ (W' : Type u) [AddCommGroup W'] [Module k W'] [FiniteDimensional k W']
      (τ' : _root_.Representation k G W'), τ'.IsIrreducible →
        ∃ i, Nonempty (τ'.Equiv (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj)) := by
    intro W' _ _ _ τ' hτ'
    have hsimple : IsSimpleModule (MonoidAlgebra k G) τ'.asModule :=
      (_root_.Representation.irreducible_iff_isSimpleModule_asModule τ').mp hτ'
    obtain ⟨i, ⟨e⟩⟩ := (TauCeti.isExhaustiveSimpleFamily_iff S).mp hSexhaustive
      (@FGModuleCat.of (MonoidAlgebra k G) _ τ'.asModule _ _
        (Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k G) τ'.asModule)) hsimple
    exact ⟨i, ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv
      (e.trans (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj).symm)⟩⟩
  have hterm : ∀ i, (TauCeti.jordanHolderMultiplicity (MonoidAlgebra k G)
      (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(P j).obj).asModule (_root_.Representation.ofModule' (k := k) (G := G)
          ↥(S i).obj).asModule : ℤ) =
      TauCeti.cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j := by
    intro i
    rw [TauCeti.cartanMatrix_apply]
    exact_mod_cast (TauCeti.jordanHolderMultiplicity_eq_of_linearEquiv
      (TauCeti.Representation.ofModule'AsModuleEquiv ↥(P j).obj) _).trans
      (TauCeti.jordanHolderMultiplicity_congr (R := MonoidAlgebra k G) (M := ↥(P j).obj)
        (TauCeti.Representation.ofModule'AsModuleEquiv ↥(S i).obj))
  have key := _root_.Representation.brauerCharacter_eq_sum_jordanHolderMultiplicity
    p τ hpair hcomp g
    (ρ := _root_.Representation.ofModule' (k := k) (G := G) ↥(P j).obj)
    (σ := fun i ↦ _root_.Representation.ofModule' (k := k) (G := G) ↥(S i).obj)
  rw [projectiveCharacter_def, key]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← hterm i]
  push_cast
  -- The two multiplicity terms are definitionally equal: `FGModuleCat` coercion of `S i`
  -- is the module underlying `(Representation.ofModule' (S i)).asModule`.
  rfl

end ProjectiveCharacterExpansion

end TauCeti
