/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
import scripts.DocRoles

set_option doc.verso true

/-!
# The identity $`P_A(B) = 0` is closed in the Zariski topology

For square matrices $`A` of size $`m` and $`B` of size $`n` over a commutative ring, write
$`P_A(X) = \det(X - A)` for the characteristic polynomial of $`A`. The entries of the $`n \times n`
matrix $`P_A(B)` are polynomials, with integer coefficients, in the entries of $`A` and $`B`
({forward}`Matrix.charpolyEvalPoly`, {forward}`Matrix.charpolyEvalPoly_map_aeval`). Hence the set of
pairs $`(A, B)` with $`P_A(B) = 0` is a zero locus: if $`P_A(B) = 0` for every pair in a set $`S`,
then also for every pair in the Zariski closure of $`S`
({forward}`Matrix.aeval_charpoly_eq_zero_of_mem_zariskiClosure`).

For two finite-dimensional representations $`\rho`, $`s` of a monoid $`\Gamma` over a field $`K`
with $`P_{\rho(g)}(s(g)) = 0` for every $`g` (as arises for Frobenius identities of Galois
representations), the identity therefore holds on the Zariski closure of the image
$`(\rho, s)(\Gamma)`, in any bases
({forward}`Representation.aeval_charpoly_eq_zero_of_mem_zariskiClosure`). Points of
$`K^{m\times m} \times K^{n\times n}` are written as functions on
$`(m \times m) \oplus (n \times n)` ({forward}`Matrix.pairPoint`), the affine coordinates used by
{name}`MvPolynomial.zariskiClosure`.

## Main definitions

* {forward_lean}`Matrix.pairPoint A B`: the pair $`(A, B)` as a point of affine space with
  coordinates $`(m \times m) \oplus (n \times n)`.
* {forward}`Matrix.charpolyEvalPoly` applied to $`R`, $`m` and $`n`: the universal matrix $`P_A(B)`
  with entries in $`R[a_{ij}, b_{kl}]`.

## Main results

* {forward}`Matrix.charpolyEvalPoly_map_aeval`: evaluating
  {forward (full := Matrix.charpolyEvalPoly)}`charpolyEvalPoly` at $`(A, B)` gives $`P_A(B)`;
  {forward}`Matrix.aeval_charpolyEvalPoly_apply` is the entrywise form.
* {forward}`Matrix.aeval_charpoly_eq_zero_of_mem_zariskiClosure`: $`P_A(B) = 0` passes to the
  Zariski closure.
* {forward}`Representation.aeval_charpoly_eq_zero_of_mem_zariskiClosure`: the same for the image of
  a pair of representations in bases.

## References

* G. Boxer, F. Calegari, T. Gee, V. Pilloni, _Modularity theorems for abelian surfaces_, §4.11,
  proofs of Propositions 4.11.1 and 4.11.2: $`P_A(B)` is polynomial in the entries of $`A` and $`B`,
  so the identity $`P_{\rho(g)}(s(g)) = 0` holds on the Zariski closure of the image of
  $`(\rho, s)`.
-/

public section

open Polynomial

namespace Matrix

variable {m n : Type*}

/-- The pair $`(A, B)` of square matrices as a point of affine space with coordinates
$`(m \times m) \oplus (n \times n)`: the entries of {lean}`A`, then those of {lean}`B`. -/
def pairPoint {K : Type*} (A : Matrix m m K) (B : Matrix n n K) : (m × m) ⊕ (n × n) → K :=
  Sum.elim (fun ij ↦ A ij.1 ij.2) fun ij ↦ B ij.1 ij.2

@[simp]
theorem pairPoint_inl {K : Type*} (A : Matrix m m K) (B : Matrix n n K) (i j : m) :
    pairPoint A B (Sum.inl (i, j)) = A i j :=
  (rfl)

@[simp]
theorem pairPoint_inr {K : Type*} (A : Matrix m m K) (B : Matrix n n K) (i j : n) :
    pairPoint A B (Sum.inr (i, j)) = B i j :=
  (rfl)

section Universal

variable (R : Type*) [CommRing R] (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The universal matrix $`P_A(B)`: the characteristic polynomial of the generic $`m \times m`
matrix $`(a_{ij})` evaluated at the generic $`n \times n` matrix $`(b_{kl})`, with entries in the
polynomial ring $`R[a_{ij}, b_{kl}]` (variables indexed by $`(m \times m) \oplus (n \times n)`). -/
noncomputable def charpolyEvalPoly : Matrix n n (MvPolynomial ((m × m) ⊕ (n × n)) R) :=
  aeval (of fun k l ↦ MvPolynomial.X (Sum.inr (k, l)))
    (of fun i j ↦ (MvPolynomial.X (Sum.inl (i, j)) : MvPolynomial ((m × m) ⊕ (n × n)) R)).charpoly

variable {R m n}

/-- *$`P_A(B)` is polynomial in the entries.* Evaluating the universal matrix
{lean}`charpolyEvalPoly R m n` at the point $`(A, B)`, for matrices over an {lean}`R`-algebra
{lean}`K`, gives $`P_A(B)`. -/
@[simp]
theorem charpolyEvalPoly_map_aeval {K : Type*} [CommRing K] [Algebra R K] (A : Matrix m m K)
    (B : Matrix n n K) :
    (charpolyEvalPoly R m n).map (MvPolynomial.aeval (pairPoint A B)) = aeval B A.charpoly := by
  set φ : MvPolynomial ((m × m) ⊕ (n × n)) R →+* K := ↑(MvPolynomial.aeval (R := R) (pairPoint A B))
  have hA : (of fun i j ↦ (MvPolynomial.X (Sum.inl (i, j)) :
      MvPolynomial ((m × m) ⊕ (n × n)) R)).map φ = A := by
    ext i j
    simp [φ]
  have hB : (of fun k l ↦ (MvPolynomial.X (Sum.inr (k, l)) :
      MvPolynomial ((m × m) ⊕ (n × n)) R)).map φ = B := by
    ext k l
    simp [φ]
  have h : (algebraMap K (Matrix n n K)).comp φ = φ.mapMatrix.comp (algebraMap _ _) :=
    RingHom.ext fun c ↦ by simp [algebraMap_eq_diagonal, diagonal_map]
  -- The first two rewrites present entrywise evaluation as the ring hom `φ.mapMatrix`, the form
  -- in which `map_aeval_eq_aeval_map` moves it inside `aeval`; `charpoly_map` then moves it inside
  -- `charpoly`, and `hA`, `hB` identify the evaluated generic matrices.
  rw [← RingHom.coe_coe, ← RingHom.mapMatrix_apply, charpolyEvalPoly, map_aeval_eq_aeval_map h,
    ← charpoly_map, RingHom.mapMatrix_apply, hA, hB]

/-- Entrywise form of {name}`Matrix.charpolyEvalPoly_map_aeval`: evaluating the $`(i, j)` entry of
{lean}`charpolyEvalPoly R m n` at the point $`(A, B)` gives the $`(i, j)` entry of $`P_A(B)`. -/
@[simp]
theorem aeval_charpolyEvalPoly_apply {K : Type*} [CommRing K] [Algebra R K] (A : Matrix m m K)
    (B : Matrix n n K) (i j : n) :
    MvPolynomial.aeval (pairPoint A B) (charpolyEvalPoly R m n i j) = aeval B A.charpoly i j := by
  rw [← charpolyEvalPoly_map_aeval (R := R), map_apply]

/-- *The identity $`P_A(B) = 0` passes to the Zariski closure.* Let {lean}`K` be a field over a
field {lean}`k`. If $`P_A(B) = 0` for every pair $`(A, B)` in a set {lean}`S` of pairs of matrices
over {lean}`K`, then $`P_A(B) = 0` for every pair whose point lies in the Zariski closure of
{lean}`S` with respect to equations over {lean}`k`. -/
theorem aeval_charpoly_eq_zero_of_mem_zariskiClosure (k : Type*) {K : Type*} [Field k]
    [Field K] [Algebra k K] {S : Set (Matrix m m K × Matrix n n K)}
    (hS : ∀ p ∈ S, aeval p.2 p.1.charpoly = 0) {A : Matrix m m K} {B : Matrix n n K}
    (h : pairPoint A B ∈ MvPolynomial.zariskiClosure k ((fun p ↦ pairPoint p.1 p.2) '' S)) :
    aeval B A.charpoly = 0 := by
  rw [← charpolyEvalPoly_map_aeval (R := k)]
  ext i j
  refine MvPolynomial.mem_zariskiClosure_iff.1 h _ ?_
  rintro _ ⟨p, hp, rfl⟩
  rw [aeval_charpolyEvalPoly_apply, hS p hp, Matrix.zero_apply]

end Universal

end Matrix

namespace Representation

variable {Γ K M N ι κ : Type*} [Monoid Γ] [Field K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] [AddCommGroup N] [Module K N] [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- *The identity $`P_{\rho(g)}(s(g)) = 0` holds on the Zariski closure of the image.* Let {lean}`ρ`
and {lean}`s` be representations of a monoid {lean}`Γ` on finite-dimensional spaces over a field
{lean}`K`, with bases {lean}`bM` and {lean}`bN`, and suppose that $`P_{\rho(g)}(s(g)) = 0` for every
$`g \in \Gamma`. Then $`P_A(B) = 0` for every pair of matrices $`(A, B)` in the Zariski closure, for
equations over a subfield {lean}`k`, of the image $`\{([\rho(g)], [s(g)]) : g \in \Gamma\}` in these
bases. -/
theorem aeval_charpoly_eq_zero_of_mem_zariskiClosure (k : Type*) [Field k] [Algebra k K]
    (ρ : Representation K Γ M) (s : Representation K Γ N) (bM : Module.Basis ι K M)
    (bN : Module.Basis κ K N) (hρs : ∀ g, aeval (s g) (ρ g).charpoly = 0)
    {A : Matrix ι ι K} {B : Matrix κ κ K}
    (h : Matrix.pairPoint A B ∈ MvPolynomial.zariskiClosure k
      (Set.range fun g ↦ Matrix.pairPoint (LinearMap.toMatrix bM bM (ρ g))
        (LinearMap.toMatrix bN bN (s g)))) :
    aeval B A.charpoly = 0 := by
  refine Matrix.aeval_charpoly_eq_zero_of_mem_zariskiClosure k
    (S := Set.range fun g ↦ (LinearMap.toMatrix bM bM (ρ g), LinearMap.toMatrix bN bN (s g)))
    ?_ (by rwa [← Set.range_comp])
  rintro _ ⟨g, rfl⟩
  simpa [LinearMap.toMatrixAlgEquiv, hρs g] using
    aeval_algHom_apply (LinearMap.toMatrixAlgEquiv bN) (s g) (ρ g).charpoly

end Representation
