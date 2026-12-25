/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp
import TauCeti.LinearAlgebra.Charpoly.Trace
import TauCeti.LinearAlgebra.End.MulGenerator
import scripts.DocRoles

set_option doc.verso true

/-!
# Field actions whose characteristic polynomials have coefficients in the base field

Let $`K \subseteq L` be fields, $`V` a finite-dimensional $`L`-vector space and $`F` a finite
separable field extension of $`K` acting $`L`-linearly on $`V` through a $`K`-algebra map $`\rho`
from $`F` to {name}`Module.End` $`L` $`V` (the $`L`-linear endomorphisms of $`V`). Suppose that the
characteristic polynomial over $`L` of every $`\rho \beta` has its coefficients in $`K`. Then
$`[F : K]` divides $`\dim_L V`, and every $`\rho \beta` has the characteristic polynomial of
multiplication by $`\beta` on $`F`, raised to the power $`\dim_L V / [F : K]`
({forward}`AlgHom.charpoly_eq_map_charpoly_lmul_pow`). Consequently
$`\operatorname{trace}(\rho(\beta)) = (\dim_L V / [F : K]) \cdot \operatorname{Tr}_{F/K} \beta` and
$`\det (\rho \beta) = N_{F/K}(\beta)^{\dim_L V / [F : K]}`.

The key input is {name}`LinearMap.exists_charpoly_eq_map_pow_of_mem_lifts`: an endomorphism killed,
up to nilpotence, by an irreducible monic $`p \in K[X]` and whose characteristic polynomial has
coefficients in $`K` has characteristic polynomial a power of $`p`. Over $`L` itself $`p` may split
into several factors, which a priori could occur with different multiplicities; rationality of the
characteristic polynomial forces them to occur equally often.

This is the linear algebra behind the trace and degree of an endomorphism of an abelian variety
lying in a subfield $`F` of its rational endomorphism algebra: there $`V` is the rational
$`\mathcal{l}`-adic Tate module, $`L = \mathbb{Q}_{\mathcal{l}}` and $`K = \mathbb{Q}`. Without
rationality of the characteristic polynomials the conclusion fails: $`\mathbb{Q}(i)` acting on the
one-dimensional $`\mathbb{Q}(i)`-vector space by multiplication has
$`[\mathbb{Q}(i) : \mathbb{Q}] = 2`, which does not divide $`1`. Separability of $`F / K` is also
needed: for a purely inseparable $`F / K` of degree $`p^2` and exponent one, every element $`\beta`
of $`F` acting on $`V = F^p` has characteristic polynomial $`X^p - \beta^p \in K[X]`, while $`p^2`
does not divide $`p`.

## Main results

* {forward}`AlgHom.finrank_dvd_finrank_of_charpoly_mem_lifts`: $`[F : K]` divides $`\dim_L V`.
* {forward}`AlgHom.charpoly_eq_map_charpoly_lmul_pow`: the characteristic polynomial of
  $`\rho \beta` is that of multiplication by $`\beta` on $`F`, to the power $`\dim_L V / [F : K]`.
* {forward}`AlgHom.trace_eq_nsmul_algebraMap_trace` and
  {forward}`AlgHom.det_eq_algebraMap_norm_pow`: the trace and determinant of $`\rho \beta` are
  $`(\dim_L V / [F : K]) \cdot \operatorname{Tr}_{F/K} \beta` and
  $`N_{F/K}(\beta)^{\dim_L V / [F : K]}`.

## References

* J. S. Milne, _Abelian Varieties_, version 2.00 (2008), Proposition 10.23 and its proof.
-/

public section

open Polynomial Module IntermediateField

namespace AlgHom

variable {K L V : Type*} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module L V]
  [Module K V] [IsScalarTower K L V] [FiniteDimensional L V] {F : Type*} [Field F] [Algebra K F]

/-- For $`\beta \in F`, the characteristic polynomial of {lean}`ρ β` is a power of the minimal
polynomial of {lean}`β`, to the power $`k` with
$`k \cdot \deg(\operatorname{minpoly}(K, \beta)) = \dim_L V`. -/
private theorem exists_charpoly_eq_map_minpoly_pow [FiniteDimensional K F]
    (ρ : F →ₐ[K] Module.End L V) (β : F) (hβ : (ρ β).charpoly ∈ lifts (algebraMap K L)) :
    ∃ k, (ρ β).charpoly = (minpoly K β).map (algebraMap K L) ^ k ∧
      k * (minpoly K β).natDegree = finrank L V := by
  have hint : IsIntegral K β := .of_finite K β
  refine (ρ β).exists_charpoly_eq_map_pow_of_mem_lifts (minpoly.irreducible hint)
    (minpoly.monic hint) ?_ hβ
  rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero]
  exact IsNilpotent.zero

/-- If $`F / K` is finite separable and acts on a finite-dimensional {lean}`L`-vector space
{lean}`V` through {lean}`ρ : F →ₐ[K] Module.End L V` with characteristic polynomials over {lean}`K`,
then $`[F : K]` divides $`\dim_L V`. -/
theorem finrank_dvd_finrank_of_charpoly_mem_lifts [FiniteDimensional K F]
    [Algebra.IsSeparable K F] (ρ : F →ₐ[K] Module.End L V)
    (hρ : ∀ β, (ρ β).charpoly ∈ lifts (algebraMap K L)) : finrank K F ∣ finrank L V := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K F
  obtain ⟨k, -, hk⟩ := exists_charpoly_eq_map_minpoly_pow ρ α (hρ α)
  rw [← IntermediateField.adjoin.finrank (.of_finite K α), hα,
    IntermediateField.finrank_top'] at hk
  exact ⟨k, by rw [← hk, mul_comm]⟩

/-- *Characteristic polynomials of a field action with coefficients in the base field.* Let $`F / K`
be finite separable, acting on a finite-dimensional {lean}`L`-vector space {lean}`V` through
{lean}`ρ : F →ₐ[K] Module.End L V`, such that every {lean}`ρ β` has its characteristic polynomial in
$`K[X]`. Then the characteristic polynomial of {lean}`ρ β` is that of multiplication by {lean}`β` on
{lean}`F`, raised to the power $`\dim_L V / [F : K]`. (Milne, _Abelian Varieties_, Proposition
10.23.) -/
theorem charpoly_eq_map_charpoly_lmul_pow [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (ρ : F →ₐ[K] Module.End L V) (hρ : ∀ β, (ρ β).charpoly ∈ lifts (algebraMap K L)) (β : F) :
    (ρ β).charpoly =
      (Algebra.lmul K F β).charpoly.map (algebraMap K L) ^ (finrank L V / finrank K F) := by
  obtain ⟨m, hm⟩ := finrank_dvd_finrank_of_charpoly_mem_lifts ρ hρ
  obtain ⟨k, hk, hkd⟩ := exists_charpoly_eq_map_minpoly_pow ρ β (hρ β)
  have hj := TauCeti.charpoly_lmul_eq_minpoly_pow (k := K) β
  set j := finrank K⟮β⟯ F
  have hjd : j * (minpoly K β).natDegree = finrank K F := by
    rw [← (minpoly.monic (.of_finite K β)).natDegree_pow, ← hj, LinearMap.charpoly_natDegree]
  have hd : 0 < (minpoly K β).natDegree := minpoly.natDegree_pos (.of_finite K β)
  have hf : 0 < finrank K F := finrank_pos
  -- comparing `k * d = dim V = [F : K] * m = j * d * m` gives `k = j * m`
  have hkjm : k = j * m := by
    refine Nat.eq_of_mul_eq_mul_right hd ?_
    rw [hkd, hm, ← hjd]
    ring
  rw [hk, hj, hm, Nat.mul_div_cancel_left _ hf, hkjm, Polynomial.map_pow, pow_mul]

/-- With the hypotheses of {name}`AlgHom.charpoly_eq_map_charpoly_lmul_pow`, the trace of
{lean}`ρ β` is $`(\dim_L V / [F : K]) \cdot \operatorname{Tr}_{F/K} \beta`. -/
theorem trace_eq_nsmul_algebraMap_trace [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (ρ : F →ₐ[K] Module.End L V) (hρ : ∀ β, (ρ β).charpoly ∈ lifts (algebraMap K L)) (β : F) :
    LinearMap.trace L V (ρ β) =
      (finrank L V / finrank K F) • algebraMap K L (Algebra.trace K F β) :=
  LinearMap.trace_eq_nsmul_algebraMap_trace_of_charpoly_eq_map_pow
    (charpoly_eq_map_charpoly_lmul_pow ρ hρ β)

/-- With the hypotheses of {name}`AlgHom.charpoly_eq_map_charpoly_lmul_pow`, the determinant of
{lean}`ρ β` is $`N_{F/K}(\beta)^{\dim_L V / [F : K]}`. -/
theorem det_eq_algebraMap_norm_pow [FiniteDimensional K F] [Algebra.IsSeparable K F]
    (ρ : F →ₐ[K] Module.End L V) (hρ : ∀ β, (ρ β).charpoly ∈ lifts (algebraMap K L)) (β : F) :
    LinearMap.det (ρ β) = algebraMap K L (Algebra.norm K β) ^ (finrank L V / finrank K F) :=
  LinearMap.det_eq_algebraMap_det_pow_of_charpoly_eq_map_pow
    (charpoly_eq_map_charpoly_lmul_pow ρ hρ β)

end AlgHom
