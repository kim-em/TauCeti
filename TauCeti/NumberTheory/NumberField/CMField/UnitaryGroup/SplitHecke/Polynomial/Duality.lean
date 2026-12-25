/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Lift
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Polynomial.Basic
import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# Split-place Hecke polynomials under semilinear maps and invariant pairings

Let $`E` be a CM field, $`\rho` a representation of $`G_f = U(1_n)(\mathbb{A}_f)` on an $`A`-module
$`W`, and $`w` a split finite place of $`E` with residue cardinality $`q_w`. The operator-valued
Hecke polynomial is $`P_w(x) = \Sigma_j (-x)^j q_w^{j(j-1)/2} T_{w,j}`
({name}`TauCeti.glnHeckePolynomialOperator` applied to $`q_w`, $`j \mapsto T_{w,j}` and $`x`). This
file records how it behaves under a ring endomorphism $`\sigma` of $`A`.

* A $`\sigma`-semilinear map $`L` intertwining the actions of $`\iota_w` carries $`P_w(x)` to
  $`P_w(\sigma x)`.
* For a pairing $`B` that is $`\sigma`-semilinear in the first variable and invariant under
  $`\iota_w`, and $`y`, $`z` spherical at $`w`,
  $`B(P_w(x)(y), z) = B(y, P_{\operatorname{conj}(w)}(\sigma(x))(z))`. In eigenvalue form, with
  {name}`Representation.HasSplitHeckePolynomialAt`: if $`y` has Hecke polynomial $`P` at $`w`, $`z`
  has Hecke polynomial $`P'` at $`\operatorname{conj}(w)`, and $`a \mapsto a \cdot B y z` is
  injective, then $`P'` equals $`P` mapped by $`\sigma` ({name}`Polynomial.map`).

The semilinear transport of $`T_{w,j}` and of Hecke polynomials of eigenvectors is
{name}`Representation.map_splitHeckeOperator_apply_semilinear` and
{name}`Representation.HasSplitHeckePolynomialAt.map_semilinear`.

## Main results

* {forward}`Representation.map_glnHeckePolynomialOperator_apply_semilinear`: a $`\sigma`-semilinear
  intertwiner sends $`P_w(x)` to $`P_w(\sigma x)`.
* {forward}`Representation.glnHeckePolynomialOperator_splitHeckeOperator_adjoint`,
  {forward}`Representation.HasSplitHeckePolynomialAt.conjPlace_eq_map`: adjointness of the Hecke
  polynomials at $`w` and $`\operatorname{conj}(w)` for an invariant pairing, and its eigenvalue
  form.

## Attribution

Adapted and generalized from the source's lemma on mapping the Hecke polynomial operator and the
source's adjointness lemma for the Hecke polynomial operator in the file
grh/src/Lib/Weil/Unramified/SplitHecke.lean of https://github.com/lsernau/grh-lean (Apache 2.0,
Copyright 2026 Anthropic, PBC), stated over a commutative ring with
{name}`TauCeti.glnHeckePolynomialOperator` and, in eigenvalue form, with
{name}`Representation.HasSplitHeckePolynomialAt`.
-/

public section

noncomputable section

open NumberField IsDedekindDomain Polynomial Function
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

section HasSplitHeckePolynomialAt

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} {hw : w.conjPlace ≠ w}
  {A W W' : Type*} [CommRing A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}
  {P P' : A[X]}

/-- *Duality of the Hecke polynomials at {lean}`w` and $`\operatorname{conj}(w)`, on eigenvectors.*
Let {lean}`B` be a pairing, {lean}`σ`-semilinear in the first variable, invariant under
$`\rho \circ \iota_w` and $`\rho' \circ \iota_w`. If {lean}`y` has Hecke polynomial {lean}`P` at
{lean}`w`, {lean}`z` has Hecke polynomial {lean}`P'` at $`\operatorname{conj}(w)`, and
$`a \mapsto a \cdot B y z` is injective, then {lean}`P' = P.map σ`. -/
theorem HasSplitHeckePolynomialAt.conjPlace_eq_map {Z : Type*} [AddCommMonoid Z] [Module A Z]
    (B : W →ₛₗ[σ] W' →ₗ[A] Z)
    (hB : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (ρ (ofSplitPlace E (Fin n) w hw g) x) (ρ' (ofSplitPlace E (Fin n) w hw g) y) = B x y)
    {hw' : w.conjPlace.conjPlace ≠ w.conjPlace} {y : W} {z : W'}
    (hy : ρ.HasSplitHeckePolynomialAt w hw y P)
    (hz : ρ'.HasSplitHeckePolynomialAt w.conjPlace hw' z P')
    (hyz : Injective fun a : A ↦ a • B y z) : P' = P.map σ := by
  have hy_sph := hy.mem_splitSphericalVectors
  have hz_sph := hz.mem_splitSphericalVectors
  obtain ⟨t, rfl, ht⟩ := hy.exists_eigenvalues
  obtain ⟨t', rfl, ht'⟩ := hz.exists_eigenvalues
  rw [splitSphericalVectors_conjPlace hw hw'] at hz_sph
  rw [map_glnHeckePolynomial, map_natCast, HeightOneSpectrum.natCard_quotient_asIdeal_conjPlace]
  congr 1
  funext j
  refine hyz ?_
  have h := splitHeckeOperator_adjoint hw B j hy_sph hz_sph hB
  rw [ht j, ht' j, LinearMap.map_smulₛₗ₂, map_smul] at h
  exact h.symm

end HasSplitHeckePolynomialAt

section HeckePolynomialOperator

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W W' : Type*} [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W']
  [Module A W'] {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
  {ρ' : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W'} {σ : A →+* A}

/-- *The Hecke polynomial under semilinear intertwiners.* A {lean}`σ`-semilinear map intertwining
$`\rho \circ \iota_w` and $`\rho' \circ \iota_w` carries $`P_w(x)` for {lean}`ρ` to $`P_w(\sigma x)`
for {lean}`ρ'`. -/
theorem map_glnHeckePolynomialOperator_apply_semilinear (L : W →ₛₗ[σ] W')
    (hL : ∀ (x : GL (Fin n) (w.adicCompletion E)) (y : W),
      L (ρ (ofSplitPlace E (Fin n) w hw x) y) = ρ' (ofSplitPlace E (Fin n) w hw x) (L y))
    (x : A) (v : W) :
    L (glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : A)
        (fun j : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw j) x v) =
      glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : A)
        (fun j : Fin (n + 1) ↦ ρ'.splitHeckeOperator w hw j) (σ x) (L v) := by
  simp only [glnHeckePolynomialOperator_apply, map_sum, LinearMap.map_smulₛₗ, map_mul, map_pow,
    map_neg, map_one, map_natCast, map_splitHeckeOperator_apply_semilinear hw L hL]

/-- *Adjointness of the Hecke polynomials at {lean}`w` and $`\operatorname{conj}(w)`.* For a pairing
{lean}`B`, {lean}`σ`-semilinear in the first variable and invariant under $`\rho \circ \iota_w` and
$`\rho' \circ \iota_w`, and {lean}`y`, {lean}`z` spherical at {lean}`w`,
$`B(P_w(x)(y), z) = B(y, P_{\operatorname{conj}(w)}(\sigma(x))(z))`. -/
theorem glnHeckePolynomialOperator_splitHeckeOperator_adjoint {Z : Type*} [AddCommMonoid Z]
    [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z)
    (hB : ∀ (g : GL (Fin n) (w.adicCompletion E)) x y,
      B (ρ (ofSplitPlace E (Fin n) w hw g) x) (ρ' (ofSplitPlace E (Fin n) w hw g) y) = B x y)
    {hw' : w.conjPlace.conjPlace ≠ w.conjPlace} {y : W} {z : W'}
    (hy : y ∈ ρ.splitSphericalVectors w hw) (hz : z ∈ ρ'.splitSphericalVectors w hw) (x : A) :
    B (glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.asIdeal) : A)
        (fun j : Fin (n + 1) ↦ ρ.splitHeckeOperator w hw j) x y) z =
      B y (glnHeckePolynomialOperator (Nat.card (𝓞 E ⧸ w.conjPlace.asIdeal) : A)
        (fun j : Fin (n + 1) ↦ ρ'.splitHeckeOperator w.conjPlace hw' j) (σ x) z) := by
  simp only [glnHeckePolynomialOperator_apply, map_sum, LinearMap.sum_apply,
    LinearMap.map_smulₛₗ₂, map_smul, map_mul, map_pow, map_neg, map_one, map_natCast,
    HeightOneSpectrum.natCard_quotient_asIdeal_conjPlace,
    splitHeckeOperator_adjoint hw B _ hy hz hB]

end HeckePolynomialOperator

end Representation
