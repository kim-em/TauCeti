/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.SymmetricPower
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.ZpowInjective
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import scripts.DocRoles

set_option doc.verso true

/-!
# The weight decomposition of $`\operatorname{Sym}^d(\mathbb{C}^2)` under the maximal torus of
$`\operatorname{SU}(2)`

{module}`TauCeti.RepresentationTheory.SU2.SymmetricPower` computes the _character_ of the symmetric
power $`\operatorname{Sym}^d(\mathbb{C}^2)` of the standard representation of
$`\operatorname{SU}(2)` on the maximal torus as the weight string
$`z^{-d} + z^{2-d} + \cdots + z^d`. A character is a trace, so it records the weights only with
multiplicity; this file builds the decomposition behind it.

The monomial basis of $`\operatorname{Sym}^d(\mathbb{C}^2)`, reindexed by
{forward_lean}`Fin (d + 1)` through {name}`TauCeti.symFinTwoEquiv`, is a basis of *weight vectors*:
$`\operatorname{diag}(z, z^{-1})` acts on the $`i`-th one by the scalar $`z^{2i - d}`. The $`d + 1`
weights $`2i - d` are pairwise distinct, so each weight occurs with multiplicity exactly one, and
the character above, {name}`TauCeti.SU2.character_symPower_torusHom_zpow`, is their sum.

Two consequences make this the form the highest-weight classification uses.

* *A torus-stable subspace is spanned by weight vectors.*  Nothing forces this for a single
  operator with repeated eigenvalues; here the eigenvalues are distinct, which is exactly the
  hypothesis of the general coordinate argument
  {module}`TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis`.  Feeding it a torus element whose
  integer powers are pairwise distinct — $`\exp(i)`, by the irrationality of $`\pi` — separates the
  $`d + 1` weights at once.  That element is a device of the proof and stays private to this file.
* *The weight spaces are lines.* A nonzero vector on which the whole torus acts through a single
  character $`z \mapsto z^m` is a multiple of one basis vector, and $`m` is one of the $`d + 1`
  weights.

## Main definitions

* {forward}`TauCeti.SU2.weightBasis`: the weight basis of $`\operatorname{Sym}^d(\mathbb{C}^2)`,
  indexed by {forward_lean}`Fin (d + 1)`.
* {forward}`TauCeti.SU2.weight`: the weight $`2i - d` of the $`i`-th weight vector.

## Main results

* {forward}`TauCeti.SU2.symPower_torusHom_weightBasis`: $`\operatorname{diag}(z, z^{-1})` acts on
  the $`i`-th weight vector by $`z^{2i - d}`, and {forward}`TauCeti.SU2.weight_injective`: the
  weights are pairwise distinct.
* {forward}`TauCeti.SU2.weightBasis_mem_of_repr_ne_zero` and
  {forward}`TauCeti.SU2.eq_span_weightBasis_mem`: a torus-stable subspace contains every weight
  vector occurring in one of its elements, and is spanned by the weight vectors it contains.
* {forward}`TauCeti.SU2.exists_weight_eq_of_forall_torusHom_smul`: a nonzero vector on which the
  torus acts through a single character $`z \mapsto z^m` is a multiple of a single weight vector,
  and $`m` is that vector's weight.

## References

* D. Bump, _Lie Groups_, 2nd ed., Springer GTM 225 (2013), Chapter 3.
* T. Bröcker, T. tom Dieck, _Representations of Compact Lie Groups_, Springer GTM 98 (1985),
  Chapter II, §5.
-/

public section

open Finset Matrix
open scoped TensorProduct

namespace TauCeti

namespace SU2

variable (d : ℕ)

/-! ### The weight basis and the weights -/

/-- *The weight basis of $`\operatorname{Sym}^d(\mathbb{C}^2)`*: the monomial basis of the symmetric
power, whose index $`i` of type {lean}`Fin (d + 1)` counts the factors equal to the first standard
basis vector of $`\mathbb{C}^2`. Its elements are eigenvectors of the maximal torus, by
{forward}`TauCeti.SU2.symPower_torusHom_weightBasis`. -/
noncomputable def weightBasis : Module.Basis (Fin (d + 1)) ℂ (Sym[ℂ]^d(Fin 2 → ℂ)) :=
  ((Pi.basisFun ℂ (Fin 2)).symmetricPower d).reindex (symFinTwoEquiv d)

/-- The {lean}`i`-th weight vector is the monomial basis vector of
$`\operatorname{Sym}^d(\mathbb{C}^2)` with {lean}`i` factors equal to the first standard basis
vector of $`\mathbb{C}^2` and $`d - i` equal to the second. -/
theorem weightBasis_apply (i : Fin (d + 1)) :
    weightBasis d i =
      (Pi.basisFun ℂ (Fin 2)).symmetricPower d ((symFinTwoEquiv d).symm i) :=
  Module.Basis.reindex_apply _ _ _

/-- *Every weight vector is a pure symmetric tensor of standard basis vectors*: some ordering of
the unordered tuple indexing it lists its factors. -/
theorem exists_weightBasis_eq_tprod (i : Fin (d + 1)) :
    ∃ f : Fin d → Fin 2, weightBasis d i = ⨂ₛ[ℂ] j, Pi.basisFun ℂ (Fin 2) (f j) := by
  obtain ⟨f, hf⟩ := Sym.ofFn_surjective ((symFinTwoEquiv d).symm i)
  exact ⟨f, by rw [weightBasis_apply, ← hf, Module.Basis.symmetricPower_apply,
    SymmetricPower.tprodOfSym_ofFn]⟩

/-- *The weight* of the {lean}`i`-th weight vector: the torus element
$`\operatorname{diag}(z, z^{-1})` acts on it by $`z^{2i - d}`. As {lean}`i` runs over
{lean}`Fin (d + 1)` these are the $`d + 1` integers $`-d, 2 - d, \ldots, d - 2, d`. -/
def weight (i : Fin (d + 1)) : ℤ := 2 * (i : ℕ) - (d : ℤ)

/-- The weight of the {lean}`i`-th weight vector, unfolded. -/
theorem weight_def (i : Fin (d + 1)) : weight d i = 2 * (i : ℕ) - (d : ℤ) := (rfl)

/-- The lowest weight of $`\operatorname{Sym}^d(\mathbb{C}^2)` is $`-d`, on the monomial with no
factor of the first basis vector. -/
@[simp]
theorem weight_zero : weight d 0 = -(d : ℤ) := by simp [weight_def]

/-- The highest weight of $`\operatorname{Sym}^d(\mathbb{C}^2)` is {lean}`d`, on the {lean}`d`-th
power of the first basis vector. -/
@[simp]
theorem weight_last : weight d (Fin.last d) = (d : ℤ) := by
  rw [weight_def, Fin.val_last]
  ring

/-- *The $`d + 1` weights $`2i - d` are pairwise distinct.* Together with
{forward}`TauCeti.SU2.symPower_torusHom_weightBasis` this is what makes each weight of
$`\operatorname{Sym}^d(\mathbb{C}^2)` occur with multiplicity one, in the form
{forward}`TauCeti.SU2.exists_weight_eq_of_forall_torusHom_smul`. -/
theorem weight_injective : Function.Injective (weight d) := by
  intro i j hij
  rw [weight_def, weight_def] at hij
  exact Fin.ext (by omega)

/-! ### The torus acts diagonally in the weight basis -/

/-- *The maximal torus is diagonal in the weight basis*: $`\operatorname{diag}(z, z^{-1})`
multiplies the {lean}`i`-th weight vector by $`z^{2i - d}`. This is the weight decomposition of
$`\operatorname{Sym}^d(\mathbb{C}^2)`, of which the character
{name}`TauCeti.SU2.character_symPower_torusHom` is the trace. -/
theorem symPower_torusHom_weightBasis (z : Circle) (i : Fin (d + 1)) :
    symPower d (torusHom z) (weightBasis d i) = (z : ℂ) ^ weight d i • weightBasis d i := by
  have hi : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
  rw [weightBasis_apply, symPower_apply, toGL_torusHom,
    Representation.symmetricPower_apply,
    Module.Basis.map_symmetricPower_of_apply (Pi.basisFun ℂ (Fin 2)) _
      (fun j => ((![Circle.toUnits z, (Circle.toUnits z)⁻¹] j : ℂˣ) : ℂ))
      (stdRep_diagGL_apply_basisFun _)]
  congr 1
  -- the eigenvalue is `z` on the `i` factors of index `0` and `z⁻¹` on the `d - i` of index `1`
  rw [weight_def, ← pow_mul_inv_pow_eq_zpow₀ (Circle.coe_ne_zero z) hi]
  simp [coe_symFinTwoEquiv_symm_apply]

/-- The coordinates of a vector in the weight basis are scaled by the weights: the torus is
diagonal, so it multiplies the {lean}`i`-th coordinate by $`z^{2i - d}`. -/
theorem weightBasis_repr_symPower_torusHom (z : Circle) (w : Sym[ℂ]^d(Fin 2 → ℂ))
    (i : Fin (d + 1)) :
    (weightBasis d).repr (symPower d (torusHom z) w) i
      = (z : ℂ) ^ weight d i * (weightBasis d).repr w i :=
  (weightBasis d).repr_apply_eq_mul_of_apply_eq_smul _ (symPower_torusHom_weightBasis d z) w i

/-! ### A torus element with pairwise distinct powers -/

/-- *A generic element of the maximal torus*: $`\exp(i)`, an element of infinite order. Its integer
powers are pairwise distinct ({forward}`TauCeti.SU2.coe_genericTorus_zpow_injective`) because $`\pi`
is irrational, so it already separates the $`d + 1` weights of $`\operatorname{Sym}^d(\mathbb{C}^2)`
for every $`d` at once.

This is the separating element the proofs below run on, not part of the interface: the results
they prove are stated for the whole torus. -/
private noncomputable def genericTorus : Circle := Circle.exp 1

/-- *The powers of {name}`genericTorus` are pairwise distinct*, since $`\pi` is irrational
({name}`Complex.exp_I_zpow_injective`). -/
private theorem coe_genericTorus_zpow_injective :
    Function.Injective fun m : ℤ => (genericTorus : ℂ) ^ m := by
  simpa [genericTorus, Circle.coe_exp] using Complex.exp_I_zpow_injective

/-- The generic torus element separates the weights of $`\operatorname{Sym}^d(\mathbb{C}^2)`: it
acts on the $`d + 1` weight vectors by $`d + 1` pairwise distinct scalars. -/
private theorem coe_genericTorus_zpow_weight_injective :
    Function.Injective fun i : Fin (d + 1) => (genericTorus : ℂ) ^ weight d i :=
  fun _ _ h => weight_injective d (coe_genericTorus_zpow_injective h)

/-! ### Torus-stable subspaces are spanned by weight vectors -/

variable {d}

/-- *A torus-stable subspace contains every weight vector that occurs in one of its elements.* The
torus is diagonal in the weight basis and the weights {lean}`weight d i` are pairwise distinct, so a
single torus element already separates the coordinates of a vector. -/
theorem weightBasis_mem_of_repr_ne_zero {W : Submodule ℂ (Sym[ℂ]^d(Fin 2 → ℂ))}
    (hW : ∀ (z : Circle) (v : Sym[ℂ]^d(Fin 2 → ℂ)), v ∈ W → symPower d (torusHom z) v ∈ W)
    {w : Sym[ℂ]^d(Fin 2 → ℂ)} (hw : w ∈ W) {i : Fin (d + 1)}
    (hi : (weightBasis d).repr w i ≠ 0) : weightBasis d i ∈ W :=
  (weightBasis d).self_mem_of_repr_ne_zero (symPower_torusHom_weightBasis d genericTorus)
    (coe_genericTorus_zpow_weight_injective d) (hW genericTorus) hw hi

/-- *A torus-stable subspace of $`\operatorname{Sym}^d(\mathbb{C}^2)` is spanned by the weight
vectors it contains.* -/
theorem eq_span_weightBasis_mem {W : Submodule ℂ (Sym[ℂ]^d(Fin 2 → ℂ))}
    (hW : ∀ (z : Circle) (v : Sym[ℂ]^d(Fin 2 → ℂ)), v ∈ W → symPower d (torusHom z) v ∈ W) :
    W = Submodule.span ℂ {v | ∃ i : Fin (d + 1), weightBasis d i = v ∧ v ∈ W} :=
  (weightBasis d).eq_span_self_mem (symPower_torusHom_weightBasis d genericTorus)
    (coe_genericTorus_zpow_weight_injective d) (hW genericTorus)

/-! ### The weight spaces are lines -/

/-- *A vector transforming under a single character of the torus is a weight vector.* A nonzero
{lean}`w` on which the whole maximal torus acts through $`z \mapsto z^m` is a multiple of a single
weight vector, and {lean}`m` is that vector's weight, one of the $`d + 1` integers $`2i - d`. -/
theorem exists_weight_eq_of_forall_torusHom_smul {w : Sym[ℂ]^d(Fin 2 → ℂ)} (hw : w ≠ 0) {m : ℤ}
    (hsmul : ∀ z : Circle, symPower d (torusHom z) w = ((z : ℂ) ^ m) • w) :
    ∃ i : Fin (d + 1), weight d i = m ∧ w ∈ Submodule.span ℂ {weightBasis d i} := by
  obtain ⟨i, hi, hspan⟩ := (weightBasis d).exists_apply_eq_and_mem_span_singleton
    (symPower_torusHom_weightBasis d genericTorus) (coe_genericTorus_zpow_weight_injective d) hw
    (hsmul genericTorus)
  exact ⟨i, coe_genericTorus_zpow_injective hi, hspan⟩

end SU2

end TauCeti
