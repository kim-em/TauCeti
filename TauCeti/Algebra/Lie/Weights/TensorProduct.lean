/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TensorProduct
public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.Algebra.Lie.Weights.Linear
public import Mathlib.LinearAlgebra.Dual.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Weight spaces of a tensor product of Lie modules

Let $`L` be a nilpotent Lie algebra acting on two modules $`M` and $`N`. Then $`L` acts on
$`M \otimes N`, and this file computes the generalized weight spaces of that action: the
$`\chi`-weight space of $`M \otimes N` is spanned by the pure tensors $`m \otimes n` with $`m` of
weight $`\mu`, $`n` of weight $`\nu` and $`\mu + \nu = \chi`.

Two facts meet. Mathlib's {name}`LieModule.weight_vector_multiplication` already says that a pure
tensor of a generalized eigenvector of eigenvalue $`\varphi` and one of eigenvalue $`\psi` is a
generalized eigenvector of eigenvalue $`\varphi + \psi`, so the _inclusion_
$`M_\mu \otimes N_\nu \le (M \otimes N)_{\mu+\nu}` needs no hypothesis beyond nilpotency of $`L`,
and the tensor product of two triangularizable modules is triangularizable over any commutative
ring. The reverse inclusion is not a computation but a counting argument: over a field, in finite
dimensions and with $`M` and $`N` triangularizable, the pure tensors of weight vectors already span
$`M \otimes N`, so the coarse family indexed by $`\chi` refines the independent family of weight
spaces of $`M \otimes N` and must agree with it termwise
({name}`iSupIndep.le_iff_eq_of_iSup_eq_top`).

## Main results

* {forward}`TauCeti.tmul_mem_maxGenEigenspace_add`: *generalized eigenvalues add on pure tensors*,
  the elementwise form of {name}`LieModule.weight_vector_multiplication`.
* {forward}`TauCeti.tmul_mem_eigenspace_add` and {forward}`TauCeti.map₂_mk_eigenspace_le`:
  *eigenvalues add on pure tensors*, for the honest eigenspaces of a single element.
* {forward}`TauCeti.eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top`: over a field of
  characteristic zero, if the integer eigenspaces of an element span both factors, then its
  eigenspace on $`M \otimes N` at an integer $`j` is the sum over $`a` of the images of
  $`M_a \otimes N_{j - a}`.
* {forward}`TauCeti.isTriangularizable_tensorProduct`: a tensor product of triangularizable modules
  is triangularizable, over any commutative ring and with no finiteness assumption.
* {forward}`TauCeti.tmul_mem_genWeightSpace_add`: *weights add on pure tensors.* If $`m` has weight
  $`\mu` and $`n` has weight $`\nu`, then $`m \otimes n` has weight $`\mu + \nu`, and
  {forward}`TauCeti.map₂_mk_genWeightSpace_le` is the submodule form.
* {forward}`TauCeti.iSup_map₂_mk_genWeightSpace_eq_top`: the pure tensors of weight vectors span
  $`M \otimes N`.
* {forward}`TauCeti.genWeightSpace_tensorProduct_eq_iSup`: *the weight-space decomposition of a
  tensor product.* The $`\chi`-weight space of $`M \otimes N` is the supremum, over the pairs
  $`(\mu, \nu)` with $`\mu + \nu = \chi`, of the submodules spanned by $`M_\mu \otimes N_\nu`.
* {forward}`TauCeti.genWeightSpace_tensorProduct_eq_iSup_weight`: the same decomposition, indexed by
  the pairs of bundled {name}`LieModule.Weight`s of $`M` and $`N` summing to $`\chi`.
* {forward}`TauCeti.genWeightSpace_tensorProduct_ne_bot` and
  {forward}`TauCeti.exists_weight_add_eq`: *the weights of $`M \otimes N` are exactly the sums of a
  weight of $`M` and a weight of $`N`.*
* {forward}`TauCeti.exists_mem_weight_tensorProduct`: if the weights of $`M` and of $`N` lie in an
  additively closed set of linear forms, such as a weight lattice, then so do those of
  $`M \otimes N`.
* {forward}`TauCeti.instLinearWeightsTensorProduct`: tensor products inherit linear weights from
  their finite-dimensional triangularizable factors.

## Implementation notes

The submodule spanned by the pure tensors $`m \otimes n` with $`m \in M_\mu` and $`n \in N_\nu` is
written as Mathlib's {name}`Submodule.map₂` applied to {name}`TensorProduct.mk` for $`R`, $`M`,
$`N`, the submodule image of a bilinear map, rather than through a new definition: the supremum and
monotonicity API the proofs need ({name}`Submodule.map₂_iSup_left`, {name}`Submodule.map₂_le`) is
already stated for it.

The weight spaces are Mathlib's _generalized_ weight spaces {name}`LieModule.genWeightSpace`, so the
statements below are read in the type {name}`Submodule` of $`R`-submodules of $`M \otimes_{R} N`
rather than in the lattice of Lie submodules; {name}`LieSubmodule.toSubmodule` mediates. Nothing in
the weight-space results needs the weight spaces to be honest eigenspaces; the eigenspace results
for a single element are stated separately.

The multiplicity count
$`\dim (M \otimes N)_\chi = \sum_{\mu + \nu = \chi} \dim M_\mu \cdot \dim N_\nu`, which is what a
formal character consumes, needs in addition that the family indexed by _pairs_ $`(\mu, \nu)` is
independent, and is not proved here.

## References

* N. Bourbaki, _Groupes et algèbres de Lie_, Chapitre VII, §1.1, Proposition 2.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §20.
-/

public section

open LieModule Module TensorProduct

namespace TauCeti

universe u v w w₁

section CommRing

variable {R : Type u} {L : Type v} {M : Type w} {N : Type w₁}
  [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-! ### Generalized eigenvalues add on pure tensors -/

/-- *Generalized eigenvalues add on pure tensors.* A pure tensor of a generalized eigenvector of
{lean}`x` of eigenvalue {lean}`φ` in {lean}`M` and one of eigenvalue {lean}`ψ` in {lean}`N` is a
generalized eigenvector of {lean}`x` of eigenvalue $`\varphi + \psi` in $`M \otimes N`.

This is the elementwise form of Mathlib's {name}`LieModule.weight_vector_multiplication`, applied to
the identity map of $`M \otimes N`. Neither nilpotency of {lean}`L` nor any finiteness is involved.
-/
theorem tmul_mem_maxGenEigenspace_add {φ ψ : R} {x : L} {m : M} {n : N}
    (hm : m ∈ (toEnd R L M x).maxGenEigenspace φ)
    (hn : n ∈ (toEnd R L N x).maxGenEigenspace ψ) :
    m ⊗ₜ[R] n ∈ (toEnd R L (M ⊗[R] N) x).maxGenEigenspace (φ + ψ) := by
  refine LieModule.weight_vector_multiplication (R := R) (L := L) M N (M ⊗[R] N)
    (LieModuleHom.id : (M ⊗[R] N) →ₗ⁅R, L⁆ (M ⊗[R] N)) φ ψ x
    ⟨(⟨m, hm⟩ : _) ⊗ₜ[R] (⟨n, hn⟩ : _), ?_⟩
  simp [TensorProduct.mapIncl]

/-- *Eigenvalues add on tensor products.* If {lean}`m` is an eigenvector of {lean}`x` at {lean}`μ`
and {lean}`n` one at {lean}`ν`, then $`m \otimes n` is an eigenvector of {lean}`x` at $`\mu + \nu`
on $`M \otimes_{R} N`. -/
theorem tmul_mem_eigenspace_add {μ ν : R} {x : L} {m : M} {n : N}
    (hm : m ∈ (toEnd R L M x).eigenspace μ) (hn : n ∈ (toEnd R L N x).eigenspace ν) :
    m ⊗ₜ[R] n ∈ (toEnd R L (M ⊗[R] N) x).eigenspace (μ + ν) := by
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hm hn ⊢
  rw [LieModule.lie_tmul_right, hm, hn, tmul_smul, ← smul_tmul', add_smul]

/-- The image of $`M_{\mu} \otimes N_{\nu}` in $`M \otimes_{R} N` lies in the eigenspace of
{lean}`x` at $`\mu + \nu`. -/
theorem map₂_mk_eigenspace_le {x : L} (μ ν : R) :
    Submodule.map₂ (TensorProduct.mk R M N) ((toEnd R L M x).eigenspace μ)
        ((toEnd R L N x).eigenspace ν) ≤
      (toEnd R L (M ⊗[R] N) x).eigenspace (μ + ν) :=
  Submodule.map₂_le.2 fun _ hm _ hn ↦ tmul_mem_eigenspace_add hm hn

/-- *A tensor product of triangularizable modules is triangularizable.* If every element of
{lean}`L` acts on {lean}`M` and on {lean}`N` with its generalized eigenspaces spanning, then the
same holds on $`M \otimes N`: the pure tensors of generalized eigenvectors span $`M \otimes N`, and
they are generalized eigenvectors by {name}`TauCeti.tmul_mem_maxGenEigenspace_add`. -/
instance isTriangularizable_tensorProduct [IsTriangularizable R L M] [IsTriangularizable R L N] :
    IsTriangularizable R L (M ⊗[R] N) := by
  refine ⟨fun x ↦ top_le_iff.mp ?_⟩
  calc (⊤ : Submodule R (M ⊗[R] N))
      = Submodule.map₂ (TensorProduct.mk R M N) (⨆ φ : R, (toEnd R L M x).maxGenEigenspace φ)
          (⨆ ψ : R, (toEnd R L N x).maxGenEigenspace ψ) := by
        rw [IsTriangularizable.maxGenEigenspace_eq_top (R := R) (M := M) x,
          IsTriangularizable.maxGenEigenspace_eq_top (R := R) (M := N) x,
          TensorProduct.map₂_mk_top_top_eq_top]
    _ ≤ ⨆ θ : R, (toEnd R L (M ⊗[R] N) x).maxGenEigenspace θ := by
        rw [Submodule.map₂_iSup_left]
        refine iSup_le fun φ ↦ ?_
        rw [Submodule.map₂_iSup_right]
        refine iSup_le fun ψ ↦ ?_
        exact (Submodule.map₂_le.mpr fun _ hm _ hn ↦ tmul_mem_maxGenEigenspace_add hm hn).trans
          (le_iSup (fun θ : R ↦ (toEnd R L (M ⊗[R] N) x).maxGenEigenspace θ) (φ + ψ))

/-! ### Weights add on pure tensors -/

section IsNilpotent

variable [LieRing.IsNilpotent L]

/-- *Weights add on pure tensors.* A pure tensor of a vector of generalized weight {lean}`χ` in
{lean}`M` and a vector of generalized weight {lean}`ψ` in {lean}`N` has generalized weight
$`\chi + \psi` in $`M \otimes N`.

This is {name}`TauCeti.tmul_mem_maxGenEigenspace_add`, applied one element $`x : L` at a time. No
finiteness or triangularizability is involved. -/
theorem tmul_mem_genWeightSpace_add {χ ψ : L → R} {m : M} {n : N}
    (hm : m ∈ genWeightSpace M χ) (hn : n ∈ genWeightSpace N ψ) :
    m ⊗ₜ[R] n ∈ genWeightSpace (M ⊗[R] N) (χ + ψ) := by
  simp only [mem_genWeightSpace, ← Module.End.mem_maxGenEigenspace, Pi.add_apply] at hm hn ⊢
  exact fun x ↦ tmul_mem_maxGenEigenspace_add (hm x) (hn x)

variable (M N) in
/-- The submodule of $`M \otimes N` spanned by the pure tensors of a {lean}`χ`-weight vector of
{lean}`M` and a {lean}`ψ`-weight vector of {lean}`N` lies in the $`(\chi + \psi)`-weight space of
$`M \otimes N`. This is the submodule form of {name}`TauCeti.tmul_mem_genWeightSpace_add`. -/
theorem map₂_mk_genWeightSpace_le (χ ψ : L → R) :
    Submodule.map₂ (TensorProduct.mk R M N) (genWeightSpace M χ).toSubmodule
        (genWeightSpace N ψ).toSubmodule ≤ (genWeightSpace (M ⊗[R] N) (χ + ψ)).toSubmodule :=
  Submodule.map₂_le.mpr fun _ hm _ hn ↦
    (LieSubmodule.mem_toSubmodule _).mpr (tmul_mem_genWeightSpace_add
      ((LieSubmodule.mem_toSubmodule _).mp hm) ((LieSubmodule.mem_toSubmodule _).mp hn))

end IsNilpotent

end CommRing

/-! ### Integer eigenspaces of a tensor product over a field -/

section Eigenspace

variable {K L M N : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N] {h : L}

/-- *Eigenspaces of a tensor product.* If the eigenspaces of {lean}`h` at the integers span
{lean}`M` and {lean}`N`, then the eigenspace of {lean}`h` on $`M \otimes_{K} N` at an integer
{lean}`j` is the sum over $`a` of the images of $`M_a \otimes N_{j - a}`. -/
theorem eigenspace_tensorProduct_eq_iSup_map₂_of_iSup_eq_top
    (hM : ⨆ a : ℤ, (toEnd K L M h).eigenspace (a : K) = ⊤)
    (hN : ⨆ b : ℤ, (toEnd K L N h).eigenspace (b : K) = ⊤) (j : ℤ) :
    (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) =
      ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N) ((toEnd K L M h).eigenspace (a : K))
        ((toEnd K L N h).eigenspace ((j - a : ℤ) : K)) := by
  -- The candidate sums lie in the eigenspaces, the eigenspaces are independent, and the
  -- candidate sums together span the tensor product.
  set S : ℤ → Submodule K (M ⊗[K] N) := fun j ↦ ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K M N)
    ((toEnd K L M h).eigenspace (a : K)) ((toEnd K L N h).eigenspace ((j - a : ℤ) : K))
  have hle : S ≤ fun j : ℤ ↦ (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) := fun j ↦
    iSup_le fun a ↦ (map₂_mk_eigenspace_le _ _).trans_eq (by rw [← Int.cast_add, add_sub_cancel])
  have htop : iSup S = ⊤ := by
    refine top_unique ?_
    rw [← map₂_mk_top_top_eq_top, ← hM, ← hN, Submodule.map₂_iSup_left]
    refine iSup_le fun a ↦ ?_
    rw [Submodule.map₂_iSup_right]
    refine iSup_le fun b ↦ le_iSup_of_le (a + b) (le_iSup_of_le a ?_)
    simp
  have hind : iSupIndep fun j : ℤ ↦ (toEnd K L (M ⊗[K] N) h).eigenspace (j : K) :=
    (toEnd K L (M ⊗[K] N) h).eigenspaces_iSupIndep.comp Int.cast_injective
  exact (congrFun ((hind.le_iff_eq_of_iSup_eq_top htop).1 hle) j).symm

end Eigenspace

/-! ### The weights of a tensor product over a field -/

section Field

variable {K : Type u} {L : Type v} {M : Type w} {N : Type w₁}
  [Field K] [LieRing L] [LieAlgebra K L] [LieRing.IsNilpotent L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
  [AddCommGroup N] [Module K N] [LieRingModule L N] [LieModule K L N]

/-- *A sum of weights is a weight of the tensor product.* If the {lean}`μ`-weight space of {lean}`M`
and the {lean}`ν`-weight space of {lean}`N` are both nonzero, then so is the $`(\mu + \nu)`-weight
space of $`M \otimes N`: a pure tensor of two nonzero vectors is nonzero over a field. This is the
converse of {forward}`TauCeti.exists_weight_add_eq`. -/
theorem genWeightSpace_tensorProduct_ne_bot {μ ν : L → K} (hμ : genWeightSpace M μ ≠ ⊥)
    (hν : genWeightSpace N ν ≠ ⊥) : genWeightSpace (M ⊗[K] N) (μ + ν) ≠ ⊥ := by
  rw [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at hμ hν ⊢
  obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).mp hμ
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).mp hν
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hm0
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero K hn0
  refine (Submodule.ne_bot_iff _).mpr ⟨m ⊗ₜ[K] n, (LieSubmodule.mem_toSubmodule _).mpr
    (tmul_mem_genWeightSpace_add ((LieSubmodule.mem_toSubmodule _).mp hm)
      ((LieSubmodule.mem_toSubmodule _).mp hn)), fun h ↦ mul_ne_zero hf hg ?_⟩
  simpa using congrArg (TensorProduct.lift (LinearMap.smulRight f g)) h

variable [FiniteDimensional K M] [FiniteDimensional K N]
  [IsTriangularizable K L M] [IsTriangularizable K L N]

variable (K L M N)

/-- *The pure tensors of weight vectors span the tensor product.* The weight spaces of {lean}`M` and
of {lean}`N` exhaust them, and {name}`Submodule.map₂` distributes over suprema in both arguments. -/
theorem iSup_map₂_mk_genWeightSpace_eq_top :
    ⨆ (χ : L → K) (ψ : L → K), Submodule.map₂ (TensorProduct.mk K M N)
        (genWeightSpace M χ).toSubmodule (genWeightSpace N ψ).toSubmodule = ⊤ := by
  simp_rw [← Submodule.map₂_iSup_right]
  rw [← Submodule.map₂_iSup_left, LieSubmodule.iSup_toSubmodule_eq_top.mpr
    (iSup_genWeightSpace_eq_top K L M), LieSubmodule.iSup_toSubmodule_eq_top.mpr
    (iSup_genWeightSpace_eq_top K L N), TensorProduct.map₂_mk_top_top_eq_top]

variable {K L M N}

/-- *The weight-space decomposition of a tensor product.* The generalized {lean}`χ`-weight space of
$`M \otimes N` is the supremum, over the pairs of weights $`(\mu, \nu)` with $`\mu + \nu = \chi`, of
the submodules spanned by the pure tensors $`m \otimes n` with $`m` of weight $`\mu` and $`n` of
weight $`\nu`.

One inclusion is {name}`TauCeti.map₂_mk_genWeightSpace_le`. For the other, the family on the right
has supremum {lean}`(⊤ : Submodule K (M ⊗[K] N))`, and it lies inside the independent family of
weight spaces of $`M \otimes N`, so {name}`iSupIndep.le_iff_eq_of_iSup_eq_top` makes the two
families agree term by term. -/
theorem genWeightSpace_tensorProduct_eq_iSup (χ : L → K) :
    (genWeightSpace (M ⊗[K] N) χ).toSubmodule
      = ⨆ (μ : L → K) (ν : L → K) (_ : μ + ν = χ), Submodule.map₂ (TensorProduct.mk K M N)
          (genWeightSpace M μ).toSubmodule (genWeightSpace N ν).toSubmodule := by
  let p : (L → K) → Submodule K (M ⊗[K] N) := fun ξ ↦
    ⨆ (μ : L → K) (ν : L → K) (_ : μ + ν = ξ), Submodule.map₂ (TensorProduct.mk K M N)
      (genWeightSpace M μ).toSubmodule (genWeightSpace N ν).toSubmodule
  let q : (L → K) → Submodule K (M ⊗[K] N) := fun ξ ↦ (genWeightSpace (M ⊗[K] N) ξ).toSubmodule
  have hle : p ≤ q := fun ξ ↦
    iSup₂_le fun μ ν ↦ iSup_le fun hμν ↦ hμν ▸ map₂_mk_genWeightSpace_le M N μ ν
  have hptop : ⨆ ξ, p ξ = ⊤ := by
    rw [← iSup_map₂_mk_genWeightSpace_eq_top K L M N]
    simp only [p]
    rw [iSup_comm]
    refine iSup_congr fun μ ↦ ?_
    rw [iSup_comm]
    exact iSup_congr fun ν ↦ iSup_iSup_eq_right
  have hindep : iSupIndep q :=
    LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K L (M ⊗[K] N))
  exact (congr_fun ((hindep.le_iff_eq_of_iSup_eq_top hptop).mp hle) χ).symm

/-- *The weight-space decomposition of a tensor product, indexed by weights.* The generalized
{lean}`χ`-weight space of $`M \otimes N` is the supremum, over the pairs of a weight of {lean}`M`
and a weight of {lean}`N` summing to {lean}`χ`, of the submodules spanned by the pure tensors of
their weight vectors.

This is {name}`TauCeti.genWeightSpace_tensorProduct_eq_iSup` with the terms whose factors are not
weights dropped: such a term has a zero factor, so it is zero. -/
theorem genWeightSpace_tensorProduct_eq_iSup_weight (χ : L → K) :
    (genWeightSpace (M ⊗[K] N) χ).toSubmodule =
      ⨆ p : {p : Weight K L M × Weight K L N // (p.1 : L → K) + (p.2 : L → K) = χ},
        Submodule.map₂ (TensorProduct.mk K M N) (genWeightSpace M p.val.1).toSubmodule
          (genWeightSpace N p.val.2).toSubmodule := by
  apply le_antisymm
  · rw [genWeightSpace_tensorProduct_eq_iSup]
    refine iSup₂_le fun μ ν ↦ iSup_le fun hμν ↦ ?_
    by_cases hμ : genWeightSpace M μ = ⊥
    · simp [hμ]
    by_cases hν : genWeightSpace N ν = ⊥
    · simp [hν]
    have hadd : ((⟨μ, hμ⟩ : Weight K L M) : L → K) + ((⟨ν, hν⟩ : Weight K L N) : L → K) = χ := by
      rwa [Weight.coe_weight_mk, Weight.coe_weight_mk]
    exact le_iSup_of_le ⟨(⟨μ, hμ⟩, ⟨ν, hν⟩), hadd⟩ le_rfl
  · refine iSup_le fun p ↦ ?_
    exact (map₂_mk_genWeightSpace_le M N p.val.1 p.val.2).trans_eq
      (congrArg (fun ξ ↦ (genWeightSpace (M ⊗[K] N) ξ).toSubmodule) p.property)

/-- *Every weight of a tensor product is a sum of weights.* If {lean}`χ` is a weight of
$`M \otimes N`, then $`\chi = \mu + \nu` for a weight $`\mu` of {lean}`M` and a weight $`\nu` of
{lean}`N`. This is the converse of {name}`TauCeti.genWeightSpace_tensorProduct_ne_bot`.

If no such pair existed then every term of the decomposition
{name}`TauCeti.genWeightSpace_tensorProduct_eq_iSup` of the {lean}`χ`-weight space would have a zero
factor, so that weight space would be zero. -/
theorem exists_weight_add_eq (χ : Weight K L (M ⊗[K] N)) :
    ∃ (μ : Weight K L M) (ν : Weight K L N), (μ : L → K) + (ν : L → K) = (χ : L → K) := by
  by_contra! hc
  refine Weight.genWeightSpace_ne_bot (M ⊗[K] N) χ ?_
  rw [← LieSubmodule.toSubmodule_eq_bot, genWeightSpace_tensorProduct_eq_iSup]
  simp only [iSup_eq_bot]
  intro μ ν hμν
  by_cases hμ : genWeightSpace M μ = ⊥
  · simp [hμ]
  by_cases hν : genWeightSpace N ν = ⊥
  · simp [hν]
  exact (hc ⟨μ, hμ⟩ ⟨ν, hν⟩ hμν).elim

/-- *Weights in an additively closed set are preserved by tensor products.* If every weight of
{lean}`M` and every weight of {lean}`N` agrees with a linear form in {lean}`s`, a set closed under
addition such as a weight lattice, then so does every weight of $`M \otimes N`: by
{name}`TauCeti.exists_weight_add_eq` it is the sum of a weight of each factor. -/
theorem exists_mem_weight_tensorProduct {S : Type*} [SetLike S (Module.Dual K L)]
    [AddMemClass S (Module.Dual K L)] {s : S}
    (hM : ∀ χ : Weight K L M, ∃ φ ∈ s, ⇑φ = ⇑χ) (hN : ∀ χ : Weight K L N, ∃ φ ∈ s, ⇑φ = ⇑χ)
    (χ : Weight K L (M ⊗[K] N)) : ∃ φ ∈ s, ⇑φ = ⇑χ := by
  obtain ⟨μ, ν, hμν⟩ := exists_weight_add_eq χ
  obtain ⟨φ, hφ, hφμ⟩ := hM μ
  obtain ⟨ψ, hψ, hψν⟩ := hN ν
  exact ⟨φ + ψ, add_mem hφ hψ, by rw [LinearMap.coe_add, hφμ, hψν, hμν]⟩

/-- A tensor product of finite-dimensional triangularizable modules with linear weights again has
linear weights. Every weight of the tensor product is a sum of weights of the two factors. -/
instance instLinearWeightsTensorProduct [LinearWeights K L M] [LinearWeights K L N] :
    LinearWeights K L (M ⊗[K] N) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro χ hχ <;>
    obtain ⟨μ, ν, hμν⟩ := exists_weight_add_eq (⟨χ, hχ⟩ : Weight K L (M ⊗[K] N)) <;>
    simp only [Weight.coe_weight_mk] at hμν <;> subst hμν <;> simp [add_add_add_comm, mul_add]

end Field

end TauCeti
