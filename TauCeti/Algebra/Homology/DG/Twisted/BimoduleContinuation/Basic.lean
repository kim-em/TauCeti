/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Bimodule.TensorProduct.Module
public import TauCeti.Algebra.Homology.DG.Twisted.Equivalence
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuation cocycles through a bimodule

Let $`mP` be a twisting cocycle on $`(P, \operatorname{ind})` over a differential graded algebra
$`(\mathcal{A}, \operatorname{dA})` and $`mQ` a twisting cocycle on $`(Q, \operatorname{indQ})` over
another one, $`(\mathcal{B}, \operatorname{dB})`. A *continuation cocycle through a DG
$`(\mathcal{A}, \mathcal{B})`-bimodule $`N`* from $`mP` to $`mQ` is a matrix $`\nu x y \in N` of
degree $`\operatorname{indQ}(y) - \operatorname{ind}(x)` with

$`\operatorname{dN}(\nu(x, y)) = \sum_z mP(x, z) \cdot \nu(z, y) + \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{indQ}(z) - 1} \cdot \nu(x, z) \cdot mQ(z, y)`,

the continuation equation of {name}`TauCeti.ContinuationCocycle` with the products replaced by the
two actions on $`N`. For $`\mathcal{A} = \mathcal{B} = N` it is a continuation cocycle. For a DG
right module $`\mathcal{M}` over $`\mathcal{A}`, such a matrix induces the map

$`\Psi : \mathcal{M} \otimes \langle P \rangle \to (\mathcal{M} \otimes_{\mathcal{A}} N) \otimes \langle Q \rangle`,
$`\Psi(\alpha \otimes x) = \sum_y (\alpha \otimes \nu(x, y)) \otimes y`,

from the twisted complex of $`\mathcal{M}` over $`mP` to the twisted complex of the DG right
$`\mathcal{B}`-module $`\mathcal{M} \otimes_{\mathcal{A}} N` over $`mQ`
({forward}`TauCeti.bimoduleContinuationMap`). It preserves the total degree and commutes with the
twisted differentials ({forward}`TauCeti.bimoduleContinuationMap_twistedDifferential`).

This is the form continuation takes when the two twisting cocycles live over different algebras. For
the chains $`C_*(\Omega_{x_0} X)` and $`C_*(\Omega_{x_1} X)` on the Moore loops at two points of a
space, and the chain bimodule $`C_*(P_{x_0 \to x_1} X)` of the Moore paths between them, the target
is the twisted complex of the DG local system at $`x_1` obtained from $`\mathcal{M}` by changing the
basepoint along the paths
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BasepointChange")}`TauCeti.DGLocalSystem.basepointChange`).
A homotopy between two collapse maps that send the critical points of a Morse function to $`x_0` and
to $`x_1` gives such a cocycle, which compares the DG Morse complexes at the two basepoints.

## Main definitions

* {forward_lean (ns := TauCeti)}`TauCeti.bimoduleContinuationMap M N ν`: the map
  $`\mathcal{M} \otimes \langle P \rangle \to (\mathcal{M} \otimes_{\mathcal{A}} N) \otimes \langle Q \rangle`
  of a matrix $`\nu : P \to Q \to N`.
* {forward}`TauCeti.BimoduleContinuationCocycle` from $`mP` to $`mQ` through $`N`: continuation
  cocycles through $`N`.
* {forward}`TauCeti.BimoduleContinuationCocycle.continuationHom`: the morphism of twisted complexes
  of a continuation cocycle through $`N`.

## Main results

* {forward}`TauCeti.bimoduleContinuationMap_mem_twistedTotalGrading`: the map preserves the total
  degree.
* {forward}`TauCeti.bimoduleContinuationMap_twistedDifferential`: the map is a chain map.
* {forward}`TauCeti.BimoduleContinuationCocycle.differential_ν_eq_zero_of_eq`: without entries
  strictly increasing the index, the entries between generators of equal index are cycles.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 4 and 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definition 1.10.
-/

public section

open MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} {Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P]

/-! ### The map of a matrix with entries in a bimodule -/

section Map

variable {M : DGRightModuleCat.{uR, uA, uM} hA} (N : DGBimoduleCat.{uR, uA, uB, uN} hA hB)

variable (M) in
/-- The map
$`\mathcal{M} \otimes \langle P \rangle \to (\mathcal{M} \otimes_{\mathcal{A}} N) \otimes \langle Q \rangle`
of a matrix $`\nu : P \to Q \to N`, on the models $`P \to \mathcal{M}` and
$`Q \to \mathcal{M} \otimes_{\mathcal{A}} N`: its $`y`-component is
$`(\Psi f) y = \Sigma_x f x \otimes \nu x y`, so that on an elementary tensor
$`\Psi(\alpha \otimes x) = \sum_y (\alpha \otimes \nu(x, y)) \otimes y`, with no Koszul sign. -/
noncomputable def bimoduleContinuationMap (ν : P → Q → N) :
    (P → M) →ₗ[R] (Q → tensorBimoduleObj M N) where
  toFun f y := ∑ x, tmul R A (f x) (ν x y)
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, add_tmul, Finset.sum_add_distrib]
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, smul_tmul, RingHom.id_apply, Finset.smul_sum]

variable {N} (ν : P → Q → N)

theorem bimoduleContinuationMap_apply (f : P → M) (y : Q) :
    bimoduleContinuationMap M N ν f y = ∑ x, tmul R A (f x) (ν x y) :=
  (rfl)

/-- The {lean}`y`-component of the map of an elementary tensor $`\alpha \otimes x` is
$`\alpha \otimes \nu x y`. -/
@[simp]
theorem bimoduleContinuationMap_single_apply [DecidableEq P] (x : P) (α : M) (y : Q) :
    bimoduleContinuationMap M N ν (Pi.single x α) y = tmul R A α (ν x y) := by
  rw [bimoduleContinuationMap_apply, Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'])
    (by simp)]
  simp

/-- The map of a matrix with homogeneous entries of degree
$`\operatorname{indQ}(y) - \operatorname{ind}(x)` preserves the total degree. -/
theorem bimoduleContinuationMap_mem_twistedTotalGrading
    (hν : ∀ x y, ν x y ∈ N.grading (indQ y - ind x)) {n : ℤ} {f : P → M}
    (hf : f ∈ twistedTotalGrading M.grading ind n) :
    bimoduleContinuationMap M N ν f ∈
      twistedTotalGrading (tensorBimoduleObj M N).grading indQ n := by
  rw [mem_twistedTotalGrading_iff] at hf ⊢
  intro y
  rw [bimoduleContinuationMap_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have := tmul_mem_tensorBimoduleObj_grading (hf x) (hν x y)
  convert this using 2
  ring

variable [Fintype Q]

/-- The chain map property of {name}`TauCeti.bimoduleContinuationMap` on a homogeneous elementary
tensor $`\alpha \otimes x`. -/
private theorem bimoduleContinuationMap_twistedDifferential_single [DecidableEq P]
    (mP : P → P → A) (mQ : Q → Q → B) (hν : ∀ x y, ν x y ∈ N.grading (indQ y - ind x))
    (hc : ∀ x y, N.differential (ν x y) =
      ∑ z, mP x z • ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ z y) • ν x z))
    (x : P) {q : ℤ} {α : M} (hα : α ∈ M.grading q) :
    bimoduleContinuationMap M N ν (twistedDifferential mP M.grading M.differential
        (Pi.single x α)) =
      twistedDifferential mQ (tensorBimoduleObj M N).grading
        (tensorBimoduleObj M N).differential (bimoduleContinuationMap M N ν (Pi.single x α)) := by
  funext w
  -- Left-hand side: `Ψ` of `D_P (α ⊗ x) = dM α ⊗ x + (-1) ^ q Σ_z (α · mP x z) ⊗ z`.
  have hL : bimoduleContinuationMap M N ν
      (twistedDifferential mP M.grading M.differential (Pi.single x α)) w =
        tmul R A (M.differential α) (ν x w) +
          ∑ z, tmul R A (q.negOnePow • (op (mP x z) • α)) (ν z w) := by
    rw [twistedDifferential_single mP M.differential x hα, map_add, map_sum, Pi.add_apply,
      Finset.sum_apply, bimoduleContinuationMap_single_apply]
    simp only [bimoduleContinuationMap_single_apply]
  -- Right-hand side: `D_Q` of `Ψ (α ⊗ x) = Σ_y (α ⊗ ν x y) ⊗ y`, through the Leibniz rule of the
  -- tensor product.
  have hR : twistedDifferential mQ (tensorBimoduleObj M N).grading
      (tensorBimoduleObj M N).differential (bimoduleContinuationMap M N ν (Pi.single x α)) w =
        (tmul R A (M.differential α) (ν x w) + q.negOnePow • tmul R A α (N.differential (ν x w))) +
          ∑ y, (q + (indQ y - ind x)).negOnePow • tmul R A α (op (mQ y w) • ν x y) := by
    rw [twistedDifferential_apply]
    simp only [bimoduleContinuationMap_single_apply]
    rw [tensorBimoduleObj_differential_tmul hα]
    congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [koszulTwist_one_eq_negOnePow_smul (tmul_mem_tensorBimoduleObj_grading hα (hν x y)),
      smul_comm, smul_tmul_right]
  rw [hL, hR, hc x w, tmul_add, smul_add, add_assoc]
  congr 1
  -- The `mP` terms agree, by balancing the left action across the tensor.
  have h₁ : q.negOnePow • tmul R A α (∑ z, mP x z • ν z w) =
      ∑ z, tmul R A (q.negOnePow • (op (mP x z) • α)) (ν z w) := by
    rw [← mk_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [mk_apply, ← balance, units_smul_tmul]
  -- The two `mQ` sums cancel through the sign identity
  -- `(-1) ^ q (-1) ^ (ind x - indQ z - 1) = -(-1) ^ (q + indQ z - ind x)`.
  have h₂ : q.negOnePow • tmul R A α
      (∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ z w) • ν x z)) +
      ∑ y, (q + (indQ y - ind x)).negOnePow • tmul R A α (op (mQ y w) • ν x y) = 0 := by
    rw [tmul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hsign : q.negOnePow * (ind x - indQ z - 1).negOnePow =
        -(q + (indQ z - ind x)).negOnePow := by
      rw [← Int.negOnePow_succ]
      exact negOnePow_mul_negOnePow_of_even ⟨ind x - indQ z - 1, by ring⟩
    rw [tmul_units_smul, smul_smul, hsign, Units.neg_smul, neg_add_cancel]
  rw [h₁, add_assoc, h₂, add_zero]


/-- *The map of a matrix satisfying the continuation equation through {lean}`N` is a chain map*: for
a matrix {lean}`ν` with homogeneous entries of degree
$`\operatorname{indQ}(y) - \operatorname{ind}(x)` which satisfies
$`\operatorname{dN}(\nu(x, y)) = \sum_z mP(x, z) \cdot \nu(z, y) + \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{indQ}(z) - 1} \cdot \nu(x, z) \cdot mQ(z, y)`,
the map
$`\Psi : \mathcal{M} \otimes \langle P \rangle \to (\mathcal{M} \otimes_{\mathcal{A}} N) \otimes \langle Q \rangle`
satisfies $`\Psi \circ D_P = D_Q \circ \Psi`. -/
theorem bimoduleContinuationMap_twistedDifferential (mP : P → P → A) (mQ : Q → Q → B)
    (hν : ∀ x y, ν x y ∈ N.grading (indQ y - ind x))
    (hc : ∀ x y, N.differential (ν x y) =
      ∑ z, mP x z • ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ z y) • ν x z))
    (f : P → M) :
    bimoduleContinuationMap M N ν (twistedDifferential mP M.grading M.differential f) =
      twistedDifferential mQ (tensorBimoduleObj M N).grading (tensorBimoduleObj M N).differential
        (bimoduleContinuationMap M N ν f) := by
  classical
  -- Reduce to a homogeneous elementary tensor `α ⊗ x`.
  have hlin : bimoduleContinuationMap M N ν ∘ₗ twistedDifferential mP M.grading M.differential =
      twistedDifferential mQ (tensorBimoduleObj M N).grading
        (tensorBimoduleObj M N).differential ∘ₗ bimoduleContinuationMap M N ν :=
    LinearMap.pi_ext_of_decomposition M.grading fun x q α hα ↦
      bimoduleContinuationMap_twistedDifferential_single ν mP mQ hν hc x hα
  exact LinearMap.congr_fun hlin f

end Map

/-! ### Continuation cocycles through a bimodule -/

variable [Fintype Q]

/-- A *continuation cocycle through the DG bimodule {lean}`N`* from the twisting cocycle {lean}`mP`
over {lean}`(𝒜, dA)` to the twisting cocycle {lean}`mQ` over {lean}`(ℬ, dB)`: a matrix
$`\nu x y \in N` of degree $`\operatorname{indQ}(y) - \operatorname{ind}(x)` with
$`\operatorname{dN}(\nu(x, y)) = \sum_z mP(x, z) \cdot \nu(z, y) + \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{indQ}(z) - 1} \cdot \nu(x, z) \cdot mQ(z, y)`.
-/
structure BimoduleContinuationCocycle (mP : TwistingCocycle 𝒜 dA P ind)
    (mQ : TwistingCocycle ℬ dB Q indQ) (N : DGBimoduleCat.{uR, uA, uB, uN} hA hB) where
  /-- The entries of the continuation cocycle. -/
  ν : P → Q → N
  /-- The entry $`\nu x y` has cohomological degree {lean}`indQ y - ind x`. -/
  mem_graded : ∀ x y, ν x y ∈ N.grading (indQ y - ind x)
  /-- The continuation equation. -/
  continuation : ∀ x y, N.differential (ν x y) =
    ∑ z, mP.m x z • ν z y + ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ.m z y) • ν x z)

namespace BimoduleContinuationCocycle

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}

@[ext]
theorem ext {ν₁ ν₂ : BimoduleContinuationCocycle mP mQ N} (h : ∀ x y, ν₁.ν x y = ν₂.ν x y) :
    ν₁ = ν₂ := by
  obtain ⟨ν₁, _, _⟩ := ν₁
  obtain ⟨ν₂, _, _⟩ := ν₂
  obtain rfl : ν₁ = ν₂ := funext fun x ↦ funext fun y ↦ h x y
  rfl

/-- *The entries of a continuation cocycle through {lean}`N` between generators of equal index are
cycles*, when {name}`ν` has no entries strictly increasing the index: in the continuation equation,
an entry $`\operatorname{mP}(x, z)` is nonzero only for
$`\operatorname{ind}(z) < \operatorname{ind}(x)`, where $`\nu z y` vanishes, and an entry
$`\operatorname{mQ}(z, y)` only for $`\operatorname{indQ}(z) > \operatorname{indQ}(y)`, where
$`\nu x z` vanishes. -/
theorem differential_ν_eq_zero_of_eq (ν : BimoduleContinuationCocycle mP mQ N)
    (hν : ∀ x y, ind x < indQ y → ν.ν x y = 0) {x : P} {y : Q} (hxy : ind x = indQ y) :
    N.differential (ν.ν x y) = 0 := by
  rw [ν.continuation]
  have h₁ : ∑ z, mP.m x z • ν.ν z y = 0 := Finset.sum_eq_zero fun z _ ↦ by
    rcases lt_or_ge (ind z) (ind x) with hz | hz
    · rw [hν z y (hz.trans_eq hxy), smul_zero]
    · rw [mP.one_sided x z hz, zero_smul]
  have h₂ : ∑ z, (ind x - indQ z - 1).negOnePow • (op (mQ.m z y) • ν.ν x z) = 0 :=
    Finset.sum_eq_zero fun z _ ↦ by
      rcases le_or_gt (indQ z) (indQ y) with hz | hz
      · rw [mQ.one_sided z y hz, op_zero, zero_smul, smul_zero]
      · rw [hν x z (hxy.trans_lt hz), smul_zero, smul_zero]
  rw [h₁, h₂, add_zero]

variable (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

/-- *The continuation map of a continuation cocycle through {lean}`N`*, as a morphism of cochain
complexes from the twisted complex of $`\mathcal{M}` over {lean}`mP` to the twisted complex of
$`\mathcal{M} \otimes_{\mathcal{A}} N` over {lean}`mQ`. -/
noncomputable def continuationHom (ν : BimoduleContinuationCocycle mP mQ N) :
    mP.twistedCochainComplex M.differential M.isDGRightModule ⟶
      mQ.twistedCochainComplex (tensorBimoduleObj M N).differential
        (tensorBimoduleObj M N).isDGRightModule where
  f n := ModuleCat.ofHom
    ((twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
        (tensorBimoduleObj M N).isDGRightModule n).symm.toLinearMap ∘ₗ
      (bimoduleContinuationMap M N ν.ν).restrict
        (fun _ hf ↦ bimoduleContinuationMap_mem_twistedTotalGrading ν.ν ν.mem_graded hf) ∘ₗ
      (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule n).toLinearMap)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
    refine (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
      (tensorBimoduleObj M N).isDGRightModule (i + 1)).injective (Subtype.ext ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      twistedCochainComplexXEquiv_d, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.restrict_apply]
    exact (bimoduleContinuationMap_twistedDifferential ν.ν mP.m mQ.m ν.mem_graded ν.continuation
      _).symm

/-- Under the identifications of the terms of the twisted complexes with functions on the
generators, the continuation morphism is the continuation map. -/
@[simp]
theorem continuationHom_f_apply (ν : BimoduleContinuationCocycle mP mQ N) (n : ℤ)
    (f : (mP.twistedCochainComplex M.differential M.isDGRightModule).X n) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
        (tensorBimoduleObj M N).isDGRightModule n (((ν.continuationHom M).f n).hom f) :
          Q → tensorBimoduleObj M N) =
      bimoduleContinuationMap M N ν.ν
        (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule n f) := by
  simp [continuationHom]

end BimoduleContinuationCocycle

end TauCeti
