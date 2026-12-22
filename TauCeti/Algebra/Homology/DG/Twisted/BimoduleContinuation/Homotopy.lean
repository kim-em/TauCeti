/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.BimoduleContinuation.Comp

import TauCeti.Algebra.BigOperators.Finset.Transpose
import scripts.DocRoles

set_option doc.verso true

/-!
# Parametrized cocycles through a bimodule and the chain homotopy between continuation maps

Let $`\mathit{mP}` be a twisting cocycle on $`(P, \operatorname{ind})` over a differential graded
algebra $`(\mathcal{A}, \mathit{dA})`, $`\mathit{mQ}` a twisting cocycle on
$`(Q, \operatorname{indQ})` over $`(\mathcal{B}, \mathit{dB})`, and $`N` a DG
$`(\mathcal{A}, \mathcal{B})`-bimodule. A *parametrized cocycle through $`N`* between two
continuation cocycles $`\nu_0 \nu_1` through $`N` from $`\mathit{mP}` to $`\mathit{mQ}`
({name}`TauCeti.BimoduleContinuationCocycle`) is a matrix $`h x y \in N` of degree
$`\operatorname{indQ}(y) - \operatorname{ind}(x) - 1` with

$`\mathit{dN}(h(x, y)) = \nu_1(x, y) - \nu_0(x, y) + \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{ind}(z)} \cdot \mathit{mP}(x, z) \cdot h(z, y) + \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{indQ}(z)} \cdot h(x, z) \cdot \mathit{mQ}(z, y)`,

the parametrized equation of {name}`TauCeti.ParametrizedCocycle` (the source's Definition 1.11) with
the products replaced by the two actions on $`N`. For $`\mathcal{A} = \mathcal{B} = N` it is a
parametrized cocycle.

For a DG right module $`\mathcal{M}` over $`\mathcal{A}`, such a matrix induces the map

$`\mathfrak{h} : \mathcal{M} \otimes \langle P \rangle \to (\mathcal{M} \otimes_{\mathcal{A}} N) \otimes \langle Q \rangle`,
$`\mathfrak{h}(\alpha \otimes x) = (-1)^{|\alpha|} \sum_y (\alpha \otimes h(x, y)) \otimes y`

({forward}`TauCeti.bimoduleHomotopyMap`), which lowers the total degree by one and is a chain
homotopy between the two continuation maps $`\Psi^0` and $`\Psi^1`
({name}`TauCeti.bimoduleContinuationMap`):
$`\Psi^1 - \Psi^0 = D^- \circ \mathfrak{h} + \mathfrak{h} \circ D^+`
({forward}`TauCeti.bimoduleHomotopyMap_twistedDifferential`). Bundled, a parametrized cocycle
through $`N` is a homotopy between the morphisms of twisted complexes of $`\nu_1` and $`\nu_0`
({forward}`TauCeti.BimoduleParametrizedCocycle.homotopy`), so homotopic continuation cocycles
through $`N` induce the same map in cohomology
({forward}`TauCeti.BimoduleParametrizedCocycle.homologyMap_continuationHom_eq`).

Parametrized cocycles through $`N` reverse and compose, so being joined by one is an equivalence
relation on continuation cocycles through $`N`. They can be pushed along morphisms of DG bimodules
({forward}`TauCeti.BimoduleParametrizedCocycle.map`), compatibly with
{name}`TauCeti.BimoduleContinuationCocycle.map`, and they compose on either side with continuation
cocycles through bimodules, compatibly with {name}`TauCeti.BimoduleContinuationCocycle.comp`: a
parametrized cocycle $`\eta` from $`\nu_0` to $`\nu_1` and a continuation cocycle $`\mu` give the
parametrized cocycles $`\Sigma_z h x z \otimes \mu z y` from
{name}`TauCeti.BimoduleContinuationCocycle.comp` of ν₀ and μ to
{name}`TauCeti.BimoduleContinuationCocycle.comp` of ν₁ and μ
({forward}`TauCeti.BimoduleParametrizedCocycle.compRight`) and
$`\Sigma_z (-1)^{\operatorname{ind}(z) - \operatorname{indT}(x)} \cdot \mu x z \otimes h z y` from
{name}`TauCeti.BimoduleContinuationCocycle.comp` of μ and ν₀ to
{name}`TauCeti.BimoduleContinuationCocycle.comp` of μ and ν₁
({forward}`TauCeti.BimoduleParametrizedCocycle.compLeft`), the bimodule forms of
{name}`TauCeti.ParametrizedCocycle.compRight` and {name}`TauCeti.ParametrizedCocycle.compLeft`.

For the chains $`C_*(\Omega_{x_0} X)` and $`C_*(\Omega_{x_1} X)` on the Moore loops at two points of
a space and the chain bimodule $`C_*(P_{x_0 \to x_1} X)` of the Moore paths between them,
continuation cocycles through $`C_*(P_{x_0 \to x_1} X)` are the changes of basepoint of twisted
complexes. This file supplies the comparison of two such changes: a parametrized cocycle between
them gives a chain homotopy between the two changes of basepoint, as
{name}`TauCeti.ParametrizedCocycle.homotopy` does for continuation cocycles over a single algebra.

## Main definitions

* {forward}`TauCeti.bimoduleHomotopyMap` applied to $`M`, $`N` and $`h`: the map
  $`\mathcal{M} \otimes \langle P \rangle \to (\mathcal{M} \otimes_{\mathcal{A}} N) \otimes \langle Q \rangle`
  of a matrix $`h : P \to Q \to N`, with the Koszul sign.
* {forward}`TauCeti.BimoduleParametrizedCocycle` applied to $`\nu_0` and $`\nu_1`: parametrized
  cocycles through $`N`.
* {forward}`TauCeti.BimoduleParametrizedCocycle.ofEq`,
  {forward}`TauCeti.BimoduleParametrizedCocycle.symm`,
  {forward}`TauCeti.BimoduleParametrizedCocycle.trans`: the zero parametrized cocycle between equal
  continuation cocycles, and the reverse and composite of parametrized cocycles.
* {forward}`TauCeti.BimoduleParametrizedCocycle.map`: the parametrized cocycle with entries pushed
  along a morphism of DG bimodules.
* {forward}`TauCeti.BimoduleParametrizedCocycle.compRight`,
  {forward}`TauCeti.BimoduleParametrizedCocycle.compLeft`: parametrized cocycles composed with
  continuation cocycles through bimodules on either side.
* {forward}`TauCeti.BimoduleParametrizedCocycle.homotopy`: the homotopy between the morphisms of
  twisted complexes of two continuation cocycles through $`N` induced by a parametrized cocycle.

## Main results

* {forward}`TauCeti.bimoduleHomotopyMap_mem_twistedTotalGrading`: the homotopy map lowers the total
  degree by one.
* {forward}`TauCeti.bimoduleHomotopyMap_twistedDifferential`: the chain homotopy identity
  $`\Psi^1 - \Psi^0 = D^- \circ \mathfrak{h} + \mathfrak{h} \circ D^+`.
* {forward}`TauCeti.BimoduleParametrizedCocycle.homologyMap_continuationHom_eq`: homotopic
  continuation cocycles through $`N` induce the same map in cohomology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3, 4 and 6.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4, Definitions 1.10 and 1.11.
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

open BalancedTensorProduct DGRightModuleCat

universe uR uA uB uC uD uM uN uP

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R] [Ring A] [Ring B] [Algebra R A] [Algebra R B]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB}
  {P : Type uP} {Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P]

/-! ### The homotopy map of a matrix with entries in a bimodule -/

section Map

variable {M : DGRightModuleCat.{uR, uA, uM} hA} (N : DGBimoduleCat.{uR, uA, uB, uN} hA hB)

variable (M) in
/-- The map
$`\mathcal{M} \otimes \langle P \rangle \to (\mathcal{M} \otimes_{\mathcal{A}} N) \otimes \langle Q \rangle`
of a matrix $`h : P \to Q \to N` with the Koszul sign, on the models $`P \to \mathcal{M}` and
$`Q \to \mathcal{M} \otimes_{\mathcal{A}} N`: its $`y`-component is
$`(\mathfrak{h} f)(y) = \sum_x \varepsilon(f(x)) \otimes h(x, y)`, where $`\varepsilon` is the
Koszul twist of parameter one, so that on a homogeneous elementary tensor
$`\mathfrak{h}(\alpha \otimes x) = (-1)^{|\alpha|} \sum_y (\alpha \otimes h(x, y)) \otimes y`
({forward}`TauCeti.bimoduleHomotopyMap_single_apply`). -/
noncomputable def bimoduleHomotopyMap (h : P → Q → N) :
    (P → M) →ₗ[R] (Q → tensorBimoduleObj M N) where
  toFun f y := ∑ x, tmul R A ((InternalGrading.ofDecomposition M.grading).koszulTwist 1 (f x))
    (h x y)
  map_add' f g := by
    funext y
    simp only [Pi.add_apply, map_add, add_tmul, Finset.sum_add_distrib]
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, map_smul, smul_tmul, RingHom.id_apply, Finset.smul_sum]

variable {N} (h : P → Q → N)

theorem bimoduleHomotopyMap_apply (f : P → M) (y : Q) :
    bimoduleHomotopyMap M N h f y =
      ∑ x, tmul R A ((InternalGrading.ofDecomposition M.grading).koszulTwist 1 (f x)) (h x y) :=
  (rfl)

/-- The {lean}`y`-component of the homotopy map of a homogeneous elementary tensor
$`\alpha \otimes x`, with {lean}`α` of degree {lean}`q`, is $`(-1)^q (\alpha \otimes h x y)`. -/
theorem bimoduleHomotopyMap_single_apply [DecidableEq P] (x : P) {q : ℤ} {α : M}
    (hα : α ∈ M.grading q) (y : Q) :
    bimoduleHomotopyMap M N h (Pi.single x α) y = q.negOnePow • tmul R A α (h x y) := by
  rw [bimoduleHomotopyMap_apply, Finset.sum_eq_single x (fun x' _ hx' ↦ by simp [hx'])
    (by simp), Pi.single_eq_same, koszulTwist_one_eq_negOnePow_smul (R := R) hα,
    units_smul_tmul]

/-- The homotopy map of a matrix with homogeneous entries of degree
$`\operatorname{indQ}(y) - \operatorname{ind}(x) - 1` lowers the total degree by one. -/
theorem bimoduleHomotopyMap_mem_twistedTotalGrading
    (hh : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1)) {n : ℤ} {f : P → M}
    (hf : f ∈ twistedTotalGrading M.grading ind n) :
    bimoduleHomotopyMap M N h f ∈
      twistedTotalGrading (tensorBimoduleObj M N).grading indQ (n - 1) := by
  rw [mem_twistedTotalGrading_iff] at hf ⊢
  intro y
  rw [bimoduleHomotopyMap_apply]
  refine Submodule.sum_mem _ fun x _ ↦ ?_
  have hfx : f x ∈ (InternalGrading.ofDecomposition M.grading).piece (n + ind x) := by
    rw [InternalGrading.ofDecomposition_piece]
    exact hf x
  have hε : (InternalGrading.ofDecomposition M.grading).koszulTwist 1 (f x) ∈
      M.grading (n + ind x) := by
    have := InternalGrading.koszulTwist_mem_piece _ hfx 1
    rwa [InternalGrading.ofDecomposition_piece] at this
  have := tmul_mem_tensorBimoduleObj_grading hε (hh x y)
  convert this using 2
  ring

/-- $`\mathfrak{h} \circ D^+` on a homogeneous elementary tensor $`\alpha \otimes x`, with {lean}`α`
of degree {lean}`q`: the {lean}`mP` terms are balanced across the tensor, onto the entries of
{lean}`h`. -/
private theorem bimoduleHomotopyMap_twistedDifferential_single_apply [DecidableEq P]
    (mP : P → P → A) (hm : ∀ x y, mP x y ∈ 𝒜 (ind y - ind x + 1)) (x : P) {q : ℤ} {α : M}
    (hα : α ∈ M.grading q) (w : Q) :
    bimoduleHomotopyMap M N h (twistedDifferential mP M.grading M.differential (Pi.single x α)) w =
      -(q.negOnePow • tmul R A (M.differential α) (h x w)) -
        ∑ z, (ind x - ind z).negOnePow • tmul R A α (mP x z • h z w) := by
  rw [twistedDifferential_single mP M.differential x hα, map_add, map_sum, Pi.add_apply,
    Finset.sum_apply, bimoduleHomotopyMap_single_apply h x
      (M.isDGRightModule.isHomogeneous.map_mem hα) w, Int.negOnePow_succ, Units.neg_smul,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hsign : (q + (ind z - ind x + 1)).negOnePow * q.negOnePow =
      -(ind x - ind z).negOnePow := by
    rw [← Int.negOnePow_succ]
    exact negOnePow_mul_negOnePow_of_even ⟨q + ind z - ind x, by ring⟩
  rw [bimoduleHomotopyMap_single_apply h z (Submodule.smul_of_tower_mem _ _
      (op_smul_mem_of_mem_graded (hm x z) hα)) w, units_smul_tmul, balance, smul_smul, hsign,
    Units.neg_smul]

variable [Fintype Q]

/-- $`D^- \circ \mathfrak{h}` on a homogeneous elementary tensor $`\alpha \otimes x`, with {lean}`α`
of degree {lean}`q`: the Leibniz rule on the leading term, and the Koszul signs of the {lean}`mQ`
terms collected. -/
private theorem twistedDifferential_bimoduleHomotopyMap_single_apply [DecidableEq P]
    (mQ : Q → Q → B) (hh : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1)) (x : P) {q : ℤ}
    {α : M} (hα : α ∈ M.grading q) (w : Q) :
    twistedDifferential mQ (tensorBimoduleObj M N).grading (tensorBimoduleObj M N).differential
        (bimoduleHomotopyMap M N h (Pi.single x α)) w =
      q.negOnePow • tmul R A (M.differential α) (h x w) + tmul R A α (N.differential (h x w)) -
        ∑ y, (ind x - indQ y).negOnePow • tmul R A α (op (mQ y w) • h x y) := by
  rw [twistedDifferential_apply]
  simp only [bimoduleHomotopyMap_single_apply h x hα]
  rw [map_zsmul_unit, tensorBimoduleObj_differential_tmul hα, smul_add, smul_smul,
    Int.units_mul_self, one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsign : (q + (indQ y - ind x - 1)).negOnePow * q.negOnePow =
      -(ind x - indQ y).negOnePow := by
    rw [← Int.negOnePow_succ]
    exact negOnePow_mul_negOnePow_of_even ⟨q + indQ y - ind x - 1, by ring⟩
  rw [koszulTwist_one_eq_negOnePow_smul (Submodule.smul_of_tower_mem _ _
      (tmul_mem_tensorBimoduleObj_grading hα (hh x y))), smul_comm (op (mQ y w)),
    smul_comm (op (mQ y w)) q.negOnePow, smul_tmul_right, smul_smul, hsign, Units.neg_smul]

/-- The chain homotopy identity of {name}`TauCeti.bimoduleHomotopyMap` on a homogeneous elementary
tensor $`\alpha \otimes x`: the terms in $`\operatorname{dM}(\alpha)` cancel, and the parametrized
equation, tensored with {lean}`α`, matches the rest. -/
private theorem bimoduleHomotopyMap_twistedDifferential_single [DecidableEq P]
    (mP : P → P → A) (mQ : Q → Q → B) (ν₀ ν₁ : P → Q → N)
    (hh : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1))
    (hm : ∀ x y, mP x y ∈ 𝒜 (ind y - ind x + 1))
    (hp : ∀ x y, N.differential (h x y) = ν₁ x y - ν₀ x y +
      ∑ z, (ind x - ind z).negOnePow • (mP x z • h z y) +
      ∑ z, (ind x - indQ z).negOnePow • (op (mQ z y) • h x z))
    (x : P) {q : ℤ} {α : M} (hα : α ∈ M.grading q) :
    bimoduleContinuationMap M N ν₁ (Pi.single x α) -
        bimoduleContinuationMap M N ν₀ (Pi.single x α) =
      twistedDifferential mQ (tensorBimoduleObj M N).grading (tensorBimoduleObj M N).differential
          (bimoduleHomotopyMap M N h (Pi.single x α)) +
        bimoduleHomotopyMap M N h
          (twistedDifferential mP M.grading M.differential (Pi.single x α)) := by
  funext w
  rw [Pi.sub_apply, bimoduleContinuationMap_single_apply, bimoduleContinuationMap_single_apply,
    Pi.add_apply, twistedDifferential_bimoduleHomotopyMap_single_apply h mQ hh x hα,
    bimoduleHomotopyMap_twistedDifferential_single_apply h mP hm x hα, hp x w, tmul_add,
    tmul_add, tmul_sub, tmul_sum, tmul_sum]
  simp only [tmul_units_smul]
  abel


/-- *The chain homotopy identity*: for a matrix {lean}`h` with homogeneous entries of degree
$`\operatorname{indQ}(y) - \operatorname{ind}(x) - 1` which satisfies the parametrized equation
through {lean}`N` between the matrices {lean}`ν₀` and {lean}`ν₁`, the continuation maps of
{lean}`ν₀` and {lean}`ν₁` satisfy
$`\Psi^1 - \Psi^0 = D^- \circ \mathfrak{h} + \mathfrak{h} \circ D^+`. -/
theorem bimoduleHomotopyMap_twistedDifferential (mP : P → P → A) (mQ : Q → Q → B)
    (ν₀ ν₁ : P → Q → N) (hh : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1))
    (hm : ∀ x y, mP x y ∈ 𝒜 (ind y - ind x + 1))
    (hp : ∀ x y, N.differential (h x y) = ν₁ x y - ν₀ x y +
      ∑ z, (ind x - ind z).negOnePow • (mP x z • h z y) +
      ∑ z, (ind x - indQ z).negOnePow • (op (mQ z y) • h x z))
    (f : P → M) :
    bimoduleContinuationMap M N ν₁ f - bimoduleContinuationMap M N ν₀ f =
      twistedDifferential mQ (tensorBimoduleObj M N).grading (tensorBimoduleObj M N).differential
          (bimoduleHomotopyMap M N h f) +
        bimoduleHomotopyMap M N h (twistedDifferential mP M.grading M.differential f) := by
  classical
  -- Reduce to a homogeneous elementary tensor `α ⊗ x`.
  have hlin : bimoduleContinuationMap M N ν₁ - bimoduleContinuationMap M N ν₀ =
      twistedDifferential mQ (tensorBimoduleObj M N).grading
          (tensorBimoduleObj M N).differential ∘ₗ bimoduleHomotopyMap M N h +
        bimoduleHomotopyMap M N h ∘ₗ twistedDifferential mP M.grading M.differential :=
    LinearMap.pi_ext_of_decomposition M.grading fun x q α hα ↦ by
      simpa using bimoduleHomotopyMap_twistedDifferential_single h mP mQ ν₀ ν₁ hh hm hp x hα
  simpa using LinearMap.congr_fun hlin f

end Map

/-! ### Parametrized cocycles through a bimodule -/

variable [Fintype Q]

/-- A *parametrized cocycle through the DG bimodule {lean}`N`* between two continuation cocycles
{lean}`ν₀` and {lean}`ν₁` through {lean}`N` from {lean}`mP` to {lean}`mQ`: a matrix $`h x y \in N`
of degree $`\operatorname{indQ}(y) - \operatorname{ind}(x) - 1` with
$`\mathit{dN}(h(x, y)) = \nu_1(x, y) - \nu_0(x, y) + \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{ind}(z)} \cdot \mathit{mP}(x, z) \cdot h(z, y) + \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{indQ}(z)} \cdot h(x, z) \cdot \mathit{mQ}(z, y)`.
-/
structure BimoduleParametrizedCocycle {mP : TwistingCocycle 𝒜 dA P ind}
    {mQ : TwistingCocycle ℬ dB Q indQ} {N : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
    (ν₀ ν₁ : BimoduleContinuationCocycle mP mQ N) where
  /-- The entries of the parametrized cocycle. -/
  h : P → Q → N
  /-- The entry $`h(x, y)` has cohomological degree {lean}`indQ y - ind x - 1`. -/
  mem_graded : ∀ x y, h x y ∈ N.grading (indQ y - ind x - 1)
  /-- The parametrized equation. -/
  parametrized : ∀ x y, N.differential (h x y) = ν₁.ν x y - ν₀.ν x y +
    ∑ z, (ind x - ind z).negOnePow • (mP.m x z • h z y) +
    ∑ z, (ind x - indQ z).negOnePow • (op (mQ.m z y) • h x z)

namespace BimoduleParametrizedCocycle

variable {mP : TwistingCocycle 𝒜 dA P ind} {mQ : TwistingCocycle ℬ dB Q indQ}
  {N N' : DGBimoduleCat.{uR, uA, uB, uN} hA hB}
  {ν₀ ν₁ ν₂ : BimoduleContinuationCocycle mP mQ N}

@[ext]
theorem ext {η₁ η₂ : BimoduleParametrizedCocycle ν₀ ν₁} (h : ∀ x y, η₁.h x y = η₂.h x y) :
    η₁ = η₂ := by
  obtain ⟨h₁, _, _⟩ := η₁
  obtain ⟨h₂, _, _⟩ := η₂
  obtain rfl : h₁ = h₂ := funext fun x ↦ funext fun y ↦ h x y
  rfl

/-- The zero matrix is a parametrized cocycle between equal continuation cocycles. -/
def ofEq (hν : ν₀ = ν₁) : BimoduleParametrizedCocycle ν₀ ν₁ where
  h := 0
  mem_graded _ _ := zero_mem _
  parametrized x y := by
    subst hν
    simp

@[simp]
theorem ofEq_h (hν : ν₀ = ν₁) : (ofEq hν).h = 0 :=
  (rfl)

/-- *Parametrized cocycles reverse*: the negative of a parametrized cocycle from {lean}`ν₀` to
{lean}`ν₁` is a parametrized cocycle from {lean}`ν₁` to {lean}`ν₀`. -/
def symm (η : BimoduleParametrizedCocycle ν₀ ν₁) : BimoduleParametrizedCocycle ν₁ ν₀ where
  h := -η.h
  mem_graded x y := neg_mem (η.mem_graded x y)
  parametrized x y := by
    simp only [Pi.neg_apply, map_neg, η.parametrized x y, smul_neg, Finset.sum_neg_distrib]
    abel

@[simp]
theorem symm_h (η : BimoduleParametrizedCocycle ν₀ ν₁) : η.symm.h = -η.h :=
  (rfl)

/-- *Parametrized cocycles compose*: the sum of parametrized cocycles from {lean}`ν₀` to {lean}`ν₁`
and from {lean}`ν₁` to {lean}`ν₂` is a parametrized cocycle from {lean}`ν₀` to {lean}`ν₂`. -/
def trans (η₁ : BimoduleParametrizedCocycle ν₀ ν₁) (η₂ : BimoduleParametrizedCocycle ν₁ ν₂) :
    BimoduleParametrizedCocycle ν₀ ν₂ where
  h := η₁.h + η₂.h
  mem_graded x y := add_mem (η₁.mem_graded x y) (η₂.mem_graded x y)
  parametrized x y := by
    simp only [Pi.add_apply, map_add, η₁.parametrized x y, η₂.parametrized x y, smul_add,
      Finset.sum_add_distrib]
    abel

@[simp]
theorem trans_h (η₁ : BimoduleParametrizedCocycle ν₀ ν₁) (η₂ : BimoduleParametrizedCocycle ν₁ ν₂) :
    (η₁.trans η₂).h = η₁.h + η₂.h :=
  (rfl)

/-- The parametrized cocycle through {lean}`N'` between the pushed continuation cocycles
{lean}`ν₀.map g` and {lean}`ν₁.map g`, obtained from a parametrized cocycle through {lean}`N` by
applying a morphism of DG bimodules $`g : N \longrightarrow N'` to its entries. -/
def map (η : BimoduleParametrizedCocycle ν₀ ν₁) (g : N ⟶ N') :
    BimoduleParametrizedCocycle (ν₀.map g) (ν₁.map g) where
  h x y := g (η.h x y)
  mem_graded x y := GradedFunLike.map_mem g (η.mem_graded x y)
  parametrized x y := by
    rw [DGBimoduleCat.map_d, η.parametrized, map_add, map_add, map_sub, map_sum, map_sum]
    simp only [DGBimoduleCat.map_smul_left, map_zsmul_unit, map_smul,
      BimoduleContinuationCocycle.map_ν]

@[simp]
theorem map_h (η : BimoduleParametrizedCocycle ν₀ ν₁) (g : N ⟶ N') (x : P) (y : Q) :
    (η.map g).h x y = g (η.h x y) :=
  (rfl)

/-! ### Composing with a continuation cocycle -/

section Comp

variable {C : Type uC} [Ring C] [Algebra R C] {𝒞 : ℤ → Submodule R C} [GradedAlgebra 𝒞]
  {dC : C →ₗ[R] C} {hC : IsDGAlgebra 𝒞 dC} {S : Type uP} {indS : S → ℤ} [Fintype S]
  {mS : TwistingCocycle 𝒞 dC S indS} {N₂ : DGBimoduleCat.{uR, uB, uC, uN} hB hC}

-- The outer actions on the balanced tensor product, as in `TauCeti.DGBimoduleCat.tensorObj`.
attribute [local instance 100] leftModule rightModule leftIsScalarTower rightIsScalarTower
  outerSMulCommClass

/-- The Leibniz rule on a term $`h x z \otimes \mu z y`, with the equations of {lean}`η` and
{lean}`μ` substituted. -/
private theorem differential_tmul_h_ν (η : BimoduleParametrizedCocycle ν₀ ν₁)
    (μ : BimoduleContinuationCocycle mQ mS N₂) (x : P) (z : Q) (y : S) :
    (DGBimoduleCat.tensorObj N N₂).differential
      (tmul R B (η.h x z) (μ.ν z y) : DGBimoduleCat.tensorObj N N₂) =
        ((tmul R B (ν₁.ν x z) (μ.ν z y) - tmul R B (ν₀.ν x z) (μ.ν z y) :
            DGBimoduleCat.tensorObj N N₂) +
          ∑ w, (ind x - ind w).negOnePow •
            (mP.m x w • (tmul R B (η.h w z) (μ.ν z y) : DGBimoduleCat.tensorObj N N₂)) +
          ∑ w, (ind x - indQ w).negOnePow •
            (tmul R B (η.h x w) (mQ.m w z • μ.ν z y) : DGBimoduleCat.tensorObj N N₂)) +
        (∑ w, (indQ z - ind x - 1).negOnePow •
            (tmul R B (η.h x z) (mQ.m z w • μ.ν w y) : DGBimoduleCat.tensorObj N N₂) +
          ∑ w, (ind x - indS w).negOnePow •
            (op (mS.m w y) • (tmul R B (η.h x z) (μ.ν z w) : DGBimoduleCat.tensorObj N N₂))) := by
  -- The sign and the action of `mP` on `h` move out of the left factor.
  have hP (w : P) : (tmul R B ((ind x - ind w).negOnePow • mP.m x w • η.h w z) (μ.ν z y) :
      DGBimoduleCat.tensorObj N N₂) =
        (ind x - ind w).negOnePow • mP.m x w • tmul R B (η.h w z) (μ.ν z y) := by
    rw [units_smul_tmul, ← smul_tmul_left]
  -- The right action of `mQ` on `h` crosses the balanced tensor product.
  have hQ (w : Q) : (tmul R B ((ind x - indQ w).negOnePow • op (mQ.m w z) • η.h x w)
      (μ.ν z y) : DGBimoduleCat.tensorObj N N₂) =
        (ind x - indQ w).negOnePow • tmul R B (η.h x w) (mQ.m w z • μ.ν z y) := by
    rw [units_smul_tmul, balance]
  -- The Koszul sign of the Leibniz rule and the sign of `μ`'s equation combine.
  have hS (w : S) : ((indQ z - ind x - 1).negOnePow • tmul R B (η.h x z)
      ((indQ z - indS w - 1).negOnePow • op (mS.m w y) • μ.ν z w) :
        DGBimoduleCat.tensorObj N N₂) =
        (ind x - indS w).negOnePow • op (mS.m w y) • tmul R B (η.h x z) (μ.ν z w) := by
    rw [tmul_units_smul, smul_smul, negOnePow_mul_negOnePow_of_even (c := ind x - indS w)
      ⟨indQ z - ind x - 1, by ring⟩, ← smul_tmul_right]
  rw [DGBimoduleCat.tensorObj_differential_tmul (η.mem_graded x z), η.parametrized,
    μ.continuation]
  simp only [add_tmul, sub_tmul, tmul_add, sum_tmul, tmul_sum, smul_add, Finset.smul_sum, hP, hQ,
    hS]

/-- The parametrized equation of the matrix $`\Sigma_z h x z \otimes \mu z y`. The two sums in which
{lean}`mQ` acts, on the right of {name}`h` and on the left of {lean}`μ`, cancel across the balanced
tensor product. -/
private theorem parametrized_compRight (η : BimoduleParametrizedCocycle ν₀ ν₁)
    (μ : BimoduleContinuationCocycle mQ mS N₂) (x : P) (y : S) :
    (DGBimoduleCat.tensorObj N N₂).differential
        (∑ z, tmul R B (η.h x z) (μ.ν z y) : DGBimoduleCat.tensorObj N N₂) =
      (ν₁.comp μ).ν x y - (ν₀.comp μ).ν x y +
        ∑ w, (ind x - ind w).negOnePow • (mP.m x w •
          (∑ z, tmul R B (η.h w z) (μ.ν z y) : DGBimoduleCat.tensorObj N N₂)) +
        ∑ w, (ind x - indS w).negOnePow • (op (mS.m w y) •
          (∑ z, tmul R B (η.h x z) (μ.ν z w) : DGBimoduleCat.tensorObj N N₂)) := by
  rw [map_sum, Finset.sum_congr rfl fun z _ ↦ differential_tmul_h_ν η μ x z y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- The two sums in which `mQ` acts cancel, since `(-1) ^ (ind x - indQ w)` and
  -- `(-1) ^ (indQ w - ind x - 1)` are opposite.
  have hQ : ∑ z, ∑ w, (ind x - indQ w).negOnePow •
        (tmul R B (η.h x w) (mQ.m w z • μ.ν z y) : DGBimoduleCat.tensorObj N N₂) +
      ∑ z, ∑ w, (indQ z - ind x - 1).negOnePow •
        (tmul R B (η.h x z) (mQ.m z w • μ.ν w y) : DGBimoduleCat.tensorObj N N₂) = 0 :=
    Finset.sum_sum_add_sum_sum_eq_zero Finset.univ Finset.univ
      (fun w z ↦ (ind x - indQ w).negOnePow •
        (tmul R B (η.h x w) (mQ.m w z • μ.ν z y) : DGBimoduleCat.tensorObj N N₂))
      (fun w z ↦ (indQ w - ind x - 1).negOnePow •
        (tmul R B (η.h x w) (mQ.m w z • μ.ν z y) : DGBimoduleCat.tensorObj N N₂))
      fun w _ _ _ ↦ by
        rw [Int.negOnePow_eq_neg_of_odd_sub (b := indQ w - ind x - 1) ⟨ind x - indQ w, by ring⟩,
          Units.neg_smul, neg_add_cancel]
  have hcomm (a b c e f g : DGBimoduleCat.tensorObj N N₂) :
      a - b + c + e + (f + g) = a - b + c + g + (e + f) := by
    abel
  rw [hcomm, hQ, add_zero, Finset.sum_comm (f := fun z w ↦ (ind x - ind w).negOnePow • _),
    Finset.sum_comm (f := fun z w ↦ (ind x - indS w).negOnePow • _)]
  simp only [← Finset.smul_sum]
  rw [BimoduleContinuationCocycle.comp_ν, BimoduleContinuationCocycle.comp_ν]

/-- *Composing on the right with a continuation cocycle*: a parametrized cocycle {lean}`η` through
{lean}`N` from {lean}`ν₀` to {lean}`ν₁` and a continuation cocycle {lean}`μ` through {lean}`N₂` from
{lean}`mQ` to {lean}`mS` give the parametrized cocycle through $`N \otimes_{\mathcal{B}} N_2` from
{lean}`ν₀.comp μ` to {lean}`ν₁.comp μ` with entries $`\Sigma_z h x z \otimes \mu z y`. -/
def compRight (η : BimoduleParametrizedCocycle ν₀ ν₁) (μ : BimoduleContinuationCocycle mQ mS N₂) :
    BimoduleParametrizedCocycle (ν₀.comp μ) (ν₁.comp μ) where
  h x y := ∑ z, tmul R B (η.h x z) (μ.ν z y)
  mem_graded x y := Submodule.sum_mem _ fun z _ ↦ by
    convert DGBimoduleCat.tmul_mem_tensorObj_grading (η.mem_graded x z) (μ.mem_graded z y)
      using 2
    ring
  parametrized := parametrized_compRight η μ

@[simp]
theorem compRight_h (η : BimoduleParametrizedCocycle ν₀ ν₁)
    (μ : BimoduleContinuationCocycle mQ mS N₂) (x : P) (y : S) :
    (η.compRight μ).h x y = ∑ z, tmul R B (η.h x z) (μ.ν z y) :=
  (rfl)

variable {D : Type uD} [Ring D] [Algebra R D] {𝒟 : ℤ → Submodule R D} [GradedAlgebra 𝒟]
  {dD : D →ₗ[R] D} {hD : IsDGAlgebra 𝒟 dD} {T : Type uP} {indT : T → ℤ} [Fintype T]
  {mT : TwistingCocycle 𝒟 dD T indT} {N₀ : DGBimoduleCat.{uR, uD, uA, uN} hD hA}

/-- The Leibniz rule on a term
$`(-1)^{\operatorname{ind}(z) - \operatorname{indT}(x)} \cdot \mu x z \otimes h z y`, with the
equations of {lean}`μ` and {lean}`η` substituted. -/
private theorem differential_smul_tmul_ν_h (η : BimoduleParametrizedCocycle ν₀ ν₁)
    (μ : BimoduleContinuationCocycle mT mP N₀) (x : T) (z : P) (y : Q) :
    (DGBimoduleCat.tensorObj N₀ N).differential
      ((ind z - indT x).negOnePow • tmul R A (μ.ν x z) (η.h z y) :
        DGBimoduleCat.tensorObj N₀ N) =
        (∑ w, (ind z - indT x).negOnePow •
            (tmul R A (mT.m x w • μ.ν w z) (η.h z y) : DGBimoduleCat.tensorObj N₀ N) +
          ∑ w, (ind z - indT x).negOnePow • (tmul R A ((indT x - ind w - 1).negOnePow •
            (op (mP.m w z) • μ.ν x w)) (η.h z y) : DGBimoduleCat.tensorObj N₀ N)) +
        ((tmul R A (μ.ν x z) (ν₁.ν z y) - tmul R A (μ.ν x z) (ν₀.ν z y) :
            DGBimoduleCat.tensorObj N₀ N) +
          ∑ w, (tmul R A (μ.ν x z) ((ind z - ind w).negOnePow • (mP.m z w • η.h w y)) :
            DGBimoduleCat.tensorObj N₀ N) +
          ∑ w, (tmul R A (μ.ν x z) ((ind z - indQ w).negOnePow • (op (mQ.m w y) • η.h z w)) :
            DGBimoduleCat.tensorObj N₀ N)) := by
  rw [map_zsmul_unit, DGBimoduleCat.tensorObj_differential_tmul (μ.mem_graded x z),
    μ.continuation, η.parametrized]
  simp only [smul_add, smul_smul, Int.units_mul_self, one_smul, add_tmul, sum_tmul, tmul_add,
    tmul_sub, tmul_sum, Finset.smul_sum]

/-- The parametrized equation of the matrix
$`\Sigma_z (-1)^{\operatorname{ind}(z) - \operatorname{indT}(x)} \cdot \mu x z \otimes h z y`. The
two sums in which {lean}`mP` acts, on the right of {lean}`μ` and on the left of {name}`h`, cancel
across the balanced tensor product. -/
private theorem parametrized_compLeft (η : BimoduleParametrizedCocycle ν₀ ν₁)
    (μ : BimoduleContinuationCocycle mT mP N₀) (x : T) (y : Q) :
    (DGBimoduleCat.tensorObj N₀ N).differential
        (∑ z, (ind z - indT x).negOnePow • tmul R A (μ.ν x z) (η.h z y) :
          DGBimoduleCat.tensorObj N₀ N) =
      (μ.comp ν₁).ν x y - (μ.comp ν₀).ν x y +
        ∑ w, (indT x - indT w).negOnePow • (mT.m x w •
          (∑ z, (ind z - indT w).negOnePow • tmul R A (μ.ν w z) (η.h z y) :
            DGBimoduleCat.tensorObj N₀ N)) +
        ∑ w, (indT x - indQ w).negOnePow • (op (mQ.m w y) •
          (∑ z, (ind z - indT x).negOnePow • tmul R A (μ.ν x z) (η.h z w) :
            DGBimoduleCat.tensorObj N₀ N)) := by
  rw [map_sum, Finset.sum_congr rfl fun z _ ↦ differential_smul_tmul_ν_h η μ x z y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- The `mT` terms.
  have hT : ∑ z, ∑ w, (ind z - indT x).negOnePow •
      (tmul R A (mT.m x w • μ.ν w z) (η.h z y) : DGBimoduleCat.tensorObj N₀ N) =
      ∑ w, (indT x - indT w).negOnePow • (mT.m x w •
        (∑ z, (ind z - indT w).negOnePow • tmul R A (μ.ν w z) (η.h z y) :
          DGBimoduleCat.tensorObj N₀ N)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← smul_tmul_left, smul_comm (mT.m x w), smul_smul,
      negOnePow_mul_negOnePow_of_even (c := ind z - indT x) ⟨indT x - indT w, by ring⟩]
  -- The `mQ` terms.
  have hQ : ∑ z, ∑ w, (tmul R A (μ.ν x z) ((ind z - indQ w).negOnePow • (op (mQ.m w y) •
      η.h z w)) : DGBimoduleCat.tensorObj N₀ N) =
      ∑ w, (indT x - indQ w).negOnePow • (op (mQ.m w y) •
        (∑ z, (ind z - indT x).negOnePow • tmul R A (μ.ν x z) (η.h z w) :
          DGBimoduleCat.tensorObj N₀ N)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [tmul_units_smul, ← smul_tmul_right, smul_comm (op (mQ.m w y)), smul_smul,
      negOnePow_mul_negOnePow_of_even (c := ind z - indQ w) ⟨0, by ring⟩]
  -- The two sums in which `mP` acts cancel.
  have hP : ∑ z, ∑ w, (ind z - indT x).negOnePow • (tmul R A ((indT x - ind w - 1).negOnePow •
      (op (mP.m w z) • μ.ν x w)) (η.h z y) : DGBimoduleCat.tensorObj N₀ N) =
      -∑ z, ∑ w, (tmul R A (μ.ν x z) ((ind z - ind w).negOnePow • (mP.m z w • η.h w y)) :
        DGBimoduleCat.tensorObj N₀ N) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [units_smul_tmul, balance, tmul_units_smul, smul_smul,
      negOnePow_mul_negOnePow_of_even (c := ind w - ind z + 1) ⟨ind z - ind w - 1, by ring⟩,
      Int.negOnePow_succ, Units.neg_smul]
  rw [hT, hQ, hP, BimoduleContinuationCocycle.comp_ν, BimoduleContinuationCocycle.comp_ν]
  abel

/-- *Composing on the left with a continuation cocycle*: a continuation cocycle {lean}`μ` through
{lean}`N₀` from {lean}`mT` to {lean}`mP` and a parametrized cocycle {lean}`η` through {lean}`N` from
{lean}`ν₀` to {lean}`ν₁` give the parametrized cocycle through $`N_0 \otimes_{\mathcal{A}} N` from
{lean}`μ.comp ν₀` to {lean}`μ.comp ν₁` with entries
$`\Sigma_z (-1)^{\operatorname{ind}(z) - \operatorname{indT}(x)} \cdot \mu x z \otimes h z y`. -/
def compLeft (η : BimoduleParametrizedCocycle ν₀ ν₁) (μ : BimoduleContinuationCocycle mT mP N₀) :
    BimoduleParametrizedCocycle (μ.comp ν₀) (μ.comp ν₁) where
  h x y := ∑ z, (ind z - indT x).negOnePow • tmul R A (μ.ν x z) (η.h z y)
  mem_graded x y := Submodule.sum_mem _ fun z _ ↦ Submodule.smul_of_tower_mem _ _ (by
    convert DGBimoduleCat.tmul_mem_tensorObj_grading (μ.mem_graded x z) (η.mem_graded z y)
      using 2
    ring)
  parametrized := parametrized_compLeft η μ

@[simp]
theorem compLeft_h (η : BimoduleParametrizedCocycle ν₀ ν₁)
    (μ : BimoduleContinuationCocycle mT mP N₀) (x : T) (y : Q) :
    (η.compLeft μ).h x y = ∑ z, (ind z - indT x).negOnePow • tmul R A (μ.ν x z) (η.h z y) :=
  (rfl)

end Comp

/-! ### The homotopy of a parametrized cocycle -/

variable (M : DGRightModuleCat.{uR, uA, max uM uN} hA)

/-- A parametrized cocycle {lean}`η` through {lean}`N` between continuation cocycles {lean}`ν₀` and
{lean}`ν₁` is a homotopy between their morphisms of twisted complexes, whose component
$`X i \longrightarrow X (i - 1)` is the homotopy map of {lean}`η`. -/
noncomputable def homotopy (η : BimoduleParametrizedCocycle ν₀ ν₁) :
    Homotopy (ν₁.continuationHom M) (ν₀.continuationHom M) where
  hom i j :=
    if hij : j + 1 = i then
      ModuleCat.ofHom
        ((twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
            (tensorBimoduleObj M N).isDGRightModule j).symm.toLinearMap ∘ₗ
          (bimoduleHomotopyMap M N η.h).restrict (fun f hf ↦ by
            have := bimoduleHomotopyMap_mem_twistedTotalGrading η.h η.mem_graded hf
            rwa [show i - 1 = j by omega] at this) ∘ₗ
          (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule i).toLinearMap)
    else 0
  zero i j hij := by
    have hij' : ¬ j + 1 = i := by simpa using hij
    simp only [hij', dite_false]
  comm i := by
    -- Write `i = n + 1`, so that both differentials are in the form `d n (n + 1)`.
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    have hnext : (ComplexShape.up ℤ).Rel (n + 1) (n + 1 + 1) := rfl
    have hprev : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    rw [dNext_eq _ hnext, prevD_eq _ hprev]
    simp only [dite_true]
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
    refine (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting
      (tensorBimoduleObj M N).isDGRightModule (n + 1)).injective (Subtype.ext ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.hom_ofHom, map_add, Submodule.coe_add, twistedCochainComplexXEquiv_d,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, LinearMap.restrict_apply]
    rw [BimoduleContinuationCocycle.continuationHom_f_apply,
      BimoduleContinuationCocycle.continuationHom_f_apply, ← sub_eq_iff_eq_add]
    exact (bimoduleHomotopyMap_twistedDifferential η.h mP.m mQ.m ν₀.ν ν₁.ν η.mem_graded
      mP.mem_graded η.parametrized _).trans (add_comm _ _)

/-- The component $`X (j + 1) \longrightarrow X j` of the homotopy of a parametrized cocycle is its
homotopy map. -/
@[simp]
theorem homotopy_hom_apply (η : BimoduleParametrizedCocycle ν₀ ν₁) (j : ℤ)
    (x : (mP.twistedCochainComplex M.differential M.isDGRightModule).X (j + 1)) :
    (twistedCochainComplexXEquiv mQ.mem_graded mQ.twisting (tensorBimoduleObj M N).isDGRightModule
        j (((η.homotopy M).hom (j + 1) j).hom x) : Q → tensorBimoduleObj M N) =
      bimoduleHomotopyMap M N η.h
        (twistedCochainComplexXEquiv mP.mem_graded mP.twisting M.isDGRightModule (j + 1) x :
          P → M) := by
  simp [homotopy]

/-- The components of the homotopy of a parametrized cocycle vanish outside adjacent degrees. -/
theorem homotopy_hom_eq_zero (η : BimoduleParametrizedCocycle ν₀ ν₁) {i j : ℤ} (hij : j + 1 ≠ i) :
    (η.homotopy M).hom i j = 0 := by
  simp only [homotopy, hij, dite_false]

/-- *Homotopic continuation cocycles through a bimodule induce the same map in cohomology.* -/
theorem homologyMap_continuationHom_eq (η : BimoduleParametrizedCocycle ν₀ ν₁) (n : ℤ) :
    HomologicalComplex.homologyMap (ν₀.continuationHom M) n =
      HomologicalComplex.homologyMap (ν₁.continuationHom M) n :=
  ((η.homotopy M).homologyMap_eq n).symm

end BimoduleParametrizedCocycle

end TauCeti
