/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CharP.NegOnePow
public import TauCeti.Algebra.Homology.DG.Twisted.LeftModule
public import TauCeti.Algebra.Homology.DG.Ungraded
public import TauCeti.Algebra.Module.GradedModule.Coarsen
public import TauCeti.LowDimTopology.Bordered.Grading.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer lifts of the gradings of type $`D` structures

The bordered algebras of Lipshitz, Ozsváth and Thurston are graded by a nonabelian group $`G` with a
distinguished central element $`\lambda`, and their type $`D` structures by left $`G`-sets $`T`: a
type $`D` structure $`N` with generators $`X` is graded by $`gr : X \to T` when its coefficient
matrix is homogeneous of the degree $`l = \lambda^{-1}` of the differential
({name}`TauCeti.homogeneousMatrices`, {module}`TauCeti.LowDimTopology.Bordered.Grading.Basic`). An
*integer lift* of such a grading is a homomorphism $`\varphi : G \to \mathbb{Z}` with
$`\varphi(l) = 1`, together with a map $`\psi : T \to \mathbb{Z}` compatible with the action,
$`\psi(g \cdot t) = \psi(t) - \varphi(g)`, as for type $`A` modules
({module -checked}`TauCeti.LowDimTopology.Bordered.Grading.TypeA.IntegerLift`). It turns the
gradings into $`\mathbb{Z}`-gradings: the degree-$`k` piece of the algebra is the sum of the pieces
$`\operatorname{Ag}(g)` with $`\varphi(g) = k` ({name}`TauCeti.coarsenGrading`), and the generator
$`x` gets the integer $`\psi(gr x)`.

This file constructs the $`\mathbb{Z}`-cochain specialization of graded type $`D` structures over
$`\mathbb{F}_2`, that is, over a ring of characteristic two, and compares it with the twisted
complexes of {module -checked}`TauCeti.Algebra.Homology.DG.Twisted`.

* *Lifted degrees.* A matrix homogeneous of degree $`c` from $`gr` to $`gr'` has its entry at
  $`(x, y)` in the lifted degree $`\psi(gr' y) - \psi(gr x) + \varphi(c)`
  ({forward}`TauCeti.mem_coarsenGrading_of_mem_homogeneousMatrices`). For the coefficient matrix,
  $`c = l`, so with $`\operatorname{ind} = \psi \circ gr` the coefficient
  $`\operatorname{coeff}(x, y)` has cohomological degree
  $`\operatorname{ind}(y) - \operatorname{ind}(x) + 1`
  ({forward}`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`), the degree of the
  entries of a twisting cochain: the generator $`x` sits in cohomological degree
  $`-\operatorname{ind}(x)`, and the lifted homological degree is minus the cohomological one.
  Homomorphisms ($`c = 1`) have entries of degree $`\operatorname{ind}'(y) - \operatorname{ind}(x)`,
  and homotopies ($`c = l^{-1}`) entries of degree
  $`\operatorname{ind}'(y) - \operatorname{ind}(x) - 1`. The degree of a row vector in the balanced
  product $`S \times_G T` of the grading sets of a right module and of $`N` determines its lifted
  total degree ({forward}`TauCeti.boxGradedPart_mk_le_twistedTotalGrading`). More generally, along
  any map $`\pi : S \to U \to V` of grading sets with $`\psi_V(\pi s u) = \psi_S(s) - \psi(u)`, the
  coarsening along $`\psi_V` of the grading of row vectors is the twisted total grading
  ({forward}`TauCeti.coarsenGrading_boxGradedPartAlong`).
* *Signs.* In characteristic two every sign $`(-1)^e` is $`1`, so the type $`D` structure equation
  $`d(\delta) + \delta \cdot \delta = 0` is the twisting equation
  $`d(\operatorname{coeff}(x, y)) = \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{ind}(z)} \operatorname{coeff}(x, z) \cdot \operatorname{coeff}(z, y)`
  ({forward}`TauCeti.TypeDStructure.d_coeff_eq_sum_negOnePow_smul`), and the box tensor differential
  $`\partial \varphi = \operatorname{dM}(\varphi) + \varphi \cdot \delta` is the twisted
  differential, whose Koszul sign $`(-1)^{|\alpha|}` disappears
  ({forward}`TauCeti.TypeDStructure.boxDifferential_eq_twistedDifferential`).
* *The $`\mathbb{Z}`-cochain specialization.* When the coefficients have degree
  $`\operatorname{ind}(y) - \operatorname{ind}(x) + 1` and $`(M, \operatorname{dM})` is a
  differential right module with $`\operatorname{dM}` of degree one for a grading $`\mathcal{M}`
  compatible with the action, the box tensor differential raises the total degree
  $`|\alpha \otimes x| = |\alpha| - \operatorname{ind}(x)` by one
  ({forward}`TauCeti.TypeDStructure.boxDifferential_mem_twistedTotalGrading`), and $`M \boxtimes N`
  is a cochain complex of $`R`-modules ({forward}`TauCeti.TypeDStructure.boxCochainComplex`).
  Homomorphisms and homotopies of type $`D` structures induce cochain maps and homotopies
  ({forward}`TauCeti.TypeDStructure.boxCochainComplexHom`,
  {forward}`TauCeti.TypeDStructure.boxCochainComplexHomotopy`), compatibly with products of matrices
  and the Kronecker matrix ({forward}`TauCeti.TypeDStructure.boxCochainComplexHom_mul`,
  {forward}`TauCeti.TypeDStructure.boxCochainComplexHom_one`). Over a DG algebra and a DG right
  module this complex is the twisted complex of the coefficient matrix
  ({forward}`TauCeti.TypeDStructure.boxCochainComplexIsoTwistedCochainComplex`), and the induced
  module $`A \boxtimes N` is a DG left module over the DG algebra
  ({forward}`TauCeti.TypeDStructure.isDGLeftModule_boxDifferential`).

## Main definitions

* {forward}`TauCeti.TypeDStructure.boxCochainComplex`: the box tensor product of an integer-graded
  type $`D` structure with a graded differential module, as a cochain complex.
* {forward}`TauCeti.TypeDStructure.boxCochainComplexHom`,
  {forward}`TauCeti.TypeDStructure.boxCochainComplexHomotopy`: the cochain maps and homotopies
  induced by homomorphisms and homotopies of type $`D` structures.
* {forward}`TauCeti.TypeDStructure.boxCochainComplexIsoTwistedCochainComplex`: over a DG algebra and
  a DG right module, the $`\mathbb{Z}`-cochain specialization of $`M \boxtimes N` is the twisted
  complex.

## Main results

* {forward}`TauCeti.mem_coarsenGrading_of_mem_homogeneousMatrices`: the lifted degrees of the
  entries of a homogeneous matrix.
* {forward}`TauCeti.coarsenGrading_boxGradedPartAlong`: the coarsened grading of row vectors along
  $`\pi` is the twisted total grading.
* {forward}`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`: an integer lift makes the
  coefficients of a graded type $`D` structure of degree
  $`\operatorname{ind}(y) - \operatorname{ind}(x) + 1`.
* {forward}`TauCeti.TypeDStructure.d_coeff_eq_sum_negOnePow_smul`: the structure equation is the
  twisting equation.
* {forward}`TauCeti.TypeDStructure.boxDifferential_eq_twistedDifferential`: the box tensor
  differential is the twisted differential.
* {forward}`TauCeti.TypeDStructure.isDGLeftModule_boxDifferential`: $`A \boxtimes N` is a DG left
  module.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687), §2.3
  (type $`D` structures and the box tensor product) and §2.5 (gradings by a group with a
  distinguished central element and by $`G`-sets).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (twisting cocycles and twisted
  complexes).
-/

public section

open CategoryTheory MulOpposite

namespace TauCeti

universe uX uM

section HomogeneousMatrices

variable {R A : Type*} [CommSemiring R] [Semiring A] [Module R A] {G : Type*} [Group G]
  {Ag : G → Submodule R A} {T : Type*} [MulAction G T] {X X' : Type*}

/-- *The lifted degrees of a homogeneous matrix.* Let $`\varphi : G \to \mathbb{Z}` and
$`\psi : T \to \mathbb{Z}` satisfy $`\psi(g \cdot t) = \psi(t) - \varphi(g)`. The entry at
$`(x, x')` of a matrix homogeneous of degree {lean}`c` from {lean}`gr` to {lean}`gr'` lies in the
lifted degree $`\psi(gr' x') - \psi(gr x) + \varphi(c)`, the sum of the pieces
$`\operatorname{Ag}(g)` with $`\varphi(g)` equal to it. -/
theorem mem_coarsenGrading_of_mem_homogeneousMatrices (φ : G →* Multiplicative ℤ) {ψ : T → ℤ}
    (hψ : ∀ (g : G) (t : T), ψ (g • t) = ψ t - (φ g).toAdd) {gr : X → T} {gr' : X' → T} {c : G}
    {F : Matrix X X' A} (hF : F ∈ homogeneousMatrices Ag gr gr' c) (x : X) (x' : X') :
    F x x' ∈ coarsenGrading Ag (fun g ↦ (φ g).toAdd) (ψ (gr' x') - ψ (gr x) + (φ c).toAdd) := by
  have hle (g : {g : G // g • gr' x' = c • gr x}) : Ag g ≤
      coarsenGrading Ag (fun g ↦ (φ g).toAdd) (ψ (gr' x') - ψ (gr x) + (φ c).toAdd) := by
    have hg := congrArg ψ g.property
    rw [hψ, hψ] at hg
    exact (le_coarsenGrading Ag _ g.val).trans_eq (congrArg _ (by omega))
  exact iSup_le hle (mem_homogeneousMatrices_iff.mp hF x x')

end HomogeneousMatrices

section BoxGradedPart

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {G : Type*} [Group G]
  {S T : Type*} [MulAction G S] [MulAction G T] {Mg : S → Submodule R M} {X : Type*}

/-- *The lifted degree of a graded row vector.* Let $`\varphi : G \to \mathbb{Z}` and
{lean}`ψS : S → ℤ`, $`\psi : T \to \mathbb{Z}` satisfy $`\psi_S(g \cdot s) = \psi_S(s) - \varphi(g)`
and $`\psi(g \cdot t) = \psi(t) - \varphi(g)`. A row vector of degree $`[\![s, t]\!]` in the
balanced product $`S \times_G T` has total degree $`\psi_S(s) - \psi(t)` for the lifted grading of
the module and the integers $`\psi(gr x)` of the generators. -/
theorem boxGradedPart_mk_le_twistedTotalGrading (φ : G →* Multiplicative ℤ) {ψS : S → ℤ}
    {ψ : T → ℤ} (hψS : ∀ (g : G) (s : S), ψS (g • s) = ψS s - (φ g).toAdd)
    (hψ : ∀ (g : G) (t : T), ψ (g • t) = ψ t - (φ g).toAdd) (gr : X → T) (s : S) (t : T) :
    boxGradedPart Mg gr (BalancedProduct.mk G s t) ≤
      twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr) (ψS s - ψ t) := by
  intro f hf
  refine mem_twistedTotalGrading_iff.mpr fun x ↦ ?_
  have hle (s' : {s' : S // BalancedProduct.mk G s' (gr x) = BalancedProduct.mk G s t}) :
      Mg s' ≤ coarsenGrading Mg ψS (ψS s - ψ t + (ψ ∘ gr) x) := by
    obtain ⟨g, hgs, hgt⟩ := BalancedProduct.mk_eq_mk_iff.mp s'.property
    refine (le_coarsenGrading Mg ψS s'.val).trans_eq (congrArg _ ?_)
    rw [Function.comp_apply, ← hgs, ← hgt, hψS, hψ]
    ring
  exact iSup_le hle (mem_boxGradedPart_iff.mp hf x)

end BoxGradedPart

section BoxGradedPartAlong

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {S U V X : Type*}
  {Mg : S → Submodule R M}

/-- *The total degree of a row vector along {lean}`π`.* Let $`\psi_S : S \to \mathbb{Z}`,
$`\psi : U \to \mathbb{Z}` and $`\psi_V : V \to \mathbb{Z}` satisfy
$`\psi_V(\pi s u) = \psi_S(s) - \psi(u)`. For finitely many generators, the row vectors
$`f : X \to M` of lifted degree $`k`, the sums of row vectors of degrees $`v` along {lean}`π` with
$`\psi_V(v) = k`, are those with each $`f(x)` of lifted degree $`k + \psi(gr x)`: the coarsening
along $`\psi_V` of the grading of row vectors along {lean}`π` is the twisted total grading of the
lifted grading of the module and the integers $`\psi(gr x)`. -/
theorem coarsenGrading_boxGradedPartAlong [Finite X] {π : S → U → V} (gr : X → U) (ψS : S → ℤ)
    (ψ : U → ℤ) {ψV : V → ℤ} (hπ : ∀ s u, ψV (π s u) = ψS s - ψ u) :
    coarsenGrading (boxGradedPartAlong Mg π gr) ψV =
      twistedTotalGrading (coarsenGrading Mg ψS) (ψ ∘ gr) := by
  funext k
  ext f
  rw [coarsenGrading_apply, iSup_subtype', mem_iSup_boxGradedPartAlong_iff,
    mem_twistedTotalGrading_iff]
  -- Entrywise, the degrees `s` with `ψ_V(π s (gr x)) = k` are those with `ψ_S(s) = k + ψ(gr x)`.
  refine forall_congr' fun x ↦ Eq.to_iff (congrArg (f x ∈ ·) (le_antisymm ?_ ?_))
  · exact iSup_le fun s ↦ (le_coarsenGrading Mg ψS s.val).trans_eq
      (congrArg _ (by have := s.property; rw [hπ] at this; simp only [Function.comp_apply]; omega))
  · exact coarsenGrading_le_iff.2 fun s hs ↦
      le_iSup_of_le (⟨s, by rw [hπ, hs]; simp⟩ : {s : S // ψV (π s (gr x)) = k}) le_rfl

end BoxGradedPartAlong

namespace TypeDStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {d : A →ₗ[R] A} {K : Type*}
  {ι : K → A} {X X' : Type uX} [Fintype X] [Fintype X']

section CharTwo

variable [CharP R 2]

/-- *The structure equation is the twisting equation.* In characteristic two, for any integers
{lean}`ind x` attached to the generators, the structure equation
$`d(\delta) + \delta \cdot \delta = 0` of a type $`D` structure reads
$`d(\operatorname{coeff}(x, y)) = \sum_z (-1)^{\operatorname{ind}(x) - \operatorname{ind}(z)} \operatorname{coeff}(x, z) \cdot \operatorname{coeff}(z, y)`,
the twisting equation of {name}`TauCeti.twistedDifferential_sq_zero`. -/
theorem d_coeff_eq_sum_negOnePow_smul (N : TypeDStructure d ι X) (ind : X → ℤ) (x y : X) :
    d (N.coeff x y) = ∑ z, (ind x - ind z).negOnePow • (N.coeff x z * N.coeff z y) := by
  simp only [negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)]
  simpa [Matrix.mul_apply] using congrFun (congrFun N.map_coeff_eq_coeff_mul_coeff x) y

/-- *The box tensor differential is the twisted differential.* In characteristic two the Koszul sign
$`(-1)^{|\alpha|}` of the twisted differential
$`D(\alpha \otimes x) = \operatorname{dM}(\alpha) \otimes x + (-1)^{|\alpha|} \sum_y (\alpha \cdot \operatorname{coeff}(x, y)) \otimes y`
is $`1`, whatever the grading {lean}`ℳ` of the module, so $`D` is the box tensor differential
$`\partial \varphi = \operatorname{dM}(\varphi) + \varphi \cdot \delta`. -/
theorem boxDifferential_eq_twistedDifferential {M : Type*} [AddCommGroup M] [Module R M]
    [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] (N : TypeDStructure d ι X) (ℳ : ℤ → Submodule R M)
    [DirectSum.Decomposition ℳ] (dM : M →ₗ[R] M) :
    N.boxDifferential dM = twistedDifferential N.coeff ℳ dM :=
  LinearMap.ext fun f ↦ funext fun y ↦ by
    refine Eq.trans ?_ (twistedDifferential_apply N.coeff dM f y).symm
    rw [InternalGrading.koszulTwist_eq_id_of_charTwo, boxDifferential_apply]
    simp only [Pi.add_apply, LinearMap.id_apply]
    exact congrArg (dM (f y) + ·) (continuationMap_apply N.coeff f y)

end CharTwo

variable {𝒜 : ℤ → Submodule R A}

section Lift

variable {G : Type*} [Group G] {Ag : G → Submodule R A} {T : Type*} [MulAction G T]

/-- *The lifted degrees of the coefficients of a graded type $`D` structure.* Let the coefficient
matrix of {lean}`N` be homogeneous of degree {lean}`l` for the grading $`gr : X \to T`, and let
$`\varphi : G \to \mathbb{Z}` and $`\psi : T \to \mathbb{Z}` be an integer lift, with
$`\varphi(l) = 1` and $`\psi(g \cdot t) = \psi(t) - \varphi(g)`. If the lifted grading of the
algebra is contained in a grading {lean}`𝒜`, the coefficient $`\operatorname{coeff}(x, y)` has
degree $`\psi(gr y) - \psi(gr x) + 1` for {lean}`𝒜`. -/
theorem coeff_mem_of_mem_homogeneousMatrices (N : TypeDStructure d ι X) {gr : X → T} {l : G}
    (hN : N.coeff ∈ homogeneousMatrices Ag gr gr l) (φ : G →* Multiplicative ℤ) {ψ : T → ℤ}
    (hψ : ∀ (g : G) (t : T), ψ (g • t) = ψ t - (φ g).toAdd) (hl : φ l = Multiplicative.ofAdd 1)
    (h𝒜 : ∀ k, coarsenGrading Ag (fun g ↦ (φ g).toAdd) k ≤ 𝒜 k) (x y : X) :
    N.coeff x y ∈ 𝒜 (ψ (gr y) - ψ (gr x) + 1) := by
  have h := mem_coarsenGrading_of_mem_homogeneousMatrices φ hψ hN x y
  rw [hl, toAdd_ofAdd] at h
  exact h𝒜 _ h

end Lift

section Complex

variable [GradedAlgebra 𝒜] {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {ind : X → ℤ}

/-- *The box tensor differential raises the total degree by one.* When the coefficients of {lean}`N`
have degree $`\operatorname{ind}(y) - \operatorname{ind}(x) + 1` and {lean}`dM` has degree one, the
box tensor differential maps row vectors of total degree {lean}`n` (each $`\varphi x` of degree
$`n + \operatorname{ind}(x)`) to row vectors of total degree $`n + 1`. -/
theorem boxDifferential_mem_twistedTotalGrading (N : TypeDStructure d ι X)
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1)
    {n : ℤ} {f : X → M} (hf : f ∈ twistedTotalGrading ℳ ind n) :
    N.boxDifferential dM f ∈ twistedTotalGrading ℳ ind (n + 1) := by
  rw [boxDifferential_apply]
  refine add_mem (mem_twistedTotalGrading_iff.mpr fun x ↦ ?_)
    (continuationMap_mem_twistedTotalGrading_add N.coeff hN hf)
  have h := hdM.map_mem (mem_twistedTotalGrading_iff.mp hf x)
  rwa [add_right_comm] at h

variable [CharP R 2]

/-- *The $`\mathbb{Z}`-cochain specialization of the box tensor product* $`M \boxtimes N`. When the
coefficients of the type $`D` structure {lean}`N` have degree
$`\operatorname{ind}(y) - \operatorname{ind}(x) + 1` (for instance by an integer lift of a grading,
{name}`TauCeti.TypeDStructure.coeff_mem_of_mem_homogeneousMatrices`) and {lean}`(M, dM)` is a
differential right module with {lean}`dM` of degree one for the grading {lean}`ℳ`, the row vectors
$`\varphi : X \to M` of total degree $`n`, with each $`\varphi x` of degree
$`n + \operatorname{ind}(x)`, form a cochain complex of {lean}`R`-modules under the box tensor
differential $`\partial \varphi = \operatorname{dM}(\varphi) + \varphi \cdot \delta`. -/
noncomputable def boxCochainComplex (N : TypeDStructure d ι X) (ℳ : ℤ → Submodule R M)
    [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] (ind : X → ℤ)
    (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) (hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1)
    (hM : IsUngradedDGRightModule d dM) : CochainComplex (ModuleCat.{max uX uM} R) ℤ :=
  gradedCochainComplex (twistedTotalGrading ℳ ind) (N.boxDifferential dM)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦
      N.boxDifferential_mem_twistedTotalGrading hN hdM hf)
    fun _ f ↦ N.boxDifferential_boxDifferential hM f

variable {N : TypeDStructure d ι X} {hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)}
  {hdM : LinearMap.IsHomogeneous dM ℳ ℳ 1} {hM : IsUngradedDGRightModule d dM}

/-- The degree-{lean}`n` term of $`M \boxtimes N` is the module of row vectors of total degree
{lean}`n`. -/
@[simp]
theorem boxCochainComplex_X (n : ℤ) :
    (N.boxCochainComplex ℳ ind hN hdM hM).X n = ModuleCat.of R (twistedTotalGrading ℳ ind n) :=
  gradedCochainComplex_X n

/-- The degree-{lean}`n` term of $`M \boxtimes N` is the submodule of row vectors of total degree
{lean}`n`. -/
noncomputable def boxCochainComplexXEquiv (n : ℤ) :
    (N.boxCochainComplex ℳ ind hN hdM hM).X n ≃ₗ[R] twistedTotalGrading ℳ ind n :=
  gradedCochainComplexXEquiv n

/-- Under {name}`TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the differential of
$`M \boxtimes N` is the box tensor differential. -/
theorem boxCochainComplexXEquiv_d (n : ℤ) (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxCochainComplexXEquiv (n + 1) (((N.boxCochainComplex ℳ ind hN hdM hM).d n (n + 1)).hom f) :
        X → M) =
      N.boxDifferential dM (boxCochainComplexXEquiv n f) :=
  gradedCochainComplexXEquiv_d n f

/-- Under {name}`TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the differential of
$`M \boxtimes N` between any two consecutive degrees is the box tensor differential. -/
theorem boxCochainComplexXEquiv_d_of_add_one_eq {n n' : ℤ} (hn : n + 1 = n')
    (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxCochainComplexXEquiv n' (((N.boxCochainComplex ℳ ind hN hdM hM).d n n').hom f) :
        X → M) =
      N.boxDifferential dM (boxCochainComplexXEquiv n f) :=
  gradedCochainComplexXEquiv_d_of_add_one_eq hn f

/-- Under {name}`TauCeti.TypeDStructure.boxCochainComplexXEquiv`, {lean}`f` is a cocycle of
$`M \boxtimes N` exactly when its box tensor differential vanishes. -/
theorem boxCochainComplex_d_eq_zero_iff {n n' : ℤ} (hn : n + 1 = n')
    (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    ((N.boxCochainComplex ℳ ind hN hdM hM).d n n').hom f = 0 ↔
      N.boxDifferential dM (boxCochainComplexXEquiv n f) = 0 :=
  gradedCochainComplex_d_eq_zero_iff hn f

/-- A term {lean}`f` of $`M \boxtimes N` is a coboundary as soon as its row vector is the box tensor
differential of some row vector {lean}`v`, homogeneous or not: the component of {lean}`v` of the
right total degree is then a preimage. -/
theorem mem_range_boxCochainComplex_d_of_boxDifferential_eq [DirectSum.Decomposition ℳ]
    {n n' : ℤ} (hn : n + 1 = n') (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n') {v : X → M}
    (hv : N.boxDifferential dM v = boxCochainComplexXEquiv n' f) :
    f ∈ LinearMap.range ((N.boxCochainComplex ℳ ind hN hdM hM).d n n').hom :=
  mem_range_gradedCochainComplex_d_of_eq hn f hv

/-- *Homomorphisms induce cochain maps.* A homomorphism {lean}`F` of type $`D` structures from
{lean}`N` to {lean}`N'`, a cycle of the morphism differential with entries of degree
$`\operatorname{ind}'(y) - \operatorname{ind}(x)`, induces the cochain map
$`\varphi \mapsto \varphi \cdot F` from $`M \boxtimes N` to $`M \boxtimes N'`. -/
noncomputable def boxCochainComplexHom {N' : TypeDStructure d ι X'} {ind' : X' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {F : Matrix X X' A}
    (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0) :
    N.boxCochainComplex ℳ ind hN hdM hM ⟶ N'.boxCochainComplex ℳ ind' hN' hdM hM :=
  gradedCochainComplexHom (continuationMap R M F)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦ by
      simpa using continuationMap_mem_twistedTotalGrading F hF hf)
    fun _ f ↦ boxDifferential_continuationMap_of_morphismDifferential_eq_zero hM hF' f

/-- Under {name}`TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the cochain map induced by a
homomorphism {lean}`F` is $`\varphi \mapsto \varphi \cdot F`. -/
@[simp]
theorem boxCochainComplexXEquiv_boxCochainComplexHom_f {N' : TypeDStructure d ι X'}
    {ind' : X' → ℤ} {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {F : Matrix X X' A}
    (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0) (n : ℤ)
    (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxCochainComplexXEquiv n (((boxCochainComplexHom (hN' := hN') hF hF').f n).hom f) :
        X' → M) =
      continuationMap R M F (boxCochainComplexXEquiv n f) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHom_f_apply _ _ _ n f

/-- Two cochain maps between box complexes agree when they agree on row vectors, under
{name}`TauCeti.TypeDStructure.boxCochainComplexXEquiv`. -/
theorem boxCochainComplex_hom_ext {N' : TypeDStructure d ι X'} {ind' : X' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)}
    {φ ψ : N.boxCochainComplex ℳ ind hN hdM hM ⟶ N'.boxCochainComplex ℳ ind' hN' hdM hM}
    (h : ∀ n (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n),
      (boxCochainComplexXEquiv n ((φ.f n).hom f) : X' → M) =
        boxCochainComplexXEquiv n ((ψ.f n).hom f)) :
    φ = ψ :=
  gradedCochainComplex_hom_ext h

/-- The Kronecker matrix $`1` induces the identity of $`M \boxtimes N`. (The identity morphism
{name}`TauCeti.TypeDStructure.idMorphism`, the diagonal of the idempotents, acts on row vectors by
$`\varphi(x) \mapsto \varphi(x) \cdot \iota(\operatorname{idem}(x))`, which is not the identity on
all row vectors.) -/
@[simp]
theorem boxCochainComplexHom_one [DecidableEq X]
    (h1 : ∀ x y, (1 : Matrix X X A) x y ∈ 𝒜 (ind y - ind x))
    (h1' : morphismDifferential N N 1 = 0) :
    boxCochainComplexHom (hN := hN) (hdM := hdM) (hM := hM) (hN' := hN) h1 h1' = 𝟙 _ :=
  boxCochainComplex_hom_ext fun n f ↦ by
    simp only [boxCochainComplexXEquiv_boxCochainComplexHom_f, continuationMap_kronecker,
      LinearMap.id_apply, HomologicalComplex.id_f, ModuleCat.hom_id]

/-- The cochain map induced by a product $`F \cdot G` of homomorphisms is the composite of the
cochain maps induced by {lean}`F` and {lean}`G`. -/
theorem boxCochainComplexHom_mul {X'' : Type uX} [Fintype X''] {N' : TypeDStructure d ι X'}
    {N'' : TypeDStructure d ι X''} {ind' : X' → ℤ} {ind'' : X'' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)}
    {hN'' : ∀ x y, N''.coeff x y ∈ 𝒜 (ind'' y - ind'' x + 1)} {F : Matrix X X' A}
    {G : Matrix X' X'' A} (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x))
    (hF' : morphismDifferential N N' F = 0) (hG : ∀ x y, G x y ∈ 𝒜 (ind'' y - ind' x))
    (hG' : morphismDifferential N' N'' G = 0) (hFG : ∀ x y, (F * G) x y ∈ 𝒜 (ind'' y - ind x))
    (hFG' : morphismDifferential N N'' (F * G) = 0) :
    boxCochainComplexHom (hN := hN) (hdM := hdM) (hM := hM) (hN' := hN'') hFG hFG' =
      boxCochainComplexHom (hN' := hN') hF hF' ≫ boxCochainComplexHom hG hG' :=
  boxCochainComplex_hom_ext fun n f ↦ by
    simp only [boxCochainComplexXEquiv_boxCochainComplexHom_f, continuationMap_matMul,
      LinearMap.comp_apply, HomologicalComplex.comp_f, ModuleCat.hom_comp]

/-- *Homotopies of type $`D` structures induce homotopies of cochain maps.* Let {lean}`F` and
{lean}`G` be homomorphisms from {lean}`N` to {lean}`N'` and {lean}`H` a morphism with entries of
degree $`\operatorname{ind}'(y) - \operatorname{ind}(x) - 1` and $`\partial H = F + G`. Then
$`\varphi \mapsto \varphi \cdot H` is a homotopy between the cochain maps of $`M \boxtimes N` to
$`M \boxtimes N'` induced by {lean}`F` and {lean}`G`. -/
noncomputable def boxCochainComplexHomotopy {N' : TypeDStructure d ι X'} {ind' : X' → ℤ}
    {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {F G H : Matrix X X' A}
    (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0)
    (hG : ∀ x y, G x y ∈ 𝒜 (ind' y - ind x)) (hG' : morphismDifferential N N' G = 0)
    (hH : ∀ x y, H x y ∈ 𝒜 (ind' y - ind x - 1)) (hH' : morphismDifferential N N' H = F + G) :
    Homotopy (boxCochainComplexHom (hN := hN) (hdM := hdM) (hM := hM) (hN' := hN') hF hF')
      (boxCochainComplexHom hG hG') :=
  gradedCochainComplexHomotopy _ _ _ _ (continuationMap R M H)
    (LinearMap.isHomogeneous_def.mpr fun _ _ hf ↦
      continuationMap_mem_twistedTotalGrading_add H (c := -1)
        (fun x y ↦ by simpa [← sub_eq_add_neg] using hH x y) hf)
    fun _ f ↦ by
      have h := boxDifferential_continuationMap (N := N) (N' := N') hM H (f : X → M)
      rw [hH', continuationMap_add, LinearMap.add_apply] at h
      rw [h, add_assoc, add_self_eq_zero_of_charTwo R, add_zero]

/-- Under {name}`TauCeti.TypeDStructure.boxCochainComplexXEquiv`, the components of the homotopy
induced by {lean}`H` are $`\varphi \mapsto \varphi \cdot H`. -/
theorem boxCochainComplexXEquiv_boxCochainComplexHomotopy_hom {N' : TypeDStructure d ι X'}
    {ind' : X' → ℤ} {hN' : ∀ x y, N'.coeff x y ∈ 𝒜 (ind' y - ind' x + 1)} {F G H : Matrix X X' A}
    (hF : ∀ x y, F x y ∈ 𝒜 (ind' y - ind x)) (hF' : morphismDifferential N N' F = 0)
    (hG : ∀ x y, G x y ∈ 𝒜 (ind' y - ind x)) (hG' : morphismDifferential N N' G = 0)
    (hH : ∀ x y, H x y ∈ 𝒜 (ind' y - ind x - 1)) (hH' : morphismDifferential N N' H = F + G)
    (n n' : ℤ) (hnn' : n + -1 = n') (f : (N.boxCochainComplex ℳ ind hN hdM hM).X n) :
    (boxCochainComplexXEquiv n'
        (((boxCochainComplexHomotopy (hN' := hN') hF hF' hG hG' hH hH').hom n n').hom f) :
        X' → M) =
      continuationMap R M H (boxCochainComplexXEquiv n f) :=
  gradedCochainComplexXEquiv_gradedCochainComplexHomotopy_hom_apply _ _ _ _ _ _ _ n n' hnn' f

end Complex

section Twisted

variable [GradedAlgebra 𝒜] [CharP R 2] {M : Type uM} [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M] {ℳ : ℤ → Submodule R M}
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M} {ind : X → ℤ} {N : TypeDStructure d ι X}
  {hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)} {h : IsDGAlgebra 𝒜 d}

/-- *The $`\mathbb{Z}`-cochain specialization is the twisted complex.* Over a DG algebra
$`(\mathcal{A}, d)` and a DG right module {lean}`(ℳ, dM)`, the complex $`M \boxtimes N` of a type
$`D` structure whose coefficients have degree $`\operatorname{ind}(y) - \operatorname{ind}(x) + 1`
is isomorphic to the twisted complex $`\mathcal{M} \otimes \langle X\rangle` of its coefficient
matrix, a twisting cochain by {name}`TauCeti.TypeDStructure.d_coeff_eq_sum_negOnePow_smul`. The
isomorphism is the identity on row vectors. -/
noncomputable def boxCochainComplexIsoTwistedCochainComplex (hM : IsDGRightModule h ℳ dM) :
    N.boxCochainComplex ℳ ind hN hM.isHomogeneous hM.isUngradedDGRightModule ≅
      twistedCochainComplex hN (N.d_coeff_eq_sum_negOnePow_smul ind) hM :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      (boxCochainComplexXEquiv n ≪≫ₗ (twistedCochainComplexXEquiv _ _ hM n).symm).toModuleIso)
    fun n n' hnn' ↦ by
      obtain rfl : n + 1 = n' := hnn'
      ext f
      apply (twistedCochainComplexXEquiv _ _ hM (n + 1)).injective
      apply Subtype.ext
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.apply_symm_apply, boxCochainComplexXEquiv_d]
      refine
        (twistedCochainComplexXEquiv_d hN (N.d_coeff_eq_sum_negOnePow_smul ind) hM n _).trans ?_
      rw [LinearEquiv.apply_symm_apply, N.boxDifferential_eq_twistedDifferential ℳ dM]

/-- Under the identifications of the terms with row vectors, the isomorphism
{name}`TauCeti.TypeDStructure.boxCochainComplexIsoTwistedCochainComplex` is the identity. -/
@[simp]
theorem twistedCochainComplexXEquiv_boxCochainComplexIsoTwistedCochainComplex_hom_f
    (hM : IsDGRightModule h ℳ dM) (n : ℤ)
    (f : (N.boxCochainComplex ℳ ind hN hM.isHomogeneous hM.isUngradedDGRightModule).X n) :
    (twistedCochainComplexXEquiv _ _ hM n
        (((N.boxCochainComplexIsoTwistedCochainComplex hM).hom.f n).hom f) : X → M) =
      boxCochainComplexXEquiv n f := by
  simp [boxCochainComplexIsoTwistedCochainComplex]

end Twisted

/-- *The induced module $`A \boxtimes N` is a DG left module.* In characteristic two, when the
coefficients of {lean}`N` have degree $`\operatorname{ind}(y) - \operatorname{ind}(x) + 1` for the
grading {lean}`𝒜` of a DG algebra $`(A, d)`, the row vectors $`\varphi : X \to A` with the total
grading and the box tensor differential $`\partial \varphi = d \varphi + \varphi \cdot \delta` form
a DG left module over $`(\mathcal{A}, d)`, for the pointwise left action. -/
theorem isDGLeftModule_boxDifferential [CharP R 2] [GradedAlgebra 𝒜] (h : IsDGAlgebra 𝒜 d)
    (N : TypeDStructure d ι X) {ind : X → ℤ} (hN : ∀ x y, N.coeff x y ∈ 𝒜 (ind y - ind x + 1)) :
    IsDGLeftModule h (twistedTotalGrading 𝒜 ind) (N.boxDifferential d) := by
  rw [N.boxDifferential_eq_twistedDifferential 𝒜 d]
  exact isDGLeftModule_twistedDifferential N.coeff d hN (N.d_coeff_eq_sum_negOnePow_smul ind)
    h.isDGBimodule

end TypeDStructure

end TauCeti
