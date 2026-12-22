/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Coefficients
public import TauCeti.Algebra.Homology.DG.Twisted.Filtration
public import TauCeti.Algebra.Homology.DG.Twisted.TrivialAction
public import TauCeti.Algebra.Homology.ModuleCat.GradedMatrix
public import TauCeti.Algebra.Homology.ModuleCat.Tensor
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.Algebra.Homology.Semisimple
import scripts.DocRoles

set_option doc.verso true

/-!
# The Künneth theorem for twisted complexes

Let $`m` be a twisting cocycle on a finite set $`P` graded by $`\operatorname{ind}`, with values in
a differential graded algebra $`A` over $`R`, and let $`(\mathcal{M}, dM)` be a differential graded
right module over $`A`. When $`A` acts on the coefficients by scalars, the twisted differential

$`D(\alpha \otimes x) = dM(\alpha) \otimes x + (-1)^{|\alpha|} \Sigma_y \alpha \cdot m(x, y) \otimes y`

is the differential of a tensor product of complexes of $`R`-modules, and the Künneth theorem
computes the homology of the twisted complex. This file proves two versions.

* *Coefficients acted on trivially.* Let $`\varepsilon : A \to R` be an augmentation and suppose
  that $`A` acts on $`\mathcal{M}` through it: $`\alpha \cdot a = \varepsilon(a) \alpha`. The
  augmented cocycle $`\varepsilon \circ m` ({name}`TauCeti.TwistingCocycle.map`) is a twisting
  cocycle over the ground ring $`R`, trivially graded with zero differential. Its twisted complex
  $`R \otimes \langle P\rangle` with coefficients in $`R`, itself a DG right module over $`R`
  ({name}`TauCeti.IsDGAlgebra.isDGRightModule`), is the module $`P \to R` graded by
  $`-\operatorname{ind}`, with the differential
  $`(D(g))(y) = \Sigma_x(g, x) \cdot \varepsilon(m(x, y))`: a cochain complex of free $`R`-modules,
  with the generator $`x` in degree $`-\operatorname{ind}(x)`
  ({name}`TauCeti.TwistingCocycle.twistedCochainComplexGenerator`, from
  {module}`TauCeti.Algebra.Homology.DG.Twisted.Complex`). The twisted complex
  $`\mathcal{M} \otimes \langle P\rangle` of $`m` is the tensor product of the complex
  $`\mathcal{M}` with $`R \otimes \langle P\rangle`
  ({forward}`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`), through
  $`\alpha \otimes g \mapsto (x \mapsto g x \cdot \alpha)`, with inverse
  $`f \mapsto \Sigma_x f x \otimes x`, built from the coefficients
  {name}`TauCeti.TwistingCocycle.twistedCochainComplexCoeff` of a chain. The image of
  $`\alpha \otimes g` is the cross product $`\alpha \times g = \Sigma_x g(x) \alpha \otimes x`
  ({forward}`TauCeti.TwistingCocycle.crossChain`), which satisfies the Leibniz rule and whose class,
  for cycles $`\alpha` and $`g`, is the homology cross product of their classes
  ({forward}`TauCeti.TwistingCocycle.homologyπ_crossChain`). Over a field $`k`, the Künneth map is
  then an isomorphism
  ({name}`HomologicalComplex.isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi`), and
  $`H^n(\mathcal{M} \otimes \langle P\rangle) \cong \bigoplus_{p + q = n} H^p(\mathcal{M}) \otimes H^q(k \otimes \langle P\rangle)`
  ({forward}`TauCeti.TwistingCocycle.twistedCochainComplexHomologyKunnethIso`).
* *Cocycles acting by scalars.* Suppose only that every entry of $`m` acts on the coefficients by
  a scalar, $`\alpha \cdot m x y = c x y \cdot \alpha` for a matrix $`c` over $`R`. Then
  ({forward}`TauCeti.TwistingCocycle.twistedCochainComplexMatrixTensorIso`)

  $`\mathcal{C} \otimes \mathcal{K}_c \cong \mathcal{M} \otimes \langle P\rangle`,

  where $`\mathcal{C}` is the underlying cochain complex of $`(\mathcal{M}, dM)` and
  $`\mathcal{K}_c` is the complex of free $`R`-modules on $`P` whose differential has the matrix
  $`c`, the generator $`x` sitting in degree $`-\operatorname{ind}(x)`
  ({name}`TauCeti.gradedMatrixComplex`). The isomorphism sends $`\alpha \otimes x` to
  $`\alpha \otimes x`. So whenever the Künneth map is an isomorphism, for instance over a semisimple
  ring such as a field, the Künneth theorem computes the homology of the twisted complex
  ({forward}`TauCeti.TwistingCocycle.twistedHomologyKunnethIso`):

  $`\bigoplus_{p + q = n} H^p(\mathcal{C}) \otimes H^q(\mathcal{K}_c) \cong H^n(\mathcal{M} \otimes \langle P\rangle)`.

In both cases the Koszul sign $`(-1)^{|\alpha|}` of the twisted differential is the tensor sign of
the cochain complexes indexed by $`\mathbb{Z}`.

The main case of the second version is the image $`\varepsilon \circ m` of a twisting cocycle under
the trivial action of an augmentation $`\varepsilon : A \to R`
({name}`TauCeti.DGAlgAugmentation.trivialAction`), whose entries $`\varepsilon(m x y)` act by
scalars on every module. The *augmented matrix* {name}`TauCeti.TwistingCocycle.augmentedMatrix` of
$`m` has the entries $`\varepsilon(m x y)`. They vanish outside index difference one, and the matrix
squares to zero, by the twisting equation and since $`\varepsilon` annihilates differentials. Its
complex $`\mathcal{K}_{\varepsilon \circ m}`
({forward}`TauCeti.TwistingCocycle.augmentedCochainComplex`) is the classical complex of $`m`: for
the Barraud–Cornea cocycle of a Morse function it is the complex of augmented counts of
trajectories. With coefficients acted on trivially through $`\varepsilon`, such as the chains on the
fibre of a trivial fibration, the twisted complex of $`m` is that of $`\varepsilon \circ m`
({name}`TauCeti.TwistingCocycle.twistedCochainComplexTrivialActionIso`), hence the tensor product of
the coefficients with the classical complex
({forward}`TauCeti.TwistingCocycle.mapTrivialActionTensorIso`).

For the Barraud–Cornea cocycle of a Morse function and the DG local system of a trivial fibration
$`Y \times F \to Y`, pulled back along $`\theta : M \to Y` to the manifold $`M` of the Morse
function, on which the loops act trivially, this is the Künneth formula for DG Morse homology
({module -checked}`TauCeti.Geometry.Manifold.Morse.DG.TrivialFibration`).

## Main definitions

* {forward}`TauCeti.TwistingCocycle.twistedCochainComplexTensorIso`: with coefficients acted on
  trivially, the tensor product of the coefficients with the free complex of $`\varepsilon \circ m`
  is the twisted complex.
* {forward}`TauCeti.TwistingCocycle.crossChain`: the cross product
  $`\alpha \times g = \Sigma_x g(x) \alpha \otimes x` of a chain of the coefficients with a chain of
  the free complex of $`\varepsilon \circ m`.
* {forward}`TauCeti.TwistingCocycle.twistedCochainComplexHomologyKunnethIso`: the Künneth
  isomorphism
  $`\bigoplus_{p + q = n} H^p(M) \otimes H^q(k \otimes \langle P\rangle) \cong H^n(M \otimes \langle P\rangle)`
  over a field.
* {forward}`TauCeti.TwistingCocycle.twistedCochainComplexMatrixTensorIso`: the twisted complex of a
  cocycle acting by scalars is the tensor product of the coefficients with the complex of the graded
  matrix.
* {forward}`TauCeti.TwistingCocycle.twistedHomologyKunnethIso`: its Künneth isomorphism, whenever
  the Künneth map is an isomorphism, for instance over a semisimple ring.
* {forward}`TauCeti.TwistingCocycle.augmentedCochainComplex`: the complex of the augmented matrix
  $`\varepsilon(m x y)` of a cocycle ({name}`TauCeti.TwistingCocycle.augmentedMatrix`).
* {forward}`TauCeti.TwistingCocycle.mapTrivialActionTensorIso`: the twisted complex of
  $`\varepsilon \circ m` is the tensor product of the coefficients with the augmented complex, and
  {forward}`TauCeti.TwistingCocycle.mapTrivialActionHomologyKunnethIso` is its Künneth isomorphism.

## Main results

In the namespace {name}`TauCeti.TwistingCocycle`:

* {forward (full := TauCeti.TwistingCocycle.twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul)}`twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul`:
  the isomorphism sends $`\alpha \otimes g` to the cross product $`\alpha \times g`, whose
  coefficients are $`x \mapsto g x \cdot \alpha`
  ({forward (full := TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_crossChain)}`twistedCochainComplexXEquiv_crossChain`),
  and
  {forward (full := TauCeti.TwistingCocycle.twistedCochainComplexTensorIso_inv_f_apply)}`twistedCochainComplexTensorIso_inv_f_apply`:
  its inverse sends $`f` to $`\Sigma_x f x \otimes x`.
* {forward (full := TauCeti.TwistingCocycle.d_crossChain)}`d_crossChain`: the Leibniz rule
  $`D(\alpha \times g) = d\alpha \times g + (-1)^p \alpha \times dg`, and
  {forward (full := TauCeti.TwistingCocycle.homologyπ_crossChain)}`homologyπ_crossChain`: the class
  of a cross product of cycles is the homology cross product of their classes.
* {forward (full := TauCeti.TwistingCocycle.ι_twistedCochainComplexHomologyKunnethIso_hom)}`ι_twistedCochainComplexHomologyKunnethIso_hom`:
  on each summand the Künneth isomorphism is the homology cross product.
* {forward (full := TauCeti.TwistingCocycle.tensorHom_toCochainMap_twistedCochainComplexMatrixTensorIso_hom)}`tensorHom_toCochainMap_twistedCochainComplexMatrixTensorIso_hom`:
  the isomorphism
  {forward (full := TauCeti.TwistingCocycle.twistedCochainComplexMatrixTensorIso)}`twistedCochainComplexMatrixTensorIso`
  is natural in the coefficients.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3 and 7.
* C. Weibel, _An Introduction to Homological Algebra_, Section 3.6, the Künneth formula.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MulOpposite HomologicalComplex
open scoped TensorProduct

namespace TauCeti

universe u uA

/-! ### Homogeneous families of the twisted grading -/

section Grading

variable {R : Type u} [CommRing R] {P : Type u} {ind : P → ℤ}

/-- The family $`x \mapsto g x \cdot \alpha`, for {lean}`α` of degree {lean}`p` and {lean}`g` of
degree {lean}`q` for the grading in which the generator $`x` has degree $`-\operatorname{ind}(x)`,
has total degree $`p + q` in the twisted complex. -/
private theorem smul_mem_twistedTotalGrading {M : Type*} [AddCommGroup M] [Module R M]
    {ℳ : ℤ → Submodule R M} {p q n : ℤ} (hpq : p + q = n) {α : M} (hα : α ∈ ℳ p)
    {g : P → R} (hg : g ∈ twistedTotalGrading (trivialGrading R R) ind q) :
    (fun x ↦ g x • α) ∈ twistedTotalGrading ℳ ind n := by
  refine mem_twistedTotalGrading_iff.2 fun x ↦ ?_
  rcases (mem_trivialGrading_iff R R).1 (mem_twistedTotalGrading_iff.1 hg x) with hx | hx
  · rw [show n + ind x = p by omega]
    exact Submodule.smul_mem _ _ hα
  · rw [hx, zero_smul]
    exact zero_mem _

variable [DecidableEq P]

/-- The generator {lean}`x` lies in degree {lean}`-ind x`. -/
private theorem single_mem_twistedTotalGrading {x : P} {q : ℤ} (hx : -ind x = q) :
    (Pi.single x 1 : P → R) ∈ twistedTotalGrading (trivialGrading R R) ind q := by
  refine mem_twistedTotalGrading_iff.2 fun y ↦ (mem_trivialGrading_iff R R).2 ?_
  rcases eq_or_ne y x with rfl | hy
  · exact Or.inl (by omega)
  · exact Or.inr (Pi.single_eq_of_ne hy 1)

/-- The coordinate {lean}`g x` of an element {lean}`g` of degree {lean}`q`, times the generator
{lean}`x`, again lies in degree {lean}`q`. -/
private theorem smul_single_mem_twistedTotalGrading {q : ℤ} {g : P → R}
    (hg : g ∈ twistedTotalGrading (trivialGrading R R) ind q) (x : P) :
    g x • (Pi.single x 1 : P → R) ∈ twistedTotalGrading (trivialGrading R R) ind q := by
  rcases (mem_trivialGrading_iff R R).1 (mem_twistedTotalGrading_iff.1 hg x) with hx | hx
  · exact Submodule.smul_mem _ _ (single_mem_twistedTotalGrading (by omega))
  · rw [hx, zero_smul]
    exact zero_mem _

end Grading

/-! ### The terms of the complex of a graded matrix as families on $`P` -/

section MatrixComplex

variable {R : Type u} [CommRing R] {P : Type u} [Fintype P] {ind : P → ℤ}
  (c : Matrix P P R) (hc : ∀ x y, c x y ≠ 0 → -ind y = -ind x + 1) (hcc : c * c = 0)

/-- The complex of the graded matrix `c`, the generator `x` sitting in degree `-ind x`. -/
local notation "𝒦" => gradedMatrixComplex (fun x ↦ -ind x) c hc hcc

/-- Its basis of generators in degree `q`. -/
local notation "bK" => gradedMatrixComplexBasis (fun x ↦ -ind x) c hc hcc

/-- An element of degree {lean}`q` of the complex of {lean}`c`, read as a family on {lean}`P`
supported on the generators of degree {lean}`q`: its coordinates in the basis of generators,
extended by zero. -/
private def matrixComplexXEquiv (q : ℤ) :
    (𝒦).X q ≃ₗ[R] twistedTotalGrading (trivialGrading R R) ind q :=
  (bK q).equivFun.trans
    (indexExtendEquivTwistedTotalGrading (ind := fun x ↦ -ind x) fun _ ↦ by omega)

private theorem matrixComplexXEquiv_basis [DecidableEq P] (q : ℤ) (i : {x // -ind x = q}) :
    (matrixComplexXEquiv c hc hcc q (bK q i) : P → R) = Pi.single i.val 1 := by
  classical
  have hi : (bK q).equivFun (bK q i) = Pi.single i 1 :=
    funext fun j ↦ by
      rw [Module.Basis.equivFun_self, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
  funext x
  rw [matrixComplexXEquiv, LinearEquiv.trans_apply, hi,
    coe_indexExtendEquivTwistedTotalGrading_apply]
  by_cases hx : -ind x = q
  · rw [indexExtend_apply_of_eq (ind := fun x ↦ -ind x) _ hx]
    simp [Pi.single_apply, Subtype.ext_iff, eq_comm]
  · rw [indexExtend_apply_of_ne (ind := fun x ↦ -ind x) _ hx,
      Pi.single_eq_of_ne fun h ↦ hx (by rw [h]; exact i.property)]

/-- Read on families on {lean}`P`, the differential of the complex of {lean}`c` is
$`g \mapsto g \cdot c`. -/
private theorem matrixComplexXEquiv_d (q : ℤ) (b : (𝒦).X q) :
    (matrixComplexXEquiv c hc hcc (q + 1) (((𝒦).d q (q + 1)).hom b) : P → R) =
      Matrix.vecMul (matrixComplexXEquiv c hc hcc q b : P → R) c := by
  classical
  have := (bK q).ext (f₁ := Submodule.subtype _ ∘ₗ
      (matrixComplexXEquiv c hc hcc (q + 1)).toLinearMap ∘ₗ ((𝒦).d q (q + 1)).hom)
    (f₂ := c.vecMulLinear ∘ₗ Submodule.subtype _ ∘ₗ (matrixComplexXEquiv c hc hcc q).toLinearMap)
    fun i ↦ by
      funext y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.subtype_apply,
        gradedMatrixComplex_d_basis, map_sum, map_smul, matrixComplexXEquiv_basis,
        Matrix.vecMulLinear_apply, Matrix.single_one_vecMul,
        Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Matrix.row_apply]
      by_cases hy : -ind y = q + 1
      · rw [Finset.sum_eq_single (⟨y, hy⟩ : {x // -ind x = q + 1})
          (fun k _ hk ↦ by
            split_ifs with h
            · exact (hk (Subtype.ext h.symm)).elim
            · rfl) (by simp)]
        simp
      · rw [Finset.sum_eq_zero fun k _ ↦ by
          split_ifs with h
          · exact (hy (by rw [h]; exact k.property)).elim
          · rfl]
        by_contra h
        exact hy ((hc i y (Ne.symm h)).trans (by rw [i.property]))
  exact congr($this b)

end MatrixComplex

/-! ### Coefficients acted on trivially through an augmentation -/

namespace IsDGRightModule

variable {R : Type u} [CommRing R] {A : Type uA} [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {M : Type u} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM)

/-- A multiple $`r \cdot \alpha` of a cycle {lean}`α` of the underlying cochain complex of a DG
right module is a cycle of the module, such as the coefficients $`g(x) \alpha` of a cross product
$`\alpha \times g` ({forward}`TauCeti.TwistingCocycle.twistedCochainComplexXEquiv_crossChain`). -/
theorem smul_gradedCochainComplexXEquiv_mem_cycles {p : ℤ}
    {α : (gradedCochainComplex ℳ dM hM.isHomogeneous fun _ x ↦ hM.sq_zero x).X p}
    (hα : ((gradedCochainComplex ℳ dM hM.isHomogeneous fun _ x ↦ hM.sq_zero x).d p
      (p + 1)).hom α = 0) (r : R) :
    r • (gradedCochainComplexXEquiv p α : M) ∈ hM.cycles :=
  hM.mem_cycles.mpr (by
    rw [map_smul, ← gradedCochainComplexXEquiv_d_of_add_one_eq rfl α, hα, map_zero,
      ZeroMemClass.coe_zero, smul_zero])

end IsDGRightModule

namespace TwistingCocycle

section TensorComparison

variable {R : Type u} [CommRing R] {A : Type uA} [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {P : Type u} [Fintype P] {ind : P → ℤ}
  {M : Type u} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM)
  (m : TwistingCocycle 𝒜 d P ind) (e : DGAlgAugmentation h)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒦" => gradedCochainComplex ℳ dM (IsDGRightModule.isHomogeneous hM)
  (fun _ x ↦ IsDGRightModule.sq_zero hM x)

/-- The free complex of the augmented cocycle: its twisted complex with coefficients in `R`. -/
local notation "𝒞" => twistedCochainComplex (map e m) (0 : R →ₗ[R] R)
  (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading R))

/-- The identification of the free complex of the augmented cocycle with functions `P → R`. -/
local notation "ℰ" => twistedCochainComplexXEquiv (TwistingCocycle.mem_graded (map e m))
  (TwistingCocycle.twisting (map e m)) (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading R))

/-- The twisted complex. -/
local notation "𝒯" => twistedCochainComplex m dM hM

/-- The comparison on the summand $`\mathcal{K}^p \otimes \mathcal{C}^q`:
$`\alpha \otimes g \mapsto (x \mapsto g x \cdot \alpha)`. -/
private def toTwistedLinear (p q n : ℤ) (hpq : p + q = n) :
    ((𝒦).X p ⊗[R] (𝒞).X q) →ₗ[R] (𝒯).X n :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun α g ↦ (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).symm
      ⟨fun x ↦ (ℰ q g : P → R) x • (gradedCochainComplexXEquiv p α : M),
        smul_mem_twistedTotalGrading hpq (gradedCochainComplexXEquiv p α).property
          (ℰ q g).property⟩)
    (fun α α' g ↦ by
      rw [← map_add]
      congr 1
      ext x
      simp [smul_add])
    (fun r α g ↦ by
      rw [← map_smul]
      congr 1
      ext x
      simp [smul_comm r])
    (fun α g g' ↦ by
      rw [← map_add]
      congr 1
      ext x
      simp [add_smul])
    (fun r α g ↦ by
      rw [← map_smul]
      congr 1
      ext x
      simp [mul_smul])

private theorem twistedCochainComplexXEquiv_toTwistedLinear_tmul {p q n : ℤ} (hpq : p + q = n)
    (α : (𝒦).X p) (g : (𝒞).X q) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n
        (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)) : P → M) =
      fun x ↦ (ℰ q g : P → R) x • (gradedCochainComplexXEquiv p α : M) := by
  simp [toTwistedLinear]

/-- The comparison in degree {lean}`n`, from the tensor product complex to the twisted complex. -/
private def toTwisted (n : ℤ) : (HomologicalComplex.tensorObj (𝒦) (𝒞)).X n ⟶ (𝒯).X n :=
  mapBifunctorDesc fun p q hpq ↦ ModuleCat.ofHom (toTwistedLinear hM m e p q n hpq)

private theorem toTwisted_ιTensorObj_apply {p q n : ℤ} (hpq : p + q = n) (α : (𝒦).X p)
    (g : (𝒞).X q) :
    (toTwisted hM m e n).hom ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g)) =
      toTwistedLinear hM m e p q n hpq (α ⊗ₜ g) :=
  congr($(ι_mapBifunctorDesc (K₁ := 𝒦) (K₂ := 𝒞) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ)
    (fun p q h ↦ ModuleCat.ofHom (toTwistedLinear hM m e p q n h)) p q hpq).hom (α ⊗ₜ g))

/-- Morphisms out of the tensor product complex in degree {lean}`n` agree once they agree on the
pure tensors of every summand. -/
private theorem tensor_hom_ext {n : ℤ} {Z : ModuleCat.{u} R}
    {φ ψ : (HomologicalComplex.tensorObj (𝒦) (𝒞)).X n ⟶ Z}
    (hφψ : ∀ (p q : ℤ) (hpq : p + q = n) (α : (𝒦).X p) (g : (𝒞).X q),
      φ.hom ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g)) =
        ψ.hom ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g))) :
    φ = ψ :=
  mapBifunctor.hom_ext fun p q hpq ↦ ModuleCat.hom_ext <| TensorProduct.ext' fun α g ↦
    hφψ p q hpq α g

/-- The summand inclusions of the tensor product complex agree on $`\alpha \otimes g` whatever the
names of the degrees, once the underlying elements agree. -/
private theorem ιTensorObj_tmul_congr {p q p' q' n : ℤ} (hp : p' = p) (hq : q' = q)
    (hpq : p + q = n) (hpq' : p' + q' = n) (α : (𝒦).X p) (α' : (𝒦).X p') (g : (𝒞).X q)
    (g' : (𝒞).X q') (hα : (gradedCochainComplexXEquiv p' α' : M) = gradedCochainComplexXEquiv p α)
    (hg : (ℰ q' g' : P → R) = ℰ q g) :
    (ιTensorObj (𝒦) (𝒞) p' q' n hpq').hom (α' ⊗ₜ g') =
      (ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g) := by
  subst hp hq
  obtain rfl := (gradedCochainComplexXEquiv p').injective (Subtype.ext hα)
  obtain rfl := (ℰ q').injective (Subtype.ext hg)
  rfl

/-- The comparison in degree {lean}`n`, from the twisted complex to the tensor product complex:
$`f \mapsto \Sigma_x f x \otimes x`. -/
private def fromTwisted (n : ℤ) : (𝒯).X n ⟶ (HomologicalComplex.tensorObj (𝒦) (𝒞)).X n :=
  ModuleCat.ofHom
    { toFun f := ∑ x, (ιTensorObj (𝒦) (𝒞) (n + ind x) (-ind x) n (by ring)).hom
        (twistedCochainComplexCoeff hM n x f ⊗ₜ (map e m).twistedCochainComplexGenerator x)
      map_add' f f' := by
        simp only [map_add, TensorProduct.add_tmul]
        exact Finset.sum_add_distrib
      map_smul' r f := by
        simp only [map_smul, ← TensorProduct.smul_tmul', RingHom.id_apply]
        exact Finset.smul_sum.symm }

private theorem fromTwisted_apply (n : ℤ) (f : (𝒯).X n) :
    (fromTwisted hM m e n).hom f = ∑ x, (ιTensorObj (𝒦) (𝒞) (n + ind x) (-ind x) n (by ring)).hom
      (twistedCochainComplexCoeff hM n x f ⊗ₜ (map e m).twistedCochainComplexGenerator x) :=
  (rfl)

open scoped Classical in
/-- The component of an element {lean}`g` of degree {lean}`q` of the free complex at a generator
{lean}`x`. -/
private def freeComponent {q : ℤ} (g : (𝒞).X q) (x : P) : (𝒞).X q :=
  (ℰ q).symm
    ⟨Pi.single x ((ℰ q g : P → R) x),
      (mem_twistedTotalGrading_iff).mpr fun y ↦ by
        rcases eq_or_ne y x with rfl | hy
        · rw [Pi.single_eq_same]
          exact (mem_twistedTotalGrading_iff.mp (ℰ q g).property) y
        · rw [Pi.single_eq_of_ne hy]
          exact Submodule.zero_mem _⟩

open scoped Classical in
private theorem sum_freeComponent {q : ℤ} (g : (𝒞).X q) : ∑ x, freeComponent m e g x = g := by
  apply (ℰ q).injective
  ext y
  simp [freeComponent, Finset.sum_apply, Pi.single_apply]

/-- *The comparison from the tensor product complex is undone by the comparison back*, on a pure
tensor $`\alpha \otimes g` of a summand. -/
private theorem fromTwisted_toTwistedLinear_tmul {p q n : ℤ} (hpq : p + q = n) (α : (𝒦).X p)
    (g : (𝒞).X q) :
    (fromTwisted hM m e n).hom (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)) =
      (ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g) := by
  classical
  rw [fromTwisted_apply]
  conv_rhs => rw [← sum_freeComponent m e g, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set gx := (ℰ q g : P → R) x with hgx
  have hcoeff : (gradedCochainComplexXEquiv (n + ind x)
      (twistedCochainComplexCoeff hM n x (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g))) : M) =
        gx • (gradedCochainComplexXEquiv p α : M) := by
    rw [gradedCochainComplexXEquiv_twistedCochainComplexCoeff,
      twistedCochainComplexXEquiv_toTwistedLinear_tmul]
  by_cases hx : gx = 0
  · -- both terms vanish
    have h₁ : twistedCochainComplexCoeff hM n x (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)) = 0 :=
      (gradedCochainComplexXEquiv (n + ind x)).injective (Subtype.ext (by simp [hcoeff, hx]))
    have h₂ : freeComponent m e g x = 0 :=
      (ℰ q).injective (Subtype.ext (by simp [freeComponent, ← hgx, hx]))
    rw [h₁, h₂, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]
  · -- the generator `x` has index `-q`, so both terms lie in the summand of bidegree `(p, q)`
    have hq : q + ind x = 0 := ((mem_trivialGrading_iff R R).mp
      ((mem_twistedTotalGrading_iff.mp (ℰ q g).property) x)).resolve_right hx
    have hp : n + ind x = p := by omega
    have hα : (gradedCochainComplexXEquiv p α : M) ∈ ℳ (n + ind x) := by
      rw [hp]
      exact (gradedCochainComplexXEquiv p α).property
    have h₁ : twistedCochainComplexCoeff hM n x (toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)) =
        gx • (gradedCochainComplexXEquiv (n + ind x)).symm ⟨_, hα⟩ :=
      (gradedCochainComplexXEquiv (n + ind x)).injective (Subtype.ext (by simp [hcoeff]))
    rw [h₁, TensorProduct.smul_tmul]
    refine ιTensorObj_tmul_congr hM m e hp (by omega) hpq _ _ _ _ _ (by simp) ?_
    ext y
    simp [freeComponent, ← hgx, Pi.single_apply]

/-- *The comparison back to the tensor product complex is undone by the comparison from it.* -/
private theorem toTwisted_fromTwisted (n : ℤ) (f : (𝒯).X n) :
    (toTwisted hM m e n).hom ((fromTwisted hM m e n).hom f) = f := by
  classical
  apply (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n).injective
  ext y
  rw [fromTwisted_apply, map_sum, map_sum, Submodule.coe_sum, Finset.sum_apply]
  simp_rw [toTwisted_ιTensorObj_apply, twistedCochainComplexXEquiv_toTwistedLinear_tmul,
    gradedCochainComplexXEquiv_twistedCochainComplexCoeff,
    twistedCochainComplexXEquiv_twistedCochainComplexGenerator]
  rw [Finset.sum_eq_single y (fun x _ hx ↦ by simp [hx.symm]) (by simp)]
  simp

/-- The comparison between the tensor product complex and the twisted complex in degree {lean}`n`.
-/
private def degreeIso (n : ℤ) : (HomologicalComplex.tensorObj (𝒦) (𝒞)).X n ≅ (𝒯).X n where
  hom := toTwisted hM m e n
  inv := fromTwisted hM m e n
  hom_inv_id := tensor_hom_ext hM m e fun p q hpq α g ↦ by
    simp [toTwisted_ιTensorObj_apply, fromTwisted_toTwistedLinear_tmul]
  inv_hom_id := by ext f; simp [toTwisted_fromTwisted]

variable {m e} in
/-- *The comparison commutes with the differentials*: on $`\alpha \otimes g`, both composites give
$`x \mapsto g(x) \cdot dM(\alpha) + (-1)^p \Sigma_y g(y) \varepsilon(m(y, x)) \cdot \alpha`. -/
private theorem toTwisted_comm (hε : ∀ (a : A) (α : M), op a • α = e a • α) (i : ℤ) :
    toTwisted hM m e i ≫ (𝒯).d i (i + 1) =
      (HomologicalComplex.tensorObj (𝒦) (𝒞)).d i (i + 1) ≫ toTwisted hM m e (i + 1) := by
  refine tensor_hom_ext hM m e fun p q hpq α g ↦ ?_
  apply (twistedCochainComplexXEquiv m.mem_graded m.twisting hM (i + 1)).injective
  ext y
  have hα := (gradedCochainComplexXEquiv p α).property
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    d_ιTensorObj_tmul _ _ hpq rfl rfl (by omega) (by omega)]
  simp only [toTwisted_ιTensorObj_apply, map_add, map_zsmul_unit, Submodule.coe_add,
    Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
    twistedCochainComplexXEquiv_toTwistedLinear_tmul, twistedDifferential_apply,
    gradedCochainComplexXEquiv_d_of_add_one_eq rfl,
    twistedCochainComplexXEquiv_d_of_add_one_eq _ _ _ rfl,
    InternalGrading.koszulTwist_ofDecomposition_trivialGrading, LinearMap.id_apply,
    LinearMap.zero_apply, zero_add, map_m, op_smul_eq_mul, ComplexShape.ε_up_ℤ, map_smul, hε,
    koszulTwist_one_eq_negOnePow_smul (Submodule.smul_mem _ _ hα), Finset.sum_smul,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [mul_smul, smul_comm (e (m.m x y))]

/-- *With coefficients acted on trivially, the twisted complex is a tensor product*: if every $`a`
acts on {lean}`M` through its augmentation, $`\alpha \cdot a = \varepsilon(a) \alpha`, the twisted
complex $`M \otimes \langle P\rangle` of {name}`m` is the tensor product of the complex {lean}`M`
with the free complex $`R \otimes \langle P\rangle` of the augmented cocycle $`\varepsilon \circ m`,
its twisted complex with coefficients in {lean}`R`. On a summand $`M^p \otimes (P \to R)^q` it sends
$`\alpha \otimes g` to $`x \mapsto g x \cdot \alpha`. -/
def twistedCochainComplexTensorIso (hε : ∀ (a : A) (α : M), op a • α = e a • α) :
    HomologicalComplex.tensorObj (𝒦) (𝒞) ≅ 𝒯 :=
  Hom.isoOfComponents (degreeIso hM m e) fun i j hij ↦ by
    obtain rfl : i + 1 = j := hij
    exact toTwisted_comm hM hε i

/-- The inverse of {name}`twistedCochainComplexTensorIso` sends a chain {lean}`f` of the twisted
complex to $`\Sigma_x f x \otimes x`, the sum over the generators of the coefficient of $`x`
tensored with the generator $`x` of the free complex. -/
theorem twistedCochainComplexTensorIso_inv_f_apply (hε : ∀ (a : A) (α : M), op a • α = e a • α)
    (n : ℤ) (f : (𝒯).X n) :
    ((m.twistedCochainComplexTensorIso hM e hε).inv.f n).hom f =
      ∑ x, (ιTensorObj (𝒦) (𝒞) (n + ind x) (-ind x) n (by ring)).hom
        (twistedCochainComplexCoeff hM n x f ⊗ₜ (map e m).twistedCochainComplexGenerator x) :=
  (rfl)

/-- *The cross product of a chain of the coefficients with a chain of the free complex.* A chain
{lean}`α` of {lean}`M` of degree {lean}`p` and a chain {lean}`g` of degree {lean}`q` of the free
complex $`R \otimes \langle P\rangle` of the augmented cocycle $`\varepsilon \circ m` give the chain
$`\alpha \times g = \Sigma_x g(x) \alpha \otimes x` of degree $`n = p + q` of the twisted complex
({forward}`twistedCochainComplexXEquiv_crossChain`). With coefficients acted on trivially, it is the
image of $`\alpha \otimes g` under {name}`twistedCochainComplexTensorIso`
({forward}`twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul`). -/
def crossChain {p q n : ℤ} (hpq : p + q = n) (α : (𝒦).X p) (g : (𝒞).X q) : (𝒯).X n :=
  toTwistedLinear hM m e p q n hpq (α ⊗ₜ g)

/-- The coefficient of the cross product $`\alpha \times g` at a generator $`x` is $`g(x) \alpha`.
-/
@[simp]
theorem twistedCochainComplexXEquiv_crossChain {p q n : ℤ} (hpq : p + q = n) (α : (𝒦).X p)
    (g : (𝒞).X q) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hM n (m.crossChain hM e hpq α g) :
        P → M) =
      fun x ↦ (ℰ q g : P → R) x • (gradedCochainComplexXEquiv p α : M) :=
  twistedCochainComplexXEquiv_toTwistedLinear_tmul hM m e hpq α g

/-- The cross product with the zero chain of the coefficients is zero. -/
@[simp]
theorem crossChain_zero_left {p q n : ℤ} (hpq : p + q = n) (g : (𝒞).X q) :
    m.crossChain hM e hpq 0 g = 0 := by
  rw [crossChain, TensorProduct.zero_tmul, map_zero]

/-- The cross product with the zero chain of the free complex is zero. -/
@[simp]
theorem crossChain_zero_right {p q n : ℤ} (hpq : p + q = n) (α : (𝒦).X p) :
    m.crossChain hM e hpq α (0 : (𝒞).X q) = 0 := by
  rw [crossChain, TensorProduct.tmul_zero, map_zero]

/-- With coefficients acted on trivially, {name}`twistedCochainComplexTensorIso` sends
$`\alpha \otimes g` to the cross product $`\alpha \times g`. -/
@[simp]
theorem twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) {p q n : ℤ} (hpq : p + q = n)
    (α : (𝒦).X p) (g : (𝒞).X q) :
    ((m.twistedCochainComplexTensorIso hM e hε).hom.f n).hom
        ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g)) = m.crossChain hM e hpq α g := by
  simp only [twistedCochainComplexTensorIso, Hom.isoOfComponents_hom_f, degreeIso]
  exact toTwisted_ιTensorObj_apply hM m e hpq α g

/-- *The Leibniz rule of the cross product*: with coefficients acted on trivially,
$`D(\alpha \times g) = d\alpha \times g + (-1)^p \alpha \times dg` for {lean}`α` of degree
{lean}`p`. -/
theorem d_crossChain (hε : ∀ (a : A) (α : M), op a • α = e a • α) {p q n : ℤ}
    (hpq : p + q = n) (α : (𝒦).X p) (g : (𝒞).X q) :
    ((𝒯).d n (n + 1)).hom (m.crossChain hM e hpq α g) =
      m.crossChain hM e (by omega : p + 1 + q = n + 1) (((𝒦).d p (p + 1)).hom α) g +
        p.negOnePow • m.crossChain hM e (by omega : p + (q + 1) = n + 1) α
          (((𝒞).d q (q + 1)).hom g) := by
  have h := ConcreteCategory.congr_hom ((m.twistedCochainComplexTensorIso hM e hε).hom.comm n
    (n + 1)) ((ιTensorObj (𝒦) (𝒞) p q n hpq).hom (α ⊗ₜ g))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul] at h
  rw [h, d_ιTensorObj_tmul _ _ hpq rfl rfl (by omega) (by omega), map_add, ComplexShape.ε_up_ℤ,
    map_zsmul_unit, twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul,
    twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul]

/-- With coefficients acted on trivially, the cross product of two cycles is a cycle. -/
theorem d_crossChain_eq_zero (hε : ∀ (a : A) (α : M), op a • α = e a • α) {p q n : ℤ}
    (hpq : p + q = n) {α : (𝒦).X p} {g : (𝒞).X q} (hα : ((𝒦).d p (p + 1)).hom α = 0)
    (hg : ((𝒞).d q (q + 1)).hom g = 0) :
    ((𝒯).d n (n + 1)).hom (m.crossChain hM e hpq α g) = 0 := by
  rw [m.d_crossChain hM e hε, hα, hg, crossChain_zero_left, crossChain_zero_right, smul_zero,
    add_zero]

/-- *The class of a cross product of cycles is their Künneth cross product*: with coefficients acted
on trivially, the class of $`\alpha \times g` is the image of $`[\alpha] \otimes [g]` under the
homology cross product
$`H^p(M) \otimes H^q(R \otimes \langle P\rangle) \longrightarrow H^n(M \otimes (R \otimes \langle P\rangle))`,
followed by {name}`twistedCochainComplexTensorIso`. -/
theorem homologyπ_crossChain (hε : ∀ (a : A) (α : M), op a • α = e a • α) {p q n : ℤ}
    (hpq : p + q = n) {α : (𝒦).X p} {g : (𝒞).X q} (hα : ((𝒦).d p (p + 1)).hom α = 0)
    (hg : ((𝒞).d q (q + 1)).hom g = 0) :
    ((𝒯).homologyπ n).hom ((𝒯).moduleCatCyclesMk (m.crossChain hM e hpq α g) (n + 1) (by simp)
        (m.d_crossChain_eq_zero hM e hε hpq hα hg)) =
      (homologyMap (m.twistedCochainComplexTensorIso hM e hε).hom n).hom
        ((homologyCross (𝒦) (𝒞) p q n hpq).hom
          (((𝒦).homologyπ p).hom ((𝒦).moduleCatCyclesMk α (p + 1) (by simp) hα) ⊗ₜ
            ((𝒞).homologyπ q).hom ((𝒞).moduleCatCyclesMk g (q + 1) (by simp) hg))) := by
  rw [moduleCat_homologyMap_homologyCross_tmul]
  congr 1
  apply moduleCat_iCycles_injective
  have hi := ConcreteCategory.congr_hom (cyclesCross_iCycles (𝒦) (𝒞) p q n hpq)
    ((𝒦).moduleCatCyclesMk α (p + 1) (by simp) hα ⊗ₜ (𝒞).moduleCatCyclesMk g (q + 1) (by simp) hg)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, iCycles_moduleCatCyclesMk] at hi
  rw [iCycles_moduleCatCyclesMk, moduleCat_iCycles_cyclesMap_apply, hi,
    twistedCochainComplexTensorIso_hom_f_ιTensorObj_tmul]

end TensorComparison

section Field

variable {k : Type u} [Field k] {A : Type uA} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {d : A →ₗ[k] A} {h : IsDGAlgebra 𝒜 d}
  {P : Type u} [Fintype P] {ind : P → ℤ}
  {M : Type u} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule k M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[k] M} (hM : IsDGRightModule h ℳ dM)
  (m : TwistingCocycle 𝒜 d P ind) (e : DGAlgAugmentation h)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒦" => gradedCochainComplex ℳ dM (IsDGRightModule.isHomogeneous hM)
  (fun _ x ↦ IsDGRightModule.sq_zero hM x)

/-- The free complex of the augmented cocycle: its twisted complex with coefficients in `k`. -/
local notation "𝒞" => twistedCochainComplex (map e m) (0 : k →ₗ[k] k)
  (IsDGAlgebra.isDGRightModule (isDGAlgebra_trivialGrading k))

/-- *The Künneth theorem for twisted complexes with coefficients acted on trivially.* Over a field
{lean}`k`, if every $`a` acts on {lean}`M` through its augmentation,
$`\alpha \cdot a = \varepsilon(a) \alpha`, the cohomology of the twisted complex
$`M \otimes \langle P\rangle` of {name}`m` is
$`H^n(M \otimes \langle P\rangle) \cong \bigoplus_{p + q = n} H^p(M) \otimes H^q(k \otimes \langle P\rangle)`,
where $`k \otimes \langle P\rangle` is the free complex of the augmented cocycle
$`\varepsilon \circ m`, its twisted complex with coefficients in {lean}`k`. On the summand
$`H^p(M) \otimes H^q(k \otimes \langle P\rangle)` it is the cross product followed by
{name}`twistedCochainComplexTensorIso`. -/
def twistedCochainComplexHomologyKunnethIso (hε : ∀ (a : A) (α : M), op a • α = e a • α)
    (n : ℤ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (𝒦).homology p)
        (fun q ↦ (𝒞).homology q) n ≅
      (twistedCochainComplex m dM hM).homology n :=
  asIso (homologyKunneth (𝒦) (𝒞) n) ≪≫
    (homologyFunctor _ _ n).mapIso (m.twistedCochainComplexTensorIso hM e hε)

/-- On the summand $`H^p(M) \otimes H^q(k \otimes \langle P\rangle)`, the Künneth isomorphism of the
twisted complex is the homology cross product followed by {name}`twistedCochainComplexTensorIso`. -/
@[reassoc (attr := simp)]
theorem ι_twistedCochainComplexHomologyKunnethIso_hom
    (hε : ∀ (a : A) (α : M), op a • α = e a • α) (p q n : ℤ) (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (𝒦).homology p)
        (fun q ↦ (𝒞).homology q) p q n hpq ≫
      (m.twistedCochainComplexHomologyKunnethIso hM e hε n).hom =
    homologyCross (𝒦) (𝒞) p q n hpq ≫
      homologyMap (m.twistedCochainComplexTensorIso hM e hε).hom n := by
  simp [twistedCochainComplexHomologyKunnethIso]

end Field

end TwistingCocycle

/-! ### The twisted complex of a cocycle acting by scalars -/

namespace TwistingCocycle

variable {R : Type u} {A : Type uA} {M : Type u}
  [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {P : Type u} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM) (m : TwistingCocycle 𝒜 d P ind)
  (c : Matrix P P R) (hc : ∀ x y, c x y ≠ 0 → -ind y = -ind x + 1) (hcc : c * c = 0)

/-- The underlying cochain complex of the coefficients. -/
local notation "𝒞" => gradedCochainComplex ℳ dM hM.isHomogeneous fun _ x ↦ hM.sq_zero x

/-- The complex of the graded matrix `c`, the generator `x` sitting in degree `-ind x`. -/
local notation "𝒦" => gradedMatrixComplex (fun x ↦ -ind x) c hc hcc

/-- Its basis of generators in degree `q`. -/
local notation "bK" => gradedMatrixComplexBasis (fun x ↦ -ind x) c hc hcc

/-- The twisted complex of `m`. -/
local notation "𝒯" => m.twistedCochainComplex dM hM

/-- The identification of the terms of the coefficient complex. -/
local notation "eC" => gradedCochainComplexXEquiv (hdeg := hM.isHomogeneous)
  (hsq := fun _ x ↦ hM.sq_zero x)

/-- The identification of the terms of the complex of `c` with families on `P`. -/
local notation "eK" => matrixComplexXEquiv c hc hcc

/-- The identification of the terms of the twisted complex. -/
local notation "eT" => twistedCochainComplexXEquiv m.mem_graded m.twisting hM

variable (ind ℳ) in
/-- The bilinear map $`\alpha \otimes g \mapsto (x \mapsto g x \cdot \alpha)` on homogeneous pieces.
-/
private def tensorLinear (p q n : ℤ) (hpq : p + q = n) :
    ℳ p ⊗[R] twistedTotalGrading (trivialGrading R R) ind q →ₗ[R] twistedTotalGrading ℳ ind n :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun α g ↦ ⟨fun x ↦ (g : P → R) x • (α : M),
      smul_mem_twistedTotalGrading hpq α.property g.property⟩)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ smul_add _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ smul_comm _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ add_smul _ _ _)
    (fun _ _ _ ↦ Subtype.ext <| funext fun _ ↦ mul_smul _ _ _)

/-- The comparison map from the tensor product to the twisted complex in degree {lean}`n`. -/
private def toTwistedMatrix (n : ℤ) : (𝒞 ⊗ 𝒦).X n ⟶ (𝒯).X n :=
  mapBifunctorDesc fun p q hpq ↦ ModuleCat.ofHom ((eT n).symm.toLinearMap ∘ₗ
    tensorLinear ind ℳ p q n hpq ∘ₗ TensorProduct.map (eC p).toLinearMap (eK q).toLinearMap)

private theorem eT_toTwisted_ιTensorObj_tmul (p q n : ℤ) (hpq : p + q = n) (a : (𝒞).X p)
    (b : (𝒦).X q) :
    (eT n ((toTwistedMatrix hM m c hc hcc n).hom ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b))) :
      P → M) = fun x ↦ (eK q b : P → R) x • (eC p a : M) := by
  have := congr($(ι_mapBifunctorDesc (K₁ := 𝒞) (K₂ := 𝒦) (F := curriedTensor (ModuleCat R))
    (c := ComplexShape.up ℤ) (fun p q hpq ↦ ModuleCat.ofHom ((eT n).symm.toLinearMap ∘ₗ
      tensorLinear ind ℳ p q n hpq ∘ₗ TensorProduct.map (eC p).toLinearMap (eK q).toLinearMap))
    p q hpq).hom (a ⊗ₜ b))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [toTwistedMatrix, this]
  simp [tensorLinear]

/-- The generator {lean}`x`, in degree {lean}`-ind x` of the complex of {lean}`c`. -/
private def unitVector (x : P) : (𝒦).X (-ind x) :=
  bK (-ind x) ⟨x, rfl⟩

open scoped Classical in
private theorem eK_unitVector (x : P) :
    (eK (-ind x) (unitVector c hc hcc x) : P → R) = Pi.single x 1 :=
  matrixComplexXEquiv_basis c hc hcc _ _

/-- The coordinate at {lean}`x` of an element of degree {lean}`n` of the twisted complex, of degree
{lean}`n + ind x` in the coefficients. -/
private def coord (n : ℤ) (x : P) : (𝒯).X n →ₗ[R] (𝒞).X (n + ind x) :=
  (eC (n + ind x)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (ℳ (n + ind x))
      ((LinearMap.proj x).comp (twistedTotalGrading ℳ ind n).subtype)
      (fun f ↦ mem_twistedTotalGrading_iff.1 f.property x) ∘ₗ (eT n).toLinearMap

private theorem eC_coord (n : ℤ) (x : P) (f : (𝒯).X n) :
    (eC (n + ind x) (coord hM m n x f) : M) = (eT n f : P → M) x := by
  simp only [coord, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact LinearMap.codRestrict_apply _ _ _

open scoped Classical in
/-- The comparison map from the twisted complex to the tensor product in degree {lean}`n`, sending
$`\alpha \otimes x` to $`\alpha \otimes x`, as a linear map. -/
private def fromTwistedLinear (n : ℤ) :
    (𝒯).X n →ₗ[R] (HomologicalComplex.tensorObj 𝒞 𝒦).X n :=
  ∑ x, (ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n (by ring)).hom ∘ₗ
    (TensorProduct.mk R _ _).flip (unitVector c hc hcc x) ∘ₗ coord hM m n x

/-- The comparison map from the twisted complex to the tensor product in degree {lean}`n`. -/
private def fromTwistedMatrix (n : ℤ) : (𝒯).X n ⟶ (𝒞 ⊗ 𝒦).X n :=
  ModuleCat.ofHom (fromTwistedLinear hM m c hc hcc n)

open scoped Classical in
private theorem fromTwistedMatrix_apply (n : ℤ) (f : (𝒯).X n) :
    (fromTwistedMatrix hM m c hc hcc n).hom f = ∑ x, (ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n
      (by ring)).hom (coord hM m n x f ⊗ₜ unitVector c hc hcc x) :=
  LinearMap.sum_apply _ _ _

/-- The summand inclusions of the tensor product agree on $`a \otimes b` whatever the names of the
degrees of {lean}`a` and {lean}`b`. -/
private theorem ιTensorObj_tmul_congr_matrix {p q p' q' n : ℤ} (hp : p' = p) (hq : q' = q)
    (hpq : p + q = n) (hpq' : p' + q' = n) (a : (𝒞).X p) (a' : (𝒞).X p') (b : (𝒦).X q)
    (b' : (𝒦).X q')
    (ha : (eC p' a' : M) = eC p a) (hb : (eK q' b' : P → R) = eK q b) :
    (ιTensorObj 𝒞 𝒦 p' q' n hpq').hom (a' ⊗ₜ b') = (ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b) := by
  subst hp hq
  obtain rfl : a' = a := (eC p').injective (Subtype.ext ha)
  obtain rfl : b' = b := (eK q').injective (Subtype.ext hb)
  rfl

open scoped Classical in
/-- On the summand of {lean}`x`, the composite of the two comparison maps sends $`a \otimes b` to
$`a \otimes (b x \cdot x)`. -/
private theorem ιTensorObj_coord_tmul_unitVector {p q n : ℤ} (hpq : p + q = n) (a : (𝒞).X p)
    (b : (𝒦).X q) (x : P) :
    (ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n (by ring)).hom
        (coord hM m n x ((toTwistedMatrix hM m c hc hcc n).hom ((ιTensorObj 𝒞 𝒦 p q n hpq).hom
          (a ⊗ₜ b))) ⊗ₜ unitVector c hc hcc x) =
      (ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ (eK q).symm
        ⟨(eK q b : P → R) x • Pi.single x 1,
          smul_single_mem_twistedTotalGrading (eK q b).property x⟩) := by
  have hcoord : (eC (n + ind x) (coord hM m n x ((toTwistedMatrix hM m c hc hcc n).hom
      ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b)))) : M) = (eK q b : P → R) x • (eC p a : M) := by
    rw [eC_coord, eT_toTwisted_ιTensorObj_tmul]
  rcases (mem_trivialGrading_iff R R).1 (mem_twistedTotalGrading_iff.1 (eK q b).property x)
    with hx | hx
  · -- The generator `x` has degree `q`, so both sides lie in the summand of `(p, q)`.
    have hsingle : (Pi.single x 1 : P → R) ∈ twistedTotalGrading (trivialGrading R R) ind q :=
      single_mem_twistedTotalGrading (by omega)
    have hb : (eK q).symm ⟨(eK q b : P → R) x • Pi.single x 1,
        smul_single_mem_twistedTotalGrading (eK q b).property x⟩ =
        (eK q b : P → R) x • (eK q).symm ⟨Pi.single x 1, hsingle⟩ := by
      rw [← map_smul, SetLike.mk_smul_mk]
    rw [hb, ← TensorProduct.smul_tmul]
    refine ιTensorObj_tmul_congr_matrix hM c hc hcc (by omega) (by omega) hpq _ _ _ _ _ ?_ ?_
    · rw [hcoord, map_smul, Submodule.coe_smul]
    · rw [eK_unitVector, LinearEquiv.apply_symm_apply]
  · -- The coordinate `b x` vanishes, and so do both sides.
    have h0 : coord hM m n x ((toTwistedMatrix hM m c hc hcc n).hom ((ιTensorObj 𝒞 𝒦 p q n hpq).hom
        (a ⊗ₜ b))) = 0 :=
      (eC (n + ind x)).injective <| Subtype.ext <| by
        rw [hcoord, hx, zero_smul, map_zero, ZeroMemClass.coe_zero]
    have h0' : (⟨(eK q b : P → R) x • Pi.single x 1,
        smul_single_mem_twistedTotalGrading (eK q b).property x⟩ :
          twistedTotalGrading (trivialGrading R R) ind q) = 0 :=
      Subtype.ext (by simp [hx])
    rw [h0, h0', map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero]

open scoped Classical in
/-- The comparison in degree {lean}`n` is an isomorphism. -/
private def degreeIsoMatrix (n : ℤ) : (𝒞 ⊗ 𝒦).X n ≅ (𝒯).X n where
  hom := toTwistedMatrix hM m c hc hcc n
  inv := fromTwistedMatrix hM m c hc hcc n
  hom_inv_id := HomologicalComplex.tensorObj_X_hom_ext fun p q hpq a b ↦ by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply, fromTwistedMatrix_apply]
      simp_rw [ιTensorObj_coord_tmul_unitVector hM m c hc hcc hpq a b]
      have key : ∑ x, (⟨(eK q b : P → R) x • Pi.single x 1,
          smul_single_mem_twistedTotalGrading (eK q b).property x⟩ :
            twistedTotalGrading (trivialGrading R R) ind q) = eK q b :=
        Subtype.ext <| funext fun y ↦ by simp [Finset.sum_apply, Pi.single_apply]
      rw [← map_sum, ← TensorProduct.tmul_sum, ← map_sum, key, LinearEquiv.symm_apply_apply]
      exact (ModuleCat.id_apply _ _).symm
  inv_hom_id := ModuleCat.hom_ext <| LinearMap.ext fun f ↦ (eT n).injective <| Subtype.ext <|
    funext fun y ↦ by
      classical
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply]
      rw [fromTwistedMatrix_apply, map_sum, map_sum, Submodule.coe_sum, Finset.sum_apply]
      simp_rw [eT_toTwisted_ιTensorObj_tmul, eC_coord, eK_unitVector]
      simp [Pi.single_apply]

/-- The differential of the tensor product of {lean}`a` and {lean}`b`, read on families on {lean}`P`
through the comparison map:
$`x \mapsto b(x) \cdot d\alpha + (-1)^p \cdot (b \cdot c)(x) \cdot \alpha`, for $`\alpha` the
element {lean}`a` of {lean}`ℳ`. -/
private theorem eT_toTwisted_d_ιTensorObj_tmul {p q n : ℤ} (hpq : p + q = n) (a : (𝒞).X p)
    (b : (𝒦).X q) :
    (eT (n + 1) ((toTwistedMatrix hM m c hc hcc (n + 1)).hom
        (((HomologicalComplex.tensorObj 𝒞 𝒦).d n (n + 1)).hom
          ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ b)))) : P → M) =
      fun x ↦ (eK q b : P → R) x • dM (eC p a : M) +
        (p.negOnePow : ℤ) • (Matrix.vecMul (eK q b : P → R) c x • (eC p a : M)) := by
  rw [d_ιTensorObj_tmul 𝒞 𝒦 hpq (rfl : p + 1 = p + 1) (rfl : q + 1 = q + 1) (by omega) (by omega)]
  simp only [map_add, Units.smul_def, map_zsmul, Submodule.coe_add, Submodule.coe_smul_of_tower,
    eT_toTwisted_ιTensorObj_tmul, gradedCochainComplexXEquiv_d, matrixComplexXEquiv_d,
    ComplexShape.ε_up_ℤ]
  funext x
  simp

/-- The comparison maps commute with the differentials: the Koszul sign $`(-1)^{|\alpha|}` of the
twisted differential is the tensor sign of the cochain complexes indexed by $`\mathbb{Z}`. -/
private theorem toTwistedMatrix_comm (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) :
    toTwistedMatrix hM m c hc hcc n ≫ (𝒯).d n (n + 1) =
      (HomologicalComplex.tensorObj 𝒞 𝒦).d n (n + 1) ≫ toTwistedMatrix hM m c hc hcc (n + 1) := by
  refine HomologicalComplex.tensorObj_X_hom_ext fun p q hpq a b ↦
    (eT (n + 1)).injective (Subtype.ext ?_)
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    twistedCochainComplexXEquiv_d, eT_toTwisted_ιTensorObj_tmul,
    eT_toTwisted_d_ιTensorObj_tmul]
  funext y
  have hα := (eC p a).property
  simp only [twistedDifferential_apply, map_smul, Matrix.vecMul, dotProduct, hmc]
  congr 1
  rw [Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [koszulTwist_one_eq_negOnePow_smul (R := R) hα, Units.smul_def]
  module

/-- *The twisted complex of a cocycle acting by scalars is a tensor product.* If every entry of the
twisting cocycle {name}`m` acts on the coefficients {lean}`(ℳ, dM)` by a scalar,
$`\alpha \cdot m x y = c x y \cdot \alpha`, then the twisted complex
$`\mathcal{M} \otimes \langle P\rangle` is the tensor product of the underlying complex of the
coefficients with the complex of free modules on {lean}`P` whose differential has the matrix
{lean}`c`, the generator $`x` sitting in degree $`-\operatorname{ind}(x)`
({name}`TauCeti.gradedMatrixComplex`). It sends $`\alpha \otimes x` to $`\alpha \otimes x`
({forward}`twistedCochainComplexXEquiv_twistedCochainComplexMatrixTensorIso_hom_f_ιTensorObj_tmul_basis`),
and so does its inverse
({forward}`twistedCochainComplexMatrixTensorIso_inv_f_twistedCochainComplexXEquiv_symm_single`). -/
def twistedCochainComplexMatrixTensorIso (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) :
    𝒞 ⊗ 𝒦 ≅ 𝒯 :=
  Hom.isoOfComponents (degreeIsoMatrix hM m c hc hcc) <| by
    rintro n _ rfl
    exact toTwistedMatrix_comm hM m c hc hcc hmc n

/-- The isomorphism {name}`twistedCochainComplexMatrixTensorIso` sends $`\alpha \otimes x` to
$`\alpha \otimes x`: the tensor product of an element $`\alpha` of degree {lean}`p` of the
coefficients with a generator {lean}`x` of degree {lean}`q` goes to the family {name}`Pi.single`
applied to $`x` and α of total degree $`p + q`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexMatrixTensorIso_hom_f_ιTensorObj_tmul_basis
    [DecidableEq P] (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (p q n : ℤ)
    (hpq : p + q = n) (a : (𝒞).X p) (x : {x // -ind x = q}) :
    (eT n (((twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc).hom.f n).hom
        ((ιTensorObj 𝒞 𝒦 p q n hpq).hom (a ⊗ₜ bK q x))) : P → M) =
      Pi.single x.val (eC p a : M) := by
  refine (eT_toTwisted_ιTensorObj_tmul hM m c hc hcc p q n hpq a _).trans (funext fun y ↦ ?_)
  rw [matrixComplexXEquiv_basis]
  rcases eq_or_ne y x.val with rfl | hy
  · simp
  · simp [Pi.single_eq_of_ne hy]

/-- The inverse of {name}`twistedCochainComplexMatrixTensorIso` sends $`\alpha \otimes x` to
$`\alpha \otimes x`: the family {name}`Pi.single` applied to $`x` and α, for $`\alpha` of degree
{lean}`n + ind x` in the coefficients, goes to the tensor product of $`\alpha` with the generator
{lean}`x` of degree {lean}`-ind x`. -/
@[simp]
theorem twistedCochainComplexMatrixTensorIso_inv_f_twistedCochainComplexXEquiv_symm_single
    [DecidableEq P] (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ) (x : P)
    (a : (𝒞).X (n + ind x))
    (ha : Pi.single x (eC (n + ind x) a : M) ∈ twistedTotalGrading ℳ ind n) :
    ((twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc).inv.f n).hom
        ((eT n).symm ⟨Pi.single x (eC (n + ind x) a : M), ha⟩) =
      (ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n (by ring)).hom (a ⊗ₜ bK (-ind x) ⟨x, rfl⟩) := by
  have hsingle : (eT n).symm ⟨Pi.single x (eC (n + ind x) a : M), ha⟩ =
      ((twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc).hom.f n).hom
        ((ιTensorObj 𝒞 𝒦 (n + ind x) (-ind x) n (by ring)).hom (a ⊗ₜ bK (-ind x) ⟨x, rfl⟩)) :=
    (eT n).symm_apply_eq.2 <| Subtype.ext
      (twistedCochainComplexXEquiv_twistedCochainComplexMatrixTensorIso_hom_f_ιTensorObj_tmul_basis
        hM m c hc hcc hmc _ _ n _ a ⟨x, rfl⟩).symm
  rw [hsingle, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    Iso.hom_inv_id, HomologicalComplex.id_f]
  exact ModuleCat.id_apply _ _

/-- *Naturality of {name}`twistedCochainComplexMatrixTensorIso` in the coefficients.* For a morphism
$`\varphi : M \longrightarrow N` of DG right modules on both of which every entry of {name}`m` acts
by the scalar $`c(x, y)`, the isomorphisms for {lean}`M` and {lean}`N` intertwine
$`\varphi \otimes \mathcal{K}_c` with the morphism of twisted complexes induced by {lean}`φ`
({name}`TauCeti.TwistingCocycle.twistedCochainComplexMap`). -/
@[reassoc]
theorem tensorHom_toCochainMap_twistedCochainComplexMatrixTensorIso_hom
    {M N : DGRightModuleCat.{u, uA, u} h} (φ : M ⟶ N)
    (hmcM : ∀ x y (α : M), op (m.m x y) • α = c x y • α)
    (hmcN : ∀ x y (α : N), op (m.m x y) • α = c x y • α) :
    HomologicalComplex.tensorHom (DGRightModuleCat.toCochainMap φ) (𝟙 𝒦) ≫
        (twistedCochainComplexMatrixTensorIso N.isDGRightModule m c hc hcc hmcN).hom =
      (twistedCochainComplexMatrixTensorIso M.isDGRightModule m c hc hcc hmcM).hom ≫
        m.twistedCochainComplexMap M.isDGRightModule N.isDGRightModule φ := by
  classical
  ext n : 1
  refine mapBifunctor.hom_ext fun p q hpq ↦ ModuleCat.hom_ext <| TensorProduct.ext <|
    LinearMap.ext fun a ↦ (bK q).ext fun x ↦ ?_
  refine (twistedCochainComplexXEquiv m.mem_graded m.twisting N.isDGRightModule n).injective
    (Subtype.ext ?_)
  rw [HomologicalComplex.comp_f, ι_mapBifunctorMap_assoc, HomologicalComplex.comp_f]
  simp only [ModuleCat.hom_comp, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    LinearMap.comp_apply, HomologicalComplex.id_f, MonoidalCategory.whiskerLeft_id,
    curriedTensor_map_app, curriedTensor_obj_map,
    twistedCochainComplexXEquiv_twistedCochainComplexMap_f_apply]
  -- `ιMapBifunctor` of the tensor product functor is `ιTensorObj`, and the whiskering of `φ`
  -- acts on `a ⊗ x` through `a`: both sides are `Pi.single x (φ a)`.
  refine Eq.trans
    (twistedCochainComplexXEquiv_twistedCochainComplexMatrixTensorIso_hom_f_ιTensorObj_tmul_basis
      N.isDGRightModule m c hc hcc hmcN p q n hpq (((DGRightModuleCat.toCochainMap φ).f p).hom a)
        x) ?_
  refine Eq.trans ?_ (congrArg (φ ∘ ·)
    (twistedCochainComplexXEquiv_twistedCochainComplexMatrixTensorIso_hom_f_ιTensorObj_tmul_basis
      M.isDGRightModule m c hc hcc hmcM p q n hpq a x).symm)
  ext y
  rcases eq_or_ne y x.val with rfl | hy
  · simp
  · simp [Pi.single_eq_of_ne hy]

/-- *The Künneth theorem for a twisted complex of a cocycle acting by scalars.* Whenever the Künneth
map is an isomorphism, for instance over a semisimple ring such as a field, or when the coefficients
have zero differential and flat terms
({name (scope := "TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Sequence.Cochain")}`CochainComplex.isIso_homologyKunneth_of_d_eq_zero_of_flat`),
the cross products of the homology of the coefficients with the homology of the complex of the
graded matrix {lean}`c` assemble into an isomorphism
$`\bigoplus_{p + q = n} H^p(\mathcal{M}) \otimes H^q(\mathcal{K}_c) \cong H^n(\mathcal{M} \otimes \langle P\rangle)`:
the Künneth map {name}`HomologicalComplex.homologyKunneth`, followed by the map in homology of
{name}`twistedCochainComplexMatrixTensorIso`. -/
def twistedHomologyKunnethIso (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α) (n : ℤ)
    [IsIso (homologyKunneth 𝒞 𝒦 n)] :
    GradedObject.Monoidal.tensorObj (fun p ↦ (𝒞).homology p) (fun q ↦ (𝒦).homology q) n ≅
      (𝒯).homology n :=
  asIso (homologyKunneth 𝒞 𝒦 n) ≪≫
    homologyMapIso (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc) n

/-- On the summand $`H^p(\mathcal{M}) \otimes H^q(\mathcal{K}_c)`, the Künneth isomorphism is the
cross product followed by the map in homology of {name}`twistedCochainComplexMatrixTensorIso`. -/
@[reassoc (attr := simp)]
theorem ι_twistedHomologyKunnethIso_hom (hmc : ∀ x y (α : M), op (m.m x y) • α = c x y • α)
    (p q n : ℤ) (hpq : p + q = n) [IsIso (homologyKunneth 𝒞 𝒦 n)] :
    GradedObject.Monoidal.ιTensorObj (fun p ↦ (𝒞).homology p) (fun q ↦ (𝒦).homology q) p q n hpq ≫
        (twistedHomologyKunnethIso hM m c hc hcc hmc n).hom =
      homologyCross 𝒞 𝒦 p q n hpq ≫
        homologyMap (twistedCochainComplexMatrixTensorIso hM m c hc hcc hmc).hom n := by
  simp [twistedHomologyKunnethIso]

end TwistingCocycle

/-! ### The augmented cocycle -/

namespace TwistingCocycle

variable {R : Type u} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {P : Type u} {ind : P → ℤ} [Fintype P]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  (m : TwistingCocycle 𝒜 d P ind) (e : DGAlgAugmentation h)

/-- The *augmented complex* of a twisting cocycle: the complex of free modules on {lean}`P` whose
differential is the augmented matrix $`\varepsilon(m x y)`. For the Barraud–Cornea cocycle of a
Morse function it is the complex of augmented counts of trajectories. -/
abbrev augmentedCochainComplex : CochainComplex (ModuleCat.{u} R) ℤ :=
  gradedMatrixComplex (fun x ↦ -ind x) (m.augmentedMatrix e)
    (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)

variable {M : Type u} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  {dM : M →ₗ[R] M} (hM : IsDGRightModule h ℳ dM)

/-- *The twisted complex of $`\varepsilon \circ m` is a tensor product*: for every differential
graded right module {lean}`(ℳ, dM)`, the twisted complex of the image $`\varepsilon \circ m` of
{name}`m` under the trivial action of an augmentation $`\varepsilon` is the tensor product of the
underlying complex of {lean}`ℳ` with the augmented complex of {name}`m`. Composed with
{name}`twistedCochainComplexTrivialActionIso`, this describes the twisted complex of {name}`m`
itself with coefficients acted on trivially through $`\varepsilon`. -/
def mapTrivialActionTensorIso :
    gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x) ⊗
        m.augmentedCochainComplex e ≅
      (m.map e.trivialAction).twistedCochainComplex dM hM :=
  twistedCochainComplexMatrixTensorIso hM (m.map e.trivialAction) (m.augmentedMatrix e)
    (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)
    (m.op_smul_map_trivialAction_m e)

/-- The isomorphism {name}`mapTrivialActionTensorIso` sends $`\alpha \otimes x` to
$`\alpha \otimes x`. -/
@[simp]
theorem twistedCochainComplexXEquiv_mapTrivialActionTensorIso_hom_f_ιTensorObj_tmul_basis
    [DecidableEq P] (p q n : ℤ) (hpq : p + q = n)
    (a : (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).X p)
    (x : {x // -ind x = q}) :
    (twistedCochainComplexXEquiv (m.map e.trivialAction).mem_graded
        (m.map e.trivialAction).twisting hM n
        (((m.mapTrivialActionTensorIso e hM).hom.f n).hom
          ((ιTensorObj (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x))
            (m.augmentedCochainComplex e) p q n hpq).hom
              (a ⊗ₜ gradedMatrixComplexBasis _ _ _ _ q x))) : P → M) =
      Pi.single x.val (gradedCochainComplexXEquiv p a : M) :=
  twistedCochainComplexXEquiv_twistedCochainComplexMatrixTensorIso_hom_f_ιTensorObj_tmul_basis
    _ _ _ _ _ _ p q n hpq a x

/-- The inverse of {name}`mapTrivialActionTensorIso` sends $`\alpha \otimes x` to
$`\alpha \otimes x`. -/
@[simp]
theorem mapTrivialActionTensorIso_inv_f_twistedCochainComplexXEquiv_symm_single [DecidableEq P]
    (n : ℤ) (x : P)
    (a : (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).X (n + ind x))
    (ha : Pi.single x (gradedCochainComplexXEquiv (n + ind x) a : M) ∈
      twistedTotalGrading ℳ ind n) :
    (((m.mapTrivialActionTensorIso e hM).inv.f n).hom
        ((twistedCochainComplexXEquiv (m.map e.trivialAction).mem_graded
          (m.map e.trivialAction).twisting hM n).symm
            ⟨Pi.single x (gradedCochainComplexXEquiv (n + ind x) a : M), ha⟩)) =
      (ιTensorObj (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x))
        (m.augmentedCochainComplex e) (n + ind x) (-ind x) n (by ring)).hom
          (a ⊗ₜ gradedMatrixComplexBasis _ _ _ _ (-ind x) ⟨x, rfl⟩) :=
  twistedCochainComplexMatrixTensorIso_inv_f_twistedCochainComplexXEquiv_symm_single
    _ _ _ _ _ _ n x a ha

/-- *The Künneth theorem for the twisted complex of $`\varepsilon \circ m`.* Over a semisimple ring,
for instance a field,
$`\bigoplus_{p + q = n} H^p(\mathcal{M}) \otimes H^q(\mathcal{K}_{\varepsilon \circ m}) \cong H^n(\mathcal{M} \otimes_{\varepsilon \circ m} \langle P\rangle)`,
where $`\mathcal{K}_{\varepsilon \circ m}` is the augmented complex of {name}`m`: the Künneth
isomorphism {name}`twistedHomologyKunnethIso` of $`\varepsilon \circ m` with the augmented matrix.
-/
def mapTrivialActionHomologyKunnethIso [IsSemisimpleRing R] (n : ℤ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).homology p)
        (fun q ↦ (m.augmentedCochainComplex e).homology q) n ≅
      ((m.map e.trivialAction).twistedCochainComplex dM hM).homology n :=
  twistedHomologyKunnethIso hM (m.map e.trivialAction) (m.augmentedMatrix e)
    (fun _ _ ↦ m.augmentedMatrix_degree e) (m.augmentedMatrix_mul_self e)
    (m.op_smul_map_trivialAction_m e) n

/-- On the summand $`H^p(\mathcal{M}) \otimes H^q(\mathcal{K}_{\varepsilon \circ m})`, the Künneth
isomorphism of $`\varepsilon \circ m` is the cross product followed by the map in homology of
{name}`mapTrivialActionTensorIso`. -/
@[reassoc (attr := simp)]
theorem ι_mapTrivialActionHomologyKunnethIso_hom [IsSemisimpleRing R] (p q n : ℤ)
    (hpq : p + q = n) :
    GradedObject.Monoidal.ιTensorObj
        (fun p ↦ (gradedCochainComplex ℳ dM hM.isHomogeneous (fun _ x ↦ hM.sq_zero x)).homology p)
        (fun q ↦ (m.augmentedCochainComplex e).homology q) p q n hpq ≫
        (m.mapTrivialActionHomologyKunnethIso e hM n).hom =
      homologyCross _ _ p q n hpq ≫ homologyMap (m.mapTrivialActionTensorIso e hM).hom n :=
  ι_twistedHomologyKunnethIso_hom _ _ _ _ _ _ p q n hpq

end TwistingCocycle

end TauCeti
