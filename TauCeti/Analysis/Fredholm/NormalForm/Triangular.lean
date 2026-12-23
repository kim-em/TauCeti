/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Open
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Fredholm.Prod
public import TauCeti.Analysis.Normed.Module.ContinuousInverse
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.SchurComplement
import TauCeti.Analysis.Normed.Operator.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The triangular normal form of operators near a Fredholm operator

Let $`T_0 : E \to F` be a Fredholm operator between Banach spaces and fix a Fredholm package for it:
decompositions $`E = X_1 \oplus X_0` and $`F = Y_1 \oplus Y_0` with $`X_0 = \ker T_0` and
$`Y_1 = \operatorname{range} T_0`, the summands $`X_0` and $`Y_0` finite-dimensional, in which
$`T_0` is $`\begin{pmatrix} \alpha_0 & 0 \\ 0 & 0 \end{pmatrix}` with $`\alpha_0 : X_1 \simeq Y_1`.
In the same decompositions every operator $`T : E \to F` is a block operator

$`T = \begin{pmatrix} A & B \\ C & D \end{pmatrix}`, $`A : X_1 \to Y_1`, $`B : X_0 \to Y_1`,
$`C : X_1 \to Y_0`, $`D : X_0 \to Y_0`

({forward}`ContinuousLinearMap.FredholmPackage.block₁₁` and its three siblings). The blocks are
continuous linear maps in $`T`, so they depend continuously and linearly on $`T`. Since
$`A(T_0) = \alpha_0` is invertible, $`A(T)` stays invertible for $`T` in a neighbourhood of $`T_0`
(Mathlib's
{name (full := ContinuousLinearMap.FredholmPackage.eventually_nhds_isInvertible)}`FredholmPackage.eventually_nhds_isInvertible`).
On the open set where $`A(T)` is invertible, the unitriangular coordinate changes

$`x \mapsto (x_1 + A^{-1} B x_0, x_0)` of $`E` and $`y \mapsto (y_1, y_0 - C A^{-1} y_1)` of $`F`

({forward}`ContinuousLinearMap.FredholmPackage.triangularDomainEquiv`,
{forward}`ContinuousLinearMap.FredholmPackage.triangularCodomainEquiv`) bring $`T` to the
block-diagonal form $`A(T) \oplus S(T)`, where

$`S(T) = D - C A^{-1} B : X_0 \to Y_0`

is the Schur complement ({forward}`ContinuousLinearMap.FredholmPackage.schurComplement`), an
operator between the fixed finite-dimensional spaces $`X_0` and $`Y_0`
({forward}`ContinuousLinearMap.FredholmPackage.triangularCodomainEquiv_comp`). The coordinate
changes, their inverses and the Schur complement all depend continuously on $`T` in the operator
norm. Hence the kernel and cokernel of $`T` are those of the finite-dimensional map $`S(T)`
({forward}`ContinuousLinearMap.FredholmPackage.kerEquivKerSchurComplement`,
{forward}`ContinuousLinearMap.FredholmPackage.cokerEquivCokerSchurComplement`), $`T` is Fredholm,
and its index is $`\dim X_0 - \dim Y_0 = \operatorname{ind}(T_0)`
({forward}`ContinuousLinearMap.FredholmPackage.index_eq_finrank_sub_finrank`). This recovers the
openness of the Fredholm operators and the local constancy of the index with an explicit continuous
model: all the variation of the kernel and cokernel near $`T_0` takes place in the matrix $`S(T)`
between two fixed finite-dimensional spaces.

Between Hilbert spaces the canonical choice is the orthogonal package
{name (scope := "TauCeti.Analysis.Fredholm.OrthogonalPackage")}`ContinuousLinearMap.IsFredholm.orthogonalFredholmPackage`
(in {module -checked}`TauCeti.Analysis.Fredholm.OrthogonalPackage`), for the orthogonal complements
$`X_1 = (\ker T_0)^\perp` and $`Y_0 = (\operatorname{range} T_0)^\perp = \ker T_0^\dagger`. Its
projections are the orthogonal projections, so for it the reduced operator is
$`S(T) : \ker T_0 \to \ker T_0^\dagger`.

## Main definitions

* {forward}`ContinuousLinearMap.FredholmPackage.block₁₁`,
  {forward (full := ContinuousLinearMap.FredholmPackage.block₁₀)}`block₁₀`,
  {forward (full := ContinuousLinearMap.FredholmPackage.block₀₁)}`block₀₁`,
  {forward (full := ContinuousLinearMap.FredholmPackage.block₀₀)}`block₀₀`: the blocks of an
  operator in the decompositions of a Fredholm package, as continuous linear maps in the operator.
* {forward}`ContinuousLinearMap.FredholmPackage.schurComplement`: the Schur complement
  $`D - C A^{-1} B`.
* {forward}`ContinuousLinearMap.FredholmPackage.triangularDomainEquiv`,
  {forward}`ContinuousLinearMap.FredholmPackage.triangularCodomainEquiv`: the triangular coordinate
  changes.
* {forward}`ContinuousLinearMap.FredholmPackage.kerEquivKerSchurComplement`,
  {forward}`ContinuousLinearMap.FredholmPackage.cokerEquivCokerSchurComplement`: the kernel and
  cokernel of $`T` as those of its Schur complement.

## Main results

* {forward}`ContinuousLinearMap.FredholmPackage.triangularCodomainEquiv_comp`: the triangular normal
  form $`\Phi(T) \circ T = (A(T) \oplus S(T)) \circ \Psi(T)`.
* {forward}`ContinuousLinearMap.FredholmPackage.continuousAt_schurComplement`,
  {forward}`ContinuousLinearMap.FredholmPackage.continuousAt_triangularDomainEquiv` and its
  siblings: norm continuity of the normal form in $`T`.
* {forward}`ContinuousLinearMap.FredholmPackage.isFredholm_of_isInvertible_block₁₁`,
  {forward}`ContinuousLinearMap.FredholmPackage.index_eq_finrank_sub_finrank`: comparison with the
  openness of the Fredholm locus and the local constancy of the index.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators. I_, Ann. of Math. 87 (1968),
  484–530, §1.
* D. S. Freed, _The Atiyah–Singer index theorem_, Bull. Amer. Math. Soc. 58 (2021), 517–566, §3.
-/

public section

open Module Topology Submodule

namespace ContinuousLinearMap.FredholmPackage

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {T₀ : E →L[𝕜] F} (pkg : T₀.FredholmPackage)

/-! ### The blocks of an operator -/

section Blocks

/-- The upper left block $`A(T) : X_1 \to Y_1` of an operator $`T` in the decompositions
$`E = X_1 \oplus X_0` and $`F = Y_1 \oplus Y_0` of a Fredholm package, as a continuous linear map in
$`T`. -/
noncomputable def block₁₁ : (E →L[𝕜] F) →L[𝕜] pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁ :=
  postcomp _ pkg.decCodom.proj ∘L precomp F pkg.decDom.X₁.subtypeL

/-- The upper right block $`B(T) : X_0 \to Y_1` of an operator $`T` in the decompositions of a
Fredholm package, as a continuous linear map in $`T`. -/
noncomputable def block₁₀ : (E →L[𝕜] F) →L[𝕜] pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₁ :=
  postcomp _ pkg.decCodom.proj ∘L precomp F pkg.decDom.X₀.subtypeL

/-- The lower left block $`C(T) : X_1 \to Y_0` of an operator $`T` in the decompositions of a
Fredholm package, as a continuous linear map in $`T`. -/
noncomputable def block₀₁ : (E →L[𝕜] F) →L[𝕜] pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₀ :=
  postcomp _ (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm) ∘L
    precomp F pkg.decDom.X₁.subtypeL

/-- The lower right block $`D(T) : X_0 \to Y_0` of an operator $`T` in the decompositions of a
Fredholm package, as a continuous linear map in $`T`. -/
noncomputable def block₀₀ : (E →L[𝕜] F) →L[𝕜] pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀ :=
  postcomp _ (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm) ∘L
    precomp F pkg.decDom.X₀.subtypeL

theorem block₁₁_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₁) :
    pkg.block₁₁ T x = pkg.decCodom.proj (T x) :=
  (rfl)

/-- The upper left block $`A(T)` is the composite
{lean}`pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL` used by Mathlib's
{name}`FredholmPackage.eventually_nhds_isInvertible`. -/
theorem block₁₁_eq_comp (T : E →L[𝕜] F) :
    pkg.block₁₁ T = pkg.decCodom.proj ∘L T ∘L pkg.decDom.X₁.subtypeL :=
  (rfl)

theorem block₁₀_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₀) :
    pkg.block₁₀ T x = pkg.decCodom.proj (T x) :=
  (rfl)

theorem block₀₁_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₁) :
    pkg.block₀₁ T x =
      pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm (T x) :=
  (rfl)

theorem block₀₀_apply (T : E →L[𝕜] F) (x : pkg.decDom.X₀) :
    pkg.block₀₀ T x =
      pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm (T x) :=
  (rfl)

/-- At the base point, the upper left block is the isomorphism $`\alpha_0` of the package. -/
@[simp]
theorem block₁₁_self : pkg.block₁₁ T₀ = (pkg.equiv : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) := by
  ext x
  simp [block₁₁_apply, pkg.eq_equiv]

theorem isInvertible_block₁₁_self : (pkg.block₁₁ T₀).IsInvertible :=
  pkg.block₁₁_self ▸ isInvertible_equiv

@[simp]
theorem block₁₀_self : pkg.block₁₀ T₀ = 0 := by
  ext x
  simp [block₁₀_apply, pkg.eq_equiv]

@[simp]
theorem block₀₁_self : pkg.block₀₁ T₀ = 0 := by
  ext x
  simp [block₀₁_apply, pkg.eq_equiv]

@[simp]
theorem block₀₀_self : pkg.block₀₀ T₀ = 0 := by
  ext x
  simp [block₀₀_apply, pkg.eq_equiv]

/-- In the decompositions $`E \simeq X_1 \times X_0` and $`F \simeq Y_1 \times Y_0` of the package,
an operator {lean}`T` is the block operator $`\begin{pmatrix} A & B \\ C & D \end{pmatrix}` of its
blocks. -/
theorem prodEquivOfIsTopCompl_symm_comp_eq (T : E →L[𝕜] F) :
    ((prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl).symm : F →L[𝕜] _) ∘L T =
      ((pkg.block₁₁ T).coprod (pkg.block₁₀ T)).prod ((pkg.block₀₁ T).coprod (pkg.block₀₀ T)) ∘L
        ((prodEquivOfIsTopCompl _ _ pkg.decDom.isTopCompl).symm : E →L[𝕜] _) := by
  ext x <;>
  simp [prodEquivOfIsTopCompl_symm_apply, block₁₁_apply, block₁₀_apply, block₀₁_apply,
    block₀₀_apply, ← map_add, projection_add_projection_eq_self pkg.decDom.isTopCompl.isCompl]

end Blocks

/-! ### The Schur complement -/

section SchurComplement

/-- The *Schur complement* $`S(T) = D - C A^{-1} B : X_0 \to Y_0` of an operator {lean}`T` in the
decompositions of a Fredholm package. It is a map between the fixed finite-dimensional summands
$`X_0 = \ker T_0` and $`Y_0`, and it is meaningful where $`A(T)` is invertible, in particular near
{lean}`T₀`. Elsewhere $`A^{-1}` is read as {name}`ContinuousLinearMap.inverse`, which is $`0` there.
-/
noncomputable def schurComplement (T : E →L[𝕜] F) : pkg.decDom.X₀ →L[𝕜] pkg.decCodom.X₀ :=
  pkg.block₀₀ T - pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T

theorem schurComplement_def (T : E →L[𝕜] F) :
    pkg.schurComplement T =
      pkg.block₀₀ T - pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T :=
  (rfl)

/-- Where $`A(T)` is the continuous linear equivalence {lean}`a`, the Schur complement of the
package is the Schur complement {name}`ContinuousLinearEquiv.schurComplement` of the block operator
of {lean}`T`. -/
theorem schurComplement_eq {T : E →L[𝕜] F} (a : pkg.decDom.X₁ ≃L[𝕜] pkg.decCodom.X₁)
    (ha : (a : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) = pkg.block₁₁ T) :
    pkg.schurComplement T = a.schurComplement (pkg.block₁₀ T) (pkg.block₀₁ T) (pkg.block₀₀ T) := by
  rw [ContinuousLinearEquiv.schurComplement_eq_sub_comp_inverse, ha, schurComplement_def]

/-- The Schur complement of {lean}`T₀` itself vanishes. -/
@[simp]
theorem schurComplement_self : pkg.schurComplement T₀ = 0 := by
  simp [schurComplement_def]

variable [CompleteSpace E]

/-- The set of operators whose upper left block $`A(T)` is invertible is open. -/
theorem isOpen_setOf_isInvertible_block₁₁ :
    IsOpen {T : E →L[𝕜] F | (pkg.block₁₁ T).IsInvertible} := by
  have : CompleteSpace pkg.decDom.X₁ :=
    pkg.decDom.isTopCompl.isClosed.isComplete.completeSpace_coe
  exact isOpen_setOfPred_isInvertible.preimage pkg.block₁₁.continuous

/-- The upper left block $`A(T)` is invertible for every $`T` near {lean}`T₀`. -/
theorem eventually_isInvertible_block₁₁ : ∀ᶠ T in 𝓝 T₀, (pkg.block₁₁ T).IsInvertible := by
  simpa only [block₁₁_eq_comp] using pkg.eventually_nhds_isInvertible

/-- The inverse $`A(T)^{-1}` of the upper left block depends continuously on {lean}`T`, in the
operator norm, wherever $`A(T)` is invertible. -/
theorem continuousAt_inverse_block₁₁ {T : E →L[𝕜] F} (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt (fun T ↦ (pkg.block₁₁ T).inverse) T :=
  pkg.block₁₁.continuous.continuousAt.clm_inverse_of_eventually_isInvertible
    (pkg.isOpen_setOf_isInvertible_block₁₁.mem_nhds hT)

/-- The Schur complement depends continuously on {lean}`T`, in the operator norm, wherever $`A(T)`
is invertible. -/
theorem continuousAt_schurComplement {T : E →L[𝕜] F} (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt pkg.schurComplement T :=
  pkg.block₀₀.continuous.continuousAt.sub (pkg.block₀₁.continuous.continuousAt.clm_comp
    ((pkg.continuousAt_inverse_block₁₁ hT).clm_comp pkg.block₁₀.continuous.continuousAt))

theorem continuousOn_schurComplement :
    ContinuousOn pkg.schurComplement {T : E →L[𝕜] F | (pkg.block₁₁ T).IsInvertible} :=
  fun _ hT ↦ (pkg.continuousAt_schurComplement hT).continuousWithinAt

end SchurComplement

/-! ### The triangular coordinate changes -/

section Triangular

/-- The upper unitriangular change of coordinates $`x \mapsto (x_1 + A^{-1} B x_0, x_0)` of the
domain $`E \simeq X_1 \times X_0` of a Fredholm package, for the blocks $`A`, $`B` of {lean}`T`. -/
noncomputable def triangularDomainEquiv (T : E →L[𝕜] F) :
    E ≃L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀ :=
  (prodEquivOfIsTopCompl _ _ pkg.decDom.isTopCompl).symm.trans
    ((pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T).shearEquiv

/-- The lower unitriangular change of coordinates $`y \mapsto (y_1, y_0 - C A^{-1} y_1)` of the
codomain $`F \simeq Y_1 \times Y_0` of a Fredholm package, for the blocks $`A`, $`C` of {lean}`T`.
-/
noncomputable def triangularCodomainEquiv (T : E →L[𝕜] F) :
    F ≃L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀ :=
  (prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl).symm.trans
    ((ContinuousLinearEquiv.refl 𝕜 _).skewProd (.refl 𝕜 _)
      (-(pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse)))

@[simp]
theorem triangularDomainEquiv_apply (T : E →L[𝕜] F) (x : E) :
    pkg.triangularDomainEquiv T x =
      (pkg.decDom.proj x + (pkg.block₁₁ T).inverse (pkg.block₁₀ T
          (pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm x)),
        pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm x) := by
  simp [triangularDomainEquiv, prodEquivOfIsTopCompl_symm_apply]

@[simp]
theorem triangularDomainEquiv_symm_apply (T : E →L[𝕜] F)
    (z : pkg.decDom.X₁ × pkg.decDom.X₀) :
    (pkg.triangularDomainEquiv T).symm z =
      ((z.1 - (pkg.block₁₁ T).inverse (pkg.block₁₀ T z.2) : pkg.decDom.X₁) : E) + z.2 := by
  simp [triangularDomainEquiv, prodEquivOfIsTopCompl_apply]

@[simp]
theorem triangularCodomainEquiv_apply (T : E →L[𝕜] F) (y : F) :
    pkg.triangularCodomainEquiv T y =
      (pkg.decCodom.proj y,
        pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm y -
          pkg.block₀₁ T ((pkg.block₁₁ T).inverse (pkg.decCodom.proj y))) := by
  simp [triangularCodomainEquiv, prodEquivOfIsTopCompl_symm_apply, sub_eq_add_neg]

@[simp]
theorem triangularCodomainEquiv_symm_apply (T : E →L[𝕜] F)
    (w : pkg.decCodom.X₁ × pkg.decCodom.X₀) :
    (pkg.triangularCodomainEquiv T).symm w =
      (w.1 : F) + ((w.2 + pkg.block₀₁ T ((pkg.block₁₁ T).inverse w.1) : pkg.decCodom.X₀) : F) := by
  simp [triangularCodomainEquiv, prodEquivOfIsTopCompl_apply]

/-- *The triangular normal form.* Where the upper left block $`A(T)` is invertible, the triangular
coordinate changes bring {lean}`T` to the block-diagonal operator $`A(T) \oplus S(T)`, with the
Schur complement $`S(T) = D - C A^{-1} B`. -/
theorem triangularCodomainEquiv_comp {T : E →L[𝕜] F} (hT : (pkg.block₁₁ T).IsInvertible) :
    (pkg.triangularCodomainEquiv T : F →L[𝕜] _) ∘L T =
      (pkg.block₁₁ T).prodMap (pkg.schurComplement T) ∘L
        (pkg.triangularDomainEquiv T : E →L[𝕜] _) := by
  -- The square `M ∘ U⁻¹ = L ∘ (A ⊕ S)` for the block operator `M` of `T`, with the shear `U` and
  -- the skew product `L` by `C A⁻¹`, solved for `M`.
  have h := congrArg (· ∘L (((pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T).shearEquiv :
      pkg.decDom.X₁ × pkg.decDom.X₀ →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀))
    (hT.toContinuousLinearEquiv.coprod_prod_coprod_comp_shearEquiv_symm (pkg.block₁₀ T)
      (pkg.block₀₁ T) (pkg.block₀₀ T))
  simp only [← pkg.schurComplement_eq _ hT.coe_toContinuousLinearEquiv,
    hT.coe_toContinuousLinearEquiv_symm, hT.coe_toContinuousLinearEquiv, comp_assoc,
    ContinuousLinearEquiv.coe_symm_comp_coe, comp_id] at h
  -- The skew product by `-(C A⁻¹)` is the inverse of `L`.
  have hL : ((ContinuousLinearEquiv.refl 𝕜 _).skewProd (.refl 𝕜 _)
      (-(pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse)) :
        pkg.decCodom.X₁ × pkg.decCodom.X₀ →L[𝕜] _) ∘L
      ((ContinuousLinearEquiv.refl 𝕜 _).skewProd (.refl 𝕜 _)
        (pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse) :
          pkg.decCodom.X₁ × pkg.decCodom.X₀ →L[𝕜] _) = .id 𝕜 _ := by
    ext <;> simp
  rw [triangularCodomainEquiv, triangularDomainEquiv, ← ContinuousLinearEquiv.comp_coe,
    ← ContinuousLinearEquiv.comp_coe, comp_assoc, prodEquivOfIsTopCompl_symm_comp_eq, h]
  simp only [← comp_assoc, hL, id_comp]

/-- The triangular normal form, solved for {lean}`T`. -/
theorem eq_triangularCodomainEquiv_symm_comp {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    T = ((pkg.triangularCodomainEquiv T).symm : _ →L[𝕜] F) ∘L
      (pkg.block₁₁ T).prodMap (pkg.schurComplement T) ∘L
        (pkg.triangularDomainEquiv T : E →L[𝕜] _) := by
  rw [← pkg.triangularCodomainEquiv_comp hT, ← comp_assoc,
    ContinuousLinearEquiv.coe_symm_comp_coe, id_comp]

variable [CompleteSpace E]

/-- The triangular change of coordinates of the domain depends continuously on {lean}`T` wherever
$`A(T)` is invertible. -/
theorem continuousAt_triangularDomainEquiv {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt
      (fun T ↦ (pkg.triangularDomainEquiv T : E →L[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀)) T := by
  have hf : ContinuousOn (fun T ↦ (pkg.block₁₁ T).inverse ∘L pkg.block₁₀ T)
      {T : E →L[𝕜] F | (pkg.block₁₁ T).IsInvertible} := fun _ hT ↦
    ((pkg.continuousAt_inverse_block₁₁ hT).clm_comp
      pkg.block₁₀.continuous.continuousAt).continuousWithinAt
  simp only [triangularDomainEquiv, ← ContinuousLinearEquiv.comp_coe]
  exact (hf.clm_shearEquiv.continuousAt
    (pkg.isOpen_setOf_isInvertible_block₁₁.mem_nhds hT)).clm_comp continuousAt_const

/-- The inverse of the triangular change of coordinates of the domain depends continuously on
{lean}`T` wherever $`A(T)` is invertible. -/
theorem continuousAt_triangularDomainEquiv_symm {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt
      (fun T ↦ ((pkg.triangularDomainEquiv T).symm : pkg.decDom.X₁ × pkg.decDom.X₀ →L[𝕜] E)) T :=
  (pkg.continuousAt_triangularDomainEquiv hT).continuousLinearEquiv_symm

/-- The triangular change of coordinates of the codomain depends continuously on {lean}`T` wherever
$`A(T)` is invertible. -/
theorem continuousAt_triangularCodomainEquiv {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt
      (fun T ↦ (pkg.triangularCodomainEquiv T : F →L[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀)) T := by
  have hg : ContinuousOn (fun T ↦ -(pkg.block₀₁ T ∘L (pkg.block₁₁ T).inverse))
      {T : E →L[𝕜] F | (pkg.block₁₁ T).IsInvertible} := fun _ hT ↦
    (pkg.block₀₁.continuous.continuousAt.clm_comp
      (pkg.continuousAt_inverse_block₁₁ hT)).neg.continuousWithinAt
  simp only [triangularCodomainEquiv, ← ContinuousLinearEquiv.comp_coe]
  exact ((hg.continuousLinearEquiv_skewProd (.refl 𝕜 _) (.refl 𝕜 _)).continuousAt
    (pkg.isOpen_setOf_isInvertible_block₁₁.mem_nhds hT)).clm_comp continuousAt_const

/-- The inverse of the triangular change of coordinates of the codomain depends continuously on
{lean}`T` wherever $`A(T)` is invertible. -/
theorem continuousAt_triangularCodomainEquiv_symm {T : E →L[𝕜] F}
    (hT : (pkg.block₁₁ T).IsInvertible) :
    ContinuousAt
      (fun T ↦ ((pkg.triangularCodomainEquiv T).symm : pkg.decCodom.X₁ × pkg.decCodom.X₀ →L[𝕜] F))
      T :=
  (pkg.continuousAt_triangularCodomainEquiv hT).continuousLinearEquiv_symm

end Triangular

/-! ### Kernel, cokernel and index -/

section KerCoker

variable {T : E →L[𝕜] F}

/-- {name}`prodEquivOfIsTopCompl_symm_comp_eq` for the underlying linear maps, with the invertible
upper left block written as a continuous linear equivalence {lean}`a`: the form taken by the
comparisons of kernels and cokernels with those of block operators. -/
private theorem toLinearMap_prodEquivOfIsTopCompl_symm_comp_eq
    (a : pkg.decDom.X₁ ≃L[𝕜] pkg.decCodom.X₁)
    (ha : (a : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁) = pkg.block₁₁ T) :
    ((prodEquivOfIsTopCompl _ _ pkg.decCodom.isTopCompl).symm.toLinearEquiv :
        F →ₗ[𝕜] pkg.decCodom.X₁ × pkg.decCodom.X₀) ∘ₗ (T : E →ₗ[𝕜] F) =
      ((((a : pkg.decDom.X₁ →L[𝕜] pkg.decCodom.X₁).coprod (pkg.block₁₀ T)).prod
          ((pkg.block₀₁ T).coprod (pkg.block₀₀ T)) : _ →L[𝕜] _) : _ →ₗ[𝕜] _) ∘ₗ
        ((prodEquivOfIsTopCompl _ _ pkg.decDom.isTopCompl).symm.toLinearEquiv :
          E →ₗ[𝕜] pkg.decDom.X₁ × pkg.decDom.X₀) := by
  rw [ha]
  exact LinearMap.ext fun x ↦ DFunLike.congr_fun (pkg.prodEquivOfIsTopCompl_symm_comp_eq T) x

/-- Where $`A(T)` is invertible, the kernel of {lean}`T` is the kernel of its Schur complement
$`S(T) = D - C A^{-1} B`, through the projection $`x \mapsto x_0` onto $`X_0` along $`X_1`
({forward}`ContinuousLinearMap.FredholmPackage.coe_kerEquivKerSchurComplement_apply`), with inverse
$`z \mapsto z - A^{-1} B z`
({forward}`ContinuousLinearMap.FredholmPackage.coe_kerEquivKerSchurComplement_symm_apply`). -/
noncomputable def kerEquivKerSchurComplement (hT : (pkg.block₁₁ T).IsInvertible) :
    (T : E →ₗ[𝕜] F).ker ≃ₗ[𝕜] (pkg.schurComplement T : pkg.decDom.X₀ →ₗ[𝕜] pkg.decCodom.X₀).ker :=
  (LinearMap.kerEquivOfComp _ _
      (pkg.toLinearMap_prodEquivOfIsTopCompl_symm_comp_eq _
        hT.coe_toContinuousLinearEquiv)).trans <|
    (hT.toContinuousLinearEquiv.kerCoprodProdCoprodEquiv _ _ _).trans <| LinearEquiv.ofEq _ _ <| by
      rw [pkg.schurComplement_eq _ hT.coe_toContinuousLinearEquiv]

@[simp]
theorem coe_kerEquivKerSchurComplement_apply (hT : (pkg.block₁₁ T).IsInvertible)
    (x : (T : E →ₗ[𝕜] F).ker) :
    (pkg.kerEquivKerSchurComplement hT x : pkg.decDom.X₀) =
      pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm x := by
  simp only [kerEquivKerSchurComplement, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearMap.coe_kerEquivOfComp_apply, ContinuousLinearEquiv.coe_kerCoprodProdCoprodEquiv_apply]
  simp

@[simp]
theorem coe_kerEquivKerSchurComplement_symm_apply (hT : (pkg.block₁₁ T).IsInvertible)
    (z : (pkg.schurComplement T : pkg.decDom.X₀ →ₗ[𝕜] pkg.decCodom.X₀).ker) :
    ((pkg.kerEquivKerSchurComplement hT).symm z : E) =
      ((-(pkg.block₁₁ T).inverse (pkg.block₁₀ T z) : pkg.decDom.X₁) : E) + (z : E) := by
  set w := (pkg.kerEquivKerSchurComplement hT).symm z
  -- The `X₀`-component of `w` is `z`, and `T w = 0` forces its `X₁`-component to be `-A⁻¹ B z`.
  have h₀ : pkg.decDom.X₀.projectionOntoL pkg.decDom.X₁ pkg.decDom.isTopCompl.symm w = z := by
    rw [← coe_kerEquivKerSchurComplement_apply pkg hT, LinearEquiv.apply_symm_apply]
  have h₁ : pkg.block₁₁ T (pkg.decDom.proj w) + pkg.block₁₀ T (z : pkg.decDom.X₀) = 0 := by
    have h := congr(($(pkg.prodEquivOfIsTopCompl_symm_comp_eq T) w).1)
    simp only [coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      prodEquivOfIsTopCompl_symm_apply, prod_apply, coprod_apply, h₀] at h
    have hw : T w = 0 := w.property
    rw [← h, hw, map_zero]
  have h₂ : pkg.decDom.proj w = -(pkg.block₁₁ T).inverse (pkg.block₁₀ T z) := by
    rw [← hT.inverse_apply_self (pkg.decDom.proj w), eq_neg_iff_add_eq_zero.2 h₁, map_neg]
  rw [← h₂, ← h₀]
  exact (projection_add_projection_eq_self pkg.decDom.isTopCompl.isCompl _).symm

/-- Where $`A(T)` is invertible, the cokernel of {lean}`T` is the cokernel of its Schur complement
$`S(T) = D - C A^{-1} B`, through $`[y] \mapsto [y_0 - C A^{-1} y_1]`
({forward}`ContinuousLinearMap.FredholmPackage.cokerEquivCokerSchurComplement_mk`). -/
noncomputable def cokerEquivCokerSchurComplement (hT : (pkg.block₁₁ T).IsInvertible) :
    (F ⧸ (T : E →ₗ[𝕜] F).range) ≃ₗ[𝕜]
      pkg.decCodom.X₀ ⧸ (pkg.schurComplement T : pkg.decDom.X₀ →ₗ[𝕜] pkg.decCodom.X₀).range :=
  (LinearMap.cokerEquivOfComp _ _
      (pkg.toLinearMap_prodEquivOfIsTopCompl_symm_comp_eq _
        hT.coe_toContinuousLinearEquiv)).trans <|
    (hT.toContinuousLinearEquiv.cokerCoprodProdCoprodEquiv _ _ _).trans <|
      Submodule.quotEquivOfEq _ _ <| by rw [pkg.schurComplement_eq _ hT.coe_toContinuousLinearEquiv]

@[simp]
theorem cokerEquivCokerSchurComplement_mk (hT : (pkg.block₁₁ T).IsInvertible) (y : F) :
    pkg.cokerEquivCokerSchurComplement hT (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk
        (pkg.decCodom.X₀.projectionOntoL pkg.decCodom.X₁ pkg.decCodom.isTopCompl.symm y -
          pkg.block₀₁ T ((pkg.block₁₁ T).inverse (pkg.decCodom.proj y))) := by
  simp only [cokerEquivCokerSchurComplement, LinearEquiv.trans_apply, LinearMap.cokerEquivOfComp_mk,
    ContinuousLinearEquiv.cokerCoprodProdCoprodEquiv_mk]
  simp

/-- Where $`A(T)` is invertible, {lean}`T` has the index of its Schur complement. -/
theorem index_eq_index_schurComplement (hT : (pkg.block₁₁ T).IsInvertible) :
    T.index = (pkg.schurComplement T).index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, (pkg.kerEquivKerSchurComplement hT).finrank_eq,
    (pkg.cokerEquivCokerSchurComplement hT).finrank_eq]

/-- Where $`A(T)` is invertible, the index of {lean}`T` is $`\dim X_0 - \dim Y_0`, the index of
{lean}`T₀`. -/
theorem index_eq_finrank_sub_finrank (hT : (pkg.block₁₁ T).IsInvertible) :
    T.index = finrank 𝕜 pkg.decDom.X₀ - finrank 𝕜 pkg.decCodom.X₀ := by
  have := pkg.decDom.finite_X₀
  have := pkg.decCodom.finite_X₀
  rw [pkg.index_eq_index_schurComplement hT, index_eq_of_finiteDimensional]

/-- Where $`A(T)` is invertible, {lean}`T` has the index of {lean}`T₀`. -/
theorem index_eq_of_isInvertible_block₁₁ (hT : (pkg.block₁₁ T).IsInvertible) :
    T.index = T₀.index := by
  rw [pkg.index_eq_finrank_sub_finrank hT,
    pkg.index_eq_finrank_sub_finrank pkg.isInvertible_block₁₁_self]

/-- Where $`A(T)` is invertible, {lean}`T` is Fredholm. -/
theorem isFredholm_of_isInvertible_block₁₁ [CompleteSpace 𝕜] (hT : (pkg.block₁₁ T).IsInvertible) :
    T.IsFredholm := by
  have := pkg.decDom.finite_X₀
  have := pkg.decCodom.finite_X₀
  rw [pkg.eq_triangularCodomainEquiv_symm_comp hT]
  exact ((hT.isFredholm.prodMap (isFredholm_of_finiteDimensional _)).comp_equiv _).equiv_comp _

end KerCoker

end ContinuousLinearMap.FredholmPackage
