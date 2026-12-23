/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued
public import TauCeti.Analysis.PDE.YangMills.StructureGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Self-duality of Lie-algebra-valued two-forms in dimension four

The curvature of a connection on an oriented four-dimensional space is, at each point, a
$`\mathfrak{g}`-valued two-form $`F`. As in
{module}`TauCeti.Analysis.InnerProductSpace.HodgeStar.VectorValued`, such a form is a linear map
$`F`, $`\mathbb{R}`-linear from $`\bigwedge^2 E` to $`\mathfrak{g}`, the inner product on
$`\mathfrak{g}` is a bilinear form $`B`, and the Hodge star acts on the form side,
$`\star F = F \circ \star^{-1}`, so that it is $`\star \otimes \operatorname{id}_{\mathfrak{g}}` and
commutes with every linear map of the values, in particular with $`\operatorname{Ad}(g)`. That file
proves the self-dual splitting $`F = F^+ + F^-`, $`|F|^2 = |F^+|^2 + |F^-|^2`,
$`\langle F, \star F\rangle = |F^+|^2 - |F^-|^2` and the pointwise Bogomol'nyi inequality in this
coordinate-free form.

This file reads these statements in a positively oriented orthonormal frame $`(e_0, e_1, e_2, e_3)`,
with coefficients $`F_{ij} = F (e_i \land e_j)`, in the normalisation used for Yang–Mills curvature:
$`|F|^2 = \sum_{i < j} \langle F_{ij}, F_{ij}\rangle`, and the density
$`\star\langle F \land F\rangle` of the wedge square of $`F` paired by $`B` is
$`2 (\langle F_{01}, F_{23}\rangle - \langle F_{02}, F_{13}\rangle + \langle F_{03}, F_{12}\rangle)`
({forward}`LinearMap.BilinForm.wedgeDensity`). The main identity, read off from the frame expansion
{name}`Orientation.vectorFormInner_vectorFormHodgeStar_fin_four` of $`\langle F, \star G\rangle`, is
that this density is $`\langle F, \star F\rangle`
({forward}`Orientation.wedgeDensity_eq_vectorFormInner_vectorFormHodgeStar`), hence
$`|F^+|^2 - |F^-|^2`, and that its absolute value is at most $`|F|^2`, with equality exactly when
$`F^+ = 0` or $`F^- = 0`. For a compact matrix structure group, $`\operatorname{Ad}(g)` preserves
the pairing of forms
({forward}`TauCeti.CompactMatrixStructureGroup.vectorFormInner_matrixAdjointRepresentation_comp`).

The examples at the end fix the normalisation. For a nonzero $`X`, the form
$`F = X (e^0 \land e^1 + e^2 \land e^3)` is self-dual with
$`|F|^2 = \star\langle F \land F\rangle = 2 |X|^2`, so the Bogomol'nyi inequality is an equality;
$`F = X e^0 \land e^1` has $`F^\pm = \tfrac{1}{2} X (e^0 \land e^1 \pm e^2 \land e^3)`,
$`|F|^2 = |X|^2` and $`\star\langle F \land F\rangle = 0`, so it is strict. Summing over all indices
instead, as $`8 (\langle F_{01}, F_{23}\rangle - \ldots)`, would make the first example violate the
inequality. The examples specialise the decomposable-form lemmas
{name}`Orientation.vectorFormHodgeStar_innerₗ`,
{name}`LinearMap.BilinForm.vectorFormInner_smulRight_innerₗ_smulRight_innerₗ`,
{name}`Orientation.vectorFormInner_smulRight_innerₗ_vectorFormHodgeStar_smulRight_innerₗ`,
{name}`Orientation.vectorFormSelfDualPart_smulRight_innerₗ` and
{name}`Orientation.vectorFormAntiSelfDualPart_smulRight_innerₗ` to the frame wedges.

## Main definitions

* {forward}`LinearMap.BilinForm.wedgeDensity`: the density $`\star\langle F \land F\rangle` of a
  two-form in a frame.

## Main results

* {forward}`Orientation.wedgeDensity_eq_sub`: $`\star\langle F \land F\rangle = |F^+|^2 - |F^-|^2`.
* {forward}`Orientation.abs_wedgeDensity_le`: the pointwise Bogomol'nyi inequality
  $`|\star\langle F \land F\rangle| \le |F|^2` in coordinates, and
  {forward}`Orientation.abs_wedgeDensity_eq_iff`: its equality case.
* {forward}`TauCeti.CompactMatrixStructureGroup.vectorFormInner_matrixAdjointRepresentation_comp`:
  $`\operatorname{Ad}(g)` preserves the pairing of $`\mathfrak{g}`-valued forms.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 1.31.
* S.-J. Oh and D. Tataru, _The Yang–Mills heat flow and the caloric gauge_, Astérisque 436
  (2022), arXiv:1709.08599, Lemma 6.9.
-/

public section

noncomputable section

open Module exteriorPower
open scoped RealInnerProductSpace

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup V] [Module ℝ V]

/-! ### The pairing in a frame -/

namespace LinearMap.BilinForm

variable (B : LinearMap.BilinForm ℝ V)

/-- For $`F = X (e^0 \land e^1 + e^2 \land e^3)`, $`|F|^2 = 2 B(X, X)`. -/
theorem vectorFormInner_smulRight_innerₗ_ιMulti_zero_one_add_ιMulti_two_three
    (e : OrthonormalBasis (Fin 4) ℝ E) (X : V) :
    vectorFormInner B 2
        ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X)
        ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X) =
      2 * B X X := by
  rw [vectorFormInner_smulRight_innerₗ_smulRight_innerₗ, inner_add_left, inner_add_right,
    inner_add_right]
  simp [inner_ιMulti_two, e.inner_eq_ite]
  ring

/-- For $`F = X e^0 \land e^1`, $`|F|^2 = B(X, X)`. -/
theorem vectorFormInner_smulRight_innerₗ_ιMulti_zero_one (e : OrthonormalBasis (Fin 4) ℝ E)
    (X : V) :
    vectorFormInner B 2 ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1])).smulRight X)
        ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1])).smulRight X) = B X X := by
  rw [vectorFormInner_smulRight_innerₗ_smulRight_innerₗ, inner_ιMulti_two]
  simp [e.inner_eq_ite]

/-- *The wedge density in a frame*: for an orthonormal basis {lean}`e` indexed by {lean}`Fin 4` and
a {lean}`V`-valued two-form {lean}`F` with coefficients $`F_{ij} = F (e_i \land e_j)`, the density
$`\star\langle F \land F\rangle = 2 (B(F_{01}, F_{23}) - B(F_{02}, F_{13}) + B(F_{03}, F_{12}))` of
the wedge square of {lean}`F` paired by {lean}`B`. For a symmetric {lean}`B` and a positively
oriented {lean}`e` it is $`\langle F, \star F\rangle`
({forward}`Orientation.wedgeDensity_eq_vectorFormInner_vectorFormHodgeStar`). -/
def wedgeDensity (e : OrthonormalBasis (Fin 4) ℝ E) (F : ⋀[ℝ]^2 E →ₗ[ℝ] V) : ℝ :=
  2 * (B (F (ιMulti ℝ 2 ![e 0, e 1])) (F (ιMulti ℝ 2 ![e 2, e 3])) -
    B (F (ιMulti ℝ 2 ![e 0, e 2])) (F (ιMulti ℝ 2 ![e 1, e 3])) +
    B (F (ιMulti ℝ 2 ![e 0, e 3])) (F (ιMulti ℝ 2 ![e 1, e 2])))

omit [FiniteDimensional ℝ E] in
theorem wedgeDensity_def (e : OrthonormalBasis (Fin 4) ℝ E) (F : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    B.wedgeDensity e F =
      2 * (B (F (ιMulti ℝ 2 ![e 0, e 1])) (F (ιMulti ℝ 2 ![e 2, e 3])) -
        B (F (ιMulti ℝ 2 ![e 0, e 2])) (F (ιMulti ℝ 2 ![e 1, e 3])) +
        B (F (ιMulti ℝ 2 ![e 0, e 3])) (F (ιMulti ℝ 2 ![e 1, e 2]))) :=
  (rfl)

end LinearMap.BilinForm

/-! ### The Hodge star and the wedge density in a positive frame -/

namespace Orientation

open LinearMap.BilinForm

variable [Fact (finrank ℝ E = 4)] {o : Orientation ℝ E (Fin 4)} (hkl : 2 + 2 = finrank ℝ E)
  {e : OrthonormalBasis (Fin 4) ℝ E} (he : e.toBasis.orientation = o)
include he

/-- *The wedge density in a positive frame*: for a symmetric {lean}`B` and a positively oriented
orthonormal basis {lean}`e` in dimension four, the density
$`\star\langle F \land F\rangle = 2 (B(F_{01}, F_{23}) - B(F_{02}, F_{13}) + B(F_{03}, F_{12}))` of
the wedge square of {lean}`F` paired by {lean}`B` is $`\langle F, \star F\rangle`. -/
theorem wedgeDensity_eq_vectorFormInner_vectorFormHodgeStar {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) (F : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    B.wedgeDensity e F = vectorFormInner B 2 F (o.vectorFormHodgeStar hkl F) := by
  rw [wedgeDensity_def, o.vectorFormInner_vectorFormHodgeStar_fin_four hkl he,
    hB.eq (F (ιMulti ℝ 2 ![e 1, e 2])),
    hB.eq (F (ιMulti ℝ 2 ![e 1, e 3])), hB.eq (F (ιMulti ℝ 2 ![e 2, e 3]))]
  ring

/-- *The wedge density through the self-dual splitting*: for a symmetric {lean}`B` and a positively
oriented orthonormal basis in dimension four, $`\star\langle F \land F\rangle = |F^+|^2 - |F^-|^2`.
-/
theorem wedgeDensity_eq_sub {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (F : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    B.wedgeDensity e F =
      vectorFormInner B 2 (o.vectorFormSelfDualPart hkl F) (o.vectorFormSelfDualPart hkl F) -
        vectorFormInner B 2 (o.vectorFormAntiSelfDualPart hkl F)
          (o.vectorFormAntiSelfDualPart hkl F) := by
  rw [o.wedgeDensity_eq_vectorFormInner_vectorFormHodgeStar hkl he hB,
    o.vectorFormInner_vectorFormHodgeStar_right_eq_sub even_two hkl]

/-- *The pointwise Bogomol'nyi inequality in a positive frame*: for a symmetric positive
semidefinite {lean}`B` and a positively oriented orthonormal basis in dimension four,
$`|\star\langle F \land F\rangle| \le |F|^2`. -/
theorem abs_wedgeDensity_le {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hB' : B.IsNonneg) (F : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    |B.wedgeDensity e F| ≤ vectorFormInner B 2 F F := by
  have hkl : 2 + 2 = finrank ℝ E := by rw [(Fact.out : finrank ℝ E = 4)]
  rw [o.wedgeDensity_eq_vectorFormInner_vectorFormHodgeStar hkl he hB]
  exact o.abs_vectorFormInner_vectorFormHodgeStar_le even_two hkl hB' F

/-- *The equality case of the Bogomol'nyi inequality in a positive frame*: for a symmetric positive
definite {lean}`B`, $`|\star\langle F \land F\rangle| = |F|^2` exactly when $`F^+ = 0` or
$`F^- = 0`. -/
theorem abs_wedgeDensity_eq_iff {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hB' : B.toQuadraticMap.PosDef) (F : ⋀[ℝ]^2 E →ₗ[ℝ] V) :
    |B.wedgeDensity e F| = vectorFormInner B 2 F F ↔
      o.vectorFormSelfDualPart hkl F = 0 ∨ o.vectorFormAntiSelfDualPart hkl F = 0 := by
  rw [o.wedgeDensity_eq_vectorFormInner_vectorFormHodgeStar hkl he hB]
  exact o.abs_vectorFormInner_vectorFormHodgeStar_eq_iff even_two hkl hB' F

/-! ### Examples fixing the normalisation -/

/-- The form $`F = X (e^0 \land e^1 + e^2 \land e^3)` is self-dual. -/
theorem vectorFormHodgeStar_smulRight_innerₗ_ιMulti_zero_one_add_ιMulti_two_three_eq_self
    (X : V) :
    o.vectorFormHodgeStar hkl
        ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X) =
      (innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X := by
  rw [vectorFormHodgeStar_smulRight, vectorFormHodgeStar_innerₗ, map_add,
    o.hodgeStar_ιMulti_zero_one hkl he, o.hodgeStar_ιMulti_two_three hkl he, add_comm]

/-- *The self-dual example*: for $`F = X (e^0 \land e^1 + e^2 \land e^3)`,
$`\langle F, \star F\rangle = 2 B(X, X) = |F|^2`. For symmetric {lean}`B` this is the density
$`\star\langle F \land F\rangle`, so the Bogomol'nyi inequality is an equality. -/
theorem vectorFormInner_smulRight_innerₗ_ιMulti_zero_one_add_ιMulti_two_three_vectorFormHodgeStar
    (B : LinearMap.BilinForm ℝ V) (X : V) :
    vectorFormInner B 2
        ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X)
        (o.vectorFormHodgeStar hkl
          ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X)) =
      2 * B X X := by
  rw [o.vectorFormHodgeStar_smulRight_innerₗ_ιMulti_zero_one_add_ιMulti_two_three_eq_self hkl he,
    B.vectorFormInner_smulRight_innerₗ_ιMulti_zero_one_add_ιMulti_two_three e]

/-- *The normalisation is pinned*: for $`F = X (e^0 \land e^1 + e^2 \land e^3)` with $`B(X, X) > 0`,
the all-index sum $`8 (B (F_{01}, F_{23}) - \ldots)`, four times $`\star\langle F \land F\rangle`,
exceeds $`|F|^2`, so with that normalisation the Bogomol'nyi inequality would fail. -/
theorem vectorFormInner_smulRight_innerₗ_ιMulti_zero_one_add_ιMulti_two_three_lt
    {B : LinearMap.BilinForm ℝ V} {X : V} (hX : 0 < B X X) :
    vectorFormInner B 2
        ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X)
        ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X) <
      4 * vectorFormInner B 2
        ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X)
        (o.vectorFormHodgeStar hkl
          ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3])).smulRight X)) := by
  rw [vectorFormInner_smulRight_innerₗ_ιMulti_zero_one_add_ιMulti_two_three_vectorFormHodgeStar
      hkl he,
    B.vectorFormInner_smulRight_innerₗ_ιMulti_zero_one_add_ιMulti_two_three e]
  linarith

/-- For $`F = X e^0 \land e^1`, the self-dual part is
$`F^+ = \tfrac{1}{2} X (e^0 \land e^1 + e^2 \land e^3)`. -/
theorem vectorFormSelfDualPart_smulRight_innerₗ_ιMulti_zero_one (X : V) :
    o.vectorFormSelfDualPart hkl ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1])).smulRight X) =
      (innerₗ (⋀[ℝ]^2 E)
        ((2⁻¹ : ℝ) • (ιMulti ℝ 2 ![e 0, e 1] + ιMulti ℝ 2 ![e 2, e 3]))).smulRight X := by
  rw [vectorFormSelfDualPart_smulRight_innerₗ, o.hodgeStar_ιMulti_zero_one hkl he]

/-- For $`F = X e^0 \land e^1`, the anti-self-dual part is
$`F^- = \tfrac{1}{2} X (e^0 \land e^1 - e^2 \land e^3)`. -/
theorem vectorFormAntiSelfDualPart_smulRight_innerₗ_ιMulti_zero_one (X : V) :
    o.vectorFormAntiSelfDualPart hkl ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1])).smulRight X) =
      (innerₗ (⋀[ℝ]^2 E)
        ((2⁻¹ : ℝ) • (ιMulti ℝ 2 ![e 0, e 1] - ιMulti ℝ 2 ![e 2, e 3]))).smulRight X := by
  rw [vectorFormAntiSelfDualPart_smulRight_innerₗ, o.hodgeStar_ιMulti_zero_one hkl he]

/-- *The strict example*: for $`F = X e^0 \land e^1`, $`\langle F, \star F\rangle = 0`. For
symmetric {lean}`B` this is the density $`\star\langle F \land F\rangle`, so when $`B(X, X) > 0` the
Bogomol'nyi inequality $`|\star\langle F \land F\rangle| \le |F|^2 = B(X, X)` is strict. -/
theorem vectorFormInner_smulRight_innerₗ_ιMulti_zero_one_vectorFormHodgeStar
    (B : LinearMap.BilinForm ℝ V) (X : V) :
    vectorFormInner B 2 ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1])).smulRight X)
        (o.vectorFormHodgeStar hkl
          ((innerₗ (⋀[ℝ]^2 E) (ιMulti ℝ 2 ![e 0, e 1])).smulRight X)) = 0 := by
  rw [vectorFormInner_smulRight_innerₗ_vectorFormHodgeStar_smulRight_innerₗ,
    o.hodgeStar_ιMulti_zero_one hkl he, inner_ιMulti_two]
  simp [e.inner_eq_ite]

end Orientation

/-! ### The adjoint action of a structure group -/

namespace TauCeti.CompactMatrixStructureGroup

open LinearMap.BilinForm

variable {n : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n) {k : ℕ}

/-- *$`\operatorname{Ad}(g)` preserves the pairing of $`\mathfrak{g}`-valued forms*: for {lean}`g`
in a compact matrix structure group,
$`\langle \operatorname{Ad}(g) F, \operatorname{Ad}(g) G\rangle = \langle F, G\rangle`. Together
with {name}`Orientation.vectorFormSelfDualPart_comp`, $`\operatorname{Ad}(g)` commutes with the
Hodge star and the self-dual splitting and preserves $`|F^+|` and $`|F^-|`. -/
theorem vectorFormInner_matrixAdjointRepresentation_comp (g : S.group)
    (F G : ⋀[ℝ]^k E →ₗ[ℝ] S.group.matrixLieAlgebra) :
    vectorFormInner S.innerForm k (S.group.matrixAdjointRepresentation g ∘ₗ F)
        (S.group.matrixAdjointRepresentation g ∘ₗ G) =
      vectorFormInner S.innerForm k F G := by
  have hAd : S.innerForm.compl₁₂ (S.group.matrixAdjointRepresentation g)
      (S.group.matrixAdjointRepresentation g) = S.innerForm :=
    LinearMap.ext fun X ↦ LinearMap.ext fun Y ↦ S.innerForm_matrixAdjointRepresentation g X Y
  rw [vectorFormInner_comp_comp, hAd]

end TauCeti.CompactMatrixStructureGroup
