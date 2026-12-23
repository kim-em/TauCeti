/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Smoothing
import TauCeti.Analysis.Pseudodifferential.Manifold.AsymptoticSum
import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.SymbolQuantization
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Parametrices of elliptic operators on a manifold

Let $`P` be a classical pseudodifferential operator of order $`m` on a manifold $`M` modelled on
$`\mathbb{R}^n` ({name}`TauCeti.classicalPseudodifferentialOperators`). A *parametrix* of $`P` is an
operator $`Q` inverting $`P` modulo the operators of order $`-\infty`
({name}`TauCeti.smoothingPseudodifferentialOperators`): $`Q \circ P - 1` and $`P \circ Q - 1` have
order $`-\infty`. This file proves two facts on which the construction of a parametrix of an
elliptic operator rests, and constructs parametrices of properly supported elliptic operators on a
σ-compact manifold, for instance of every elliptic operator on a compact one. Conversely, an
operator with a parametrix is elliptic, so on a σ-compact manifold the elliptic operators of order
$`m` are exactly those invertible modulo operators of order $`-\infty`.

*Left and right parametrices agree.* If $`L` is a left parametrix and $`R` a right parametrix of
$`P`, both classical pseudodifferential operators, then $`L - R` has order $`-\infty`
({forward}`TauCeti.sub_mem_smoothingPseudodifferentialOperators_of_comp_sub_id`), because

$`L - R = (L \circ P - 1) \circ R - L \circ (P \circ R - 1)`

and the operators of order $`-\infty` form a two-sided ideal
({name}`TauCeti.comp_mem_smoothingPseudodifferentialOperators_of_left`,
{name}`TauCeti.comp_mem_smoothingPseudodifferentialOperators_of_right`). Consequently each of them
is a two-sided parametrix
({forward}`TauCeti.comp_left_sub_id_mem_smoothingPseudodifferentialOperators`,
{forward}`TauCeti.right_comp_sub_id_mem_smoothingPseudodifferentialOperators`), and a parametrix is
unique modulo order $`-\infty`. So a parametrix may be built one side at a time.

*The inverse principal symbol is quantized.* If $`P` is elliptic at every point of a compact set
$`K` ({name}`TauCeti.IsClassicalEllipticAt`), there is a classical pseudodifferential operator
$`Q_0` of order $`-m`, elliptic over $`K`, whose principal symbol is $`\sigma_m(P)(x, \xi)^{-1}` for
$`x \in K` ({forward}`IsCompact.exists_classicalPrincipalSymbol_eq_inv`). It quantizes the cut-off
inverse $`\sigma(x) \sigma_m(P)(x, \xi)^{-1}`
({name}`TauCeti.mul_inv_mem_homogeneousCotangentSymbols`) for a smooth cutoff $`\sigma` equal to
$`1` near $`K` and supported where $`P` is elliptic. On a σ-compact manifold every smooth
homogeneous function on the cotangent bundle is a principal symbol
({name}`TauCeti.classicalPrincipalSymbolLinearMap_surjective`), so an elliptic $`P` has an elliptic
$`Q_0` with $`\sigma_{-m}(Q_0) = \sigma_m(P)^{-1}` everywhere
({forward}`TauCeti.IsClassicalElliptic.exists_classicalPrincipalSymbol_eq_inv`). This $`Q_0` is the
first approximation to a parametrix: the principal symbols of $`P \circ Q_0` and $`Q_0 \circ P` are
$`\sigma_m(P) \sigma_{-m}(Q_0) = 1` at nonzero covectors, so these compositions differ from the
identity by operators of order $`-1` ({name}`TauCeti.classicalPrincipalSymbol_comp`,
{name}`TauCeti.classicalPrincipalSymbol_id`).

*Parametrices modulo order $`-\infty`.* With $`R = 1 - P Q_0` and $`L = 1 - Q_0 P`, both of order
$`-1`, the full Neumann series $`\sum_k R^k` has an asymptotic sum $`S` of order $`0` on a σ-compact
manifold, with $`(1 - R) S - 1` of order $`-\infty`
({name}`TauCeti.exists_one_sub_mul_sub_one_mem_smoothingPseudodifferentialOperators`). Then $`Q_0 S`
is a right parametrix of $`P`; in the same way a left parametrix is obtained from $`Q_0 P = 1 - L`,
and since left and right parametrices agree, $`Q_0 S` is a two-sided parametrix of $`P`
({forward}`TauCeti.IsClassicalElliptic.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators`);
on a compact manifold every operator is properly supported
({name}`TauCeti.isProperlySupported_of_compactSpace`). It is unique modulo operators of order
$`-\infty`
({forward}`TauCeti.comp_sub_id_mem_and_comp_sub_id_mem_iff_sub_mem_smoothingPseudodifferentialOperators`).
In particular, on a compact manifold an elliptic $`P` of order $`m` has, for every
$`N : \mathbb{N}`, an operator $`Q` of order $`-m` with $`P \circ Q - 1` and $`Q \circ P - 1` of
order $`-N`
({forward}`TauCeti.IsClassicalElliptic.exists_comp_sub_id_mem_classicalPseudodifferentialOperators`).
Operators of negative order are compact between Sobolev spaces of a compact manifold, so these
parametrices are what makes an elliptic operator Fredholm.

*The converse.* If $`Q` has order $`-m` and $`P \circ Q - 1` has order $`-1`, the principal symbols
satisfy $`\sigma_m(P) \sigma_{-m}(Q) = 1` at nonzero covectors
({forward}`TauCeti.classicalPrincipalSymbol_mul_classicalPrincipalSymbol_of_comp_sub_id_mem`), so
both $`P` and $`Q` are elliptic and $`\sigma_{-m}(Q) = \sigma_m(P)^{-1}`. In particular, on a
σ-compact manifold $`P` is elliptic exactly when it has a two-sided parametrix modulo operators of
order $`-\infty`
({forward}`TauCeti.isClassicalElliptic_iff_exists_comp_sub_id_mem_smoothingPseudodifferentialOperators`).

## Main results

* {forward}`TauCeti.sub_mem_smoothingPseudodifferentialOperators_of_comp_sub_id`: a left and a right
  parametrix of the same operator differ by an operator of order $`-\infty`.
* {forward}`TauCeti.comp_left_sub_id_mem_smoothingPseudodifferentialOperators`,
  {forward}`TauCeti.right_comp_sub_id_mem_smoothingPseudodifferentialOperators`: if an operator has
  both a left parametrix and a right parametrix, each of them is a two-sided parametrix.
* {forward}`IsCompact.exists_classicalPrincipalSymbol_eq_inv`: an operator of order $`m` elliptic
  over a compact set $`K` has an operator of order $`-m` elliptic over $`K` with the inverse
  principal symbol over $`K`.
* {forward}`TauCeti.IsClassicalElliptic.exists_classicalPrincipalSymbol_eq_inv`: on a σ-compact
  manifold, an elliptic operator of order $`m` has an elliptic operator of order $`-m` with the
  inverse principal symbol.
* {forward}`TauCeti.IsClassicalElliptic.exists_comp_sub_id_mem_classicalPseudodifferentialOperators`:
  an elliptic classical pseudodifferential operator of order $`m` on a compact manifold has, for
  every $`N : \mathbb{N}`, a two-sided parametrix of order $`-m` modulo operators of order $`-N`.
* {forward}`TauCeti.IsClassicalElliptic.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators`:
  a properly supported elliptic operator of order $`m` on a σ-compact manifold, for instance any
  elliptic operator on a compact manifold, has a two-sided parametrix of order $`-m` modulo
  operators of order $`-\infty`.
* {forward}`TauCeti.comp_sub_id_mem_and_comp_sub_id_mem_iff_sub_mem_smoothingPseudodifferentialOperators`:
  parametrices modulo operators of order $`-\infty` are unique modulo operators of order $`-\infty`.
* {forward}`TauCeti.classicalPrincipalSymbol_eq_inv_of_comp_sub_id_mem`,
  {forward}`TauCeti.isClassicalElliptic_left_of_comp_sub_id_mem`,
  {forward}`TauCeti.isClassicalElliptic_right_of_comp_sub_id_mem`: if $`P \circ Q - 1` has order
  $`-1`, then $`P` and $`Q` are elliptic with inverse principal symbols.
* {forward}`TauCeti.IsClassicalElliptic.comp`: compositions of elliptic operators are elliptic.
* {forward}`TauCeti.isClassicalElliptic_iff_exists_comp_sub_id_mem_smoothingPseudodifferentialOperators`:
  on a σ-compact manifold, ellipticity is invertibility modulo operators of order $`-\infty`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1 (parametrices
  of elliptic operators, and the discussion after Definition 18.1.20).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §4,
  (4.1)–(4.6).
* R. Melrose, _Introduction to Microlocal Analysis_, §5.3.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
  {P Q L R : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-! ### Left and right parametrices -/

section LeftRight

variable {m' m'' : ℝ} (hL : L ∈ classicalPseudodifferentialOperators m')
  (hR : R ∈ classicalPseudodifferentialOperators m'')
  (hLP : L ∘ₗ P - LinearMap.id ∈ smoothingPseudodifferentialOperators)
  (hPR : P ∘ₗ R - LinearMap.id ∈ smoothingPseudodifferentialOperators)

include hL hR hLP hPR

/-- *Left and right parametrices agree modulo order $`-\infty`.* If {lean}`L` and {lean}`R` are
classical pseudodifferential operators such that $`L \circ P - 1` and $`P \circ R - 1` have order
$`-\infty`, then $`L - R` has order $`-\infty`, since
$`L - R = (L \circ P - 1) \circ R - L \circ (P \circ R - 1)`. No hypothesis on {lean}`P` is needed.
-/
theorem sub_mem_smoothingPseudodifferentialOperators_of_comp_sub_id :
    L - R ∈ smoothingPseudodifferentialOperators := by
  have h : L - R = (L ∘ₗ P - LinearMap.id) ∘ₗ R - L ∘ₗ (P ∘ₗ R - LinearMap.id) := by
    ext u : 1
    simp
  rw [h]
  exact sub_mem (comp_mem_smoothingPseudodifferentialOperators_of_left hLP hR)
    (comp_mem_smoothingPseudodifferentialOperators_of_right hL hPR)

/-- *A right parametrix is a left parametrix.* If {lean}`P` is a classical pseudodifferential
operator with a left parametrix {lean}`L` and a right parametrix {lean}`R`, then $`R \circ P - 1`
has order $`-\infty`. -/
theorem right_comp_sub_id_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    R ∘ₗ P - LinearMap.id ∈ smoothingPseudodifferentialOperators := by
  have h : R ∘ₗ P - LinearMap.id = (L ∘ₗ P - LinearMap.id) - (L - R) ∘ₗ P := by
    ext u : 1
    simp
  rw [h]
  exact sub_mem hLP (comp_mem_smoothingPseudodifferentialOperators_of_left
    (sub_mem_smoothingPseudodifferentialOperators_of_comp_sub_id hL hR hLP hPR) hP)

/-- *A left parametrix is a right parametrix.* If {lean}`P` is a classical pseudodifferential
operator with a left parametrix {lean}`L` and a right parametrix {lean}`R`, then $`P \circ L - 1`
has order $`-\infty`. -/
theorem comp_left_sub_id_mem_smoothingPseudodifferentialOperators
    (hP : P ∈ classicalPseudodifferentialOperators m) :
    P ∘ₗ L - LinearMap.id ∈ smoothingPseudodifferentialOperators := by
  have h : P ∘ₗ L - LinearMap.id = (P ∘ₗ R - LinearMap.id) + P ∘ₗ (L - R) := by
    ext u : 1
    simp
  rw [h]
  exact add_mem hPR (comp_mem_smoothingPseudodifferentialOperators_of_right hP
    (sub_mem_smoothingPseudodifferentialOperators_of_comp_sub_id hL hR hLP hPR))

end LeftRight

/-! ### The inverse principal symbol -/

/-- *Quantizing the inverse principal symbol over a compact set.* Let {lean}`P` be a classical
pseudodifferential operator of order {lean}`m` which is elliptic at every point of a compact set
{lean}`K`. Then there is a classical pseudodifferential operator $`Q` of order $`-m`, elliptic at
every point of {lean}`K`, whose principal symbol is the inverse of that of {lean}`P` over {lean}`K`:
$`\sigma_{-m}(Q)(x, \xi) = \sigma_m(P)(x, \xi)^{-1}` for $`x \in K` and every covector
$`\xi \in T^*_x M`.

The operator $`Q` quantizes $`\sigma(x) \sigma_m(P)(x, \xi)^{-1}` for a smooth cutoff $`\sigma`
equal to $`1` near {lean}`K` and supported in the open set where {lean}`P` is elliptic. -/
theorem _root_.IsCompact.exists_classicalPrincipalSymbol_eq_inv {K : Set M} (hK : IsCompact K)
    (hP : ∀ x ∈ K, IsClassicalEllipticAt m P x) :
    ∃ Q ∈ classicalPseudodifferentialOperators (-m), (∀ x ∈ K, IsClassicalEllipticAt (-m) Q x) ∧
      ∀ x ∈ K, ∀ ξ, classicalPrincipalSymbol (-m) Q x ξ = (classicalPrincipalSymbol m P x ξ)⁻¹ := by
  obtain ⟨σ, hσ, hσK, hσc, hσW, -⟩ := hK.exists_contMDiff_one_nhds_tsupport_subset
    𝓘(ℝ, CoordinateSpace n) (isOpen_setOf_isClassicalEllipticAt m P) hP
  obtain ⟨Q, hQ, hQs⟩ := exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_eq
    (mul_inv_mem_homogeneousCotangentSymbols
      classicalPrincipalSymbol_mem_homogeneousCotangentSymbols hσ
      fun x hx ξ hξ ↦ isClassicalEllipticAt_iff.1 (hσW hx) ξ hξ) hσc
    fun x hx ↦ funext fun ξ ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
  have hQK (x : M) (hx : x ∈ K) (ξ) :
      classicalPrincipalSymbol (-m) Q x ξ = (classicalPrincipalSymbol m P x ξ)⁻¹ := by
    simp [hQs, hσK.self_of_nhdsSet x hx]
  refine ⟨Q, hQ, fun x hx ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_, hQK⟩
  rw [hQK x hx]
  exact inv_ne_zero (isClassicalEllipticAt_iff.1 (hP x hx) ξ hξ)

/-- *Quantizing the inverse principal symbol.* On a σ-compact manifold, for instance a compact one,
an elliptic classical pseudodifferential operator {lean}`P` of order {lean}`m` has an elliptic
classical pseudodifferential operator $`Q` of order $`-m` whose principal symbol is the inverse of
that of {lean}`P`: $`\sigma_{-m}(Q)(x, \xi) = \sigma_m(P)(x, \xi)^{-1}` for every covector
$`\xi \in T^*_x M`. -/
theorem IsClassicalElliptic.exists_classicalPrincipalSymbol_eq_inv [SigmaCompactSpace M]
    (hP : IsClassicalElliptic m P) :
    ∃ Q ∈ classicalPseudodifferentialOperators (-m), IsClassicalElliptic (-m) Q ∧
      ∀ x ξ, classicalPrincipalSymbol (-m) Q x ξ = (classicalPrincipalSymbol m P x ξ)⁻¹ := by
  obtain ⟨⟨Q, hQ⟩, hQs⟩ := classicalPrincipalSymbolLinearMap_surjective (n := n) (M := M) (m := -m)
    ⟨_, hP.inv_classicalPrincipalSymbol_mem_homogeneousCotangentSymbols⟩
  have hσ (x : M) (ξ) :
      classicalPrincipalSymbol (-m) Q x ξ = (classicalPrincipalSymbol m P x ξ)⁻¹ :=
    by simpa using congrFun (congrFun (congrArg Subtype.val hQs) x) ξ
  refine ⟨Q, hQ, isClassicalElliptic_iff.2 fun x ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_, hσ⟩
  rw [hσ]
  exact inv_ne_zero (isClassicalEllipticAt_iff.1 (isClassicalElliptic_iff.1 hP x) ξ hξ)

/-! ### Inverting the principal symbol modulo order $`-1` -/

/-- *Inverting the principal symbol.* On a σ-compact manifold, a properly supported elliptic
operator {lean}`P` of order {lean}`m` has an inverse modulo operators of order $`-1`: an operator
$`Q` of order $`-m` with principal symbol $`\sigma_m(P)^{-1}`. -/
private theorem IsClassicalElliptic.exists_comp_sub_id_mem_neg_one [SigmaCompactSpace M]
    (hPe : IsClassicalElliptic m P) (hPs : IsProperlySupported P) :
    ∃ Q ∈ classicalPseudodifferentialOperators (-m),
      P ∘ₗ Q - LinearMap.id ∈ classicalPseudodifferentialOperators (-1) ∧
      Q ∘ₗ P - LinearMap.id ∈ classicalPseudodifferentialOperators (-1) := by
  have hP := hPe.mem_of_isProperlySupported hPs
  have hPe' (x : M) (ξ) (hξ : ξ ≠ 0) : classicalPrincipalSymbol m P x ξ ≠ 0 :=
    isClassicalEllipticAt_iff.1 (isClassicalElliptic_iff.1 hPe x) ξ hξ
  obtain ⟨Q, hQ, -, hσQ⟩ := hPe.exists_classicalPrincipalSymbol_eq_inv
  -- Both products have principal symbol `σ_m(P) σ_m(P)⁻¹ = 1`, that of the identity.
  have key (A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) (hA : A ∈ classicalPseudodifferentialOperators 0)
      (hσA : ∀ x ξ, classicalPrincipalSymbol 0 A x ξ =
        classicalPrincipalSymbol m P x ξ * (classicalPrincipalSymbol m P x ξ)⁻¹) :
      A - LinearMap.id ∈ classicalPseudodifferentialOperators (-1) := by
    rw [show (-1 : ℝ) = 0 - 1 by norm_num]
    refine sub_mem_classicalPseudodifferentialOperators_of_classicalPrincipalSymbol_eq hA
      id_mem_classicalPseudodifferentialOperators fun x ξ ↦ ?_
    rw [hσA]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · rw [mul_inv_cancel₀ (hPe' x ξ hξ), classicalPrincipalSymbol_id x hξ]
  refine ⟨Q, hQ, key _ ?_ fun x ξ ↦ ?_, key _ ?_ fun x ξ ↦ ?_⟩
  · simpa using comp_mem_classicalPseudodifferentialOperators hP hQ
  · have h := classicalPrincipalSymbol_comp hP hQ x ξ
    rwa [add_neg_cancel, hσQ] at h
  · simpa using comp_mem_classicalPseudodifferentialOperators hQ hP
  · have h := classicalPrincipalSymbol_comp hQ hP x ξ
    rwa [neg_add_cancel, hσQ, mul_comm] at h

/-! ### The principal symbol of a parametrix -/

section PrincipalSymbol

variable (hP : P ∈ classicalPseudodifferentialOperators m)
  (hQ : Q ∈ classicalPseudodifferentialOperators (-m))
  (hPQ : P ∘ₗ Q - LinearMap.id ∈ classicalPseudodifferentialOperators (-1))

include hP hQ hPQ

/-- *The principal symbols of an operator and of a right parametrix are inverse.* If {lean}`P` has
order {lean}`m`, {lean}`Q` has order $`-m` and $`P \circ Q - 1` has order $`-1`, then
$`\sigma_m(P)(x, \xi) \sigma_{-m}(Q)(x, \xi) = 1` at every nonzero covector $`\xi \in T^*_x M`. -/
theorem classicalPrincipalSymbol_mul_classicalPrincipalSymbol_of_comp_sub_id_mem {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    classicalPrincipalSymbol m P x ξ * classicalPrincipalSymbol (-m) Q x ξ = 1 := by
  have h : P ∘ₗ Q = LinearMap.id + (P ∘ₗ Q - LinearMap.id) := by abel
  rw [← classicalPrincipalSymbol_comp hP hQ, add_neg_cancel, h,
    classicalPrincipalSymbol_add_of_mem_sub_one (by simpa using hPQ),
    classicalPrincipalSymbol_id x hξ]

/-- *The principal symbol of a right parametrix.* If {lean}`P` has order {lean}`m`, {lean}`Q` has
order $`-m` and $`P \circ Q - 1` has order $`-1`, then
$`\sigma_{-m}(Q)(x, \xi) = \sigma_m(P)(x, \xi)^{-1}` for every covector {lean}`ξ`. At $`\xi = 0`
both sides vanish. -/
theorem classicalPrincipalSymbol_eq_inv_of_comp_sub_id_mem (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol (-m) Q x ξ = (classicalPrincipalSymbol m P x ξ)⁻¹ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · exact eq_inv_of_mul_eq_one_right
      (classicalPrincipalSymbol_mul_classicalPrincipalSymbol_of_comp_sub_id_mem hP hQ hPQ hξ)

/-- *An operator with a right parametrix is elliptic.* If {lean}`P` has order {lean}`m` and there is
an operator {lean}`Q` of order $`-m` such that $`P \circ Q - 1` has order $`-1`, then {lean}`P` is
elliptic. -/
theorem isClassicalElliptic_left_of_comp_sub_id_mem : IsClassicalElliptic m P :=
  isClassicalElliptic_iff.2 fun _ ↦ isClassicalEllipticAt_iff.2 fun _ hξ ↦
    left_ne_zero_of_mul_eq_one
      (classicalPrincipalSymbol_mul_classicalPrincipalSymbol_of_comp_sub_id_mem hP hQ hPQ hξ)

/-- *A right parametrix is elliptic.* If {lean}`P` has order {lean}`m` and {lean}`Q` is an operator
of order $`-m` such that $`P \circ Q - 1` has order $`-1`, then {lean}`Q` is elliptic. -/
theorem isClassicalElliptic_right_of_comp_sub_id_mem : IsClassicalElliptic (-m) Q :=
  isClassicalElliptic_iff.2 fun _ ↦ isClassicalEllipticAt_iff.2 fun _ hξ ↦
    right_ne_zero_of_mul_eq_one
      (classicalPrincipalSymbol_mul_classicalPrincipalSymbol_of_comp_sub_id_mem hP hQ hPQ hξ)

end PrincipalSymbol

/-- *Compositions of elliptic operators are elliptic.* If {lean}`P` is an elliptic classical
pseudodifferential operator of order {lean}`m'` and {lean}`Q` one of order {lean}`m`, then
$`P \circ Q` is elliptic of order $`m' + m`: its principal symbol is the product of theirs
({name}`TauCeti.classicalPrincipalSymbol_comp`). -/
theorem IsClassicalElliptic.comp {m' : ℝ} (hP : P ∈ classicalPseudodifferentialOperators m')
    (hQ : Q ∈ classicalPseudodifferentialOperators m) (hPe : IsClassicalElliptic m' P)
    (hQe : IsClassicalElliptic m Q) : IsClassicalElliptic (m' + m) (P ∘ₗ Q) :=
  isClassicalElliptic_iff.2 fun x ↦ isClassicalEllipticAt_iff.2 fun ξ hξ ↦ by
    rw [classicalPrincipalSymbol_comp hP hQ]
    exact mul_ne_zero (isClassicalEllipticAt_iff.1 (isClassicalElliptic_iff.1 hPe x) ξ hξ)
      (isClassicalEllipticAt_iff.1 (isClassicalElliptic_iff.1 hQe x) ξ hξ)

/-! ### Parametrices modulo operators of order $`-\infty` -/

/-- *Parametrices of elliptic operators.* On a σ-compact manifold {lean}`M`, let {lean}`P` be a
properly supported elliptic operator of order {lean}`m`: its principal symbol of order {lean}`m`
vanishes at no nonzero covector (so {lean}`P` is a classical pseudodifferential operator of order
{lean}`m`, {name}`TauCeti.IsClassicalElliptic.mem_of_isProperlySupported`). Then there is a
classical pseudodifferential operator $`Q` of order $`-m` that inverts {lean}`P` modulo operators of
order $`-\infty` on both sides: $`P \circ Q - 1` and $`Q \circ P - 1` have order $`-\infty`.

The parametrix $`Q` is unique modulo operators of order $`-\infty`
({forward}`TauCeti.comp_sub_id_mem_and_comp_sub_id_mem_iff_sub_mem_smoothingPseudodifferentialOperators`),
elliptic of order $`-m` ({name}`TauCeti.isClassicalElliptic_right_of_comp_sub_id_mem`) and its
principal symbol is $`\sigma_m(P)^{-1}`
({name}`TauCeti.classicalPrincipalSymbol_eq_inv_of_comp_sub_id_mem`). -/
theorem IsClassicalElliptic.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators
    [SigmaCompactSpace M] (hPe : IsClassicalElliptic m P) (hPs : IsProperlySupported P) :
    ∃ Q ∈ classicalPseudodifferentialOperators (-m),
      P ∘ₗ Q - LinearMap.id ∈ smoothingPseudodifferentialOperators ∧
      Q ∘ₗ P - LinearMap.id ∈ smoothingPseudodifferentialOperators := by
  have hP := hPe.mem_of_isProperlySupported hPs
  obtain ⟨Q₀, hQ₀, hPQ₀, hQ₀P⟩ := hPe.exists_comp_sub_id_mem_neg_one hPs
  -- `P Q₀ = 1 - R` and `Q₀ P = 1 - L` with `R`, `L` of order `-1`. The Neumann series inverts
  -- `1 - R` on the right by `S` and `1 - L` on the left by `S'`, modulo order `-∞`.
  obtain ⟨S, hS, hS₁, -⟩ := exists_one_sub_mul_sub_one_mem_smoothingPseudodifferentialOperators
    (R := LinearMap.id - P ∘ₗ Q₀) (by simpa using neg_mem hPQ₀)
  obtain ⟨S', hS', -, hS'₁⟩ := exists_one_sub_mul_sub_one_mem_smoothingPseudodifferentialOperators
    (R := LinearMap.id - Q₀ ∘ₗ P) (by simpa using neg_mem hQ₀P)
  -- So `Q₀ S` is a right parametrix and `S' Q₀` a left parametrix; hence both are two-sided.
  have hR : Q₀ ∘ₗ S ∈ classicalPseudodifferentialOperators (-m) := by
    simpa using comp_mem_classicalPseudodifferentialOperators hQ₀ hS
  have hL : S' ∘ₗ Q₀ ∈ classicalPseudodifferentialOperators (-m) := by
    simpa using comp_mem_classicalPseudodifferentialOperators hS' hQ₀
  have hPR : P ∘ₗ (Q₀ ∘ₗ S) - LinearMap.id ∈ smoothingPseudodifferentialOperators := by
    simpa [Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.comp_assoc] using hS₁
  have hLP : (S' ∘ₗ Q₀) ∘ₗ P - LinearMap.id ∈ smoothingPseudodifferentialOperators := by
    simpa [Module.End.mul_eq_comp, Module.End.one_eq_id, LinearMap.comp_assoc] using hS'₁
  exact ⟨Q₀ ∘ₗ S, hR, hPR,
    right_comp_sub_id_mem_smoothingPseudodifferentialOperators hL hR hLP hPR hP⟩

/-- *Parametrices modulo operators of finite order.* On a compact manifold {lean}`M`, let {lean}`P`
be an elliptic operator of order {lean}`m`. For every $`N : \mathbb{N}` there is a classical
pseudodifferential operator $`Q` of order $`-m` that inverts {lean}`P` modulo operators of order
$`-N` on both sides: $`P \circ Q - 1` and $`Q \circ P - 1` are classical pseudodifferential
operators of order $`-N`. The parametrix of
{name}`TauCeti.IsClassicalElliptic.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators`
does, since every operator on a compact manifold is properly supported. -/
theorem IsClassicalElliptic.exists_comp_sub_id_mem_classicalPseudodifferentialOperators
    [CompactSpace M] (hPe : IsClassicalElliptic m P) (N : ℕ) :
    ∃ Q ∈ classicalPseudodifferentialOperators (-m),
      P ∘ₗ Q - LinearMap.id ∈ classicalPseudodifferentialOperators (-N) ∧
      Q ∘ₗ P - LinearMap.id ∈ classicalPseudodifferentialOperators (-N) :=
  let ⟨Q, hQ, hPQ, hQP⟩ := hPe.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators
    (isProperlySupported_of_compactSpace P)
  ⟨Q, hQ, smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hPQ,
    smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hQP⟩

/-- *Ellipticity is invertibility modulo operators of order $`-\infty`.* On a σ-compact manifold, a
classical pseudodifferential operator {lean}`P` of order {lean}`m` is elliptic exactly when it has a
two-sided parametrix of order $`-m`: an operator $`Q` of order $`-m` with $`P \circ Q - 1` and
$`Q \circ P - 1` of order $`-\infty`. -/
theorem isClassicalElliptic_iff_exists_comp_sub_id_mem_smoothingPseudodifferentialOperators
    [SigmaCompactSpace M] (hP : P ∈ classicalPseudodifferentialOperators m) :
    IsClassicalElliptic m P ↔ ∃ Q ∈ classicalPseudodifferentialOperators (-m),
      P ∘ₗ Q - LinearMap.id ∈ smoothingPseudodifferentialOperators ∧
      Q ∘ₗ P - LinearMap.id ∈ smoothingPseudodifferentialOperators :=
  ⟨fun hPe ↦ hPe.exists_comp_sub_id_mem_smoothingPseudodifferentialOperators
      (mem_classicalPseudodifferentialOperators_iff.1 hP).1,
    fun ⟨_, hQ, hPQ, _⟩ ↦ isClassicalElliptic_left_of_comp_sub_id_mem hP hQ
      (smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators _ hPQ)⟩

/-- *Parametrices are unique modulo operators of order $`-\infty`.* Let {lean}`Q` be a two-sided
parametrix of a classical pseudodifferential operator {lean}`P` modulo operators of order
$`-\infty`. A classical pseudodifferential operator {lean}`Q'` is also a two-sided parametrix of
{lean}`P` exactly when $`Q' - Q` has order $`-\infty`. -/
theorem comp_sub_id_mem_and_comp_sub_id_mem_iff_sub_mem_smoothingPseudodifferentialOperators
    {m' m'' : ℝ} {Q' : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hP : P ∈ classicalPseudodifferentialOperators m)
    (hQ : Q ∈ classicalPseudodifferentialOperators m')
    (hQ' : Q' ∈ classicalPseudodifferentialOperators m'')
    (hPQ : P ∘ₗ Q - LinearMap.id ∈ smoothingPseudodifferentialOperators)
    (hQP : Q ∘ₗ P - LinearMap.id ∈ smoothingPseudodifferentialOperators) :
    (P ∘ₗ Q' - LinearMap.id ∈ smoothingPseudodifferentialOperators ∧
      Q' ∘ₗ P - LinearMap.id ∈ smoothingPseudodifferentialOperators) ↔
      Q' - Q ∈ smoothingPseudodifferentialOperators := by
  refine ⟨fun ⟨_, hQ'P⟩ ↦
    sub_mem_smoothingPseudodifferentialOperators_of_comp_sub_id hQ' hQ hQ'P hPQ, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [show P ∘ₗ Q' - LinearMap.id = (P ∘ₗ Q - LinearMap.id) + P ∘ₗ (Q' - Q) by
      ext u : 1; simp]
    exact add_mem hPQ (comp_mem_smoothingPseudodifferentialOperators_of_right hP h)
  · rw [show Q' ∘ₗ P - LinearMap.id = (Q ∘ₗ P - LinearMap.id) + (Q' - Q) ∘ₗ P by
      ext u : 1; simp]
    exact add_mem hQP (comp_mem_smoothingPseudodifferentialOperators_of_left h hP)

end TauCeti
