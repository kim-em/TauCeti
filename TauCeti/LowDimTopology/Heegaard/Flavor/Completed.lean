/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Monomial.CompletedHomology
public import TauCeti.LowDimTopology.Heegaard.Flavor.Tower
import TauCeti.RingTheory.PowerSeries.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The completed minus complex of a Heegaard diagram over $`\mathbb{F}_2[[U]]`

Let $`H` be a Heegaard diagram, given by its region incidence data
{name}`TauCeti.HeegaardRegionSystem`. Its combinatorial minus complex $`\mathit{CF}^-`
({name}`TauCeti.HeegaardRegionSystem.minusDifferential`) is the free $`\mathbb{F}_2[U]`-module on
the generators, with coefficients
$`\operatorname{minusCoefficient}_H(\chi, x, y) \in \mathbb{F}_2[U]`. Comparisons of Heegaard Floer
homology with lattice homology and with the link surgery complexes of Manolescu and Ozsváth are
stated over the power series ring $`\mathbb{F}_2[[U]]`, for the *completed* minus complex, which
this file constructs.

A completed chain is a function $`c \colon x \mapsto c(x) \in \mathbb{F}_2[[U]]` on the generators,
and the completed differential ({forward}`TauCeti.HeegaardRegionSystem.completedMinusDifferential`)
has the same coefficients:

$`(\hat{\partial} c)(y) = \sum_x \langle \partial x, y \rangle \, c(x)`,

the product with the matrix of these coefficients ({name}`Matrix.mulVecLin`).

It extends the minus differential: on polynomial chains read in the completion it is $`\partial`
({forward}`TauCeti.HeegaardRegionSystem.completedMinusDifferential_coe`). It squares to zero exactly
when the minus differential does
({forward}`TauCeti.HeegaardRegionSystem.completedMinusDifferential_comp_self_eq_zero_iff`), and it
vanishes exactly when the minus differential does
({forward}`TauCeti.HeegaardRegionSystem.completedMinusDifferential_eq_zero_iff`).

*Grading.* For a Maslov grading $`\operatorname{gr}`
({name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading`), the chain $`U^k x` has degree
$`\operatorname{gr}(x) - 2 k`, and the completed chains are the direct *product* of their
homogeneous pieces ({name}`TauCeti.completedMonomialEquivPi`), not their direct sum. The completed
differential lowers the degree by one: it commutes with taking homogeneous components, shifting the
degree by $`-1`
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.completedMonomialComponent_sub_one_completedMinusDifferential)}`IsMaslovGrading.completedMonomialComponent_sub_one_completedMinusDifferential`),
and is homogeneous of degree $`-1`
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_completedMinusDifferential)}`IsMaslovGrading.isHomogeneous_completedMinusDifferential`),
both in the namespace {name}`TauCeti.HeegaardRegionSystem`.

*Completed homology.* Only finitely many chains $`U^k x` have a given degree, one for each generator
at most ({name}`TauCeti.HeegaardRegionSystem.finite_setOf_sub_two_mul_eq`). So a homogeneous chain
of $`\mathit{CF}^-` is a boundary exactly when its image is a completed boundary
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.coe_mem_range_completedMinusDifferential_iff)}`IsMaslovGrading.coe_mem_range_completedMinusDifferential_iff`),
and the homology of the completed minus complex is, as an $`\mathbb{F}_2`-vector space, the product
over all degrees $`q` of the degree-$`q` pieces of $`\mathit{HF}^-`
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.completedMinusHomologyEquivPi)}`IsMaslovGrading.completedMinusHomologyEquivPi`):
the degree-$`q` entry of the class of a completed cycle is the class of the polynomial cycle which
is its degree-$`q` component
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.completedMinusHomologyEquivPi_homologyπ)}`IsMaslovGrading.completedMinusHomologyEquivPi_homologyπ`),
and $`U` acts on the product by moving the entry of degree $`q + 2` to degree $`q`
({forward (full := TauCeti.HeegaardRegionSystem.IsMaslovGrading.coe_completedMinusHomologyEquivPi_X_smul)}`IsMaslovGrading.coe_completedMinusHomologyEquivPi_X_smul`).
This is the general comparison {name}`TauCeti.completedMonomialHomologyEquivPi`, which works on the
chain carriers; no equality of the completion of $`\mathit{HF}^-` with the homology of the completed
complex is assumed.

As for $`\mathit{CF}^-` itself, these are counts of domains rather than of holomorphic disks, and
$`\partial^- \circ \partial^- = 0` is a hypothesis.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.completedMinusDifferential`: the differential of the
  completed minus complex over $`\mathbb{F}_2[[U]]`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.completedMinusHomologyEquivPi`: its
  homology as the product of the graded pieces of $`\mathit{HF}^-`.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.completedMinusDifferential_coe`: the completed differential
  extends the minus differential.
* {forward}`TauCeti.HeegaardRegionSystem.completedMinusDifferential_comp_self_eq_zero_iff`:
  $`\hat{\partial} \circ \hat{\partial} = 0` exactly when $`\partial \circ \partial = 0`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.isHomogeneous_completedMinusDifferential`:
  the completed differential has degree $`-1`.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.coe_mem_range_completedMinusDifferential_iff`:
  the completion detects boundaries of homogeneous chains.
* {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.completedMinusHomologyEquivPi_homologyπ`
  and
  {forward}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.coe_completedMinusHomologyEquivPi_X_smul`:
  the product decomposition on classes of cycles and on multiples by $`U`.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §4.1 (the complex $`\mathit{CF}^-`).
* I. Zemke, _The equivalence of lattice and Heegaard Floer homology_,
  [arXiv:2111.14962](https://arxiv.org/abs/2111.14962), §2 (Heegaard Floer and lattice complexes
  over $`\mathbb{F}[[U]]`, completed as direct products over their generators).
-/

public section

open PowerSeries
open scoped Polynomial

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  {H : HeegaardRegionSystem n Point Region Basepoint}
  [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] {χ : Region → ℤ}

/-! ### The completed differential -/

variable (H χ) in
/-- The differential of the completed minus complex: the $`\mathbb{F}_2[[U]]`-linear endomorphism of
the completed chains $`\operatorname{Generator}(H) \to \mathbb{F}_2[[U]]` given by the matrix whose
entry at $`(y, x)` is the coefficient
$`\operatorname{minusCoefficient}_H(\chi, x, y) \in \mathbb{F}_2[U]` of the minus differential, read
as a power series. Its component at $`y` is the sum, over the generators $`x`, of that coefficient
times the component at $`x` ({forward}`completedMinusDifferential_apply`). -/
noncomputable def completedMinusDifferential :
    (H.Generator → (ZMod 2)⟦X⟧) →ₗ[(ZMod 2)⟦X⟧] H.Generator → (ZMod 2)⟦X⟧ :=
  (Matrix.of fun y x => (H.minusCoefficient χ x y : (ZMod 2)⟦X⟧)).mulVecLin

/-- *The components of the completed differential.* The component at {lean}`y` is the sum, over the
generators $`x`, of the coefficient of the minus differential from $`x` to {lean}`y` times the
component at $`x`. -/
@[simp]
theorem completedMinusDifferential_apply (c : H.Generator → (ZMod 2)⟦X⟧) (y : H.Generator) :
    H.completedMinusDifferential χ c y =
      ∑ x, (H.minusCoefficient χ x y : (ZMod 2)⟦X⟧) * c x :=
  (rfl)

/-- *The completed differential extends the minus differential.* On a chain of $`\mathit{CF}^-`,
read in the completion, the completed differential is the minus differential. -/
@[simp]
theorem completedMinusDifferential_coe (p : H.Generator →₀ (ZMod 2)[X]) :
    H.completedMinusDifferential χ (fun x => (p x : (ZMod 2)⟦X⟧)) =
      fun y => (H.minusDifferential χ p y : (ZMod 2)⟦X⟧) := by
  funext y
  rw [completedMinusDifferential_apply, minusDifferential_apply,
    Finsupp.sum_fintype _ _ fun _ => zero_mul _, Polynomial.coe_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Polynomial.coe_mul, mul_comm]

omit [Fintype Point] [DecidableEq Region] [Fintype Region] [Fintype Basepoint] in
/-- Two $`\mathbb{F}_2[[U]]`-linear maps out of the completed chains agree once they agree on the
completed chains supported at a single generator with value $`1`, which are the chains $`x` of
$`\mathit{CF}^-` read in the completion. -/
private theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module (ZMod 2)⟦X⟧ M]
    {f g : (H.Generator → (ZMod 2)⟦X⟧) →ₗ[(ZMod 2)⟦X⟧] M}
    (h : ∀ x, f (fun y => ((Finsupp.single x 1 : H.Generator →₀ (ZMod 2)[X]) y : (ZMod 2)⟦X⟧)) =
      g (fun y => ((Finsupp.single x 1 : H.Generator →₀ (ZMod 2)[X]) y : (ZMod 2)⟦X⟧))) :
    f = g := by
  classical
  refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
  have hx : (fun y => ((Finsupp.single x 1 : H.Generator →₀ (ZMod 2)[X]) y : (ZMod 2)⟦X⟧)) =
      Pi.single x 1 := by
    funext y
    rcases eq_or_ne y x with rfl | hy
    · simp
    · simp [Finsupp.single_eq_of_ne hy, Pi.single_eq_of_ne hy]
  simpa [hx] using h x

/-- *The completed differential vanishes exactly when the minus differential does.* -/
theorem completedMinusDifferential_eq_zero_iff :
    H.completedMinusDifferential χ = 0 ↔ H.minusDifferential χ = 0 := by
  refine ⟨fun h => LinearMap.ext fun p => coe_polynomial_finsupp_injective ?_,
    fun h => linearMap_ext fun x => ?_⟩
  · beta_reduce
    rw [← completedMinusDifferential_coe, h, LinearMap.zero_apply, LinearMap.zero_apply,
      coe_polynomial_finsupp_zero]
  · rw [completedMinusDifferential_coe, h, LinearMap.zero_apply, LinearMap.zero_apply,
      coe_polynomial_finsupp_zero]

/-- *The completed differential squares to zero exactly when the minus differential does.* -/
theorem completedMinusDifferential_comp_self_eq_zero_iff :
    H.completedMinusDifferential χ ∘ₗ H.completedMinusDifferential χ = 0 ↔
      H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0 := by
  refine ⟨fun h => LinearMap.ext fun p => coe_polynomial_finsupp_injective ?_,
    fun h => linearMap_ext fun x => ?_⟩
  · beta_reduce
    have := congr($h (fun x => (p x : (ZMod 2)⟦X⟧)))
    rw [LinearMap.comp_apply, completedMinusDifferential_coe, completedMinusDifferential_coe]
      at this
    rw [LinearMap.comp_apply, this, LinearMap.zero_apply, LinearMap.zero_apply,
      coe_polynomial_finsupp_zero]
  · rw [LinearMap.comp_apply, completedMinusDifferential_coe, completedMinusDifferential_coe,
      ← LinearMap.comp_apply, h, LinearMap.zero_apply, LinearMap.zero_apply,
      coe_polynomial_finsupp_zero]

/-! ### The grading of the completed complex -/

namespace IsMaslovGrading

variable {gr : H.Generator → ℚ}

/-- The completed differential at {lean}`y` is the {name}`finsum` over all generators. -/
private theorem completedMinusDifferential_apply_eq_finsum (c : H.Generator → (ZMod 2)⟦X⟧)
    (y : H.Generator) :
    H.completedMinusDifferential χ c y =
      ∑ᶠ x, (H.minusCoefficient χ x y : (ZMod 2)⟦X⟧) * c x := by
  rw [completedMinusDifferential_apply, finsum_eq_sum_of_fintype]

/-- A term $`U^j` of the coefficient from {lean}`x` to {lean}`y` sends $`U^k x` to $`U^{k + j} y`,
of degree one less. -/
private theorem sub_two_mul_eq_of_coeff_minusCoefficient_ne_zero (h : H.IsMaslovGrading χ gr)
    {x y : H.Generator} (k : ℕ) {j : ℕ} (hj : (H.minusCoefficient χ x y).coeff j ≠ 0) :
    gr y - 2 * ((k + j : ℕ) : ℚ) = gr x - 2 * (k : ℚ) + -1 := by
  have := h.sub_eq_one_sub_two_mul_of_coeff_minusCoefficient_ne_zero hj
  push_cast
  linarith

/-- *The completed differential commutes with homogeneous components*, lowering the degree by one:
for a Maslov grading {lean}`gr`, in which $`U^k x` has degree $`\operatorname{gr}(x) - 2 k`, the
degree-$`(q - 1)` component of the completed differential of {lean}`c` is the completed differential
of the degree-{lean}`q` component of {lean}`c`. -/
theorem completedMonomialComponent_sub_one_completedMinusDifferential
    (h : H.IsMaslovGrading χ gr) (q : ℚ) (c : H.Generator → (ZMod 2)⟦X⟧) :
    completedMonomialComponent (ZMod 2) (fun x k => gr x - 2 * k) (q - 1)
        (H.completedMinusDifferential χ c) =
      H.completedMinusDifferential χ
        (completedMonomialComponent (ZMod 2) (fun x k => gr x - 2 * k) q c) := by
  rw [sub_eq_add_neg]
  exact completedMonomialComponent_add_apply_eq_apply_completedMonomialComponent _
    (H.minusCoefficient χ) (fun _ => Set.toFinite _) completedMinusDifferential_apply_eq_finsum
    (fun _ _ k _ hj => h.sub_two_mul_eq_of_coeff_minusCoefficient_ne_zero k hj) q c

/-- The completed differential commutes with homogeneous components, shifting the degree by $`-1`,
in the form of the hypothesis of {name}`TauCeti.completedMonomialHomologyEquivPi`. -/
private theorem completedMonomialComponent_add_neg_one_completedMinusDifferential
    (h : H.IsMaslovGrading χ gr) (q : ℚ) (c : H.Generator → (ZMod 2)⟦X⟧) :
    completedMonomialComponent (ZMod 2) (fun x k => gr x - 2 * k) (q + -1)
        (H.completedMinusDifferential χ c) =
      H.completedMinusDifferential χ
        (completedMonomialComponent (ZMod 2) (fun x k => gr x - 2 * k) q c) := by
  rw [← sub_eq_add_neg, h.completedMonomialComponent_sub_one_completedMinusDifferential]

/-- *The completed differential has degree $`-1`* for a Maslov grading {lean}`gr`, in which $`U^k x`
has degree $`\operatorname{gr}(x) - 2 k`. -/
theorem isHomogeneous_completedMinusDifferential (h : H.IsMaslovGrading χ gr) :
    LinearMap.IsHomogeneous (H.completedMinusDifferential χ)
      (completedMonomialGradedPiece (ZMod 2) fun x k => gr x - 2 * k)
      (completedMonomialGradedPiece (ZMod 2) fun x k => gr x - 2 * k) (-1) :=
  isHomogeneous_completedMonomialGradedPiece _ (H.minusCoefficient χ) (fun _ => Set.toFinite _)
    completedMinusDifferential_apply_eq_finsum
    fun _ _ k _ hj => h.sub_two_mul_eq_of_coeff_minusCoefficient_ne_zero k hj

/-- *The completed differential detects boundaries.* For a Maslov grading {lean}`gr`, a homogeneous
chain of $`\mathit{CF}^-` is a boundary exactly when, read in the completion, it is a boundary of
the completed differential. -/
theorem coe_mem_range_completedMinusDifferential_iff (h : H.IsMaslovGrading χ gr) {q : ℚ}
    {p : H.Generator →₀ (ZMod 2)[X]} (hp : p ∈ H.minusGradedPiece (ZMod 2) gr q) :
    (fun x => (p x : (ZMod 2)⟦X⟧)) ∈ LinearMap.range (H.completedMinusDifferential χ) ↔
      p ∈ LinearMap.range (H.minusDifferential χ) := by
  rw [minusGradedPiece_eq_monomialGradedPiece] at hp
  exact coe_polynomial_finsupp_mem_range_iff completedMinusDifferential_coe
    h.completedMonomialComponent_add_neg_one_completedMinusDifferential
    (H.finite_setOf_sub_two_mul_eq (gr := gr)) hp

/-! ### The completed homology -/

variable {hd : H.minusDifferential χ ∘ₗ H.minusDifferential χ = 0}

variable (hd) in
/-- *The completed minus homology is the product of the graded pieces of $`\mathit{HF}^-`.* For a
Maslov grading {lean}`gr`, the homology of the completed minus complex over $`\mathbb{F}_2[[U]]` is,
as an $`\mathbb{F}_2`-vector space, the product over all degrees $`q` of the degree-$`q` pieces of
$`\mathit{HF}^-` ({name}`TauCeti.HeegaardRegionSystem.IsMaslovGrading.minusHomologyGrading`). The
degree-$`q` entry of the class of a completed cycle is the class of the cycle of $`\mathit{CF}^-`
which is its degree-$`q` component ({forward}`completedMinusHomologyEquivPi_homologyπ`), and $`U`
moves the entry of degree $`q + 2` to degree $`q`
({forward}`coe_completedMinusHomologyEquivPi_X_smul`). -/
noncomputable def completedMinusHomologyEquivPi (h : H.IsMaslovGrading χ gr) :
    (H.completedMinusDifferential χ).homology
        (completedMinusDifferential_comp_self_eq_zero_iff.mpr hd) ≃ₗ[ZMod 2]
      ∀ q, (h.minusHomologyGrading hd).piece q :=
  completedMonomialHomologyEquivPi completedMinusDifferential_coe
    h.completedMonomialComponent_add_neg_one_completedMinusDifferential
    (H.finite_setOf_sub_two_mul_eq (gr := gr))
    (fun q _ => by
      rw [mem_minusHomologyGrading_piece_iff, minusGradedPiece_eq_monomialGradedPiece]) _

/-- The degree-{lean}`q` entry of the class of a completed cycle {lean}`c` is the class of a cycle
{lean}`z` of $`\mathit{CF}^-` whose image in the completion is the degree-{lean}`q` component of
{lean}`c`. -/
theorem completedMinusHomologyEquivPi_homologyπ (h : H.IsMaslovGrading χ gr)
    {c : H.Generator → (ZMod 2)⟦X⟧} (hc : c ∈ LinearMap.ker (H.completedMinusDifferential χ))
    {q : ℚ} {z : H.Generator →₀ (ZMod 2)[X]} (hz : z ∈ LinearMap.ker (H.minusDifferential χ))
    (hzc : (fun x => (z x : (ZMod 2)⟦X⟧)) =
      completedMonomialComponent (ZMod 2) (fun x k => gr x - 2 * k) q c) :
    (h.completedMinusHomologyEquivPi hd ((H.completedMinusDifferential χ).homologyπ _ ⟨c, hc⟩) q :
        H.minusHomology χ hd) = (H.minusDifferential χ).homologyπ hd ⟨z, hz⟩ :=
  completedMonomialHomologyEquivPi_homologyπ _ _ _ _ _ hc hz hzc

/-- *$`U` moves the entries down two degrees.* The degree-{lean}`q` entry of $`U` times a class of
the completed minus homology is $`U` times the degree-$`(q + 2)` entry of the class. -/
@[simp]
theorem coe_completedMinusHomologyEquivPi_X_smul (h : H.IsMaslovGrading χ gr)
    (y : (H.completedMinusDifferential χ).homology
      (completedMinusDifferential_comp_self_eq_zero_iff.mpr hd)) (q : ℚ) :
    (h.completedMinusHomologyEquivPi hd ((X : (ZMod 2)⟦X⟧) • y) q : H.minusHomology χ hd) =
      (Polynomial.X : (ZMod 2)[X]) •
        (h.completedMinusHomologyEquivPi hd y (q + 2) : H.minusHomology χ hd) :=
  coe_completedMonomialHomologyEquivPi_X_smul _ _ _ _ _ (fun x k => by push_cast; ring) y q

end IsMaslovGrading

end HeegaardRegionSystem

end TauCeti
