/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Dual
public import TauCeti.Algebra.Lie.BracketNorm
public import TauCeti.Algebra.Lie.Coadjoint
public import TauCeti.LinearAlgebra.CrossProduct
public import TauCeti.LinearAlgebra.Matrix.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# The orthogonal Lie algebra $`\operatorname{so}(3)` and the cross product

The skew-symmetric $`3 \times 3` matrices are the matrices of the maps $`v \mapsto u \times v`. The
*hat map* $`u \mapsto \hat{u}` ({name}`TauCeti.crossProductMatrix`, in
{module}`TauCeti.LinearAlgebra.Matrix.CrossProduct`) sends $`u` to the matrix of this map;
{forward_lean}`û` is skew-symmetric, and the commutator of two such matrices is the matrix of the
cross product of their vectors:

$`[\hat{u}, \hat{v}] = \widehat{u \times v}`.

When $`R` has no zero divisors and $`2 \ne 0` in $`R`, the hat map is a linear isomorphism
{forward}`TauCeti.soThreeEquiv` from $`R^3`, with the cross product as its bracket, onto the
orthogonal Lie algebra $`\operatorname{so}(3)`, that is {name}`LieAlgebra.Orthogonal.so` applied to
{lean}`Fin 3` and $`R`. (In characteristic $`2` a skew-symmetric matrix need not have zero
diagonal.) Composing the dot product $`n \mapsto n \cdot (\,\cdot\,)` with this isomorphism
identifies $`R^3` with the dual $`\operatorname{so}(3)^*` ({forward}`TauCeti.soThreeDualEquiv`): a
linear functional on $`\operatorname{so}(3)` is $`\nu_n : \hat{u} \mapsto n \cdot u` for a unique
vector $`n`.

## Coadjoint orbits

Through these identifications the coadjoint action of $`\operatorname{so}(3)` on its dual is the
infinitesimal rotation of $`R^3`:

$`[\hat{\xi}, \nu_n] = \nu_{\xi \times n}`

({forward}`TauCeti.lie_soThreeEquiv_soThreeDualEquiv`). Hence $`\hat{\xi}` stabilizes $`\nu_n`
exactly when $`\xi \times n = 0`. Over a field and for $`n \ne 0` the stabilizer is the line spanned
by $`\hat{n}` ({forward}`TauCeti.lieAnnihilator_soThreeDualEquiv_toSubmodule_eq_span_soThreeEquiv`),
so the algebraic tangent model $`so(3) / so(3)_{\nu}` of the coadjoint orbit through $`\nu_n` has
dimension $`2`, and the orbit derivative $`[\hat{\xi}] \mapsto \nu_{\xi \times n}` maps it onto the
plane $`n^\perp` ({forward}`TauCeti.soThreeDualEquiv_mem_range_coadjointTangentMap_iff`). Over
$`\mathbb{R}`, $`n^\perp` is the tangent plane at $`n` of the sphere of radius $`r = \|n\|` about
the origin; this sphere is the coadjoint orbit of the rotation group $`\operatorname{SO}(3)` through
$`\nu_n`
({name (scope := "TauCeti.Algebra.Lie.Orthogonal.CoadjointOrbit")}`TauCeti.range_specialOrthogonalCoadjointRepresentation_soThreeDualEquiv`,
in {module -checked}`TauCeti.Algebra.Lie.Orthogonal.CoadjointOrbit`).

The Kirillov–Kostant–Souriau form of $`\nu_n` is the triple product

$`\omega_n([\hat{\xi}], [\hat{\eta}]) = n \cdot (\xi \times \eta)`

({forward}`TauCeti.kksForm_soThreeDualEquiv_mk`). Its value on the tangent vectors
$`a = \xi \times n` and $`b = \eta \times n` compares with the area form
$`(n / r) \cdot (a \times b)` of that sphere, with its outward normal, by

$`(n \cdot n)\, \omega_n([\hat{\xi}], [\hat{\eta}]) = n \cdot (a \times b)`

({forward}`TauCeti.dotProduct_self_mul_kksForm_soThreeDualEquiv_mk`). So on the sphere of radius
$`r > 0` the KKS form is $`1 / r` times the area form, and its total KKS area is
$`4\pi r^2 / r = 4\pi r`; that integral is not formalized here.

## The invariant form

Read through the hat map, the dot product is a bilinear form $`B(\hat{u}, \hat{v}) = u \cdot v` on
$`\operatorname{so}(3)` ({forward}`TauCeti.soThreeForm`), with $`B(\hat{u}) = \nu_u`. It is
symmetric, nondegenerate, and invariant, since $`[\hat{\xi}, \nu_n] = \nu_{\xi \times n}`
({forward}`TauCeti.lieInvariant_soThreeForm`). Over $`\mathbb{R}` it is an inner product for which
the bracket has norm $`1` ({forward}`TauCeti.lieBracketNorm_soThreeForm`): Lagrange's identity gives
$`|u \times v| \le |u|\,|v|`, with equality for orthonormal $`u` and $`v`.

## Main definitions

* {forward}`TauCeti.soThreeEquiv` $`R`: the isomorphism $`u \mapsto \hat{u}` from $`R^3` onto
  $`\operatorname{so}(3)`.
* {forward}`TauCeti.soThreeDualEquiv` $`R`: the identification of $`R^3` with
  $`\operatorname{so}(3)^*` by the dot product.
* {forward}`TauCeti.soThreeForm` $`R`: the dot product on $`\operatorname{so}(3)`, read through the
  hat map.

## Main results

* {forward}`TauCeti.lie_soThreeEquiv`: $`[\hat{u}, \hat{v}] = \widehat{u \times v}` in
  $`\operatorname{so}(3)`.
* {forward}`TauCeti.finrank_so_three`: $`\operatorname{so}(3)` has dimension $`3`.
* {forward}`TauCeti.lie_soThreeEquiv_soThreeDualEquiv`: the coadjoint action is the rotation
  $`n \mapsto \xi \times n`.
* {forward}`TauCeti.lieAnnihilator_soThreeDualEquiv_toSubmodule_eq_span_soThreeEquiv`,
  {forward}`TauCeti.lieAnnihilator_soThreeDualEquiv_eq_top_iff`: the coadjoint stabilizers.
* {forward}`TauCeti.finrank_quotient_lieAnnihilator_soThreeDualEquiv`: nonzero coadjoint orbits are
  two-dimensional.
* {forward}`TauCeti.soThreeDualEquiv_mem_range_coadjointTangentMap_iff`: the orbit tangent plane at
  $`\nu_n` is $`n^\perp`.
* {forward}`TauCeti.kksForm_soThreeDualEquiv_mk`,
  {forward}`TauCeti.dotProduct_self_mul_kksForm_soThreeDualEquiv_mk`: the KKS form is the triple
  product, and it is $`1 / \|n\|` times the area form of the sphere.
* {forward}`TauCeti.isSymm_soThreeForm`, {forward}`TauCeti.lieInvariant_soThreeForm`,
  {forward}`TauCeti.separatingLeft_soThreeForm`, {forward}`TauCeti.nondegenerate_soThreeForm`: the
  dot product on $`\operatorname{so}(3)` is a symmetric, invariant, nondegenerate form.
* {forward}`TauCeti.lieBracketNorm_soThreeForm`: for the dot product, the bracket of
  $`\operatorname{so}(3)` has norm $`1`.

## References

* J. E. Marsden and T. S. Ratiu, _Introduction to Mechanics and Symmetry_, second edition, Texts
  in Applied Mathematics 17, Springer, 1999, Chapters 9 and 14 (the hat map and the coadjoint
  orbits of $`\operatorname{SO}(3)`).
* A. A. Kirillov, _Lectures on the Orbit Method_, Graduate Studies in Mathematics 64, AMS, 2004,
  Section 1.2.
-/

public section

open Matrix Module LieAlgebra.Orthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-! ### The hat map onto $`\operatorname{so}(3)` -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The matrix {forward_lean}`û` lies in the orthogonal Lie algebra $`\operatorname{so}(3)`. -/
theorem crossProductMatrix_mem_so (u : Fin 3 → R) : crossProductMatrix R u ∈ so (Fin 3) R :=
  (mem_so _ _ _).mpr (transpose_crossProductMatrix u)

end CommRing

section CharNeTwo

variable (R : Type*) [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]

/-- The hat map $`u \mapsto \hat{u}` as a linear isomorphism from $`R^3` onto the orthogonal Lie
algebra $`\operatorname{so}(3)`. It carries the cross product to the bracket
({forward}`TauCeti.lie_soThreeEquiv`). Since $`2 \ne 0` and {lean}`R` has no zero divisors,
skew-symmetric matrices have zero diagonal, so every element of $`\operatorname{so}(3)` is some
{forward_lean}`û`. -/
def soThreeEquiv : (Fin 3 → R) ≃ₗ[R] so (Fin 3) R where
  toFun u := ⟨crossProductMatrix R u, crossProductMatrix_mem_so u⟩
  map_add' u v := Subtype.ext (map_add _ u v)
  map_smul' c u := Subtype.ext (map_smul _ c u)
  invFun A := ![(A : Matrix (Fin 3) (Fin 3) R) 2 1, (A : Matrix (Fin 3) (Fin 3) R) 0 2,
    (A : Matrix (Fin 3) (Fin 3) R) 1 0]
  left_inv u := by
    ext i
    fin_cases i <;> simp [crossProductMatrix_apply]
  right_inv A := by
    obtain ⟨A, hA⟩ := A
    have h : ∀ i j, A j i = -A i j := fun i j ↦ by
      simpa using congrFun (congrFun ((mem_so _ _ _).mp hA) i) j
    have hd : ∀ i, A i i = 0 := fun i ↦ by
      have h2 : 2 * A i i = 0 := by linear_combination h i i
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    ext i j
    fin_cases i <;> fin_cases j <;> simp [crossProductMatrix_apply, hd, h 0 1, h 0 2, h 1 2]

variable {R}

@[simp]
theorem coe_soThreeEquiv (u : Fin 3 → R) :
    (soThreeEquiv R u : Matrix (Fin 3) (Fin 3) R) = crossProductMatrix R u :=
  (rfl)

/-- The inverse of the hat map reads $`u` off the off-diagonal entries of {forward_lean}`A = û`:
$`u = (A_{21}, A_{02}, A_{10})`. -/
theorem soThreeEquiv_symm_apply (A : so (Fin 3) R) :
    (soThreeEquiv R).symm A = ![(A : Matrix (Fin 3) (Fin 3) R) 2 1,
      (A : Matrix (Fin 3) (Fin 3) R) 0 2, (A : Matrix (Fin 3) (Fin 3) R) 1 0] :=
  (rfl)

/-- The bracket of $`\operatorname{so}(3)` is the cross product:
$`[\hat{u}, \hat{v}] = \widehat{u \times v}`. -/
@[simp]
theorem lie_soThreeEquiv (u v : Fin 3 → R) :
    ⁅soThreeEquiv R u, soThreeEquiv R v⁆ = soThreeEquiv R (u ⨯₃ v) :=
  Subtype.ext (crossProductMatrix_cross u v).symm

/-- The basis $`\hat{e}_0, \hat{e}_1, \hat{e}_2` of $`\operatorname{so}(3)` satisfies
$`[\hat{e}_0, \hat{e}_1] = \hat{e}_2`. -/
theorem lie_soThreeEquiv_single_zero_one :
    ⁅soThreeEquiv R (Pi.single 0 1), soThreeEquiv R (Pi.single 1 1)⁆ =
      soThreeEquiv R (Pi.single 2 1) := by
  rw [lie_soThreeEquiv]
  congr 1
  ext i
  fin_cases i <;> simp [cross_apply]

/-- The basis $`\hat{e}_0, \hat{e}_1, \hat{e}_2` of $`\operatorname{so}(3)` satisfies
$`[\hat{e}_1, \hat{e}_2] = \hat{e}_0`. -/
theorem lie_soThreeEquiv_single_one_two :
    ⁅soThreeEquiv R (Pi.single 1 1), soThreeEquiv R (Pi.single 2 1)⁆ =
      soThreeEquiv R (Pi.single 0 1) := by
  rw [lie_soThreeEquiv]
  congr 1
  ext i
  fin_cases i <;> simp [cross_apply]

/-- The basis $`\hat{e}_0, \hat{e}_1, \hat{e}_2` of $`\operatorname{so}(3)` satisfies
$`[\hat{e}_2, \hat{e}_0] = \hat{e}_1`. -/
theorem lie_soThreeEquiv_single_two_zero :
    ⁅soThreeEquiv R (Pi.single 2 1), soThreeEquiv R (Pi.single 0 1)⁆ =
      soThreeEquiv R (Pi.single 1 1) := by
  rw [lie_soThreeEquiv]
  congr 1
  ext i
  fin_cases i <;> simp [cross_apply]

/-- *$`\operatorname{so}(3)` is not abelian*: $`[\hat{e}_1, \hat{e}_2] = \hat{e}_0 \ne 0`. -/
theorem not_isLieAbelian_so_three : ¬IsLieAbelian (so (Fin 3) R) := fun _ ↦ by
  have : Nontrivial R := nontrivial_of_ne 2 0 two_ne_zero
  have h := lie_soThreeEquiv_single_one_two (R := R)
  rw [trivial_lie_zero, eq_comm, (soThreeEquiv R).map_eq_zero_iff] at h
  simpa using congrFun h 0

/-- The orthogonal Lie algebra $`\operatorname{so}(3)` has dimension $`3`. -/
theorem finrank_so_three : finrank R (so (Fin 3) R) = 3 := by
  have : Nontrivial R := nontrivial_of_ne 2 0 two_ne_zero
  rw [← (soThreeEquiv R).finrank_eq, finrank_fin_fun]

variable (R) in
/-- The dot product identifies $`R^3` with the dual of $`\operatorname{so}(3)`: the vector $`n`
gives the functional $`\nu_n : \hat{u} \mapsto n \cdot u`
({forward}`TauCeti.soThreeDualEquiv_apply_soThreeEquiv`). -/
def soThreeDualEquiv : (Fin 3 → R) ≃ₗ[R] Dual R (so (Fin 3) R) :=
  (dotProductEquiv R (Fin 3)).trans (soThreeEquiv R).symm.dualMap

/-- The functional $`\nu_n` pairs $`A \in so(3)` with $`n \cdot u`, where {forward_lean}`A = û`. -/
theorem soThreeDualEquiv_apply (n : Fin 3 → R) (A : so (Fin 3) R) :
    soThreeDualEquiv R n A = n ⬝ᵥ (soThreeEquiv R).symm A :=
  (rfl)

/-- The functional $`\nu_n` pairs {forward_lean}`û` with {lean}`n ⬝ᵥ u`. -/
@[simp]
theorem soThreeDualEquiv_apply_soThreeEquiv (n u : Fin 3 → R) :
    soThreeDualEquiv R n (soThreeEquiv R u) = n ⬝ᵥ u := by
  simp [soThreeDualEquiv_apply]

/-- The inverse of {name}`soThreeDualEquiv` reads off the vector of a functional {lean}`f` on
$`\operatorname{so}(3)` from its values $`f(\hat{e}_i)` on the hat matrices of the standard basis
vectors $`e_i`. -/
theorem soThreeDualEquiv_symm_apply (f : Dual R (so (Fin 3) R)) :
    (soThreeDualEquiv R).symm f = fun i ↦ f (soThreeEquiv R (Pi.single i 1)) := by
  rw [LinearEquiv.symm_apply_eq]
  refine LinearMap.ext fun A ↦ ?_
  obtain ⟨u, rfl⟩ := (soThreeEquiv R).surjective A
  rw [soThreeDualEquiv_apply_soThreeEquiv]
  conv_lhs => rw [pi_eq_sum_univ' u]
  simp [dotProduct, mul_comm]

end CharNeTwo

/-! ### Coadjoint orbits -/

section Coadjoint

variable {R : Type*} [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]

/-- *The coadjoint action of $`\operatorname{so}(3)` is the infinitesimal rotation of $`R^3`*:
$`[\hat{\xi}, \nu_n] = \nu_{\xi \times n}`. -/
@[simp]
theorem lie_soThreeEquiv_soThreeDualEquiv (ξ n : Fin 3 → R) :
    ⁅soThreeEquiv R ξ, soThreeDualEquiv R n⁆ = soThreeDualEquiv R (ξ ⨯₃ n) := by
  refine LinearMap.ext fun A ↦ ?_
  obtain ⟨η, rfl⟩ := (soThreeEquiv R).surjective A
  rw [Dual.lie_apply, lie_soThreeEquiv, soThreeDualEquiv_apply_soThreeEquiv,
    soThreeDualEquiv_apply_soThreeEquiv, ← cross_anticomm n ξ, neg_dotProduct,
    dotProduct_comm (n ⨯₃ ξ), triple_product_permutation η n ξ]

/-- The element $`\hat{\xi}` stabilizes $`\nu_n` exactly when {lean}`ξ ⨯₃ n = 0`. -/
theorem soThreeEquiv_mem_lieAnnihilator_iff (ξ n : Fin 3 → R) :
    soThreeEquiv R ξ ∈ lieAnnihilator R (so (Fin 3) R) (soThreeDualEquiv R n) ↔ ξ ⨯₃ n = 0 := by
  rw [mem_lieAnnihilator, lie_soThreeEquiv_soThreeDualEquiv, LinearEquiv.map_eq_zero_iff]

/-- The zero functional is the only one stabilized by all of $`\operatorname{so}(3)`. -/
theorem lieAnnihilator_soThreeDualEquiv_eq_top_iff (n : Fin 3 → R) :
    lieAnnihilator R (so (Fin 3) R) (soThreeDualEquiv R n) = ⊤ ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The basis vectors `eᵢ` all stabilize, and `eᵢ ⨯₃ n = 0` for every `i` forces `n = 0`.
    have hmem : ∀ ξ, ξ ⨯₃ n = 0 := fun ξ ↦
      (soThreeEquiv_mem_lieAnnihilator_iff ξ n).mp (h ▸ LieSubalgebra.mem_top _)
    have h0 := hmem ![1, 0, 0]
    have h1 := hmem ![0, 1, 0]
    simp only [cross_apply] at h0 h1
    ext i
    fin_cases i
    · simpa using congrFun h1 2
    · simpa using congrFun h0 2
    · simpa using congrFun h0 1
  · rintro rfl
    refine eq_top_iff.mpr fun A _ ↦ ?_
    obtain ⟨ξ, rfl⟩ := (soThreeEquiv R).surjective A
    exact (soThreeEquiv_mem_lieAnnihilator_iff ξ 0).mpr (map_zero _)

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- *The coadjoint stabilizer of a nonzero $`\nu_n` is the line spanned by $`\hat{n}`*, the
infinitesimal rotations about the axis {lean}`n`. -/
theorem lieAnnihilator_soThreeDualEquiv_toSubmodule_eq_span_soThreeEquiv {n : Fin 3 → K}
    (hn : n ≠ 0) :
    (lieAnnihilator K (so (Fin 3) K) (soThreeDualEquiv K n)).toSubmodule =
      K ∙ soThreeEquiv K n := by
  ext A
  obtain ⟨ξ, rfl⟩ := (soThreeEquiv K).surjective A
  -- `ξ ⨯₃ n = 0` exactly when `n, ξ` are linearly dependent, that is, `ξ` is a multiple of `n`.
  rw [LieSubalgebra.mem_toSubmodule, soThreeEquiv_mem_lieAnnihilator_iff, ← cross_anticomm,
    neg_eq_zero, ← not_ne_iff, crossProduct_ne_zero_iff_linearIndependent,
    LinearIndependent.pair_iff' hn, Submodule.mem_span_singleton]
  simp only [ne_eq, not_forall, not_not, ← map_smul, (soThreeEquiv K).injective.eq_iff]

/-- *The coadjoint orbits of $`\operatorname{so}(3)` through nonzero functionals are
two-dimensional*: the algebraic tangent model $`so(3) / so(3)_{\nu}` at a nonzero $`\nu_n` has
dimension $`2`. -/
theorem finrank_quotient_lieAnnihilator_soThreeDualEquiv {n : Fin 3 → K} (hn : n ≠ 0) :
    finrank K
      (so (Fin 3) K ⧸ (lieAnnihilator K (so (Fin 3) K) (soThreeDualEquiv K n)).toSubmodule) =
        2 := by
  have h := Submodule.finrank_quotient_add_finrank
    (lieAnnihilator K (so (Fin 3) K) (soThreeDualEquiv K n)).toSubmodule
  rw [lieAnnihilator_soThreeDualEquiv_toSubmodule_eq_span_soThreeEquiv hn,
    finrank_span_singleton ((soThreeEquiv K).map_ne_zero_iff.mpr hn), finrank_so_three] at h
  rw [lieAnnihilator_soThreeDualEquiv_toSubmodule_eq_span_soThreeEquiv hn]
  omega

/-- *The tangent plane of the coadjoint orbit through $`\nu_n` is {lean}`n^⊥`.* For $`n \ne 0`, the
image of the algebraic orbit derivative $`[\hat{\xi}] \mapsto \nu_{\xi \times n}` consists of the
$`\nu_m` with {lean}`n ⬝ᵥ m = 0`. -/
theorem soThreeDualEquiv_mem_range_coadjointTangentMap_iff {n : Fin 3 → K} (hn : n ≠ 0)
    (m : Fin 3 → K) :
    soThreeDualEquiv K m ∈ LinearMap.range (soThreeDualEquiv K n).coadjointTangentMap ↔
      n ⬝ᵥ m = 0 := by
  -- The pullback `T` of the image lies in the plane `n^⊥ = ker (n ⬝ᵥ ·)`, and both are
  -- two-dimensional.
  set T : Submodule K (Fin 3 → K) :=
    (LinearMap.range (soThreeDualEquiv K n).coadjointTangentMap).comap
      (soThreeDualEquiv K).toLinearMap with hT_def
  have hle : T ≤ LinearMap.ker (dotProductEquiv K (Fin 3) n) := by
    rintro m ⟨y, hy⟩
    induction y using Submodule.Quotient.induction_on with
    | H A =>
      obtain ⟨ξ, rfl⟩ := (soThreeEquiv K).surjective A
      rw [Dual.coadjointTangentMap_mk, lie_soThreeEquiv_soThreeDualEquiv] at hy
      rw [LinearMap.mem_ker, dotProductEquiv_apply_apply, ← (soThreeDualEquiv K).injective hy,
        dot_cross_self]
  have hT : finrank K T = 2 := by
    rw [← finrank_quotient_lieAnnihilator_soThreeDualEquiv hn,
      ← LinearMap.finrank_range_of_inj (soThreeDualEquiv K n).coadjointTangentMap_injective]
    exact (Submodule.equivMapOfInjective _ (soThreeDualEquiv K).injective T).finrank_eq.trans
      (by rw [hT_def, Submodule.map_comap_eq_of_surjective (soThreeDualEquiv K).surjective])
  have hP : finrank K (LinearMap.ker (dotProductEquiv K (Fin 3) n)) = 2 := by
    have h := Dual.finrank_ker_add_one_of_ne_zero
      ((dotProductEquiv K (Fin 3)).map_ne_zero_iff.mpr hn)
    rw [finrank_fin_fun] at h
    omega
  have hm := SetLike.ext_iff.mp (Submodule.eq_of_le_of_finrank_eq hle (hT.trans hP.symm)) m
  rwa [hT_def, Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearMap.mem_ker,
    dotProductEquiv_apply_apply] at hm

end Coadjoint

/-! ### The Kirillov–Kostant–Souriau form -/

section KKS

variable {R : Type*} [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]

/-- *The KKS form of $`\operatorname{so}(3)` is the triple product*:
$`\omega_n([\hat{\xi}], [\hat{\eta}]) = n \cdot (\xi \times \eta)`. -/
theorem kksForm_soThreeDualEquiv_mk (n ξ η : Fin 3 → R) :
    (soThreeDualEquiv R n).kksForm (Submodule.Quotient.mk (soThreeEquiv R ξ))
      (Submodule.Quotient.mk (soThreeEquiv R η)) = n ⬝ᵥ ξ ⨯₃ η := by
  rw [Dual.kksForm_mk, lie_soThreeEquiv, soThreeDualEquiv_apply_soThreeEquiv]

/-- *The KKS form compared with the area form of the sphere.* For the orbit tangent vectors
$`a = \xi \times n` and $`b = \eta \times n` at {lean}`n`,
$`(n \cdot n)\, \omega_n([\hat{\xi}], [\hat{\eta}]) = n \cdot (a \times b)`. Over $`\mathbb{R}` and
for $`r = \|n\| > 0` the area form of the sphere of radius $`r` is
$`(a, b) \mapsto (n / r) \cdot (a \times b)`, so this says that the KKS form is $`1 / r` times the
area form. -/
theorem dotProduct_self_mul_kksForm_soThreeDualEquiv_mk (n ξ η : Fin 3 → R) :
    (n ⬝ᵥ n) * (soThreeDualEquiv R n).kksForm (Submodule.Quotient.mk (soThreeEquiv R ξ))
      (Submodule.Quotient.mk (soThreeEquiv R η)) = n ⬝ᵥ (ξ ⨯₃ n) ⨯₃ (η ⨯₃ n) := by
  -- `(ξ ⨯₃ n) ⨯₃ (η ⨯₃ n) = (ξ ⬝ᵥ η ⨯₃ n) • n`, and `ξ ⬝ᵥ η ⨯₃ n = n ⬝ᵥ ξ ⨯₃ η`.
  rw [kksForm_soThreeDualEquiv_mk, cross_cross_cross_eq_smul, dotProduct_smul, smul_eq_mul,
    triple_product_permutation n ξ η, mul_comm]

end KKS

/-! ### The invariant dot product -/

section Form

variable (R : Type*) [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]

/-- The dot product on $`\operatorname{so}(3)`, read through the hat map:
$`B(\hat{u}, \hat{v}) = u \cdot v`. -/
def soThreeForm : LinearMap.BilinForm R (so (Fin 3) R) :=
  ((soThreeEquiv R).symm.trans (soThreeDualEquiv R)).toLinearMap

variable {R}

/-- The dot product of $`A, C \in so(3)` is that of their vectors {forward_lean}`A = û`,
$`C = \hat{v}`. -/
theorem soThreeForm_apply (A C : so (Fin 3) R) :
    soThreeForm R A C = (soThreeEquiv R).symm A ⬝ᵥ (soThreeEquiv R).symm C :=
  (rfl)

/-- The dot product pairs {forward_lean}`û` with the functional $`\nu_u`. -/
@[simp]
theorem soThreeForm_soThreeEquiv (u : Fin 3 → R) :
    soThreeForm R (soThreeEquiv R u) = soThreeDualEquiv R u := by
  simp [soThreeForm]

/-- The dot product on $`\operatorname{so}(3)` pairs {forward_lean}`û` and $`\hat{v}` to
{lean}`u ⬝ᵥ v`. -/
theorem soThreeForm_apply_soThreeEquiv (u v : Fin 3 → R) :
    soThreeForm R (soThreeEquiv R u) (soThreeEquiv R v) = u ⬝ᵥ v := by
  simp

/-- The dot product on $`\operatorname{so}(3)` is symmetric. -/
theorem isSymm_soThreeForm : (soThreeForm R).IsSymm :=
  ⟨fun A C ↦ by rw [soThreeForm_apply, soThreeForm_apply, dotProduct_comm]⟩

/-- *The dot product on $`\operatorname{so}(3)` is invariant*, because the coadjoint action is the
infinitesimal rotation:
$`B([\hat{u}, \hat{v}]) = \nu_{u \times v} = [\hat{u}, \nu_v] = [\hat{u}, B(\hat{v})]`. -/
theorem lieInvariant_soThreeForm : (soThreeForm R).lieInvariant (so (Fin 3) R) := by
  intro x y z
  obtain ⟨u, rfl⟩ := (soThreeEquiv R).surjective x
  obtain ⟨v, rfl⟩ := (soThreeEquiv R).surjective y
  rw [lie_soThreeEquiv, soThreeForm_soThreeEquiv, soThreeForm_soThreeEquiv,
    ← lie_soThreeEquiv_soThreeDualEquiv, Dual.lie_apply]

/-- The dot product on $`\operatorname{so}(3)` is nondegenerate: $`\hat{u} \mapsto \nu_u` is a
linear equivalence.
-/
theorem separatingLeft_soThreeForm : (soThreeForm R).SeparatingLeft :=
  LinearMap.separatingLeft_iff_ker_eq_bot.mpr (LinearEquiv.ker _)

/-- The dot product on $`\operatorname{so}(3)` is nondegenerate: it is separating and symmetric. -/
theorem nondegenerate_soThreeForm : (soThreeForm R).Nondegenerate :=
  (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (isSymm_soThreeForm (R := R)).isRefl).mpr
    separatingLeft_soThreeForm

end Form

/-! ### The norm of the bracket -/

/-- *The norm of the bracket of $`\operatorname{so}(3)` for the dot product is $`1`*: Lagrange's
identity $`|u \times v|^2 = |u|^2 |v|^2 - (u \cdot v)^2` gives $`|u \times v| \le |u|\,|v|`, with
equality for orthonormal $`u` and $`v`. -/
theorem lieBracketNorm_soThreeForm : (soThreeForm ℝ).toQuadraticMap.lieBracketNorm = 1 := by
  have hQ (u : Fin 3 → ℝ) : (soThreeForm ℝ).toQuadraticMap (soThreeEquiv ℝ u) = u ⬝ᵥ u := by
    simp
  have hpos : (soThreeForm ℝ).toQuadraticMap.PosDef := by
    intro A hA
    obtain ⟨u, rfl⟩ := (soThreeEquiv ℝ).surjective A
    rw [hQ]
    exact (Matrix.dotProduct_self_nonneg u).lt_of_ne'
      (dotProduct_self_eq_zero.not.mpr (by rintro rfl; simp at hA))
  refine le_antisymm ?_ ?_
  · refine QuadraticMap.lieBracketNorm_le_of_forall_apply_le hpos.nonneg zero_le_one
      fun A C ↦ ?_
    obtain ⟨u, rfl⟩ := (soThreeEquiv ℝ).surjective A
    obtain ⟨v, rfl⟩ := (soThreeEquiv ℝ).surjective C
    rw [lie_soThreeEquiv, hQ, hQ, hQ, cross_dot_cross, dotProduct_comm v u]
    nlinarith [sq_nonneg (u ⬝ᵥ v)]
  · have hc : ![(1 : ℝ), 0, 0] ⨯₃ ![0, 1, 0] = ![0, 0, 1] := by
      simp [cross_apply]
    have h := QuadraticMap.sqrt_apply_lie_le_lieBracketNorm hpos
      (X := soThreeEquiv ℝ ![1, 0, 0]) (Y := soThreeEquiv ℝ ![0, 1, 0])
      (by simp [hQ, dotProduct, Fin.sum_univ_three]) (by simp [hQ, dotProduct, Fin.sum_univ_three])
    rwa [lie_soThreeEquiv, hQ, hc, show ![(0 : ℝ), 0, 1] ⬝ᵥ ![0, 0, 1] = 1 by
      simp [dotProduct, Fin.sum_univ_three], Real.sqrt_one] at h

end TauCeti
