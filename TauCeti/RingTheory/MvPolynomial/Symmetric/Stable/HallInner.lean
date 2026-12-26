/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.BasisToDual
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Algebra
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hall inner product on the symmetric functions

The *Hall inner product* on the ring $`\Lambda_R` of symmetric functions over a commutative ring is
the symmetric bilinear form for which the Schur functions $`s_{\mu}`, over all partitions $`\mu` of
all degrees, are orthonormal. Symmetric functions of different degrees are orthogonal.

In degree $`n` the form is {forward}`TauCeti.stableHallInner` for $`R` and $`n`, the dot product of
coordinates in the Schur basis {name}`TauCeti.stableSchurBasis` for $`R` and $`n`. It is the Hall
inner product of symmetric polynomials {name}`TauCeti.hallInner` read through the projection to any
alphabet {forward_lean}`Fin d` with $`n \le d` ({forward}`TauCeti.hallInner_stableSymmetricProj`),
so it does not depend on the alphabet. Below degree the projection forgets the Schur functions of
the partitions with more than $`d` parts (they vanish in $`d` variables,
{name}`TauCeti.schurPoly_eq_zero_of_card_lt`), so it does not preserve the form: $`s_{1,1}` has norm
$`1`, while its image in one variable is $`0`.

Through this comparison the orthogonality of the power sums in finitely many variables passes to the
symmetric functions: $`\langle p_{\mu}, p_{\nu} \rangle = z_{\mu} \delta_{\mu\nu}` for the power-sum
products $`p_{\mu}`. That needs the character table of the symmetric group, and is proved in
{module -checked}`TauCeti.RepresentationTheory.Symmetric.Stable.HallInner`.

On all of $`\Lambda_R` the Hall inner product {forward}`TauCeti.SymmetricFunction.hallInner` for
$`R` is defined by the Schur basis {name}`TauCeti.SymmetricFunction.schurBasis` for $`R`, indexed by
{lean}`Σ n : ℕ, n.Partition`, which collects the Schur bases of all degrees (it is set up with the
ring $`\Lambda_R` itself). It restricts to {forward}`TauCeti.stableHallInner` for $`R` and $`n` in
degree $`n` ({forward}`TauCeti.SymmetricFunction.hallInner_of_of`) and pairs different degrees to
zero ({forward}`TauCeti.SymmetricFunction.hallInner_of_of_of_ne`), so it is the sum over all degrees
of the Hall inner products of the homogeneous components
({forward}`TauCeti.SymmetricFunction.hallInner_apply`).

Since the norm $`\langle f, f\rangle` is the sum of the squares of the Schur coordinates of $`f`,
the Hall inner product is positive definite over a linearly ordered ring such as $`\mathbb{Q}` or
$`\mathbb{R}`. Over $`\mathbb{Z}` a nonzero square is at least $`1`, so the elements of norm one are
exactly the $`\pm s_{\mu}`: up to sign, the Schur functions are determined by the Hall inner product
of $`\Lambda_{\mathbb{Z}}`. Over $`\mathbb{Q}` there are many more, such as
$`(3 s_2 + 4 s_{1,1}) / 5`.

## Main definitions

* {forward}`TauCeti.stableHallInner` for $`R` and $`n`: the Hall inner product on the symmetric
  functions of degree $`n`.
* {forward}`TauCeti.SymmetricFunction.hallInner` for $`R`: the Hall inner product on $`\Lambda_R`.

## Main results

* {forward}`TauCeti.stableHallInner_stableSchur`: the Schur functions of degree $`n` are
  orthonormal.
* {forward}`TauCeti.hallInner_stableSymmetricProj`: in an alphabet of at least $`n` letters,
  projection is an isometry from {forward}`TauCeti.stableHallInner` for $`R` and $`n` to the Hall
  inner product of symmetric polynomials.
* {forward}`TauCeti.SymmetricFunction.hallInner_schurBasis`: the Schur functions of all degrees are
  orthonormal.
* {forward}`TauCeti.SymmetricFunction.hallInner_apply`: the Hall inner product on $`\Lambda_R` is
  the sum of the Hall inner products of the homogeneous components.
* {forward}`TauCeti.SymmetricFunction.hallInner_of_stableSchur_sum_smul`: pairing $`s_{\mu}` with
  $`\sum_{\kappa \in s} c_{\kappa} s_{\kappa}` gives $`c_{\mu}` if $`\mu \in s`, and $`0` otherwise.
* {forward}`TauCeti.SymmetricFunction.isSymm_hallInner`,
  {forward}`TauCeti.SymmetricFunction.nondegenerate_hallInner`: the Hall inner product on
  $`\Lambda_R` is symmetric and nondegenerate.
* {forward}`TauCeti.posDef_toQuadraticMap_stableHallInner`,
  {forward}`TauCeti.SymmetricFunction.posDef_toQuadraticMap_hallInner`: over a linearly ordered ring
  the Hall inner product is positive definite.
* {forward}`TauCeti.stableHallInner_self_eq_one_iff`,
  {forward}`TauCeti.SymmetricFunction.hallInner_self_eq_one_iff`: over $`\mathbb{Z}` the elements of
  norm one, in degree $`n` and in all of $`\Lambda_{\mathbb{Z}}`, are the $`\pm s_{\mu}`.
* {forward}`TauCeti.SymmetricFunction.hallInner_injective`: a symmetric function is determined by
  its Hall inner products.
* {forward}`TauCeti.SymmetricFunction.hallInner_of_stableSchur_shapePartition`,
  {forward}`TauCeti.SymmetricFunction.ext_hallInner_of_stableSchur_shapePartition`: the Schur
  functions of Young diagrams are orthonormal, and a symmetric function is determined by its Hall
  inner products with them.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 4, (4.5)–(4.8): the scalar product on $`\Lambda` and the orthonormality of the Schur
  functions.
-/

public section

namespace TauCeti

open MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

/-! ### The Hall inner product in a fixed degree -/

variable (R n) in
/-- *The Hall inner product on the symmetric functions of degree {lean}`n`*: the bilinear form in
which the Schur functions $`s_{\mu}` of the partitions $`\mu` of {lean}`n` are orthonormal
({forward}`TauCeti.stableHallInner_stableSchur`). It is the dot product of the coordinates in the
Schur basis ({forward}`TauCeti.stableHallInner_apply`), and agrees with the Hall inner product of
symmetric polynomials in any alphabet of at least {lean}`n` letters
({forward}`TauCeti.hallInner_stableSymmetricProj`). -/
noncomputable def stableHallInner : LinearMap.BilinForm R (stableSymmetricSubmodule R n) :=
  (stableSchurBasis R n).toDual

variable (R n) in
/-- The Hall inner product on the symmetric functions of degree {lean}`n` is the bilinear form of
the Schur basis. -/
theorem stableHallInner_def : stableHallInner R n = (stableSchurBasis R n).toDual :=
  (rfl)

/-- *Pairing with a Schur function on the right reads off the Schur coordinate.* -/
@[simp]
theorem stableHallInner_stableSchur_right (f : stableSymmetricSubmodule R n) (μ : n.Partition) :
    stableHallInner R n f (stableSchur R μ) = (stableSchurBasis R n).repr f μ := by
  rw [← stableSchurBasis_apply]
  exact Module.Basis.toDual_apply_left _ f μ

/-- *Pairing with a Schur function on the left reads off the Schur coordinate.* -/
@[simp]
theorem stableHallInner_stableSchur_left (μ : n.Partition) (f : stableSymmetricSubmodule R n) :
    stableHallInner R n (stableSchur R μ) f = (stableSchurBasis R n).repr f μ := by
  rw [← stableSchurBasis_apply]
  exact Module.Basis.toDual_apply_right _ μ f

/-- *The Schur functions are orthonormal for the Hall inner product*:
$`\langle s_{\mu}, s_{\nu} \rangle = \delta_{\mu\nu}`. It is not a {tactic}`simp` lemma:
{name}`TauCeti.stableHallInner_stableSchur_right` and
{name}`TauCeti.stableSchurBasis_repr_stableSchur` already prove it. -/
theorem stableHallInner_stableSchur (μ ν : n.Partition) :
    stableHallInner R n (stableSchur R μ) (stableSchur R ν) = if μ = ν then 1 else 0 := by
  simp [Finsupp.single_apply, eq_comm]

/-- *The Hall inner product is the dot product of Schur coordinates.* -/
theorem stableHallInner_apply (f g : stableSymmetricSubmodule R n) :
    stableHallInner R n f g =
      ∑ μ, (stableSchurBasis R n).repr f μ * (stableSchurBasis R n).repr g μ :=
  Module.Basis.toDual_apply_eq_sum _ f g

/-- *The Hall inner product is symmetric.* -/
theorem stableHallInner_comm (f g : stableSymmetricSubmodule R n) :
    stableHallInner R n f g = stableHallInner R n g f :=
  Module.Basis.toDual_comm _ f g

/-- *The Hall inner product is a symmetric bilinear form.* -/
theorem isSymm_stableHallInner : (stableHallInner R n).IsSymm :=
  Module.Basis.isSymm_toDual _

/-- *The Hall inner product is nondegenerate*: a symmetric function orthogonal to every Schur
function has all its Schur coordinates $`0`. -/
theorem nondegenerate_stableHallInner : (stableHallInner R n).Nondegenerate :=
  Module.Basis.nondegenerate_toDual _

/-- *The Hall inner product is positive definite over a linearly ordered ring*:
$`\langle f, f\rangle`, the sum of the squares of the Schur coordinates of $`f`, is positive for
$`f \ne 0`. -/
theorem posDef_toQuadraticMap_stableHallInner [LinearOrder R] [IsStrictOrderedRing R] :
    (stableHallInner R n).toQuadraticMap.PosDef := by
  rw [stableHallInner_def]
  exact (stableSchurBasis R n).posDef_toQuadraticMap_toDual

/-- *Over $`\mathbb{Z}` the symmetric functions of degree {lean}`n` and norm one are the
$`\pm s_{\mu}`*: $`\langle f, f\rangle = 1` exactly when $`f = s_{\mu}` or $`f = -s_{\mu}` for a
partition $`\mu` of {lean}`n`. -/
theorem stableHallInner_self_eq_one_iff (f : stableSymmetricSubmodule ℤ n) :
    stableHallInner ℤ n f f = 1 ↔ ∃ μ, f = stableSchur ℤ μ ∨ f = -stableSchur ℤ μ := by
  rw [stableHallInner_def]
  simpa only [stableSchurBasis_apply] using (stableSchurBasis ℤ n).toDual_self_eq_one_iff f

/-- *The Hall inner product of symmetric functions is the Hall inner product of their projections to
any alphabet of at least {lean}`n` letters.* In particular it does not depend on the alphabet. With
fewer letters this fails: $`s_{1,1}` has norm $`1` but projects to $`0` in one variable. -/
theorem hallInner_stableSymmetricProj {d : ℕ} (hn : n ≤ d) (f g : stableSymmetricSubmodule R n) :
    hallInner (Fin d) R n (stableSymmetricProj R n d f) (stableSymmetricProj R n d g) =
      stableHallInner R n f g := by
  rw [hallInner_apply, stableHallInner_apply]
  exact (Fintype.sum_equiv (partitionEquivSchurIndex (Fin d) n (by simpa using hn)) _ _
    fun μ => by rw [stableSchurBasis_repr_apply hn f, stableSchurBasis_repr_apply hn g]).symm

/-! ### The Hall inner product on the ring of symmetric functions -/

namespace SymmetricFunction

open DirectSum

variable (R) in
/-- *The Hall inner product on the ring of symmetric functions*: the bilinear form in which the
Schur functions of all degrees are orthonormal
({forward}`TauCeti.SymmetricFunction.hallInner_schurBasis`). In each degree $`n` it is
{name}`TauCeti.stableHallInner` ({forward}`TauCeti.SymmetricFunction.hallInner_of_of`), and
symmetric functions of different degrees are orthogonal
({forward}`TauCeti.SymmetricFunction.hallInner_of_of_of_ne`). -/
noncomputable def hallInner : LinearMap.BilinForm R (SymmetricFunction R) :=
  (schurBasis R).toDual

variable (R) in
/-- The Hall inner product on $`\Lambda_R` is the bilinear form of the Schur basis. -/
theorem hallInner_def : hallInner R = (schurBasis R).toDual :=
  (rfl)

/-- *The Schur functions of all degrees are orthonormal for the Hall inner product.* It is not a
{tactic}`simp` lemma, since {name}`TauCeti.SymmetricFunction.schurBasis_apply` rewrites its left
side. -/
theorem hallInner_schurBasis (μ ν : Σ n : ℕ, n.Partition) :
    hallInner R (schurBasis R μ) (schurBasis R ν) = if μ = ν then 1 else 0 :=
  Module.Basis.toDual_apply _ μ ν

/-- *Pairing with a Schur function of degree {lean}`n` on the right reads off a Schur coordinate of
the homogeneous component of degree {lean}`n`.* -/
@[simp]
theorem hallInner_of_stableSchur_right (x : SymmetricFunction R) (μ : n.Partition) :
    hallInner R x (of _ n (stableSchur R μ)) = (stableSchurBasis R n).repr (x n) μ := by
  have h := Module.Basis.toDual_apply_left (schurBasis R) x ⟨n, μ⟩
  rw [schurBasis_apply, schurBasis_repr_apply] at h
  exact h

/-- *Pairing with a Schur function of degree {lean}`n` on the left reads off a Schur coordinate of
the homogeneous component of degree {lean}`n`.* -/
@[simp]
theorem hallInner_of_stableSchur_left (μ : n.Partition) (x : SymmetricFunction R) :
    hallInner R (of _ n (stableSchur R μ)) x = (stableSchurBasis R n).repr (x n) μ := by
  have h := Module.Basis.toDual_apply_right (schurBasis R) ⟨n, μ⟩ x
  rw [schurBasis_apply, schurBasis_repr_apply] at h
  exact h

/-- *In degree {lean}`n` the Hall inner product of $`\Lambda_R` is the Hall inner product of the
symmetric functions of degree {lean}`n`.* -/
@[simp]
theorem hallInner_of_of (f g : stableSymmetricSubmodule R n) :
    hallInner R (of _ n f) (of _ n g) = stableHallInner R n f g := by
  have : hallInner R (of _ n f) ∘ₗ lof R ℕ _ n = stableHallInner R n f :=
    (stableSchurBasis R n).ext fun μ => by simp [lof_eq_of]
  exact LinearMap.congr_fun this g

/-- *Symmetric functions of different degrees are orthogonal for the Hall inner product.* -/
@[simp]
theorem hallInner_of_of_of_ne {m : ℕ} (h : n ≠ m) (f : stableSymmetricSubmodule R n)
    (g : stableSymmetricSubmodule R m) : hallInner R (of _ n f) (of _ m g) = 0 := by
  have : hallInner R (of _ n f) ∘ₗ lof R ℕ _ m = 0 :=
    (stableSchurBasis R m).ext fun μ => by simp [lof_eq_of, of_eq_of_ne _ _ _ h.symm]
  exact LinearMap.congr_fun this g

/-- *Pairing a Schur function with a combination of Schur functions of its degree*: the Hall inner
product of $`s_{\mu}` with $`\sum_{\kappa \in s} c_{\kappa} s_{\kappa}` is $`c_{\mu}` if
$`\mu \in s`, and $`0` otherwise. -/
theorem hallInner_of_stableSchur_sum_smul (μ : n.Partition) (s : Finset n.Partition)
    (c : n.Partition → R) :
    hallInner R (of _ n (stableSchur R μ)) (∑ κ ∈ s, c κ • of _ n (stableSchur R κ)) =
      if μ ∈ s then c μ else 0 := by
  simp [Finsupp.single_apply]

/-- *Pairing a Schur function with a sum of Schur functions of its degree* gives $`1` if the sum
contains it, and $`0` otherwise. -/
theorem hallInner_of_stableSchur_sum (μ : n.Partition) (s : Finset n.Partition) :
    hallInner R (of _ n (stableSchur R μ)) (∑ κ ∈ s, of _ n (stableSchur R κ)) =
      if μ ∈ s then 1 else 0 := by
  simpa only [one_smul] using hallInner_of_stableSchur_sum_smul μ s fun _ => (1 : R)

/-- *Pairing with a symmetric function of degree {lean}`n` on the left pairs it with the homogeneous
component of degree {lean}`n`.* -/
theorem hallInner_of_left (f : stableSymmetricSubmodule R n) (y : SymmetricFunction R) :
    hallInner R (of _ n f) y = stableHallInner R n f (y n) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | of m g =>
    by_cases h : n = m
    · subst h
      rw [hallInner_of_of, of_eq_same]
    · rw [hallInner_of_of_of_ne h, of_eq_of_ne _ _ _ h, map_zero]
  | add y z hy hz => rw [map_add, hy, hz, DirectSum.add_apply, map_add]

/-- *The Hall inner product on $`\Lambda_R` is the sum over all degrees of the Hall inner products
of the homogeneous components.* -/
theorem hallInner_apply [∀ (i : ℕ) (f : stableSymmetricSubmodule R i), Decidable (f ≠ 0)]
    (x y : SymmetricFunction R) :
    hallInner R x y = ∑ n ∈ x.support, stableHallInner R n (x n) (y n) := by
  conv_lhs => rw [← sum_support_of x]
  simp only [map_sum, LinearMap.sum_apply, hallInner_of_left]

/-- *The Hall inner product on $`\Lambda_R` is symmetric.* -/
theorem hallInner_comm (x y : SymmetricFunction R) : hallInner R x y = hallInner R y x :=
  Module.Basis.toDual_comm _ x y

/-- *The Hall inner product on $`\Lambda_R` is a symmetric bilinear form.* -/
theorem isSymm_hallInner : (hallInner R).IsSymm :=
  Module.Basis.isSymm_toDual _

/-- *The Hall inner product on $`\Lambda_R` is nondegenerate.* -/
theorem nondegenerate_hallInner : (hallInner R).Nondegenerate :=
  Module.Basis.nondegenerate_toDual _

/-- *A symmetric function is determined by its Hall inner products*:
$`x \mapsto \langle x, \cdot\rangle` is injective, by nondegeneracy. -/
theorem hallInner_injective : Function.Injective (hallInner R) :=
  LinearMap.ker_eq_bot.mp nondegenerate_hallInner.ker_eq_bot

/-- *The Hall inner product on $`\Lambda_R` is positive definite over a linearly ordered ring*:
$`\langle x, x\rangle`, the sum of the squares of the Schur coordinates of {lean}`x` in all degrees,
is positive for $`x \ne 0`. -/
theorem posDef_toQuadraticMap_hallInner [LinearOrder R] [IsStrictOrderedRing R] :
    (hallInner R).toQuadraticMap.PosDef := by
  rw [hallInner_def]
  exact (schurBasis R).posDef_toQuadraticMap_toDual

/-- *Over $`\mathbb{Z}` the symmetric functions of norm one are the $`\pm s_{\mu}`*:
$`\langle x, x\rangle = 1` exactly when $`x = s_{\mu}` or $`x = -s_{\mu}` for a partition $`\mu` of
some $`n`. -/
theorem hallInner_self_eq_one_iff (x : SymmetricFunction ℤ) :
    hallInner ℤ x x = 1 ↔ ∃ (n : ℕ) (μ : n.Partition),
      x = of _ n (stableSchur ℤ μ) ∨ x = -of _ n (stableSchur ℤ μ) := by
  rw [hallInner_def]
  simpa only [schurBasis_apply, Sigma.exists] using (schurBasis ℤ).toDual_self_eq_one_iff x

open scoped Classical in
/-- *The Schur functions of Young diagrams are orthonormal*: for diagrams {lean}`μ` and {lean}`ν`,
$`\langle s_{\mu}, s_{\nu}\rangle` is $`1` when $`\mu = \nu` and $`0` otherwise. -/
theorem hallInner_of_stableSchur_shapePartition (μ ν : YoungDiagram) :
    hallInner R (of _ μ.card (stableSchur R (shapePartition μ)))
        (of _ ν.card (stableSchur R (shapePartition ν))) = if μ = ν then 1 else 0 := by
  by_cases h : μ.card = ν.card
  · rw [← of_stableSchur_toPartition ν h.symm, hallInner_of_of, stableHallInner_stableSchur]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · simpa [YoungDiagram.ofPartition_toPartition] using congrArg YoungDiagram.ofPartition e
    · subst e
      exact (toPartition_eq_shapePartition μ).symm
  · rw [hallInner_of_of_of_ne h, ite_eq_right fun e : μ = ν => h (congrArg YoungDiagram.card e)]

/-- *A symmetric function is determined by its Hall inner products with the Schur functions of
all Young diagrams.* -/
theorem ext_hallInner_of_stableSchur_shapePartition {x y : SymmetricFunction R}
    (h : ∀ μ : YoungDiagram, hallInner R x (of _ μ.card (stableSchur R (shapePartition μ))) =
      hallInner R y (of _ μ.card (stableSchur R (shapePartition μ)))) : x = y :=
  hallInner_injective <| (schurBasis R).ext fun α => by
    rw [schurBasis_apply, ← of_stableSchur_shapePartition_ofPartition]
    exact h _

end SymmetricFunction

end TauCeti
