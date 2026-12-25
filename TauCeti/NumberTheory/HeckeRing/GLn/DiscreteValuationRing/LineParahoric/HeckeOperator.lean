/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.LineParahoric.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Adjoint
public import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hecke relation for the stabiliser of a line

Let $`R` be a discrete valuation ring with uniformizer $`\varpi` and residue field with $`q`
elements, $`K` a field containing $`R` in which $`\varpi` maps to $`\pi`, $`\iota` a finite index
type with $`n \ge 2` elements, $`i \in \iota`, $`J \subseteq \operatorname{GL}_{\iota}(R)` the
stabiliser of the line $`k e_i` modulo the maximal ideal ({name}`HeckeRing.GLn.lineParahoric`) and
$`t = \operatorname{diag}(1, \ldots, \pi, \ldots, 1)` with $`\pi` in position $`i`. For a
representation $`\rho` of $`\operatorname{GL}_{\iota}(K)` on a module over a commutative semiring,
the double coset operators $`T^+ = [J t J]` and $`T^- = [J t^{-1} J]` act on the $`J`-invariant
vectors. They satisfy the *quadratic relation*

$`T^+ T^- y = q^{n-2} (y + (q - 1) \sum_{h \in \operatorname{GL}_{\iota}(R) / J} \rho(h) y)`

({forward}`Representation.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric`): composing
Hecke operators is convolving their functions, and $`1_{J t J} \star 1_{J t^{-1} J}` is
$`q^{n-2} (1_J + (q - 1) 1_{\operatorname{GL}_{\iota}(R)})` by the count of cosets
{name}`HeckeRing.GLn.sum_indicator_doubleCoset_inv_lineParahoric`. When the index
$`[\operatorname{GL}_{\iota}(R) : J]` is a unit $`u` of the coefficient semiring, for instance over
a field of characteristic zero, it reads $`T^+ T^- y = q^{n-2} (y + (q^n - 1) e y)` with
$`e = u^{-1} \sum_{h \in \operatorname{GL}_{\iota}(R) / J} \rho(h)` the normalized relative norm
{name}`Representation.relNorm` of $`J` in $`\operatorname{GL}_{\iota}(R)`, which carries the
$`J`-invariant vectors onto the vectors fixed by $`\operatorname{GL}_{\iota}(R)` and is the identity
on the latter
({forward}`Representation.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric_eq_mean`).

For a $`\rho`-invariant sesquilinear form, in particular for the inner product of a unitary
representation, $`T^+` and $`T^-` are adjoint on the $`J`-invariant vectors, and so are $`[J d J]`
and $`[J d^{-1} J]` for every invertible diagonal matrix $`d`
({forward}`Representation.sesqForm_doubleCosetOperator_lineParahoric_left_eq_right_inv`), since
$`J d J` and $`J d^{-1} J` consist of the same number of left cosets of $`J`.

## Main results

* {forward}`Representation.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric`,
  {forward}`Representation.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric_eq_mean`: the
  quadratic relation for $`T^+ T^-`.
* {forward}`Representation.sesqForm_doubleCosetOperator_lineParahoric_left_eq_right_inv`: $`[J d J]`
  and $`[J d^{-1} J]` are adjoint for every invertible diagonal $`d`, in particular $`T^+` and
  $`T^-`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), ch. 3, for Hecke operators of double cosets.

The statements follow grh-lean ({url}`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright
2026 Anthropic PBC),
[Lib/Adelic/TraceFormula/LineStabiliser.lean](https://github.com/lsernau/grh-lean/blob/main/Lib/Adelic/TraceFormula/LineStabiliser.lean)
(the source's lemma composing its line raising and lowering operators, the source's lemma on the
adjoint of its line raising operator).
-/

public section

open IsLocalRing Matrix TauCeti Function HeckeRing.GLn
open scoped Pointwise

namespace Representation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {i : ι}

section CommSemiring

variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  (ρ : Representation A (GL ι K) W)

/-- *The quadratic relation for the stabiliser of a line.* Let $`J` be the stabiliser of the line
$`k e_i` modulo the maximal ideal, $`t = \operatorname{diag}(1, \ldots, \pi, \ldots, 1)` with
{lean}`π` in position {lean}`i`, $`q` the size of the residue field and $`n = |\iota| \ge 2`. On
$`J`-invariant vectors the double coset operators $`T^+ = [J t J]` and $`T^- = [J t^{-1} J]` satisfy
$`T^+ T^- y = q^{n-2} (y + (q - 1) \sum_{h \in \operatorname{GL}_{\iota}(R) / J} \rho(h) y)`. -/
theorem doubleCosetOperator_doubleCosetOperator_inv_lineParahoric [Finite (ResidueField R)]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hn : 2 ≤ Fintype.card ι) {y : W}
    (hy : y ∈ weightSpace (ρ.comp (lineParahoric R K i).subtype) 1) :
    ρ.doubleCosetOperator (lineParahoric R K i) (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
        (ρ.doubleCosetOperator (lineParahoric R K i)
          (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ y) =
      Nat.card (ResidueField R) ^ (Fintype.card ι - 2) •
        (y + (Nat.card (ResidueField R) - 1) •
          ∑ᶠ h : integralGL R K ι ⧸ (lineParahoric R K i).subgroupOf (integralGL R K ι),
            ρ h.out y) := by
  have := isFiniteRelIndex_conjAct_lineParahoric (i := i) hϖ hπ
  have := isFiniteRelIndex_conjAct_inv_lineParahoric (i := i) hϖ hπ
  have := Fintype.ofFinite (DoubleCoset.DecompQuotient (lineParahoric R K i)
    (lineParahoric R K i) (GeneralLinearGroup.diagonal (Pi.mulSingle i π)))
  have := isFiniteRelIndex_lineParahoric R K i
  have hJK : lineParahoric R K i ≤ integralGL R K ι := by
    rw [lineParahoric_def]
    exact Subgroup.map_le_range _ _
  set J := lineParahoric R K i
  set K₀ := integralGL R K ι
  set a : A := ((Nat.card (ResidueField R) ^ (Fintype.card ι - 2) : ℕ) : A)
  set b : A := ((Nat.card (ResidueField R) ^ (Fintype.card ι - 2) *
    (Nat.card (ResidueField R) - 1) : ℕ) : A)
  -- by the count of cosets, `T⁺ T⁻` is the Hecke operator of `a 1_J + b 1_{GL_ι(R)}`
  set t := GeneralLinearGroup.diagonal (Pi.mulSingle i π)
  have hfun : (fun x ↦ ∑ h : DoubleCoset.DecompQuotient J J t,
      (DoubleCoset.doubleCoset t⁻¹ (J : Set (GL ι K)) J).indicator
        (1 : GL ι K → A) (((h.out : GL ι K) * t)⁻¹ * x)) =
      fun x ↦ ∑ j ∈ Finset.univ, ![a, b] j *
        ![(J : Set (GL ι K)).indicator 1, (K₀ : Set (GL ι K)).indicator 1] j x := by
    funext x
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact sum_indicator_doubleCoset_inv_lineParahoric hϖ hπ hn
      (Subgroup.isCosetSystem_out_mul J J _) x
  have hfin : ∀ j ∈ (Finset.univ : Finset (Fin 2)), (support fun r : GL ι K ⧸ J ↦
      (![(J : Set (GL ι K)).indicator 1, (K₀ : Set (GL ι K)).indicator 1] j : GL ι K → A)
        r.out).Finite :=
    Fin.forall_fin_two.mpr ⟨fun _ ↦ QuotientGroup.finite_support_indicator_of_isFiniteRelIndex,
      fun _ ↦ QuotientGroup.finite_support_indicator_of_isFiniteRelIndex⟩
  rw [doubleCosetOperator_doubleCosetOperator_apply (Subgroup.isCosetSystem_out_mul J J _) hy, hfun,
    heckeOperator_sum _ _ _ hfin, Fin.sum_univ_two, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heckeOperator_indicator_self_apply hy, heckeOperator_indicator_apply hJK hy,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, smul_add, mul_smul]

/-- *Adjointness of the Hecke operators of the stabiliser of a line.* For an invertible diagonal
matrix {lean}`d` and a {lean}`ρ`-invariant sesquilinear form {lean}`B`, in particular for the inner
product of a unitary representation, the operators $`[J d J]` and $`[J d^{-1} J]` are adjoint on the
$`J`-invariant vectors: $`B([J d J] x, y) = B(x, [J d^{-1} J] y)`. For $`d = t` these are $`T^+` and
$`T^-`. The uniformizer {lean}`ϖ` mapping to {lean}`π` identifies the inverse transpose of $`J` with
$`t J t^{-1}`. -/
theorem sesqForm_doubleCosetOperator_lineParahoric_left_eq_right_inv [StarRing A]
    {B : W →ₗ⋆[A] W →ₗ[A] A} (hB : ρ.IsInvariantSesqForm B) (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (d : ι → Kˣ) {x y : W}
    (hx : x ∈ weightSpace (ρ.comp (lineParahoric R K i).subtype) 1)
    (hy : y ∈ weightSpace (ρ.comp (lineParahoric R K i).subtype) 1) :
    B (ρ.doubleCosetOperator (lineParahoric R K i) (GeneralLinearGroup.diagonal d) x) y =
      B x (ρ.doubleCosetOperator (lineParahoric R K i) (GeneralLinearGroup.diagonal d)⁻¹ y) :=
  ρ.sesqForm_doubleCosetOperator_left_eq_right_inv hB
    (relIndex_conjAct_inv_lineParahoric_eq hϖ hπ d) hx hy

/-- *The quadratic relation with the spherical mean.* Let {lean}`u` be a unit of the coefficient
semiring {lean}`A` whose value is the index $`[\operatorname{GL}_{\iota}(R) : J]`, which exists for
instance over a field of characteristic zero, or over $`\mathbb{Z}[1/N]` for $`N` a multiple of the
index. On the $`J`-invariant vectors let
$`e = u^{-1} \sum_{h \in \operatorname{GL}_{\iota}(R) / J} \rho(h)` be the normalized relative norm
{name}`Representation.relNorm` of $`J` in $`\operatorname{GL}_{\iota}(R)`: it carries the
$`J`-invariant vectors to the vectors fixed by $`\operatorname{GL}_{\iota}(R)`
({name}`Representation.relNorm_apply_eq_self`) and is the identity on the latter
({name}`Representation.relNorm_apply_of_forall_apply_eq`), so it is the projector onto them. Then
$`T^+ T^- y = q^{n-2} (y + (q^n - 1) e y)`. -/
theorem doubleCosetOperator_doubleCosetOperator_inv_lineParahoric_eq_mean [Finite (ResidueField R)]
    [Fintype (integralGL R K ι ⧸ (lineParahoric R K i).subgroupOf (integralGL R K ι))]
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) (hn : 2 ≤ Fintype.card ι) (u : Aˣ)
    (hu : (u : A) = (lineParahoric R K i).relIndex (integralGL R K ι)) {y : W}
    (hy : y ∈ weightSpace (ρ.comp (lineParahoric R K i).subtype) 1) :
    ρ.doubleCosetOperator (lineParahoric R K i) (GeneralLinearGroup.diagonal (Pi.mulSingle i π))
        (ρ.doubleCosetOperator (lineParahoric R K i)
          (GeneralLinearGroup.diagonal (Pi.mulSingle i π))⁻¹ y) =
      Nat.card (ResidueField R) ^ (Fintype.card ι - 2) •
        (y + (Nat.card (ResidueField R) ^ Fintype.card ι - 1) •
          ((↑u⁻¹ : A) • relNorm (ρ.comp (integralGL R K ι).subtype)
            ((lineParahoric R K i).subgroupOf (integralGL R K ι)) y)) := by
  have hS (S : W) : (lineParahoric R K i).relIndex (integralGL R K ι) • ((↑u⁻¹ : A) • S) = S := by
    rw [← Nat.cast_smul_eq_nsmul A, ← hu, smul_smul, Units.mul_inv, one_smul]
  rw [ρ.doubleCosetOperator_doubleCosetOperator_inv_lineParahoric hϖ hπ hn hy, relNorm_apply,
    finsum_eq_sum_of_fintype, ← relIndex_lineParahoric_mul (R := R) (K := K) (i := i), mul_comm,
    mul_smul, hS]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype]

end CommSemiring

end Representation
