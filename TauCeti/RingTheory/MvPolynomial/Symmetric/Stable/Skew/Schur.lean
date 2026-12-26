/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Skew
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.LittlewoodRichardson
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MurnaghanNakayama
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Basic
public import TauCeti.Combinatorics.Young.StandardTableau.Corner.Skew
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew Schur functions

For Young diagrams $`\mu` and $`\lambda` of any sizes, the *skew Schur function* in the ring
$`\Lambda_R` of symmetric functions is $`s_{\lambda/\mu} = s_{\mu}^{\perp} s_{\lambda}`, the image
of the Schur function $`s_{\lambda}` under the skewing operator of $`s_{\mu}`, the adjoint of
multiplication by $`s_{\mu}` for the Hall inner product. So $`s_{\lambda/\mu}` is characterized by
$`\langle s_{\lambda/\mu}, f\rangle = \langle s_{\lambda}, s_{\mu} f\rangle` for every $`f`; its
Schur coordinates are the coefficients $`\langle s_{\lambda}, s_{\mu} s_{\nu}\rangle` of
$`s_{\lambda}` in the products $`s_{\mu} s_{\nu}`, which by the Littlewood–Richardson rule are the
Littlewood–Richardson coefficients $`c^{\lambda}_{\mu\nu}`. Following the convention for skew
shapes, the inner diagram $`\mu` is the first argument. These are the functions in the coproduct
formula $`\Delta s_{\lambda} = \sum_{\mu} s_{\mu} \otimes s_{\lambda/\mu}`.

The skew Schur function vanishes unless $`\mu \le \lambda`, and it is homogeneous of degree
$`|\lambda| - |\mu|`. It is $`s_{\lambda}` when $`\mu` is empty and $`1` when $`\mu = \lambda`, and
$`\omega s_{\lambda/\mu} = s_{\lambda^t/\mu^t}`. Skewing commutes with the coproduct, so applying
$`s_{\mu}^{\perp} \otimes \operatorname{id}` to $`\Delta s_{\lambda}` gives the coproduct of a skew
Schur function,
$`\Delta s_{\lambda/\mu} = \sum_{\mu \le \nu \le \lambda} s_{\nu/\mu} \otimes s_{\lambda/\nu}`.

The adjoints of the two Pieri rules read off which Schur functions appear when skewing by $`h_r` and
by $`e_r`: $`h_r^{\perp} s_{\lambda}` is the sum of the $`s_{\nu}` over the diagrams $`\nu` such
that $`\lambda/\nu` is a horizontal strip of $`r` cells, and $`e_r^{\perp} s_{\lambda}` is the same
sum over vertical strips. Likewise the adjoint of the Murnaghan–Nakayama rule gives
$`p_r^{\perp} s_{\lambda} = \sum (-1)^{\operatorname{ht}(\lambda/\nu)} s_{\nu}` over the $`\nu` such
that $`\lambda/\nu` is a rim hook of $`r` cells.

Skewing by $`h_1 = p_1` removes one corner of the outer diagram:
$`h_1^{\perp} s_{\lambda/\mu} = \sum_c s_{(\lambda - c)/\mu}`. The largest label of a standard
tableau of shape $`\lambda/\mu` sits at a corner of $`\lambda` as well, and deleting it is the
corner recursion for standard skew tableaux. Comparing the two recursions,
$`\langle s_{\lambda/\mu}, h_1^n\rangle` with $`n = |\lambda| - |\mu|` is the number of standard
tableaux of shape $`\lambda/\mu`.

The skew Schur function $`s_{\lambda/\mu}` is the generating function of the semistandard tableaux
of the skew shape $`\lambda/\mu`: its specialization to $`d` variables is the skew Schur polynomial
{name}`TauCeti.skewSchurPoly` ({forward}`TauCeti.SymmetricFunction.specialization_skewSchur`). The
proof reads coefficients through the Hall inner product. The coefficient of $`x^a` in the
specialization of $`f` to $`d + 1` variables is $`\langle h_a, f\rangle` for
$`h_a = \prod_i h_{a_i}` ({name}`TauCeti.SymmetricFunction.hallInner_prod_of_stableHsymm`), and
splitting off the last factor of $`h_a` turns it into the coefficient of the remaining exponents in
the specialization of $`h_{a_d}^{\perp} f` to $`d` variables
({name}`TauCeti.SymmetricFunction.coeff_specialization_succ`). For the skew Schur functions,
$`h_k^{\perp}` commutes with $`s_{\mu}^{\perp}` and acts on $`s_{\lambda}` by the adjoint Pieri
rule, here indexed by diagrams
({forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableSchur_shapePartition`). On
the tableau side, erasing the largest letter of a skew tableau gives the same recursion
({name}`TauCeti.coeff_skewSchurPoly_succ`), so the two agree by induction on the number of
variables.

Since the comultiplication is adjoint to the multiplication, the skew Schur functions are the
coefficients of the coproduct of a Schur function in the Schur basis:
$`\Delta s_{\lambda} = \sum_{\mu \le \lambda} s_{\mu} \otimes s_{\lambda/\mu}`.

## Main definitions

* {forward}`TauCeti.SymmetricFunction.skewSchur` R μ λ: the skew Schur function
  $`s_{\lambda/\mu} = s_{\mu}^{\perp} s_{\lambda}`.

## Main results

* {forward}`TauCeti.SymmetricFunction.hallInner_skewSchur`:
  $`\langle s_{\lambda/\mu}, f\rangle = \langle s_{\lambda}, s_{\mu} f\rangle`.
* {forward}`TauCeti.SymmetricFunction.skewSchur_eq_sum`,
  {forward}`TauCeti.SymmetricFunction.skewSchur_eq_sum_natCard_lrTableau`: for
  $`n + |\mu| = |\lambda|`,
  $`s_{\lambda/\mu} = \sum_{\nu} \langle s_{\lambda}, s_{\mu} s_{\nu}\rangle s_{\nu} = \sum_{\nu} c^{\lambda}_{\mu\nu} s_{\nu}`
  over the partitions $`\nu` of $`n`.
* {forward}`TauCeti.SymmetricFunction.skewSchur_apply_eq_zero`: $`s_{\lambda/\mu}` is homogeneous of
  degree $`|\lambda| - |\mu|`.
* {forward}`TauCeti.SymmetricFunction.of_skewSchur_apply`: $`s_{\lambda/\mu}` is its component in
  degree $`|\lambda| - |\mu|`.
* {forward}`TauCeti.SymmetricFunction.skewSchur_eq_zero_of_not_le`,
  {forward}`TauCeti.SymmetricFunction.skewSchur_eq_zero_of_card_lt`: $`s_{\lambda/\mu} = 0` unless
  $`\mu \le \lambda`, and in particular when $`|\lambda| < |\mu|`.
* {forward}`TauCeti.SymmetricFunction.skew_comp_mulLeft_eq_sum`: the Leibniz rule
  $`s_{\lambda}^{\perp} \circ s_{\mu} = \sum_{\tau} s_{\mu/\tau} \circ s_{\lambda/\tau}^{\perp}`.
* {forward}`TauCeti.SymmetricFunction.skewSchur_bot`,
  {forward}`TauCeti.SymmetricFunction.skewSchur_self`: $`s_{\lambda/\emptyset} = s_{\lambda}` and
  $`s_{\lambda/\lambda} = 1`.
* {forward}`TauCeti.SymmetricFunction.omega_skewSchur`:
  $`\omega s_{\lambda/\mu} = s_{\lambda^t/\mu^t}`.
* {forward}`TauCeti.SymmetricFunction.comul_skewSchur`: *the coproduct of a skew Schur function*,
  $`\Delta s_{\lambda/\mu} = \sum_{\mu \le \nu \le \lambda} s_{\nu/\mu} \otimes s_{\lambda/\nu}`.
* {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableSchur`,
  {forward}`TauCeti.SymmetricFunction.skew_of_stableEsymm_apply_of_stableSchur`: *the adjoint Pieri
  rules*, $`h_r^{\perp} s_{\lambda} = \sum s_{\nu}` over horizontal strips and
  $`e_r^{\perp} s_{\lambda} = \sum s_{\nu}` over vertical strips.
* {forward}`TauCeti.SymmetricFunction.skew_of_stablePsum_apply_of_stableSchur`: *the adjoint
  Murnaghan–Nakayama rule*
  $`p_r^{\perp} s_{\lambda} = \sum (-1)^{\operatorname{ht}(\lambda/\nu)} s_{\nu}` over rim hooks.
* {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_one_apply_of_stableSchur`:
  $`h_1^{\perp} s_{\lambda} = \sum_c s_{\lambda - c}` over the corners $`c` of $`\lambda`.
* {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_one_apply_skewSchur`:
  $`h_1^{\perp} s_{\lambda/\mu} = \sum_c s_{(\lambda - c)/\mu}` over the corners $`c` of $`\lambda`.
* {forward}`TauCeti.SymmetricFunction.hallInner_skewSchur_of_stableHsymm_one_pow`:
  $`\langle s_{\lambda/\mu}, h_1^n\rangle` is the number of standard tableaux of shape
  $`\lambda/\mu`.
* {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableSchur_shapePartition`: the
  adjoint Pieri rule $`h_k^{\perp} s_{\lambda} = \sum s_{\nu}` over the diagrams $`\nu` with
  $`\lambda/\nu` a horizontal strip of $`k` cells.
* {forward}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_skewSchur`: the adjoint Pieri rule
  $`h_k^{\perp} s_{\lambda/\mu} = \sum s_{\nu/\mu}` over the diagrams $`\nu` with $`\lambda/\nu` a
  horizontal strip of $`k` cells.
* {forward}`TauCeti.SymmetricFunction.specialization_skewSchur`: the specialization of
  $`s_{\lambda/\mu}` to $`d` variables is the skew Schur polynomial.
* {forward}`TauCeti.SymmetricFunction.comul_of_stableSchur_shapePartition`: *the coproduct formula*
  $`\Delta s_{\lambda} = \sum_{\mu \le \lambda} s_{\mu} \otimes s_{\lambda/\mu}`.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5: skew Schur functions, defined by
  $`\langle s_{\lambda/\mu}, s_{\nu}\rangle = \langle s_{\lambda}, s_{\mu} s_{\nu}\rangle`, their
  vanishing unless $`\mu \subset \lambda` and $`\omega s_{\lambda/\mu} = s_{\lambda'/\mu'}`; Example
  3: $`s_{\lambda/\mu} = s_{\mu}^{\perp} s_{\lambda}`; the tableau expansion of $`s_{\lambda/\mu}`,
  and Example 25 on the coproduct.
* D. Grinberg, V. Reiner, _Hopf algebras in combinatorics_, Section 2.8: skewing operators, the skew
  Schur functions as $`s_{\mu}^{\perp} s_{\lambda}` and the adjoint Pieri rules; Proposition
  2.3.6(v) (arXiv version 7): the coproduct
  $`\Delta s_{\lambda/\mu} = \sum_{\mu \le \nu \le \lambda} s_{\nu/\mu} \otimes s_{\lambda/\nu}`.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Section 7.15 and Theorem A1.3.3: the
  Littlewood–Richardson coefficients of skew Schur functions.
-/

public section

open DirectSum MvPolynomial TensorProduct YoungDiagram

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

variable (R) in
/-- *The skew Schur function* $`s_{\lambda/\mu} = s_{\mu}^{\perp} s_{\lambda}` of the inner diagram
$`\mu` and the outer diagram $`\lambda`, in that argument order: the image of the Schur function
$`s_{\lambda}` under the skewing operator of $`s_{\mu}`, where $`s_{\lambda}` is the Schur function
of the shape partition of $`\lambda` in degree $`|\lambda|`. The diagrams may be of any sizes;
$`s_{\lambda/\mu}` vanishes unless $`\mu \le \lambda`
({forward}`TauCeti.SymmetricFunction.skewSchur_eq_zero_of_not_le`). -/
noncomputable def skewSchur (inner outer : YoungDiagram) : SymmetricFunction R :=
  skew R (of _ inner.card (stableSchur R (shapePartition inner)))
    (of _ outer.card (stableSchur R (shapePartition outer)))

/-- The skew Schur function $`s_{\lambda/\mu}` is $`s_{\mu}^{\perp} s_{\lambda}`. -/
theorem skewSchur_def (inner outer : YoungDiagram) :
    skewSchur R inner outer =
      skew R (of _ inner.card (stableSchur R (shapePartition inner)))
        (of _ outer.card (stableSchur R (shapePartition outer))) :=
  (rfl)

/-- The skew Schur function of the diagrams of two partitions is the skewing operator of the
Schur function of the inner partition applied to that of the outer partition. -/
theorem skewSchur_ofPartition {m n : ℕ} (ν : m.Partition) (μ : n.Partition) :
    skewSchur R (ofPartition ν) (ofPartition μ) =
      skew R (of _ m (stableSchur R ν)) (of _ n (stableSchur R μ)) := by
  rw [skewSchur_def, of_stableSchur_shapePartition_ofPartition,
    of_stableSchur_shapePartition_ofPartition]

/-- *The skew Schur function is adjoint to multiplication*:
$`\langle s_{\lambda/\mu}, f\rangle = \langle s_{\lambda}, s_{\mu} f\rangle`. -/
@[simp]
theorem hallInner_skewSchur (inner outer : YoungDiagram) (f : SymmetricFunction R) :
    hallInner R (skewSchur R inner outer) f =
      hallInner R (of _ outer.card (stableSchur R (shapePartition outer)))
        (of _ inner.card (stableSchur R (shapePartition inner)) * f) :=
  hallInner_skew _ _ _

/-- *The Schur expansion of a skew Schur function*: if $`n + |\mu| = |\lambda|`, then
$`s_{\lambda/\mu} = \sum_{\nu} \langle s_{\lambda}, s_{\mu} s_{\nu}\rangle s_{\nu}`, the sum running
over the partitions $`\nu` of {lean}`n`. -/
theorem skewSchur_eq_sum {inner outer : YoungDiagram} {n : ℕ} (h : n + inner.card = outer.card) :
    skewSchur R inner outer =
      ∑ ν : n.Partition,
        hallInner R (of _ outer.card (stableSchur R (shapePartition outer)))
            (of _ inner.card (stableSchur R (shapePartition inner)) *
              of _ n (stableSchur R ν)) •
          of _ n (stableSchur R ν) :=
  skew_of_apply_of_eq_sum _ _ h

/-- *The skew Schur function $`s_{\lambda/\mu}` is homogeneous of degree $`|\lambda| - |\mu|`*: its
component in degree {lean}`k` vanishes unless $`k + |\mu| = |\lambda|`. In particular
$`s_{\lambda/\mu} = 0` when $`|\lambda| < |\mu|`. -/
theorem skewSchur_apply_eq_zero {inner outer : YoungDiagram} {k : ℕ}
    (h : k + inner.card ≠ outer.card) : skewSchur R inner outer k = 0 :=
  skew_of_of_apply_eq_zero _ _ h

/-- *The Littlewood–Richardson expansion of a skew Schur function*: if $`n + |\mu| = |\lambda|`,
then $`s_{\lambda/\mu} = \sum_{\nu} c^{\lambda}_{\mu\nu} s_{\nu}`, the sum running over the
partitions $`\nu` of {lean}`n`, with the Littlewood–Richardson coefficient
$`c^{\lambda}_{\mu\nu} = ` {name}`Nat.card` ({name}`LRTableau` $`\mu` $`\lambda` $`\nu`). -/
theorem skewSchur_eq_sum_natCard_lrTableau {inner outer : YoungDiagram} {n : ℕ}
    (h : n + inner.card = outer.card) :
    skewSchur R inner outer =
      ∑ ν : n.Partition, Nat.card (LRTableau inner outer (ofPartition ν)) •
        of _ n (stableSchur R ν) := by
  rw [skewSchur_eq_sum h]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hd : outer.card = inner.card + (ofPartition ν).card := by rw [card_ofPartition]; omega
  rw [← Nat.cast_smul_eq_nsmul R, ← of_stableSchur_shapePartition_ofPartition ν,
    of_stableSchur_mul_of_stableSchur_eq_sum_natCard_lrTableau,
    ← of_stableSchur_toPartition outer hd]
  simp_rw [← Nat.cast_smul_eq_nsmul R]
  rw [hallInner_of_stableSchur_sum_smul, ite_eq_left (Finset.mem_univ _), ofPartition_toPartition]

/-- *A skew Schur function vanishes unless the inner diagram is contained in the outer one*:
$`s_{\lambda/\mu} = 0` when $`\mu \not\le \lambda`, even when $`|\mu| \le |\lambda|`. -/
theorem skewSchur_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬inner ≤ outer) :
    skewSchur R inner outer = 0 := by
  by_cases hc : inner.card ≤ outer.card
  · rw [skewSchur_eq_sum_natCard_lrTableau (Nat.sub_add_cancel hc)]
    refine Finset.sum_eq_zero fun ν _ => ?_
    -- A Littlewood–Richardson tableau of shape `λ/μ` exists only when `μ ≤ λ`.
    have : IsEmpty (LRTableau inner outer (ofPartition ν)) := ⟨fun T => h T.val.le⟩
    rw [Nat.card_of_isEmpty, zero_smul]
  · exact DirectSum.ext fun k => by rw [skewSchur_apply_eq_zero (by omega), DirectSum.zero_apply]

/-- *A skew Schur function vanishes when the inner diagram is larger*: $`s_{\lambda/\mu} = 0` when
$`|\lambda| < |\mu|`. -/
@[simp]
theorem skewSchur_eq_zero_of_card_lt {inner outer : YoungDiagram} (h : outer.card < inner.card) :
    skewSchur R inner outer = 0 :=
  skew_of_of_eq_zero_of_lt _ _ h

/-- *A skew Schur function is its homogeneous component of degree $`|\lambda| - |\mu|`*: if
$`n + |\mu| = |\lambda|`, then the component of $`s_{\lambda/\mu}` in degree {lean}`n`, placed back
in $`\Lambda_R`, is $`s_{\lambda/\mu}`. -/
@[simp]
theorem of_skewSchur_apply {inner outer : YoungDiagram} {n : ℕ} (h : n + inner.card = outer.card) :
    of _ n (skewSchur R inner outer n) = skewSchur R inner outer := by
  obtain rfl : n = outer.card - inner.card := by omega
  exact of_skew_of_of_apply _ _

/-- *The Leibniz rule for skewing a product by a Schur function, in skew Schur functions*:
$`s_{\lambda}^{\perp} \circ s_{\mu} = \sum_{\tau} s_{\mu/\tau} \circ s_{\lambda/\tau}^{\perp}`, the
sum running over the partitions $`\tau` of the $`j \le |\lambda|`, where $`s_{\mu}` and
$`s_{\mu/\tau}` stand for multiplication by them. It comes from the coproduct
$`\Delta s_{\lambda} = \sum_{\tau} s_{\tau} \otimes s_{\tau}^{\perp} s_{\lambda}`. -/
theorem skew_comp_mulLeft_eq_sum {inner₁ inner₂ : YoungDiagram} :
    skew R (of _ inner₁.card (stableSchur R (shapePartition inner₁))) ∘ₗ
        LinearMap.mulLeft R (of _ inner₂.card (stableSchur R (shapePartition inner₂)) :
          SymmetricFunction R) =
      ∑ j ∈ Finset.range (inner₁.card + 1), ∑ τ : j.Partition,
        LinearMap.mulLeft R (skewSchur R (ofPartition τ) inner₂) ∘ₗ
          skew R (skewSchur R (ofPartition τ) inner₁) := by
  have hskew (j : ℕ) (τ : j.Partition) (x : YoungDiagram) :
      skew R (schurBasis R ⟨j, τ⟩) (of _ x.card (stableSchur R (shapePartition x))) =
        skewSchur R (ofPartition τ) x := by
    rw [schurBasis_apply, skewSchur_def, of_stableSchur_shapePartition_ofPartition]
  -- Only the partitions `τ` with `|τ| ≤ |λ|` have `s_τ^⊥ s_λ ≠ 0`.
  let S : Finset (Σ n : ℕ, n.Partition) := (Finset.range (inner₁.card + 1)).sigma fun _ =>
    Finset.univ
  have hS : ∀ τ ∉ S, skew R (schurBasis R τ)
      (of _ inner₁.card (stableSchur R (shapePartition inner₁))) = 0 := fun ⟨j, τ⟩ hτ => by
    rw [hskew, skewSchur_eq_zero_of_card_lt]
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true, not_lt] at hτ
    rw [card_ofPartition]
    omega
  rw [skew_comp_mulLeft
    { index := S
      left := schurBasis R
      right := fun τ => skew R (schurBasis R τ) _
      eq := (comul_eq_sum_tmul_skew _ hS).symm }, Finset.sum_sigma]
  simp only [hskew]

/-- *Skewing by the empty diagram*: $`s_{\lambda/\emptyset} = s_{\lambda}`. -/
@[simp]
theorem skewSchur_bot (outer : YoungDiagram) :
    skewSchur R ⊥ outer = of _ outer.card (stableSchur R (shapePartition outer)) := by
  rw [skewSchur_def, of_stableSchur_shapePartition_bot, map_one, one_apply_eq_self]

/-- *A diagram skewed by itself*: $`s_{\lambda/\lambda} = 1`. -/
@[simp]
theorem skewSchur_self (outer : YoungDiagram) : skewSchur R outer outer = 1 := by
  rw [skewSchur_eq_sum (zero_add _), Fintype.sum_unique, stableSchur_eq_stableSymmetricOne]
  simp

/-- *$`\omega s_{\lambda/\mu} = s_{\lambda^t/\mu^t}`*: the involution $`\omega` sends a skew Schur
function to the skew Schur function of the transposed diagrams. -/
@[simp]
theorem omega_skewSchur (inner outer : YoungDiagram) :
    omega R (skewSchur R inner outer) = skewSchur R inner.transpose outer.transpose := by
  rw [skewSchur_def, omega_skew_apply, omega_of_stableSchur_shapePartition,
    omega_of_stableSchur_shapePartition, skewSchur_def]

/-- *The coproduct of a skew Schur function*:
$`\Delta s_{\lambda/\mu} = \sum_{\mu \le \nu \le \lambda} s_{\nu/\mu} \otimes s_{\lambda/\nu}`. It
is the image of $`\Delta s_{\lambda} = \sum_{\nu \le \lambda} s_{\nu} \otimes s_{\lambda/\nu}` under
$`s_{\mu}^{\perp} \otimes \operatorname{id}`, since skewing commutes with the coproduct
({name}`TauCeti.SymmetricFunction.comul_skew_apply_eq_rTensor`); the terms with $`\mu \not\le \nu`
vanish. -/
@[simp]
theorem comul_skewSchur (inner outer : YoungDiagram) :
    Coalgebra.comul (R := R) (skewSchur R inner outer) =
      ∑ ν ∈ Finset.Icc inner outer, skewSchur R inner ν ⊗ₜ[R] skewSchur R ν outer := by
  classical
  -- Index the expansion of `Δ s_λ` in the Schur basis by the diagrams `ν ≤ λ`.
  let S : Finset (Σ n : ℕ, n.Partition) :=
    (Finset.Iic outer).image fun ν => ⟨ν.card, shapePartition ν⟩
  have hS : ∀ τ ∉ S, skew R (schurBasis R τ)
      (of _ outer.card (stableSchur R (shapePartition outer))) = 0 := by
    rintro ⟨n, τ⟩ hτ
    obtain ⟨ν, rfl, rfl⟩ : ∃ (ν : YoungDiagram) (h : ν.card = n), ν.toPartition h = τ :=
      ⟨_, _, toPartition_ofPartition⟩
    rw [toPartition_eq_shapePartition] at hτ ⊢
    rw [schurBasis_apply, ← skewSchur_def]
    exact skewSchur_eq_zero_of_not_le fun hle =>
      hτ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr hle))
  rw [skewSchur_def, comul_skew_apply_eq_rTensor, comul_eq_sum_tmul_skew _ hS,
    Finset.sum_image fun ν _ ν' _ h => by
      simpa only [ofPartition_shapePartition] using
        congrArg (fun α : Σ n : ℕ, n.Partition => ofPartition α.2) h, map_sum]
  simp only [LinearMap.rTensor_tmul, schurBasis_apply, ← skewSchur_def]
  -- Only the diagrams `ν ≥ μ` contribute, since `s_(ν/μ) = 0` otherwise.
  refine (Finset.sum_subset (fun ν hν => Finset.mem_Iic.mpr (Finset.mem_Icc.mp hν).2)
    fun ν hνo hν => ?_).symm
  rw [skewSchur_eq_zero_of_not_le fun hle => hν (Finset.mem_Icc.mpr ⟨hle, Finset.mem_Iic.mp hνo⟩),
    TensorProduct.zero_tmul]

open scoped Classical in
/-- *The adjoint Pieri rule*: for a partition {lean}`μ` of $`n + r`,
$`h_r^{\perp} s_{\mu} = \sum_{\nu} s_{\nu}`, the sum running over the partitions $`\nu` of {lean}`n`
whose diagram is contained in that of {lean}`μ` with a horizontal strip as complement. -/
theorem skew_of_stableHsymm_apply_of_stableSchur {n r : ℕ} (μ : (n + r).Partition) :
    skew R (of _ r (stableHsymm R r)) (of _ (n + r) (stableSchur R μ)) =
      ∑ ν : n.Partition with (ofPartition μ).InterlacedBy (ofPartition ν),
        of _ n (stableSchur R ν) := by
  simp_rw [skew_of_apply_of_eq_sum _ _ rfl, of_stableHsymm_mul_of_stableSchur,
    hallInner_of_stableSchur_sum, Finset.mem_filter, Finset.mem_univ, true_and, ite_smul,
    one_smul, zero_smul, Finset.sum_filter]

open scoped Classical in
/-- *The adjoint dual Pieri rule*: for a partition {lean}`μ` of $`n + r`,
$`e_r^{\perp} s_{\mu} = \sum_{\nu} s_{\nu}`, the sum running over the partitions $`\nu` of {lean}`n`
whose diagram is contained in that of {lean}`μ` with a vertical strip as complement. -/
theorem skew_of_stableEsymm_apply_of_stableSchur {n r : ℕ} (μ : (n + r).Partition) :
    skew R (of _ r (stableEsymm R r)) (of _ (n + r) (stableSchur R μ)) =
      ∑ ν : n.Partition with (ofPartition μ).IsVerticalStrip (ofPartition ν),
        of _ n (stableSchur R ν) := by
  simp_rw [skew_of_apply_of_eq_sum _ _ rfl, of_stableEsymm_mul_of_stableSchur,
    hallInner_of_stableSchur_sum, Finset.mem_filter, Finset.mem_univ, true_and, ite_smul,
    one_smul, zero_smul, Finset.sum_filter]

open scoped Classical in
/-- *The adjoint Murnaghan–Nakayama rule*: for a partition {lean}`μ` of $`n + r` with $`r \ne 0`,
$`p_r^{\perp} s_{\mu} = \sum_{\nu} (-1)^{\operatorname{ht}(\mu/\nu)} s_{\nu}`, the sum running over
the partitions $`\nu` of {lean}`n` whose diagram is contained in that of {lean}`μ` with a rim hook
as complement. -/
theorem skew_of_stablePsum_apply_of_stableSchur {n r : ℕ} (hr : r ≠ 0) (μ : (n + r).Partition) :
    skew R (of _ r (stablePsum R hr)) (of _ (n + r) (stableSchur R μ)) =
      ∑ ν : n.Partition with (ofPartition μ).IsRimHook (ofPartition ν),
        (-1 : R) ^ (ofPartition μ).rimHookHeight (ofPartition ν) • of _ n (stableSchur R ν) := by
  simp_rw [skew_of_apply_of_eq_sum _ _ rfl, of_stablePsum_mul_of_stableSchur,
    hallInner_of_stableSchur_sum_smul, Finset.mem_filter, Finset.mem_univ, true_and, ite_smul,
    zero_smul, Finset.sum_filter]

/-- *Skewing a Schur function by $`h_1` removes a corner*:
$`h_1^{\perp} s_{\lambda} = \sum_c s_{\lambda - c}`, the sum running over the corners $`c` of
$`\lambda`, where $`\lambda - c` is $`\lambda` with the cell $`c` erased. -/
theorem skew_of_stableHsymm_one_apply_of_stableSchur (outer : YoungDiagram) :
    skew R (of _ 1 (stableHsymm R 1)) (of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ c ∈ outer.corners,
        of _ (outer.erase c).card (stableSchur R (shapePartition (outer.erase c))) := by
  by_cases h0 : outer.card = 0
  · -- An empty diagram has no corners, and `h_1^⊥` kills the symmetric functions of degree `0`.
    have hc : outer.corners = ∅ := Finset.eq_empty_of_forall_notMem fun c hc => by
      have := (mem_corners.mp hc).card_pos
      omega
    rw [hc, Finset.sum_empty]
    exact DirectSum.ext fun k => by
      rw [skew_of_of_apply_eq_zero _ _ (by omega), DirectSum.zero_apply]
  obtain ⟨n, hn⟩ : ∃ n, outer.card = n + 1 := Nat.exists_eq_add_one.mpr (by omega)
  -- Since `h_1 = p_1`, this is the adjoint Murnaghan–Nakayama rule for rim hooks of one cell,
  -- which are the corners, of height `0`.
  rw [← of_stableSchur_toPartition outer hn, ← stablePsum_one,
    skew_of_stablePsum_apply_of_stableSchur, ofPartition_toPartition]
  refine (Finset.sum_congr rfl fun ν _ => ?_).trans
    ((sum_isRimHook_ofPartition_eq_sum_corners hn fun D => (-1 : R) ^ outer.rimHookHeight D •
      of _ D.card (stableSchur R (shapePartition D))).trans
      (Finset.sum_congr rfl fun c hc => ?_))
  · rw [of_stableSchur_shapePartition_ofPartition]
  · rw [(mem_corners.mp hc).rimHookHeight_erase, pow_zero, one_smul]

/-- *Skewing by $`h_1` removes a corner*:
$`h_1^{\perp} s_{\lambda/\mu} = \sum_c s_{(\lambda - c)/\mu}`, the sum running over the corners $`c`
of the outer diagram $`\lambda`, where $`\lambda - c` is $`\lambda` with the cell $`c` erased. For
$`\mu = \emptyset` it is
{name}`TauCeti.SymmetricFunction.skew_of_stableHsymm_one_apply_of_stableSchur`. -/
theorem skew_of_stableHsymm_one_apply_skewSchur (inner outer : YoungDiagram) :
    skew R (of _ 1 (stableHsymm R 1)) (skewSchur R inner outer) =
      ∑ c ∈ outer.corners, skewSchur R inner (outer.erase c) := by
  have hcomm := LinearMap.congr_fun ((commute_skew (of _ 1 (stableHsymm R 1))
    (of _ inner.card (stableSchur R (shapePartition inner)))).eq)
    (of _ outer.card (stableSchur R (shapePartition outer)))
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply] at hcomm
  simp only [skewSchur_def]
  rw [hcomm, skew_of_stableHsymm_one_apply_of_stableSchur, map_sum]

/-- *$`\langle s_{\lambda/\mu}, h_1^n\rangle` counts the standard skew tableaux*: for
$`n = |\lambda| - |\mu|` the pairing of the skew Schur function $`s_{\lambda/\mu}` with $`h_1^n` is
the number of standard tableaux of shape $`\lambda/\mu`, both sides vanishing unless
$`\mu \le \lambda`. -/
theorem hallInner_skewSchur_of_stableHsymm_one_pow (inner outer : YoungDiagram) :
    hallInner R (skewSchur R inner outer) (of _ 1 (stableHsymm R 1) ^ (outer.card - inner.card)) =
      Fintype.card (SkewStandardYoungTableau inner outer) := by
  induction hn : outer.card - inner.card generalizing outer with
  | zero =>
    by_cases hle : inner ≤ outer
    · obtain rfl : inner = outer := YoungDiagram.ext (Finset.eq_of_subset_of_card_le
        (YoungDiagram.cells_subset_iff.mpr hle) (by simp only [YoungDiagram.card] at hn; omega))
      rw [skewSchur_self, pow_zero, hallInner_one_left, Bialgebra.counit_one, Fintype.card_unique,
        Nat.cast_one]
    · have : IsEmpty (SkewStandardYoungTableau inner outer) := ⟨fun T => hle T.le⟩
      rw [skewSchur_eq_zero_of_not_le hle, map_zero, LinearMap.zero_apply, Fintype.card_eq_zero,
        Nat.cast_zero]
  | succ n ih =>
    have hlt : inner.card < outer.card := by omega
    rw [pow_succ', ← hallInner_skew, skew_of_stableHsymm_one_apply_skewSchur, map_sum,
      LinearMap.sum_apply, SkewStandardYoungTableau.card_eq_sum_corners hlt,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun c hc => ih (outer.erase c) ?_
    have := (YoungDiagram.mem_corners.mp hc).card_erase
    omega

/-! ### Specialization to finitely many variables -/

/-- *The adjoint Pieri rule*: $`h_k^{\perp} s_{\lambda} = \sum s_{\nu}`, the sum over the diagrams
$`\nu` of size $`|\lambda| - k` such that $`\lambda/\nu` is a horizontal strip. These are exactly
the $`\nu` for which $`s_{\lambda}` occurs in $`h_k s_{\nu}` by the Pieri rule. -/
theorem skew_of_stableHsymm_apply_of_stableSchur_shapePartition (k : ℕ) (outer : YoungDiagram) :
    skew R (of _ k (stableHsymm R k)) (of _ outer.card (stableSchur R (shapePartition outer))) =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer with ν.card + k = outer.card,
        of _ ν.card (stableSchur R (shapePartition ν)) := by
  classical
  refine ext_hallInner_of_stableSchur_shapePartition fun ν => ?_
  -- Both sides pair with `s_ν` to `1` exactly when `λ/ν` is a horizontal strip of `k` cells.
  have hpair {m : ℕ} (ρ : m.Partition) :
      hallInner R (of _ outer.card (stableSchur R (shapePartition outer)))
        (of _ m (stableSchur R ρ)) = if outer = YoungDiagram.ofPartition ρ then 1 else 0 := by
    rw [← of_stableSchur_shapePartition_ofPartition ρ, hallInner_of_stableSchur_shapePartition]
  rw [hallInner_skew, of_stableHsymm_mul_of_stableSchur, map_sum, map_sum, LinearMap.sum_apply]
  simp only [hpair, hallInner_of_stableSchur_shapePartition, ofPartition_shapePartition,
    Finset.sum_ite_eq', Finset.mem_filter, YoungDiagram.mem_interlacingShapes]
  by_cases hcard : ν.card + k = outer.card
  · have hρ (ρ : (ν.card + k).Partition) :
        outer = YoungDiagram.ofPartition ρ ↔ outer.toPartition hcard.symm = ρ := by
      rw [← YoungDiagram.ofPartition_injective.eq_iff, YoungDiagram.ofPartition_toPartition,
        eq_comm]
    simp only [hρ, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      YoungDiagram.ofPartition_toPartition, hcard, and_true]
    exact if_congr ⟨fun h => ⟨h, YoungDiagram.colLen_le_of_le h.le 0⟩, fun h => h.1⟩ rfl rfl
  · have hρ (ρ : (ν.card + k).Partition) : outer ≠ YoungDiagram.ofPartition ρ := fun h =>
      hcard (by rw [h, YoungDiagram.card_ofPartition])
    simp [hρ, hcard]

/-- *The adjoint Pieri rule for skew Schur functions*:
$`h_k^{\perp} s_{\lambda/\mu} = \sum s_{\nu/\mu}`, the sum over the diagrams $`\nu` of size
$`|\lambda| - k` such that $`\lambda/\nu` is a horizontal strip. Skewing by $`h_k` commutes with
skewing by $`s_{\mu}`, and acts on $`s_{\lambda}` by
{name}`TauCeti.SymmetricFunction.skew_of_stableHsymm_apply_of_stableSchur_shapePartition`. -/
theorem skew_of_stableHsymm_apply_skewSchur (k : ℕ) (inner outer : YoungDiagram) :
    skew R (of _ k (stableHsymm R k)) (skewSchur R inner outer) =
      ∑ ν ∈ YoungDiagram.interlacingShapes (outer.colLen 0) outer with ν.card + k = outer.card,
        skewSchur R inner ν := by
  simp only [skewSchur_def]
  rw [← mul_apply_eq_comp, ← (commute_skew _ _).eq, mul_apply_eq_comp,
    skew_of_stableHsymm_apply_of_stableSchur_shapePartition, map_sum]

/-- *The skew Schur function is the generating function of skew tableaux*: its specialization to
{lean}`d` variables is the skew Schur polynomial, the sum of the weight monomials of the
semistandard tableaux of shape $`\lambda/\mu` with entries below {lean}`d`. -/
@[simp]
theorem specialization_skewSchur (d : ℕ) (inner outer : YoungDiagram) :
    specialization R d (skewSchur R inner outer) = skewSchurPoly d R inner outer := by
  classical
  induction d generalizing outer with
  | zero =>
    ext a
    rw [← hallInner_prod_of_stableHsymm, Finset.univ_eq_empty, Finset.prod_empty, hallInner_comm,
      hallInner_skewSchur, mul_one, hallInner_of_stableSchur_shapePartition, skewSchurPoly_zero,
      Subsingleton.elim a 0]
    simp only [eq_comm (a := outer)]
    split_ifs <;> simp
  | succ d ih =>
    ext a
    -- Skewing by `h_(a d)` follows the adjoint Pieri rule; the skew tableaux satisfy the same
    -- recursion.
    rw [coeff_specialization_succ, skew_of_stableHsymm_apply_skewSchur, map_sum, coeff_sum,
      coeff_skewSchurPoly_succ]
    exact Finset.sum_congr rfl fun ν _ => by rw [ih]

/-! ### The coproduct of a Schur function -/

/-- *The coproduct formula for Schur functions*:
$`\Delta s_{\lambda} = \sum_{\mu \le \lambda} s_{\mu} \otimes s_{\lambda/\mu}`, the sum over the
diagrams $`\mu` contained in $`\lambda`. -/
theorem comul_of_stableSchur_shapePartition (outer : YoungDiagram) :
    Coalgebra.comul (R := R) (of _ outer.card (stableSchur R (shapePartition outer)) :
        SymmetricFunction R) =
      ∑ μ ∈ (YoungDiagram.finite_Iic outer).toFinset,
        of _ μ.card (stableSchur R (shapePartition μ)) ⊗ₜ[R] skewSchur R μ outer := by
  classical
  -- Index the terms of the expansion of `Δ s_λ` in the Schur basis by the diagrams `μ ≤ λ`.
  rw [comul_eq_sum_tmul_skew _ (S := (YoungDiagram.finite_Iic outer).toFinset.image
    fun μ => ⟨μ.card, shapePartition μ⟩) ?_, Finset.sum_image fun μ _ ν _ h => ?_]
  · simp only [schurBasis_apply, skewSchur_def]
  · simpa only [ofPartition_shapePartition] using
      congrArg (fun α : Σ n : ℕ, n.Partition => YoungDiagram.ofPartition α.2) h
  · rintro ⟨n, ν⟩ hν
    obtain ⟨μ, rfl, rfl⟩ : ∃ (μ : YoungDiagram) (h : μ.card = n), μ.toPartition h = ν :=
      ⟨_, _, YoungDiagram.toPartition_ofPartition⟩
    rw [toPartition_eq_shapePartition] at hν ⊢
    rw [schurBasis_apply, ← skewSchur_def]
    exact skewSchur_eq_zero_of_not_le fun hle =>
      hν (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).mpr hle))

end TauCeti.SymmetricFunction
