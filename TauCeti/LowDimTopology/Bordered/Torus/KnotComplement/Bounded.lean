/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A bounded model of a knot complement at the framing $`2\tau`

The type $`D` structure {name}`TauCeti.SimplifiedKnotComplex.typeD` of a knot complement with
framing $`n`, built from simplified arrow data $`C` in
{module}`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic`, has at the framing
$`n = 2\tau` the unstable chain $`\xi_0 \to \rho_{12} \otimes \eta_0`. When $`\xi_0 = \eta_0` this
arrow is a loop, as for the unknot with framing $`0`, whose structure is
$`\delta^1 x = \rho_{12} \otimes x`; the structure is then not bounded, and its pairing with the
solid-torus module $`M_0`, whose operations
$`m_{k+3}(x, \rho_2, \rho_{12}, \ldots, \rho_{12}, \rho_1)` never vanish, would be an infinite sum.
This file constructs a homotopy equivalent model which is bounded, generalizing the model
{name}`TauCeti.StrandsAlgebra.torusBoundedRho₁₂TypeD` of $`\delta^1 x = \rho_{12} \otimes x`.

The *bounded model* {forward}`TauCeti.SimplifiedKnotComplex.boundedTypeD` has the generators of
$`\operatorname{typeD}_C(2\tau)` and two more generators $`\nu_0 = \operatorname{inr}(0)` and
$`\nu_1 = \operatorname{inr}(1)` at the idempotent $`\iota_1`. It keeps the coefficients of
$`\operatorname{typeD}_C(2\tau)` except the arrow $`\xi_0 \to \rho_{12} \otimes \eta_0`, which it
replaces by the zigzag

$`\xi_0 \to \rho_1 \otimes \nu_1`, $`\nu_0 \to \iota_1 \otimes \nu_1`,
$`\nu_0 \to \rho_2 \otimes \eta_0`,

with $`\eta_0` written in the basis $`\xi`. Its structure equation holds since $`\rho_2 \rho_1 = 0`,
no coefficient leaves $`\nu_1` or enters $`\nu_0`, and the products of the old coefficients with the
removed arrow vanish in {name}`TauCeti.SimplifiedKnotComplex.typeD` of $`C` at the framing $`2`
times {name}`TauCeti.SimplifiedKnotComplex.tau` of $`C` already: nothing that leads into $`\xi_0` is
followed by $`\rho_1`, and nothing that leaves $`\eta_0` follows $`\rho_2`, since no horizontal
arrow starts at $`\eta_0`.

* *Homotopy equivalence.* Cancelling the arrow $`\nu_0 \to \nu_1`, labelled by the idempotent, gives
  back the arrow $`\xi_0 \to \rho_1 \rho_2 \otimes \eta_0 = \rho_{12} \otimes \eta_0`. Over a ring
  of characteristic two the two structures are homotopy equivalent, by explicit morphisms $`F` and
  $`G` with $`F G = 1` and an explicit homotopy $`H` with $`\partial H = G F + 1`
  ({forward}`TauCeti.SimplifiedKnotComplex.exists_homotopyEquiv_typeD_boundedTypeD`).
* *Boundedness.* When the two simplified bases coincide, the coefficients of the model increase a
  height function, whether or not $`\xi_0 = \eta_0`, so the model is bounded
  ({forward}`TauCeti.SimplifiedKnotComplex.isBounded_boundedTypeD`), unlike
  {name}`TauCeti.SimplifiedKnotComplex.typeD` of $`C` at the framing $`2` times
  {name}`TauCeti.SimplifiedKnotComplex.tau` of $`C` itself when $`\xi_0 = \eta_0`.

Its pairing with $`M_0`, which computes the filling with framing $`2\tau`, is in
{module -checked}`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Pairing`. These are algebraic
structures: identifying them with the type $`D` structures of knot complements defined by
holomorphic curves is not part of this file.

## Main definitions

* {forward}`TauCeti.SimplifiedKnotComplex.BoundedGen`: the generators of the bounded model.
* {forward}`TauCeti.SimplifiedKnotComplex.boundedTypeD`: the bounded model at the framing $`2\tau`.

## Main results

* {forward}`TauCeti.SimplifiedKnotComplex.boundedTypeD_coeff_inl_inl` and the neighbouring
  lemmas {forward}`TauCeti.SimplifiedKnotComplex.boundedTypeD_coeff_inl_inr`,
  {forward}`TauCeti.SimplifiedKnotComplex.boundedTypeD_coeff_inr_inl`,
  {forward}`TauCeti.SimplifiedKnotComplex.boundedTypeD_coeff_inr_inr` and
  {forward}`TauCeti.SimplifiedKnotComplex.boundedTypeD_coeff_eq`: the coefficients of the model.
* {forward}`TauCeti.SimplifiedKnotComplex.isBounded_boundedTypeD`: the model is bounded when the two
  simplified bases coincide.
* {forward}`TauCeti.SimplifiedKnotComplex.exists_homotopyEquiv_typeD_boundedTypeD`: the model is
  homotopy equivalent to the type $`D` structure with framing $`2\tau`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (boundedness and homotopy equivalences of type $`D` structures), Chapter 11 and
  Appendix A, Theorem A.11 (the type $`D` structures of knot complements).
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra

namespace SimplifiedKnotComplex

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G] [Fintype V]
  [DecidableEq V] [Fintype H] [DecidableEq H] (C : SimplifiedKnotComplex R G V H)

/-- The generators of the bounded model at the framing $`2\tau`: the generators of the type $`D`
structure {name}`TauCeti.SimplifiedKnotComplex.typeD` of $`C` at the framing $`2` times
{name}`TauCeti.SimplifiedKnotComplex.tau` of $`C`, and two more generators
$`\nu_0 = \operatorname{inr}(0)` and $`\nu_1 = \operatorname{inr}(1)` at the idempotent $`\iota_1`.
-/
abbrev BoundedGen : Type _ :=
  C.Gen (2 * C.tau) ⊕ Fin 2

/-- Decidable equality of the generators of the bounded model, assembled from that of its two
summands: the instance found by unfolding {name}`BoundedGen` exceeds the size bound of typeclass
synthesis. -/
instance instDecidableEqBoundedGen : DecidableEq C.BoundedGen :=
  @instDecidableEqSum _ _ inferInstance inferInstance

/-- The coefficients of the arrow $`\xi_0 \to \rho_1 \otimes \nu_1`, as a column on the generators
of the type $`D` structure with framing $`2\tau`. -/
private def rho₁Col : C.Gen (2 * C.tau) → matchedSummand R genusOne.pair 1 :=
  Pi.single (.inl C.vertUnpaired) (oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1))

/-- The coefficients of the arrow $`\nu_0 \to \rho_2 \otimes \eta_0`, with $`\eta_0` written in the
basis $`\xi`, as a row on the generators of the type $`D` structure with framing $`2\tau`. -/
private def rho₂Row : C.Gen (2 * C.tau) → matchedSummand R genusOne.pair 1 :=
  Sum.elim (fun b ↦ (C.basisChange : Matrix G G R) C.horizUnpaired b •
    oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)) 0

/-- Nothing that leads into $`\xi_0` is followed by $`\rho_1`: the coefficients into $`\xi_0` are
$`\rho_2` and $`\rho_{12}`. -/
private theorem typeD_coeff_mulVec_rho₁Col : (C.typeD (2 * C.tau)).coeff *ᵥ rho₁Col C = 0 := by
  funext x
  rw [rho₁Col, Matrix.mulVec_single]
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;>
    simp [oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]

/-- Nothing that leaves $`\eta_0` follows $`\rho_2`: the coefficients $`\rho_3` out of the knot
complex lead into the horizontal chains, none of which starts at $`\eta_0`. -/
private theorem rho₂Row_vecMul_typeD_coeff : rho₂Row C ᵥ* (C.typeD (2 * C.tau)).coeff = 0 := by
  funext z
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases z with b | ⟨v, k⟩ | ⟨h, k⟩ | j
  · simp [rho₂Row, oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]
  · simp [rho₂Row, mul_add,
      oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]
  · by_cases hk : (k : ℕ) = 0
    · -- The coefficients are those of `(P P⁻¹) η₀ (s h) = 0`, since `s h ≠ η₀`.
      simp [rho₂Row, hk, smul_smul, ← Finset.sum_smul,
        mul_comm (((C.basisChange⁻¹ : (Matrix G G R)ˣ) : Matrix G G R) _ _), ← Matrix.mul_apply,
        Matrix.one_apply_ne (C.horizSource_ne_horizUnpaired h).symm]
    · simp [rho₂Row, hk]
  · simp [rho₂Row]

/-- $`\rho_2` is never followed by $`\rho_1`. -/
private theorem rho₂Row_dotProduct_rho₁Col : rho₂Row C ⬝ᵥ rho₁Col C = 0 := by
  simp [rho₁Col, rho₂Row, dotProduct_single,
    oneStrandChord_mul_oneStrandChord_of_ne _ _ _ (by decide : (2 : Fin 4) ≠ 0)]

/-- The idempotent $`\iota_1 = I(\{1, 3\})`. -/
private abbrev iota₁ : matchedSummand R genusOne.pair 1 :=
  oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)

/-- *The bounded model of the type $`D` structure with framing $`2\tau`*, over the torus algebra.
Its generators are those of {lean}`C.typeD (2 * C.tau)` and two more generators $`\nu_0`, $`\nu_1`
at $`\iota_1`. Its coefficients are those of {lean}`C.typeD (2 * C.tau)` with the arrow
$`\xi_0 \to \rho_{12} \otimes \eta_0` of the unstable chain removed, together with the arrows
$`\xi_0 \to \rho_1 \otimes \nu_1`, $`\nu_0 \to \rho_2 \otimes \eta_0` and
$`\nu_0 \to \iota_1 \otimes \nu_1`, with $`\eta_0` written in the basis $`\xi`. Cancelling the arrow
$`\nu_0 \to \nu_1` labelled by the idempotent gives back the arrow
$`\xi_0 \to \rho_1 \rho_2 \otimes \eta_0 = \rho_{12} \otimes \eta_0`, so the two structures are
homotopy equivalent
({forward}`TauCeti.SimplifiedKnotComplex.exists_homotopyEquiv_typeD_boundedTypeD`). Unlike
{lean}`C.typeD (2 * C.tau)` when $`\xi_0 = \eta_0`, the model is bounded when the two simplified
bases coincide ({forward}`TauCeti.SimplifiedKnotComplex.isBounded_boundedTypeD`). -/
def boundedTypeD : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) C.BoundedGen where
  idem := Sum.elim (C.typeD (2 * C.tau)).idem fun _ ↦ Set.rangeFactorization genusOne.pair 1
  coeff := Matrix.fromBlocks
    ((C.typeD (2 * C.tau)).coeff - Matrix.vecMulVec (rho₁Col C) (rho₂Row C))
    (Matrix.vecMulVec (rho₁Col C) (Pi.single 1 1)) (Matrix.vecMulVec (Pi.single 0 1) (rho₂Row C))
    (Matrix.single 0 1 iota₁)
  idem_mul_coeff x y := by
    rcases x with (a | ⟨v, k⟩ | ⟨h, k⟩ | j) | i <;>
      rcases y with (b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i'
    all_goals simp [rho₁Col, rho₂Row, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single_apply,
      mul_add, mul_ite, genusOne_pair_zero, genusOne_pair_one]
  coeff_mul_idem x y := by
    rcases x with (a | ⟨v, k⟩ | ⟨h, k⟩ | j) | i <;>
      rcases y with (b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i'
    all_goals simp [rho₁Col, rho₂Row, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.single_apply,
      add_mul, ite_mul, genusOne_pair_zero, genusOne_pair_one, genusOne_pair_two,
      genusOne_pair_three]
  map_coeff_add_coeff_mul_coeff := by
    -- The torus algebra has no differential. In the block product, every product of the rank-one
    -- blocks passes through `ρ₂ ρ₁ = 0`, or through `ν₀` or `ν₁` in the wrong order, and the
    -- products of the old coefficients with the removed arrow `ξ₀ → ρ₁₂ ⊗ η₀` vanish.
    rw [Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl, zero_add,
      Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_zero]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      (C.typeD (2 * C.tau)).coeff_mul_coeff_eq_zero_of_map_coeff_eq_zero
        (Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl), typeD_coeff_mulVec_rho₁Col,
      rho₂Row_vecMul_typeD_coeff, rho₂Row_dotProduct_rho₁Col, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec]
    have h₁ : (Pi.single 1 1 : Fin 2 → matchedSummand R genusOne.pair 1) ⬝ᵥ Pi.single 0 1 = 0 := by
      simp [dotProduct_single]
    simp only [h₁]
    ext (x | x) (y | y) <;> simp [Matrix.vecMulVec_apply]

@[simp]
theorem boundedTypeD_idem_inl (x : C.Gen (2 * C.tau)) :
    C.boundedTypeD.idem (.inl x) = (C.typeD (2 * C.tau)).idem x :=
  (rfl)

@[simp]
theorem boundedTypeD_idem_inr (j : Fin 2) :
    C.boundedTypeD.idem (.inr j) = Set.rangeFactorization genusOne.pair 1 :=
  (rfl)

/-- The coefficients between the old generators are those of {lean}`C.typeD (2 * C.tau)`, except
that the arrow $`\xi_0 \to \rho_{12} \otimes \eta_0` between generators of the knot complex is
removed. -/
@[simp]
theorem boundedTypeD_coeff_inl_inl (x y : C.Gen (2 * C.tau)) :
    C.boundedTypeD.coeff (.inl x) (.inl y) =
      if x.isLeft ∧ y.isLeft then 0 else (C.typeD (2 * C.tau)).coeff x y := by
  rcases x with a | x <;> rcases y with b | y <;>
    simp [boundedTypeD, rho₁Col, rho₂Row, Matrix.vecMulVec_apply, Pi.single_apply]

/-- The coefficient $`\rho_1` from $`\xi_0` to $`\nu_1`. -/
@[simp]
theorem boundedTypeD_coeff_inl_inr (x : C.Gen (2 * C.tau)) (j : Fin 2) :
    C.boundedTypeD.coeff (.inl x) (.inr j) =
      if x = .inl C.vertUnpaired ∧ j = 1 then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1)
      else 0 := by
  simp only [boundedTypeD, Matrix.fromBlocks_apply₁₂, Matrix.vecMulVec_apply, rho₁Col,
    Pi.single_apply, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- The coefficients $`\rho_2` from $`\nu_0` to the knot complex, those of $`\eta_0` in the basis
$`\xi`. -/
@[simp]
theorem boundedTypeD_coeff_inr_inl (j : Fin 2) (y : C.Gen (2 * C.tau)) :
    C.boundedTypeD.coeff (.inr j) (.inl y) =
      if j = 0 then
        Sum.elim (fun b ↦ (C.basisChange : Matrix G G R) C.horizUnpaired b •
          oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)) 0 y
      else 0 := by
  simp [boundedTypeD, rho₂Row, Matrix.vecMulVec_apply, Pi.single_apply]

/-- The coefficient $`\iota_1` from $`\nu_0` to $`\nu_1`. -/
@[simp]
theorem boundedTypeD_coeff_inr_inr (j j' : Fin 2) :
    C.boundedTypeD.coeff (.inr j) (.inr j') =
      if j = 0 ∧ j' = 1 then oneStrandIdem R genusOne.pair (Set.rangeFactorization genusOne.pair 1)
      else 0 := by
  simp only [boundedTypeD, Matrix.fromBlocks_apply₂₂, Matrix.single_apply, @eq_comm _ (0 : Fin 2),
    @eq_comm _ (1 : Fin 2)]

/-! ### Boundedness -/

open scoped Classical in
/-- A height function on the generators of the bounded model which its coefficients increase when
the two simplified bases coincide. In increasing order: $`\nu_0` and the sources of the horizontal
arrows, the horizontal chains, the other generators of the basis $`\xi`, and last $`\nu_1` and the
vertical chains. -/
private def boundedHeight : C.BoundedGen → ℕ
  | .inl (.inl a) => if a ∈ Set.range C.horizSource then 0 else Finset.univ.sup C.horizLength + 1
  | .inl (.inr (.inl ⟨v, k⟩)) => Finset.univ.sup C.horizLength + 2 + (C.vertLength v - k)
  | .inl (.inr (.inr (.inl ⟨_, k⟩))) => 1 + k
  | .inl (.inr (.inr (.inr _))) => 0
  | .inr j => if j = 0 then 0 else Finset.univ.sup C.horizLength + 2

/-- *The bounded model is bounded* when the vertically and horizontally simplified bases coincide,
whether or not $`\xi_0 = \eta_0`: its coefficients then increase a height function. -/
theorem isBounded_boundedTypeD (hP : C.basisChange = 1) : C.boundedTypeD.IsBounded := by
  refine C.boundedTypeD.isBounded_of_lt (boundedHeight C) fun x y hxy ↦ ?_
  have hsup (h : H) := Finset.le_sup (f := C.horizLength) (Finset.mem_univ h)
  have hη : C.horizUnpaired ∉ Set.range C.horizSource := fun ⟨h, hh⟩ ↦
    C.horizSource_ne_horizUnpaired h hh
  have hT (h : H) : C.horizTarget h ∉ Set.range C.horizSource := fun ⟨h', hh⟩ ↦
    C.horizTarget_ne_horizSource h h' hh.symm
  contrapose! hxy
  rcases x with (a | ⟨v, k⟩ | ⟨h, k⟩ | j) | i <;>
    rcases y with (b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i' <;>
    simp [hP, Matrix.one_apply] <;> grind [boundedHeight]

/-! ### The homotopy equivalence with the type $`D` structure with framing $`2\tau` -/

private theorem boundedTypeD_coeff_eq : C.boundedTypeD.coeff = Matrix.fromBlocks
    ((C.typeD (2 * C.tau)).coeff - Matrix.vecMulVec (rho₁Col C) (rho₂Row C))
    (Matrix.vecMulVec (rho₁Col C) (Pi.single 1 1)) (Matrix.vecMulVec (Pi.single 0 1) (rho₂Row C))
    (Matrix.single 0 1 iota₁) :=
  (rfl)

/-- The idempotent $`\iota_0` of $`\xi_0` fixes the coefficient $`\rho_1` out of it. -/
private theorem idMorphism_mulVec_rho₁Col :
    (C.typeD (2 * C.tau)).idMorphism *ᵥ rho₁Col C = rho₁Col C := by
  funext x
  rw [rho₁Col, Matrix.mulVec_single]
  rcases x with a | x <;> simp [Pi.single_apply, genusOne_pair_zero]

/-- The idempotent $`\iota_0` of the basis $`\xi` fixes the coefficients $`\rho_2` into it. -/
private theorem rho₂Row_vecMul_idMorphism :
    rho₂Row C ᵥ* (C.typeD (2 * C.tau)).idMorphism = rho₂Row C := by
  funext y
  rcases y with b | y <;>
    simp [rho₂Row, Matrix.vecMul, dotProduct, genusOne_pair_two]

/-- The morphism $`F` from the type $`D` structure with framing $`2\tau` to the bounded model:
$`F \xi_0 = \iota_0 \otimes \xi_0 + \rho_1 \otimes \nu_0`, and $`F x = \iota \otimes x` on the other
generators. -/
private def boundedIncl :
    Matrix (C.Gen (2 * C.tau)) C.BoundedGen (matchedSummand R genusOne.pair 1) :=
  Matrix.fromCols (C.typeD (2 * C.tau)).idMorphism (Matrix.vecMulVec (rho₁Col C) (Pi.single 0 1))

/-- The morphism {lean}`G` from the bounded model back to the type $`D` structure with framing
$`2\tau`: $`G \nu_1 = \rho_2 \otimes \eta_0`, $`G \nu_0 = 0`, and $`G x = \iota \otimes x` on the
old generators. -/
private def boundedProj :
    Matrix C.BoundedGen (C.Gen (2 * C.tau)) (matchedSummand R genusOne.pair 1) :=
  Matrix.fromRows (C.typeD (2 * C.tau)).idMorphism (Matrix.vecMulVec (Pi.single 1 1) (rho₂Row C))

/-- The homotopy {lean}`H` of the bounded model, with the single coefficient $`\iota_1` from
$`\nu_1` to $`\nu_0`. -/
private def boundedHomotopy :
    Matrix C.BoundedGen C.BoundedGen (matchedSummand R genusOne.pair 1) :=
  Matrix.fromBlocks 0 0 0 (Matrix.single 1 0 iota₁)

/-- $`F` respects the idempotents: on the old generators it is the identity morphism, and $`\rho_1`
starts at $`\iota_0` and ends at $`\iota_1`. -/
private theorem boundedIncl_mem_morphisms :
    boundedIncl C ∈ (C.typeD (2 * C.tau)).morphisms C.boundedTypeD := by
  rw [boundedIncl]
  have hι := (C.typeD (2 * C.tau)).idMorphism_mem_morphisms
    (isIdempotentElem_oneStrandIdem genusOne.pair)
  rw [TypeDStructure.mem_morphisms_iff]
  rintro x (y | j)
  · exact TypeDStructure.mem_morphisms_iff.1 hι x y
  · rcases eq_or_ne x (.inl C.vertUnpaired) with rfl | hx
    · fin_cases j <;>
        simp [rho₁Col, Matrix.vecMulVec_apply, genusOne_pair_zero, genusOne_pair_one]
    · simp [rho₁Col, Matrix.vecMulVec_apply, hx]

/-- {lean}`G` respects the idempotents: on the old generators it is the identity morphism, and
$`\rho_2` starts at $`\iota_1` and ends at $`\iota_0`. -/
private theorem boundedProj_mem_morphisms :
    boundedProj C ∈ C.boundedTypeD.morphisms (C.typeD (2 * C.tau)) := by
  rw [boundedProj]
  have hι := (C.typeD (2 * C.tau)).idMorphism_mem_morphisms
    (isIdempotentElem_oneStrandIdem genusOne.pair)
  rw [TypeDStructure.mem_morphisms_iff]
  rintro (x | j) y
  · exact TypeDStructure.mem_morphisms_iff.1 hι x y
  · rcases y with b | y
    · fin_cases j <;>
        simp [rho₂Row, Matrix.vecMulVec_apply, genusOne_pair_one, genusOne_pair_two]
    · simp [rho₂Row, Matrix.vecMulVec_apply]

/-- {lean}`H` respects the idempotents. -/
private theorem boundedHomotopy_mem_morphisms :
    boundedHomotopy C ∈ C.boundedTypeD.morphisms C.boundedTypeD := by
  rw [boundedHomotopy]
  rw [TypeDStructure.mem_morphisms_iff]
  rintro (x | j) (y | j')
  · simp
  · simp
  · simp
  · fin_cases j <;> fin_cases j' <;> simp

variable [CharP R 2] in
/-- $`F` is a cycle: the removed arrow $`\xi_0 \to \rho_{12} \otimes \eta_0` is the composite
$`\rho_1 \rho_2` through $`\nu_0`, and the two coefficients $`\rho_1` into $`\nu_1` cancel in
characteristic two. -/
private theorem morphismDifferential_boundedIncl :
    (C.typeD (2 * C.tau)).morphismDifferential C.boundedTypeD (boundedIncl C) = 0 := by
  rw [boundedIncl]
  rw [TypeDStructure.morphismDifferential_apply,
    Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl, zero_add,
    boundedTypeD_coeff_eq, Matrix.fromCols_mul_fromBlocks, Matrix.mul_fromCols]
  have hN := (C.typeD (2 * C.tau)).coeff_mem_morphisms
  simp only [Matrix.mul_sub, TypeDStructure.idMorphism_mul hN, TypeDStructure.mul_idMorphism hN,
    Matrix.mul_vecMulVec, idMorphism_mulVec_rho₁Col, typeD_coeff_mulVec_rho₁Col,
    Matrix.vecMulVec_mul]
  refine Matrix.ext fun x y ↦ ?_
  rcases y with y | j
  · simp [Matrix.vecMulVec_apply, add_self_eq_zero_of_charTwo R]
  · simp only [Matrix.add_apply, Matrix.fromCols_apply_inr, Matrix.zero_apply,
      Matrix.vecMulVec_apply, Pi.zero_apply, zero_mul, add_zero]
    -- Both terms are `ρ₁` at `(ξ₀, ν₁)`, since `ρ₁ ι₁ = ρ₁`.
    rcases eq_or_ne x (.inl C.vertUnpaired) with rfl | hx
    · fin_cases j <;> simp [rho₁Col, Matrix.vecMul, dotProduct, Matrix.single_apply,
        genusOne_pair_one, add_self_eq_zero_of_charTwo R]
    · simp [rho₁Col, hx]

variable [CharP R 2] in
/-- {lean}`G` is a cycle: the removed arrow $`\xi_0 \to \rho_{12} \otimes \eta_0` is the composite
$`\rho_1 \rho_2` through $`\nu_1`, and the two coefficients $`\rho_2` out of $`\nu_0` cancel in
characteristic two. -/
private theorem morphismDifferential_boundedProj :
    C.boundedTypeD.morphismDifferential (C.typeD (2 * C.tau)) (boundedProj C) = 0 := by
  rw [boundedProj]
  rw [TypeDStructure.morphismDifferential_apply,
    Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl, zero_add,
    boundedTypeD_coeff_eq, Matrix.fromRows_mul, Matrix.fromBlocks_mul_fromRows]
  have hN := (C.typeD (2 * C.tau)).coeff_mem_morphisms
  simp only [Matrix.sub_mul, TypeDStructure.idMorphism_mul hN, TypeDStructure.mul_idMorphism hN,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, rho₂Row_vecMul_idMorphism,
    rho₂Row_vecMul_typeD_coeff]
  refine Matrix.ext fun x y ↦ ?_
  rcases x with x | j
  · simp [Matrix.vecMulVec_apply, add_self_eq_zero_of_charTwo R]
  · simp only [Matrix.add_apply, Matrix.fromRows_apply_inr, Matrix.zero_apply,
      Matrix.vecMulVec_apply, Pi.zero_apply, mul_zero, zero_add]
    -- Both terms are `ρ₂` at `(ν₀, η₀)`, since `ι₁ ρ₂ = ρ₂`.
    rcases y with b | y
    · fin_cases j <;> simp [rho₂Row, Matrix.mulVec, dotProduct, Matrix.single_apply,
        genusOne_pair_one, add_self_eq_zero_of_charTwo R]
    · simp [rho₂Row]

/-- $`F G` is the identity: the coefficient $`\rho_1` of $`F` leads to $`\nu_0`, where {lean}`G`
vanishes. -/
private theorem boundedIncl_mul_boundedProj :
    boundedIncl C * boundedProj C = (C.typeD (2 * C.tau)).idMorphism := by
  rw [boundedIncl, boundedProj]
  have hι := (C.typeD (2 * C.tau)).idMorphism_mem_morphisms
    (isIdempotentElem_oneStrandIdem genusOne.pair)
  rw [Matrix.fromCols_mul_fromRows, TypeDStructure.idMorphism_mul hι,
    Matrix.vecMulVec_mul_vecMulVec, dotProduct_single]
  simp

variable [CharP R 2] in
/-- $`\partial H = G F + 1`. -/
private theorem morphismDifferential_boundedHomotopy :
    C.boundedTypeD.morphismDifferential C.boundedTypeD (boundedHomotopy C) =
      boundedProj C * boundedIncl C + C.boundedTypeD.idMorphism := by
  rw [boundedHomotopy, boundedProj, boundedIncl]
  rw [TypeDStructure.morphismDifferential_apply,
    Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl, zero_add,
    boundedTypeD_coeff_eq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
    Matrix.fromRows_mul_fromCols]
  have hι := (C.typeD (2 * C.tau)).idMorphism_mem_morphisms
    (isIdempotentElem_oneStrandIdem genusOne.pair)
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, idMorphism_mulVec_rho₁Col, rho₂Row_vecMul_idMorphism,
    TypeDStructure.idMorphism_mul hι]
  refine Matrix.ext fun x y ↦ ?_
  -- Entrywise: the diagonal of `G F + 1` on the old generators cancels in characteristic two,
  -- `ρ₁ ι₁ = ρ₁` and `ι₁ ρ₂ = ρ₂` give the off-diagonal blocks, and the block at `ν₀, ν₁` of
  -- `G F` passes through `ρ₂ ρ₁ = 0`.
  rcases x with x | j <;> rcases y with y | j'
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, Matrix.add_apply,
      TypeDStructure.idMorphism_apply, boundedTypeD_idem_inl, Sum.inl.injEq]
    split_ifs <;> simp [add_self_eq_zero_of_charTwo R]
  · rcases eq_or_ne x (.inl C.vertUnpaired) with rfl | hx
    · fin_cases j' <;> simp [rho₁Col, Matrix.vecMulVec_apply, genusOne_pair_one]
    · simp [rho₁Col, Matrix.vecMulVec_apply, hx]
  · rcases y with b | y
    · fin_cases j <;> simp [rho₂Row, Matrix.vecMulVec_apply, genusOne_pair_one]
    · simp [rho₂Row, Matrix.vecMulVec_apply]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.vecMulVec_mulVec,
      rho₂Row_dotProduct_rho₁Col, MulOpposite.op_zero, zero_smul, Matrix.zero_vecMulVec,
      Matrix.zero_apply, zero_add, TypeDStructure.idMorphism_apply,
      boundedTypeD_idem_inr, Sum.inr.injEq]
    fin_cases j <;> fin_cases j' <;> simp

variable [CharP R 2] in
/-- *The type $`D` structure with framing $`2\tau` is homotopy equivalent to its bounded model*,
over a ring of characteristic two. The morphisms are
$`F \xi_0 = \iota_0 \otimes \xi_0 + \rho_1 \otimes \nu_0` and $`F x = \iota \otimes x` on the other
generators, from {lean}`C.typeD (2 * C.tau)` to the model, and $`G \nu_1 = \rho_2 \otimes \eta_0`,
$`G \nu_0 = 0` and $`G x = \iota \otimes x` on the old generators back. Both are cycles, $`F G` is
the identity, and the morphism {lean}`H` of the model with the single coefficient $`\iota_1` from
$`\nu_1` to $`\nu_0` satisfies $`\partial H = G F + 1`. -/
theorem exists_homotopyEquiv_typeD_boundedTypeD :
    ∃ F ∈ (C.typeD (2 * C.tau)).morphisms C.boundedTypeD,
    ∃ G ∈ C.boundedTypeD.morphisms (C.typeD (2 * C.tau)),
      (C.typeD (2 * C.tau)).morphismDifferential C.boundedTypeD F = 0 ∧
      C.boundedTypeD.morphismDifferential (C.typeD (2 * C.tau)) G = 0 ∧
      F * G = (C.typeD (2 * C.tau)).idMorphism ∧
      ∃ H ∈ C.boundedTypeD.morphisms C.boundedTypeD,
        C.boundedTypeD.morphismDifferential C.boundedTypeD H =
          G * F + C.boundedTypeD.idMorphism :=
  ⟨boundedIncl C, boundedIncl_mem_morphisms C, boundedProj C, boundedProj_mem_morphisms C,
    morphismDifferential_boundedIncl C, morphismDifferential_boundedProj C,
    boundedIncl_mul_boundedProj C, boundedHomotopy C, boundedHomotopy_mem_morphisms C,
    morphismDifferential_boundedHomotopy C⟩

end SimplifiedKnotComplex

end TauCeti
