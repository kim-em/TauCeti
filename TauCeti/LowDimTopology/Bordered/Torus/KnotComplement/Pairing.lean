/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SquareZero.Matrix
public import TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Bounded
public import TauCeti.LowDimTopology.Bordered.Torus.TypeA
import TauCeti.Algebra.BigOperators.Pi
import TauCeti.Data.Fin.Basic
import TauCeti.LowDimTopology.Bordered.TypeA.Homology
import TauCeti.LinearAlgebra.Matrix.Triangular
import scripts.DocRoles

set_option doc.verso true

/-!
# Filling knot complements with solid tori

By the pairing theorem of bordered Floer homology, gluing a solid torus to the complement of a knot
$`K` in $`S^3` gives a closed three-manifold $`Y` with $`\widehat{HF}(Y)` the homology of the box
tensor product of the type $`A` module of the solid torus with the type $`D` structure of the
complement. This file pairs the type $`D` structures {name}`TauCeti.SimplifiedKnotComplex.typeD` of
{module}`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Basic`, built from simplified arrow
data with framing $`n`, with the two solid-torus modules of
{module}`TauCeti.LowDimTopology.Bordered.Torus.TypeA`:

* $`M_{\infty}` = {name}`TauCeti.StrandsAlgebra.torusRho₃Rho₂TypeA`, with
  $`m_{k+3}(x, \rho_3, \rho_{23}, \ldots, \rho_{23}, \rho_2) = x`, whose pairing with the
  solid-torus chains gives $`\widehat{HF}(S^3)` in every framing; filling the knot complement with
  it gives back $`S^3`;
* {forward_lean}`M₀ = TauCeti.StrandsAlgebra.torusRho₂Rho₁TypeA`, with
  $`m_{k+3}(x, \rho_2, \rho_{12}, \ldots, \rho_{12}, \rho_1) = x`, whose pairing with the
  solid-torus chain of framing $`-(p + 1)` gives $`\widehat{HF}(L(p + 1, 1))`; filling the knot
  complement with it gives the surgery $`S^3_n(K)`.

Both computations use {name}`TauCeti.StrandsAlgebra.typeABoxDifferential_threePointTypeA_apply`.
Write $`p`, $`q`, $`r` for the coordinate matrices along the three chords the module reads. When
there are no idempotent coefficients and $`p \cdot q^K = 0`, the box differential acts on row
vectors by right multiplication by $`\sum_{k < K} p \cdot q^k \cdot r`. The square-zero identity
holds more generally because the algebra differential vanishes on the coefficients
({name}`TauCeti.TypeDStructure.typeABoxDifferential_comp_self_eq_zero_of_map_coeff_eq_zero`).

*The filling with $`M_{\infty}`.* The generators of $`M_{\infty} \boxtimes N` are the basis $`\xi`
of the knot complex
({forward}`TauCeti.SimplifiedKnotComplex.mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff`). The only
contributing paths enter a horizontal chain $`\lambda_0, \ldots, \lambda_{\ell-1}` along $`\rho_3`
and leave it along $`\rho_2`, so in the horizontally simplified basis $`\eta` the differential sends
$`\eta s` to the sum of the targets of all positive-length horizontal arrows starting at $`\eta s`.
In particular, $`\partial \eta s = \eta t` when $`\eta s \to \eta t` is the only such arrow
({forward}`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl`).
Thus the box tensor product is the horizontal complex. When all horizontal arrows have positive
lengths and injective sources and targets, its homology has dimension $`|G| - 2 |H|`
({forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card`),
and it is $`1`, the rank of $`\widehat{HF}(S^3)`, when the arrows pair off every basis element other
than $`\eta_0`, whatever the framing
({forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one`).

*The filling with $`M_0`.* Away from the framing $`2\tau`, the knot complex carries no $`\rho_{12}`
coefficient, so the only contributing paths are $`\rho_2` followed by $`\rho_1`: from the end of a
horizontal chain, or of the unstable chain when $`2\tau < n`, through the knot complex to the start
of a vertical chain, or of the unstable chain when $`n < 2\tau`
({forward}`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply`). The
raw differential squares to zero in every framing
({forward}`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero`).
For the unknot with framing $`n \ne 0`, the differential vanishes and the homology has rank $`|n|`,
the rank of $`\widehat{HF}` of the lens space $`L(|n|, 1)`
({forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot`),
although for $`0 < n` the type $`D` structure is not bounded
({name}`TauCeti.SimplifiedKnotComplex.not_isBounded_typeD_unknot`); the negative framings are also
the solid-torus chains of {module -checked}`TauCeti.LowDimTopology.Bordered.Torus.Pairing`.

*The homology of the filling with $`M_0`.* The box tensor product $`M_0 \boxtimes N` is free on the
generators of the chains, $`\sum \ell(v) + \sum \ell(h) + |n - 2\tau|` of them. For positive arrow
lengths and $`n \ne 2\tau` its differential is the matrix
{forward}`TauCeti.SimplifiedKnotComplex.surgeryMatrix` read from the ends of the horizontal and
unstable chains to the starts of the vertical and unstable chains. The entry from
$`\eta s \to \eta t` to $`\xi s' \to \xi t'` is the coefficient of $`\xi s'` in $`\eta t`, and the
unstable chain contributes the coefficients of $`\xi_0` in the $`\eta t` when $`n < 2\tau`, and
those of the $`\xi s'` in $`\eta_0` when $`2\tau < n`. The homology of $`M_0 \boxtimes N` therefore
has dimension
$`\sum \ell(v) + \sum \ell(h) + |n - 2\tau| - 2 \operatorname{rank}(\operatorname{surgeryMatrix})`
({forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank`),
over a field of characteristic two. The staircase complexes of L-space knots, such as the
right-handed trefoil, are treated in
{module -checked}`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Staircase`.

*The filling with $`M_0` at the framing $`2\tau`.* At the framing $`2\tau` the unstable chain is the
arrow $`\xi_0 \to \rho_{12} \otimes \eta_0`, a loop when $`\xi_0 = \eta_0`, and then neither $`M_0`
nor $`N` is bounded. Infinitely many of the maps corresponding to $`p \cdot q^k \cdot r` can be
nonzero for abstract arrow data. In that case the raw differential is zero by the convention for
{name}`finsum`. Its square-zero property does not justify using it for surgery. The filling is
computed with the bounded model $`N'` = {name}`TauCeti.SimplifiedKnotComplex.boundedTypeD` of
{module}`TauCeti.LowDimTopology.Bordered.Torus.KnotComplement.Bounded`, homotopy equivalent to $`N`,
which replaces that arrow by $`\xi_0 \to \rho_1 \otimes \nu_1`, $`\nu_0 \to \iota_1 \otimes \nu_1`
and $`\nu_0 \to \rho_2 \otimes \eta_0`. It has no coefficient along $`\rho_{12}`, so the
differential of $`M_0 \boxtimes N'` is the right action of $`e + p r`, for the matrices $`e`, $`p`
and $`r` of coordinates along $`\iota_1`, $`\rho_2` and $`\rho_1`
({forward}`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply`),
and it squares to zero
({forward (full := TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero)}`typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero`,
in the namespace {name}`TauCeti.SimplifiedKnotComplex`). In the role of the ends and the starts of
the unstable chain, $`\nu_0` and $`\nu_1` give the unstable row and column of
$`\operatorname{surgeryMatrix}(2\tau)`, and the arrow $`\nu_0 \to \iota_1 \otimes \nu_1` adds $`1`
to their common entry. So when all arrows have positive lengths, the homology of $`M_0 \boxtimes N'`
has dimension
$`\sum \ell(v) + \sum \ell(h) + 2 - 2 \operatorname{rank}(\operatorname{surgeryMatrix}(2\tau))`
({forward (full := TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank)}`finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank`,
in the same namespace). For the unknot this is $`2`, the rank of $`\widehat{HF}(S^1 \times S^2)`.

All three unknot calculations work over a commutative ring of characteristic two. The vanishing
differentials are recorded in the following lemmas in {name}`TauCeti.SimplifiedKnotComplex`.

* {forward (full := TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_unknot)}`typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_unknot`
  for the meridional filling,
* {forward (full := TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot)}`typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot`
  for the raw pairing with $`M_0`,
* {forward (full := TauCeti.SimplifiedKnotComplex.typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_unknot)}`typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_unknot`
  for bounded zero surgery.

At framing zero the original type $`D` structure of the unknot has no generator at $`\iota_1`. Its
raw pairing with $`M_0` has rank zero. The two extra generators of the bounded model give the
correct zero surgery rank of two.

These are computations with the algebraic modules and structures. The data of a
{name}`TauCeti.SimplifiedKnotComplex` are abstract, and identifying the pairings with
$`\widehat{HF}` of the filled manifolds needs the pairing theorem and the holomorphic type $`D`
structures of knot complements, which are not part of this file.

## Main definitions

* {forward}`TauCeti.SimplifiedKnotComplex.surgeryMatrix` records the coefficients from the chain
  ends to the chain starts for positive arrow lengths. It describes the differential of
  $`M_0 \boxtimes N` away from the framing $`2\tau` and of the bounded model $`M_0 \boxtimes N'` at
  $`2\tau`.

## Main results

* {forward}`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl`:
  the differential of $`M_{\infty} \boxtimes N` is the horizontal differential.
* {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card`,
  {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one`: the
  homology of $`M_{\infty} \boxtimes N` has dimension $`|G| - 2 |H|` for positive horizontal lengths
  and injective sources and targets, and $`1` when these arrows pair off the basis except for
  $`\eta_0`.
* {forward}`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply`: away
  from the framing $`2\tau`, the differential of $`M_0 \boxtimes N` counts the paths
  $`\rho_2 \rho_1`.
* {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot`: the raw
  pairing for the unknot has rank $`|n|` at all framings. For $`n \ne 0` this is the surgery rank.
* {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank`:
  the homology of $`M_0 \boxtimes N` has dimension
  $`\sum \ell(v) + \sum \ell(h) + |n - 2\tau| - 2 \operatorname{rank}(\operatorname{surgeryMatrix})`
  for positive arrow lengths and $`n \ne 2\tau`.
* {forward}`TauCeti.SimplifiedKnotComplex.typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply`:
  at the framing $`2\tau`, the differential of $`M_0 \boxtimes N'` with the bounded model.
* {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank`:
  for positive arrow lengths the homology of $`M_0 \boxtimes N'` has dimension
  $`\sum \ell(v) + \sum \ell(h) + 2 - 2 \operatorname{rank}(\operatorname{surgeryMatrix}(2\tau))`.
* {forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_unknot`:
  zero surgery on the unknot gives rank $`2`.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Theorem 1.3 (the pairing theorem), Chapter 11 and Appendix A, Theorem A.11 (the type $`D`
  structures of knot complements).
* J. Hom, _Bordered Heegaard Floer homology and the tau-invariant of cable knots_, J. Topol. *7*
  (2014), [arXiv:1202.1463](https://arxiv.org/abs/1202.1463), §2.4.
* P. S. Ozsváth and Z. Szabó, _Knot Floer homology and integer surgeries_, Algebr. Geom. Topol. *8*
  (2008), [arXiv:math/0410300](https://arxiv.org/abs/math/0410300) ($`\widehat{HF}` of the integer
  surgeries on a knot).
-/

public section

noncomputable section

open scoped Matrix

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra

namespace SimplifiedKnotComplex

section Ring

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G]

section Chains

variable (C : SimplifiedKnotComplex R G V H) (n : ℤ)

/-! ### The matrix of the filling with $`M_0` -/

/-- *The matrix of the filling with $`M_0`*, from the ends of the horizontal chains and of the
unstable chain (the rows, {lean}`H ⊕ Unit`) to the starts of the vertical chains and of the unstable
chain (the columns, {lean}`V ⊕ Unit`). The entry from a horizontal arrow $`\eta s \to \eta t` to a
vertical arrow $`\xi s' \to \xi t'` is the coefficient $`P(\eta t, \xi s')` of $`\xi s'` in
$`\eta t`, for the change of basis $`P`. The unstable column carries the coefficients
$`P(\eta t, \xi_0)` when $`n \le 2\tau` and vanishes otherwise, and the unstable row carries the
coefficients $`P(\eta_0, \xi s')` when $`2\tau \le n` and vanishes otherwise; their common entry is
$`P \eta_0 \xi_0 + 1` when $`n = 2\tau` and $`0` otherwise. Away from the framing $`2\tau`, the box
tensor differential of $`M_0 \boxtimes N` counts the paths $`\rho_2 \rho_1` from the chain ends to
the chain starts through the knot complex, with these coefficients. At the framing $`2\tau` the
unstable chain is replaced by the generators $`\nu_0` (its end) and $`\nu_1` (its start) of the
bounded model {name}`TauCeti.SimplifiedKnotComplex.boundedTypeD`, whose arrow
$`\nu_0 \to \iota_1 \otimes \nu_1` gives the summand $`1`. So, over a field of characteristic two
and for positive arrow lengths, the rank of this matrix equals the rank of that differential
({forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank`,
{forward}`TauCeti.SimplifiedKnotComplex.finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank`).
-/
def surgeryMatrix : Matrix (H ⊕ Unit) (V ⊕ Unit) R := Matrix.of fun
  | .inl h, .inl v => (C.basisChange : Matrix G G R) (C.horizTarget h) (C.vertSource v)
  | .inl h, .inr _ =>
    if n ≤ 2 * C.tau then (C.basisChange : Matrix G G R) (C.horizTarget h) C.vertUnpaired else 0
  | .inr _, .inl v =>
    if 2 * C.tau ≤ n then (C.basisChange : Matrix G G R) C.horizUnpaired (C.vertSource v) else 0
  | .inr _, .inr _ =>
    if n = 2 * C.tau then (C.basisChange : Matrix G G R) C.horizUnpaired C.vertUnpaired + 1 else 0

@[simp]
theorem surgeryMatrix_inl_inl (h : H) (v : V) :
    C.surgeryMatrix n (.inl h) (.inl v) =
      (C.basisChange : Matrix G G R) (C.horizTarget h) (C.vertSource v) :=
  (rfl)

@[simp]
theorem surgeryMatrix_inl_inr (h : H) (u : Unit) :
    C.surgeryMatrix n (.inl h) (.inr u) =
      if n ≤ 2 * C.tau then (C.basisChange : Matrix G G R) (C.horizTarget h) C.vertUnpaired
      else 0 :=
  (rfl)

@[simp]
theorem surgeryMatrix_inr_inl (u : Unit) (v : V) :
    C.surgeryMatrix n (.inr u) (.inl v) =
      if 2 * C.tau ≤ n then (C.basisChange : Matrix G G R) C.horizUnpaired (C.vertSource v)
      else 0 :=
  (rfl)

@[simp]
theorem surgeryMatrix_inr_inr (u u' : Unit) :
    C.surgeryMatrix n (.inr u) (.inr u') =
      if n = 2 * C.tau then (C.basisChange : Matrix G G R) C.horizUnpaired C.vertUnpaired + 1
      else 0 :=
  (rfl)

/-! ### Chain ends and starts away from the framing $`2\tau` -/

private theorem natAbs_sub_pos (hn : n ≠ 2 * C.tau) : 0 < (n - 2 * C.tau).natAbs :=
  Int.natAbs_pos.2 (sub_ne_zero.2 hn)

/-- The last generator $`\lambda_{\ell-1}` of the chain of each horizontal arrow, and the last
generator $`\mu_{m-1}` of the unstable chain. -/
private def chainEnd (hh : ∀ h, 0 < C.horizLength h) (hn : n ≠ 2 * C.tau) :
    H ⊕ Unit → ChainGen C n
  | .inl h => .inr (.inl ⟨h, ⟨C.horizLength h - 1, Nat.sub_lt (hh h) one_pos⟩⟩)
  | .inr _ => .inr (.inr ⟨(n - 2 * C.tau).natAbs - 1, Nat.sub_lt (natAbs_sub_pos C n hn) one_pos⟩)

/-- The first generator $`\kappa_0` of the chain of each vertical arrow, and the first generator
$`\mu_0` of the unstable chain. -/
private def chainStart (hv : ∀ v, 0 < C.vertLength v) (hn : n ≠ 2 * C.tau) :
    V ⊕ Unit → ChainGen C n
  | .inl v => .inl ⟨v, ⟨0, hv v⟩⟩
  | .inr _ => .inr (.inr ⟨0, natAbs_sub_pos C n hn⟩)

private theorem chainEnd_injective (hh : ∀ h, 0 < C.horizLength h) (hn : n ≠ 2 * C.tau) :
    Function.Injective (chainEnd C n hh hn) := by
  rintro (h | ⟨⟩) (h' | ⟨⟩) hhh' <;> simp_all [chainEnd]

private theorem chainStart_injective (hv : ∀ v, 0 < C.vertLength v) (hn : n ≠ 2 * C.tau) :
    Function.Injective (chainStart C n hv hn) := by
  rintro (v | ⟨⟩) (v' | ⟨⟩) hvv' <;> simp_all [chainStart]

/-! ### Chain ends and starts in the bounded model -/

/-- The generators of the bounded model at the idempotent $`\iota_1`: the chains, and $`\nu_0` and
$`\nu_1`. -/
private abbrev BoundedChainGen : Type _ :=
  C.ChainGen (2 * C.tau) ⊕ Fin 2

/-- A row vector on the generators of the bounded model at $`\iota_1`, extended by zero on the basis
$`\xi`. -/
private def boundedLift (ψ : BoundedChainGen C → R) : C.BoundedGen → R :=
  Sum.elim (Sum.elim 0 (ψ ∘ Sum.inl)) (ψ ∘ Sum.inr)

/-- The last generator $`\lambda_{\ell-1}` of the chain of each horizontal arrow, and the generator
$`\nu_0` of the bounded model, which ends its replacement of the unstable chain. -/
private def boundedChainEnd (hh : ∀ h, 0 < C.horizLength h) : H ⊕ Unit → BoundedChainGen C
  | .inl h => .inl (.inr (.inl ⟨h, ⟨C.horizLength h - 1, Nat.sub_lt (hh h) one_pos⟩⟩))
  | .inr _ => .inr 0

/-- The first generator $`\kappa_0` of the chain of each vertical arrow, and the generator $`\nu_1`
of the bounded model, which starts its replacement of the unstable chain. -/
private def boundedChainStart (hv : ∀ v, 0 < C.vertLength v) : V ⊕ Unit → BoundedChainGen C
  | .inl v => .inl (.inl ⟨v, ⟨0, hv v⟩⟩)
  | .inr _ => .inr 1

private theorem boundedChainEnd_injective (hh : ∀ h, 0 < C.horizLength h) :
    Function.Injective (boundedChainEnd C hh) := by
  rintro (h | ⟨⟩) (h' | ⟨⟩) hhh' <;> simp_all [boundedChainEnd]

private theorem boundedChainStart_injective (hv : ∀ v, 0 < C.vertLength v) :
    Function.Injective (boundedChainStart C hv) := by
  rintro (v | ⟨⟩) (v' | ⟨⟩) hvv' <;> simp_all [boundedChainStart]

/-- Extending by zero from the generators at $`\iota_1` is additive. -/
private theorem boundedLift_add (ψ ψ' : BoundedChainGen C → R) :
    boundedLift C ψ + boundedLift C ψ' = boundedLift C (ψ + ψ') := by
  funext y
  rcases y with ((b | y) | j) <;> simp [boundedLift]

/-- Reading a row vector extended by zero on the generators at $`\iota_1` gives it back. -/
private theorem boundedLift_comp (ψ : BoundedChainGen C → R) :
    boundedLift C ψ ∘ Sum.map Sum.inr id = ψ := by
  funext x
  rcases x with x | j <;> rfl

variable [Fintype V] [Fintype H] in
private theorem horizLength_le_card (h : H) : C.horizLength h ≤ Fintype.card (C.Gen n) := by
  simpa using Fintype.card_le_of_injective
    (fun k : Fin (C.horizLength h) ↦ (.inr (.inr (.inl ⟨h, k⟩)) : C.Gen n))
    fun k k' hkk' ↦ by simpa using hkk'

end Chains

variable [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]
  (C : SimplifiedKnotComplex R G V H) (n : ℤ)

/-! ### Coordinates of the coefficients -/

/-- The coefficients of the knot complement have no idempotent component. -/
@[simp]
theorem oneStrandIdemCoord_typeD_coeff (p : Set.range genusOne.pair) (x y : C.Gen n) :
    oneStrandIdemCoord R genusOne.pair p ((C.typeD n).coeff x y) = 0 := by
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [apply_ite (oneStrandIdemCoord _ _ _)]

/-- A height on the generators which the $`\rho_{23}` coefficients increase: they run down the
vertical chains, up the horizontal chains, and along the unstable chain. -/
private def chainHeight : C.Gen n → ℤ
  | .inl _ => 0
  | .inr (.inl ⟨_, k⟩) => -k
  | .inr (.inr (.inl ⟨_, k⟩)) => k
  | .inr (.inr (.inr j)) => if n < 2 * C.tau then -j else j

/-- The matrix of $`\rho_{23}` coordinates of the coefficients is nilpotent. -/
theorem typeD_coeff_map_rho23_pow_card_eq_zero :
    (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 3)) ^
      Fintype.card (C.Gen n) = 0 :=
  Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le (b := chainHeight C n) fun x y hxy ↦ by
    rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
      simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord] <;>
      simp [chainHeight] at hxy <;> grind

/-- Away from the framing $`2\tau`, no coefficient lies along $`\rho_{12}`. -/
theorem typeD_coeff_map_rho12_eq_zero_of_ne (hn : n ≠ 2 * C.tau) :
    (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 2)) =
      0 := by
  ext x y
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, hn]

section MeridionalFilling

/-! ### Paths through the horizontal chains -/

/-- The row vector reached from the knot complex after $`\rho_3` and {lean}`m` copies of
$`\rho_{23}`, when the row vector {lean}`c` on the basis $`\eta` is entered: $`c(\eta s)` at the
{lean}`m`-th generator $`\lambda_m` of the chain of each horizontal arrow $`\eta s \to \eta t`, and
$`c \eta_0` at $`\mu_{|n - 2\tau| - 1 - m}` when $`n < 2\tau`. -/
private def horizRow (c : G → R) (m : ℕ) : C.Gen n → R
  | .inr (.inr (.inl ⟨h, k⟩)) => if (k : ℕ) = m then c (C.horizSource h) else 0
  | .inr (.inr (.inr j)) =>
    if n < 2 * C.tau ∧ (j : ℕ) + 1 + m = (n - 2 * C.tau).natAbs then c C.horizUnpaired else 0
  | _ => 0

/-- The coefficients along $`\rho_3` lead from the knot complex, written in the basis $`\eta`, to
the starts of the horizontal chains and, when $`n < 2\tau`, to the end of the unstable chain. -/
private theorem vecMul_coeff_map_rho3 (φ : C.Gen n → R) :
    φ ᵥ* (C.typeD n).coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (2 : Fin 4) < 3)) =
      horizRow C n ((φ ∘ Sum.inl) ᵥ* (↑C.basisChange⁻¹ : Matrix G G R)) 0 := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [horizRow, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]

/-- The coefficients along $`\rho_{23}` move one step up the horizontal chains and down the unstable
chain. -/
private theorem horizRow_vecMul_coeff_map_rho23 (c : G → R) (m : ℕ) :
    horizRow C n c m ᵥ*
        (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 3)) =
      horizRow C n c (m + 1) := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
  · simp [horizRow, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]
  · simp [horizRow, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]
  · simp only [horizRow, Fin.isValue, Matrix.map_apply, typeD_coeff_inl_horizChain,
      Matrix.coe_units_inv, apply_ite (oneStrandChordCoord _ _ _), map_smul,
      oneStrandChordCoord_oneStrandChord, Fin.reduceEq, and_true, ↓reduceIte, smul_eq_mul, mul_zero,
      map_zero, ite_self, Finset.sum_const_zero, Fintype.sum_sum_type, zero_mul, ite_mul,
      Fintype.sum_sigma, typeD_coeff_horizChain_horizChain, and_self, mul_ite, mul_one,
      typeD_coeff_unstableChain_horizChain, add_zero, zero_add]
    simp only [sum_ite_val_eq, ite_and]
    rw [Fintype.sum_eq_single h' fun h hh ↦ by simp [hh]]
    have := k'.isLt
    simp only [ite_true]
    split_ifs <;> first | rfl | omega
  · simp only [horizRow, Fin.isValue, Matrix.map_apply, typeD_coeff_inl_unstableChain,
      Matrix.coe_units_inv, map_add, apply_ite (oneStrandChordCoord _ _ _),
      oneStrandChordCoord_oneStrandChord, zero_ne_one, Fin.reduceEq, and_self, ↓reduceIte, map_zero,
      ite_self, map_smul, and_true, smul_eq_mul, mul_zero, add_zero, Finset.sum_const_zero,
      Fintype.sum_sum_type, zero_mul, ite_mul, Fintype.sum_sigma,
      typeD_coeff_horizChain_unstableChain, typeD_coeff_unstableChain_unstableChain, mul_ite,
      mul_one, zero_add]
    by_cases hn : n < 2 * C.tau
    · -- The `ρ₂₃` coefficient into `μ_{j'}` comes from `μ_{j' + 1}`, whose condition
      -- `(j' + 1) + 1 + m = |n - 2τ|` is the condition on the right; when `j' + 1` is out of range
      -- the right condition fails as well.
      simp only [hn, true_and, not_lt_of_gt hn, false_and, or_false, sum_ite_val_eq]
      split_ifs <;> first | rfl | omega
    · simp [hn]

private theorem horizRow_vecMul_pow (c : G → R) (m : ℕ) :
    horizRow C n c 0 ᵥ*
        (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 3)) ^
          m =
      horizRow C n c m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, horizRow_vecMul_coeff_map_rho23]

/-- The coefficients along $`\rho_2` lead from the ends of the horizontal chains
$`\eta s \to \eta t` back to $`\eta t`; the end of the unstable chain is not reached when
$`2\tau < n`. -/
private theorem horizRow_vecMul_coeff_map_rho2_inl (c : G → R) (m : ℕ) (b : G) :
    (horizRow C n c m ᵥ*
        (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)))
      (.inl b) = ∑ h, if C.horizLength h = m + 1 then
        c (C.horizSource h) * (C.basisChange : Matrix G G R) (C.horizTarget h) b else 0 := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  simp only [horizRow, Fin.isValue, Matrix.map_apply, typeD_coeff_inl_inl,
    apply_ite (oneStrandChordCoord _ _ _), map_smul, oneStrandChordCoord_oneStrandChord,
    zero_ne_one, and_true, ↓reduceIte, smul_eq_mul, mul_zero, map_zero, ite_self,
    Finset.sum_const_zero, Fintype.sum_sum_type, zero_mul, ite_mul, Fintype.sum_sigma,
    typeD_coeff_horizChain_inl, and_self, mul_one, mul_ite, sum_ite_val_eq,
    typeD_coeff_unstableChain_inl, zero_add]
  rw [Finset.sum_eq_zero (s := Finset.univ (α := Fin (n - 2 * C.tau).natAbs)) fun j _ ↦ by
    split_ifs <;> first | rfl | omega, add_zero]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  split_ifs <;> first | rfl | omega

/-- The coefficients along $`\rho_2` only lead into the knot complex. -/
private theorem horizRow_vecMul_coeff_map_rho2_inr (c : G → R) (m : ℕ) (x : ChainGen C n) :
    (horizRow C n c m ᵥ*
        (C.typeD n).coeff.map (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)))
      (.inr x) = 0 := by
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases x with ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    simp [horizRow, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
      Fintype.sum_sum_type, Fintype.sum_sigma]

variable [CharP R 2]

/-! ### The filling with $`M_{\infty}` -/

/-- The box tensor differential with $`M_{\infty}` as a sum over the number of $`\rho_{23}` steps.
-/
private theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD (φ : C.Gen n → R) :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) φ =
      ∑ m ∈ Finset.range (Fintype.card (C.Gen n)),
        horizRow C n ((φ ∘ Sum.inl) ᵥ* (↑C.basisChange⁻¹ : Matrix G G R)) m ᵥ*
          (C.typeD n).coeff.map
            (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) := by
  have hI : (C.typeD n).coeff.map
      (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 2, 2, rfl⟩) = 0 := by
    ext
    simp
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA, typeABoxDifferential_threePointTypeA_apply
    (by rw [typeD_coeff_map_rho23_pow_card_eq_zero, mul_zero]), hI, zero_add, Matrix.vecMul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, vecMul_coeff_map_rho3, horizRow_vecMul_pow]

/-- *The box tensor differential of $`M_{\infty} \boxtimes N` is the horizontal differential.* At
the generator $`\xi b` of the knot complex it is $`\sum (\varphi P^{-1})(\eta s) \, P(\eta t, b)`
over the horizontal arrows $`\eta s \to \eta t` of positive length, where $`P` is the change of
basis from $`\eta` to $`\xi`. Thus $`\partial \eta s` is the sum of the targets of all
positive-length arrows with source $`\eta s`, equal to $`\eta t` if the only such arrow is
$`\eta s \to \eta t`. -/
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl (φ : C.Gen n → R) (b : G) :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) φ (.inl b) =
      ∑ h, if 0 < C.horizLength h then
        ((φ ∘ Sum.inl) ᵥ* (↑C.basisChange⁻¹ : Matrix G G R)) (C.horizSource h) *
          (C.basisChange : Matrix G G R) (C.horizTarget h) b
      else 0 := by
  rw [typeABoxDifferential_torusRho₃Rho₂TypeA_typeD, Finset.sum_apply]
  simp only [horizRow_vecMul_coeff_map_rho2_inl]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  -- The chain of `h` is traversed in `ℓ - 1` steps along `ρ₂₃`, and `ℓ` is at most the number of
  -- generators.
  have := horizLength_le_card C n h
  rw [Finset.sum_eq_single (C.horizLength h - 1)
    (fun m _ hm ↦ by split_ifs <;> first | rfl | omega)
    fun hm ↦ by split_ifs <;> first | rfl | (rw [Finset.mem_range] at hm; omega)]
  split_ifs <;> first | rfl | omega

/-- The box tensor differential of $`M_{\infty} \boxtimes N` vanishes at the generators of the
chains. -/
@[simp]
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inr (φ : C.Gen n → R)
    (x : C.ChainGen n) :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) φ (.inr x) = 0 := by
  rw [typeABoxDifferential_torusRho₃Rho₂TypeA_typeD, Finset.sum_apply]
  simp [horizRow_vecMul_coeff_map_rho2_inr]

/-- The box tensor differential of $`M_{\infty} \boxtimes N` squares to zero, in every framing. -/
@[simp]
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero :
    (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) ∘ₗ
      (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) = 0 :=
  (C.typeD n).typeABoxDifferential_comp_self_eq_zero_of_map_coeff_eq_zero _
    (Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl)

open TypeDStructure in
/-- The differential of the box tensor product $`M_{\infty} \boxtimes N` squares to zero, in every
framing. -/
@[simp]
theorem typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero :
    (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₃Rho₂TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∘ₗ
      (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₃Rho₂TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 :=
  typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_comp_self_eq_zero _ _
    (typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero C n)

/-- The box tensor product $`M_{\infty} \boxtimes N` consists of the row vectors supported on the
knot complex, whose generators lie at the idempotent $`\iota_0` of $`M_{\infty}`. -/
theorem mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff {φ : C.Gen n → R} :
    φ ∈ (C.typeD n).typeABoxTensor (torusRho₃Rho₂TypeA R) ↔ ∀ x, φ (.inr x) = 0 := by
  rw [torusRho₃Rho₂TypeA_eq_threePointTypeA, mem_typeABoxTensor_threePointTypeA_iff]
  refine ⟨fun h x ↦ h _ ?_, fun h y hy ↦ ?_⟩
  · simp [Subtype.ext_iff, genusOne_pair_one, genusOne_pair_two]
  · rcases y with a | x
    · exact absurd (by simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_two]) hy
    · exact h x

/-- The box tensor product $`M_{\infty} \boxtimes N` as the row vectors on the basis of the knot
complex. -/
private def typeABoxTensorTorusRho₃Rho₂TypeAEquiv :
    (C.typeD n).typeABoxTensor (torusRho₃Rho₂TypeA R) ≃ₗ[R] (G → R) where
  toFun φ := (φ : C.Gen n → R) ∘ Sum.inl
  invFun ψ := ⟨Sum.elim ψ 0, (mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff C n).2 fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun x ↦ by
    rcases x with a | x
    · rfl
    · exact ((mem_typeABoxTensor_torusRho₃Rho₂TypeA_typeD_iff C n).1 φ.property x).symm
  right_inv _ := rfl

private theorem typeABoxTensorTorusRho₃Rho₂TypeAEquiv_apply
    (φ : (C.typeD n).typeABoxTensor (torusRho₃Rho₂TypeA R)) :
    typeABoxTensorTorusRho₃Rho₂TypeAEquiv C n φ = (φ : C.Gen n → R) ∘ Sum.inl :=
  rfl

private theorem coe_typeABoxTensorTorusRho₃Rho₂TypeAEquiv_symm_apply (ψ : G → R) :
    ((typeABoxTensorTorusRho₃Rho₂TypeAEquiv C n).symm ψ : C.Gen n → R) = Sum.elim ψ 0 :=
  rfl

variable (R) in
/-- The meridional box differential for the unknot vanishes in every framing because there
are no horizontal arrows. -/
@[simp]
theorem typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_unknot :
    ((unknot R).typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R) = 0 := by
  refine LinearMap.ext fun φ ↦ funext fun x ↦ ?_
  rcases x with b | y <;> simp [typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl]

variable (R) in
/-- The filling of the unknot complement with $`M_{\infty}` has homology of rank $`1` in every
framing, including the positive framings, whose type $`D` structures are not bounded. -/
theorem finrank_homology_torusRho₃Rho₂TypeA_typeD_unknot :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero (unknot R) n)) =
      1 := by
  rw [finrank_homology_threePointTypeA_of_typeABoxDifferential_eq_zero _ _
    (torusRho₃Rho₂TypeA_eq_threePointTypeA R)
    (typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_unknot R n)]
  refine (Fintype.card_congr ((Equiv.subtypeEquivRight fun x ↦ ?_).trans Equiv.sumIsLeft)).trans
    ?_
  · rcases x with a | x <;> simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_two]
  · simp

end MeridionalFilling

section Surgery

/-! ### The paths $`\rho_2 \rho_1` away from the framing $`2\tau` -/

/-- The coefficients along $`\rho_2` lead from the ends of the horizontal chains
$`\eta s \to \eta t` to $`\eta t`, and, when $`2\tau < n`, from the end of the unstable chain to
$`\eta_0`, written in the basis $`\xi`. -/
private theorem vecMul_coeff_map_rho2 (hh : ∀ h, 0 < C.horizLength h) (hn : n ≠ 2 * C.tau)
    (ψ : ChainGen C n → R) :
    Sum.elim 0 ψ ᵥ* (C.typeD n).coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) =
      Sum.elim (fun b ↦ ∑ h, ψ (chainEnd C n hh hn (.inl h)) *
          (C.basisChange : Matrix G G R) (C.horizTarget h) b +
        if 2 * C.tau < n then
          ψ (chainEnd C n hh hn (.inr ())) * (C.basisChange : Matrix G G R) C.horizUnpaired b
        else 0) 0 := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
  · simp only [Sum.elim_inl, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Fintype.sum_sum_type, Sum.elim_inr, Matrix.map_apply, Fintype.sum_sigma,
      typeD_coeff_vertChain_inl, map_zero, mul_zero, typeD_coeff_horizChain_inl,
      apply_ite (oneStrandChordCoord _ _ _), map_smul, oneStrandChordCoord_oneStrandChord,
      typeD_coeff_unstableChain_inl, chainEnd]
    congr 1
    · refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp [mul_ite, ← eq_tsub_iff_add_eq_of_le (Nat.succ_le_of_lt (hh h)),
        sum_ite_val_eq, Nat.sub_lt (hh h) one_pos]
    · by_cases hlt : 2 * C.tau < n
      · have hm := natAbs_sub_pos C n hn
        simp [hlt, mul_ite, ← eq_tsub_iff_add_eq_of_le (Nat.succ_le_of_lt hm),
          sum_ite_val_eq, Nat.sub_lt hm one_pos]
      · simp [hlt]
  all_goals simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
    Fintype.sum_sum_type, Fintype.sum_sigma]

/-- The coefficients along $`\rho_1` lead from $`\xi s` to the start of the chain of each vertical
arrow $`\xi s \to \xi t` and, when $`n < 2\tau`, from $`\xi_0` to the start of the unstable chain.
-/
private theorem elim_vecMul_coeff_map_rho1 (hv : ∀ v, 0 < C.vertLength v) (hn : n ≠ 2 * C.tau)
    (c : G → R) :
    Sum.elim c 0 ᵥ* (C.typeD n).coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1)) =
      Sum.elim (0 : G → R) (Function.extend (chainStart C n hv hn)
        (Sum.elim (fun v ↦ c (C.vertSource v))
          fun _ ↦ if n < 2 * C.tau then c C.vertUnpaired else 0) 0) := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  rcases y with b | ⟨v', ⟨k', hk'⟩⟩ | ⟨h', k'⟩ | j'
  · simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  · -- Only the chain of `v'` starts at the vertical chain of `v'`.
    rw [Sum.elim_inr, (chainStart_injective C n hv hn).extend_zero_eq_sum_single,
      Finset.sum_apply, Fintype.sum_eq_single (Sum.inl v' : V ⊕ Unit) fun c hc ↦
        Pi.single_eq_of_ne' (fun h ↦ hc (by rcases c with v | ⟨⟩ <;> simp_all [chainStart])) _]
    · simp [chainStart, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord,
        ite_and, Pi.single_apply]
  all_goals simp [(chainStart_injective C n hv hn).extend_zero_eq_sum_single, Finset.sum_apply,
    Pi.single_apply, chainStart, Fintype.sum_sum_type, ite_and,
    apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, Fin.ext_iff,
    ite_ite_distrib_right (p := n < 2 * C.tau)]

variable [CharP R 2]

/-! ### The filling with $`M_0` -/

/-- *The box tensor differential of $`M_0 \boxtimes N` away from the framing $`2\tau`* is the right
action of the product of the matrices of $`\rho_2` and $`\rho_1` coordinates of the coefficients: it
counts the paths from the end of a horizontal chain, or of the unstable chain when $`2\tau < n`,
through the knot complex to the start of a vertical chain, or of the unstable chain when
$`n < 2\tau`. -/
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply (hn : n ≠ 2 * C.tau) (φ : C.Gen n → R) :
    (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) φ =
      φ ᵥ* ((C.typeD n).coeff.map
          (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) *
        (C.typeD n).coeff.map
          (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1))) := by
  have hI : (C.typeD n).coeff.map
      (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 1, 1, rfl⟩) = 0 := by
    ext
    simp
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, typeABoxDifferential_threePointTypeA_apply (K := 1)
    (by rw [pow_one, C.typeD_coeff_map_rho12_eq_zero_of_ne n hn, mul_zero]), hI, zero_add]
  simp

/-- The raw box differential of $`M_0` with the knot complement squares to zero in every framing. At
$`n = 2\tau` this includes the case of infinite support, when the defining {name}`finsum` is zero by
convention. -/
@[simp]
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero :
    (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) ∘ₗ
      (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) = 0 :=
  (C.typeD n).typeABoxDifferential_comp_self_eq_zero_of_map_coeff_eq_zero _
    (Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl)

open TypeDStructure in
/-- The raw differential restricted to $`M_0 \boxtimes N` squares to zero in every framing. At
$`n = 2\tau` the surgery calculation uses the bounded model. -/
@[simp]
theorem typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero :
    (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∘ₗ
      (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 :=
  typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_comp_self_eq_zero _ _
    (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero C n)

/-- The box tensor product $`M_0 \boxtimes N` consists of the row vectors supported on the chains,
whose generators lie at the idempotent $`\iota_1` of $`M_0`. -/
theorem mem_typeABoxTensor_torusRho₂Rho₁TypeA_typeD_iff {φ : C.Gen n → R} :
    φ ∈ (C.typeD n).typeABoxTensor (torusRho₂Rho₁TypeA R) ↔ ∀ a, φ (.inl a) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, mem_typeABoxTensor_threePointTypeA_iff]
  refine ⟨fun h a ↦ h _ ?_, fun h y hy ↦ ?_⟩
  · simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_one]
  · rcases y with a | x
    · exact h a
    · exact absurd (by simp [Subtype.ext_iff]) hy

/-- *The box tensor differential of $`M_0 \boxtimes N` through the matrix of the filling.* Away from
the framing $`2\tau`, it sends a row vector {lean}`ψ` on the chains to the row vector
{lean}`(ψ ∘ chainEnd C n hh hn) ᵥ* C.surgeryMatrix n` on the starts of the vertical chains and of
the unstable chain, extended by zero. -/
private theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_elim_zero (hn : n ≠ 2 * C.tau)
    (hv : ∀ v, 0 < C.vertLength v) (hh : ∀ h, 0 < C.horizLength h) (ψ : ChainGen C n → R) :
    (C.typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) (Sum.elim 0 ψ) =
      Sum.elim (0 : G → R) (Function.extend (chainStart C n hv hn)
        ((ψ ∘ chainEnd C n hh hn) ᵥ* C.surgeryMatrix n) 0) := by
  rw [typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_apply C n hn, ← Matrix.vecMul_vecMul,
    vecMul_coeff_map_rho2 C n hh hn, elim_vecMul_coeff_map_rho1 C n hv hn]
  congr 2
  funext c
  -- Away from `2τ`, the conditions `2τ ≤ n` and `n ≤ 2τ` of the matrix are strict.
  have h₁ : 2 * C.tau ≤ n ↔ 2 * C.tau < n := ⟨fun h ↦ h.lt_of_ne hn.symm, le_of_lt⟩
  have h₂ : n ≤ 2 * C.tau ↔ n < 2 * C.tau := ⟨fun h ↦ h.lt_of_ne hn, le_of_lt⟩
  rcases c with v | ⟨⟩
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, mul_ite, h₁]
  · by_cases hlt : n < 2 * C.tau
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hlt, not_lt.2 hlt.le, h₂, hn]
    · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, hlt, h₂, hn]

/-- The box tensor product $`M_0 \boxtimes N` as the row vectors on the chains. -/
private def typeABoxTensorTorusRho₂Rho₁TypeAEquiv :
    (C.typeD n).typeABoxTensor (torusRho₂Rho₁TypeA R) ≃ₗ[R] (ChainGen C n → R) where
  toFun φ := (φ : C.Gen n → R) ∘ Sum.inr
  invFun ψ := ⟨Sum.elim 0 ψ, (mem_typeABoxTensor_torusRho₂Rho₁TypeA_typeD_iff C n).2 fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun x ↦ by
    rcases x with a | x
    · exact ((mem_typeABoxTensor_torusRho₂Rho₁TypeA_typeD_iff C n).1 φ.property a).symm
    · rfl
  right_inv _ := rfl

private theorem typeABoxTensorTorusRho₂Rho₁TypeAEquiv_apply
    (φ : (C.typeD n).typeABoxTensor (torusRho₂Rho₁TypeA R)) :
    typeABoxTensorTorusRho₂Rho₁TypeAEquiv C n φ = (φ : C.Gen n → R) ∘ Sum.inr :=
  rfl

private theorem coe_typeABoxTensorTorusRho₂Rho₁TypeAEquiv_symm_apply (ψ : ChainGen C n → R) :
    ((typeABoxTensorTorusRho₂Rho₁TypeAEquiv C n).symm ψ : C.Gen n → R) = Sum.elim (0 : G → R) ψ :=
  rfl

variable (R) in
/-- The raw box differential of $`M_0` with the unknot vanishes in every framing. For $`n \le 0` the
initial chord $`\rho_2` is absent, and for $`0 < n` the final chord $`\rho_1` is absent. -/
@[simp]
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot :
    ((unknot R).typeD n).typeABoxDifferential (torusRho₂Rho₁TypeA R) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA]
  rcases le_or_gt n 0 with hn | hn <;>
    [refine typeABoxDifferential_threePointTypeA_eq_zero_of_coord_eq_zero_left
      (fun x y ↦ oneStrandIdemCoord_typeD_coeff _ _ _ x y) fun x y ↦ ?_;
    refine typeABoxDifferential_threePointTypeA_eq_zero_of_coord_eq_zero_right
      (fun x y ↦ oneStrandIdemCoord_typeD_coeff _ _ _ x y) fun x y ↦ ?_] <;>
  rcases x with a | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | j <;> rcases y with b | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | j' <;>
    simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord] <;>
    omega

variable (R) in
/-- The raw pairing of $`M_0` with the unknot has rank $`|n|`. For nonzero {lean}`n` this gives the
rank of the lens space $`L(|n|, 1)`. At zero it gives rank zero, whereas the bounded model
for zero surgery gives rank two. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_unknot :
    Module.finrank R (LinearMap.homology _
      (TypeDStructure.typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_eq_zero
        (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
        (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot R n))) = n.natAbs := by
  rw [finrank_homology_threePointTypeA_of_typeABoxDifferential_eq_zero _ _
    (torusRho₂Rho₁TypeA_eq_threePointTypeA R)
    (typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_unknot R n)]
  -- The generators at `ι₁` are the `|n|` generators of the unstable chain.
  refine (Fintype.card_congr ((Equiv.subtypeEquivRight fun x ↦ ?_).trans Equiv.sumIsRight)).trans
    ?_
  · rcases x with a | x <;> simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_one]
  · simp

end Surgery

section Bounded

/-! ### Coefficients of the bounded model -/

/-- The bounded model has no coefficient along $`\rho_{12}`: its arrow
$`\xi_0 \to \rho_{12} \otimes \eta_0` is removed. -/
private theorem boundedTypeD_coeff_map_rho12_eq_zero :
    C.boundedTypeD.coeff.map
      (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 2)) = 0 := by
  ext ((a | ⟨v, k⟩ | ⟨h, k⟩ | j) | i) ((b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i') <;>
    simp [apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]

/-- The only idempotent coordinate of the bounded model is that of
$`\nu_0 \to \iota_1 \otimes \nu_1`: every other coefficient is a combination of chords. -/
private theorem oneStrandIdemCoord_boundedTypeD_coeff (q : Set.range genusOne.pair)
    (x y : C.BoundedGen) (hxy : ¬(x = .inr 0 ∧ y = .inr 1)) :
    oneStrandIdemCoord R genusOne.pair q (C.boundedTypeD.coeff x y) = 0 := by
  rcases x with ((a | x) | j) <;> rcases y with ((b | y) | j') <;>
    simp_all [apply_ite (oneStrandIdemCoord _ _ _)]

/-- The coefficients along $`\rho_2` lead from the ends of the horizontal chains
$`\eta s \to \eta t` to $`\eta t`, and from $`\nu_0` to $`\eta_0`, written in the basis $`\xi`. -/
private theorem vecMul_boundedTypeD_coeff_map_rho2 (hh : ∀ h, 0 < C.horizLength h)
    (ψ : BoundedChainGen C → R) :
    boundedLift C ψ ᵥ* C.boundedTypeD.coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) =
      Sum.elim (Sum.elim (fun b ↦ ∑ h, ψ (boundedChainEnd C hh (.inl h)) *
          (C.basisChange : Matrix G G R) (C.horizTarget h) b +
        ψ (boundedChainEnd C hh (.inr ())) * (C.basisChange : Matrix G G R) C.horizUnpaired b) 0)
        0 := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases y with ((b | ⟨v', k'⟩ | ⟨h', k'⟩ | j') | i')
  · -- Only the last generator of each horizontal chain has a coefficient along `ρ₂`.
    simp [boundedLift, boundedChainEnd, Fintype.sum_sum_type, Fintype.sum_sigma,
      apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, mul_ite,
      ← fun h k ↦ eq_tsub_iff_add_eq_of_le (a := k) (Nat.succ_le_of_lt (hh h)),
      sum_ite_val_eq, fun h ↦ Nat.sub_lt (hh h) one_pos]
  all_goals simp [boundedLift, Fintype.sum_sum_type, Fintype.sum_sigma,
    apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]

/-- The coefficients along $`\rho_1` lead from $`\xi s` to the start of the chain of each vertical
arrow $`\xi s \to \xi t`, and from $`\xi_0` to $`\nu_1`. -/
private theorem vecMul_boundedTypeD_coeff_map_rho1 (hv : ∀ v, 0 < C.vertLength v) (c : G → R) :
    Sum.elim (Sum.elim c 0) 0 ᵥ* C.boundedTypeD.coeff.map
        (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1)) =
      boundedLift C (Function.extend (boundedChainStart C hv)
        (Sum.elim (fun v ↦ c (C.vertSource v)) fun _ ↦ c C.vertUnpaired) 0) := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases y with ((b | ⟨v', ⟨k', hk'⟩⟩ | ⟨h', k'⟩ | j') | i')
  · simp [boundedLift, apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord]
  · -- Only the chain of `v'` starts at the vertical chain of `v'`.
    rw [boundedLift, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      (boundedChainStart_injective C hv).extend_zero_eq_sum_single, Finset.sum_apply,
      Fintype.sum_eq_single (Sum.inl v' : V ⊕ Unit) fun c hc ↦ Pi.single_eq_of_ne'
        (fun h ↦ hc (by rcases c with v | ⟨⟩ <;> simp_all [boundedChainStart])) _]
    · simp [boundedChainStart, apply_ite (oneStrandChordCoord _ _ _),
        oneStrandChordCoord_oneStrandChord, ite_and, Pi.single_apply]
  all_goals simp [boundedLift, (boundedChainStart_injective C hv).extend_zero_eq_sum_single,
    Finset.sum_apply, Pi.single_apply, boundedChainStart, Fintype.sum_sum_type,
    apply_ite (oneStrandChordCoord _ _ _), oneStrandChordCoord_oneStrandChord, ite_and]

/-- The idempotent contribution transfers the $`\nu_0` coordinate to $`\nu_1`. -/
private theorem vecMul_boundedTypeD_coeff_map_idem (hv : ∀ v, 0 < C.vertLength v)
    (hh : ∀ h, 0 < C.horizLength h) (ψ : BoundedChainGen C → R) :
    boundedLift C ψ ᵥ* C.boundedTypeD.coeff.map
        (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 1, 1, rfl⟩) =
      boundedLift C (Function.extend (boundedChainStart C hv)
        (Sum.elim 0 fun _ ↦ ψ (boundedChainEnd C hh (.inr ()))) 0) := by
  funext y
  rw [Matrix.vecMul, dotProduct, Fintype.sum_eq_single (.inr 0) fun x hx ↦ by
    rw [Matrix.map_apply, oneStrandIdemCoord_boundedTypeD_coeff C _ x y fun h ↦ hx h.1, mul_zero]]
  rcases y with ((b | y) | j)
  · simp [boundedLift]
  · simp [boundedLift, (boundedChainStart_injective C hv).extend_zero_eq_sum_single,
      boundedChainStart]
  · fin_cases j <;> simp [boundedLift, (boundedChainStart_injective C hv).extend_zero_eq_sum_single,
      boundedChainStart, boundedChainEnd, oneStrandIdemCoord_oneStrandIdem, Subtype.ext_iff]

variable [CharP R 2]

/-! ### The filling with $`M_0` at the framing $`2\tau` -/

/-- *The box tensor differential of $`M_0` with the bounded model* is the right action of
$`e + p \cdot r`, for the matrices $`e`, $`p` and $`r` of coordinates of the coefficients along the
idempotent $`\iota_1` and the chords $`\rho_2` and $`\rho_1`: the bounded model has no coefficient
along $`\rho_{12}`, so the higher operations of $`M_0` only contribute along the paths
$`\rho_2 \rho_1`. -/
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply (φ : C.BoundedGen → R) :
    C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) φ =
      φ ᵥ* (C.boundedTypeD.coeff.map
          (oneStrandIdemCoord R genusOne.pair ⟨genusOne.pair 1, 1, rfl⟩) +
        C.boundedTypeD.coeff.map
            (oneStrandChordCoord R genusOne.pair (by decide : (1 : Fin 4) < 2)) *
          C.boundedTypeD.coeff.map
            (oneStrandChordCoord R genusOne.pair (by decide : (0 : Fin 4) < 1))) := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, typeABoxDifferential_threePointTypeA_apply (K := 1)
    (by rw [pow_one, boundedTypeD_coeff_map_rho12_eq_zero, mul_zero])]
  simp

/-- The box differential of $`M_0` with the bounded model squares to zero, including the
idempotent contribution from $`\nu_0` to $`\nu_1`. -/
@[simp]
theorem typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero :
    C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) ∘ₗ
      C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) = 0 :=
  C.boundedTypeD.typeABoxDifferential_comp_self_eq_zero_of_map_coeff_eq_zero _
    (Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl)

open TypeDStructure in
/-- The differential of the box tensor product $`M_0 \boxtimes N'` with the bounded model squares to
zero. -/
@[simp]
theorem typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero :
    C.boundedTypeD.typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) ∘ₗ
      C.boundedTypeD.typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
        (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 :=
  typeABoxTensorDifferential_comp_self_eq_zero_of_typeABoxDifferential_comp_self_eq_zero _ _
    (typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero C)

/-- The box tensor product $`M_0 \boxtimes N'` with the bounded model consists of the row vectors
supported on the chains and on $`\nu_0` and $`\nu_1`, the generators at the idempotent $`\iota_1` of
$`M_0`. -/
theorem mem_typeABoxTensor_torusRho₂Rho₁TypeA_boundedTypeD_iff {φ : C.BoundedGen → R} :
    φ ∈ C.boundedTypeD.typeABoxTensor (torusRho₂Rho₁TypeA R) ↔ ∀ a, φ (.inl (.inl a)) = 0 := by
  rw [torusRho₂Rho₁TypeA_eq_threePointTypeA, mem_typeABoxTensor_threePointTypeA_iff]
  refine ⟨fun h a ↦ h _ ?_, fun h y hy ↦ ?_⟩
  · simp [Subtype.ext_iff, genusOne_pair_zero, genusOne_pair_one]
  · rcases y with (a | x) | j
    · exact h a
    · exact absurd (by simp [Subtype.ext_iff]) hy
    · exact absurd (by simp [Subtype.ext_iff]) hy

/-- *The box tensor differential of $`M_0 \boxtimes N'` through the matrix of the filling.* It sends
a row vector {lean}`ψ` on the generators at $`\iota_1` of the bounded model to the row vector
$`(\psi \circ \operatorname{boundedChainEnd}) \cdot \operatorname{surgeryMatrix}(2\tau)` on the
starts of the vertical chains and on $`\nu_1`, extended by zero. -/
private theorem typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_boundedLift
    (hv : ∀ v, 0 < C.vertLength v) (hh : ∀ h, 0 < C.horizLength h) (ψ : BoundedChainGen C → R) :
    C.boundedTypeD.typeABoxDifferential (torusRho₂Rho₁TypeA R) (boundedLift C ψ) =
      boundedLift C (Function.extend (boundedChainStart C hv)
        ((ψ ∘ boundedChainEnd C hh) ᵥ* C.surgeryMatrix (2 * C.tau)) 0) := by
  rw [typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_apply, Matrix.vecMul_add,
    ← Matrix.vecMul_vecMul, vecMul_boundedTypeD_coeff_map_rho2 C hh,
    vecMul_boundedTypeD_coeff_map_rho1 C hv, vecMul_boundedTypeD_coeff_map_idem C hv hh,
    boundedLift_add]
  congr 1
  let T := Function.ExtendByZero.linearMap R R (boundedChainStart C hv)
  refine (map_add T _ _).symm.trans (congrArg T ?_)
  funext c
  rw [Pi.add_apply]
  rcases c with v | ⟨⟩
  · simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type]
  · simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Function.comp_apply, Sum.elim_inr,
      surgeryMatrix_inl_inr, surgeryMatrix_inr_inr, le_refl, ↓reduceIte,
      Finset.univ_unique, Finset.sum_singleton, mul_add, mul_one]
    abel

/-- The box tensor product $`M_0 \boxtimes N'` with the bounded model as the row vectors on the
generators at $`\iota_1`. -/
private def typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv :
    C.boundedTypeD.typeABoxTensor (torusRho₂Rho₁TypeA R) ≃ₗ[R] (BoundedChainGen C → R) where
  toFun φ := (φ : C.BoundedGen → R) ∘ Sum.map Sum.inr id
  invFun ψ := ⟨boundedLift C ψ,
    (mem_typeABoxTensor_torusRho₂Rho₁TypeA_boundedTypeD_iff C).2 fun _ ↦ rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| funext fun x ↦ by
    rcases x with (a | x) | j
    · exact ((mem_typeABoxTensor_torusRho₂Rho₁TypeA_boundedTypeD_iff C).1 φ.property a).symm
    · rfl
    · rfl
  right_inv := boundedLift_comp C

private theorem typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_apply
    (φ : C.boundedTypeD.typeABoxTensor (torusRho₂Rho₁TypeA R)) :
    typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv C φ =
      (φ : C.BoundedGen → R) ∘ Sum.map Sum.inr id :=
  rfl

private theorem coe_typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_symm_apply
    (ψ : BoundedChainGen C → R) :
    ((typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv C).symm ψ : C.BoundedGen → R) =
      boundedLift C ψ :=
  rfl

variable (R) in
/-- In the bounded model for zero surgery on the unknot the two contributions from $`\nu_0`
to $`\nu_1` cancel in characteristic two, so the box tensor differential vanishes. -/
@[simp]
theorem typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_unknot :
    (unknot R).boundedTypeD.typeABoxTensorDifferential (isStrictlyUnital_torusRho₂Rho₁TypeA R)
      (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _) = 0 := by
  have hD : (unknot R).surgeryMatrix 0 = 0 := by
    ext (r | r) (c | c)
    · exact r.elim
    · exact r.elim
    · exact c.elim
    · simp [CharTwo.add_self_eq_zero]
  refine LinearMap.ext fun φ ↦ ?_
  let e := typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv (unknot R)
  obtain ⟨ψ, rfl⟩ := e.symm.surjective φ
  refine Subtype.ext ?_
  simp only [e, TypeDStructure.coe_typeABoxTensorDifferential_apply,
    coe_typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_symm_apply, LinearMap.zero_apply,
    Submodule.coe_zero]
  rw [typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_boundedLift _
    (fun v ↦ v.elim) (fun h ↦ h.elim)]
  rw [unknot_tau, mul_zero, hD]
  simp only [Matrix.vecMul_zero, Function.extend_zero, boundedLift, Pi.zero_comp,
    Sum.elim_zero_zero]

variable (R) in
/-- *Zero surgery on the unknot.* At the framing $`0 = 2\tau`, the filling of the unknot complement
with $`M_0`, through the bounded model, has homology of rank $`2`, the rank of
$`\widehat{HF}(S^1 \times S^2)`: the matrix of the filling is the $`1 \times 1` matrix
$`P \eta_0 \xi_0 + 1 = 1 + 1 = 0`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_unknot :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero
        (unknot R))) = 2 := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (by decide : (2 : ℕ) ≠ 1)
  rw [(LinearMap.homologyEquivOfEqZero _ _
    (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_unknot R)).finrank_eq,
    (typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv (unknot R)).finrank_eq,
    Module.finrank_fintype_fun_eq_card]
  simp [BoundedChainGen, ChainGen]

end Bounded

end Ring

section Homology

variable {R : Type*} [Field R] [CharP R 2] {G V H : Type*} [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] (C : SimplifiedKnotComplex R G V H)
  (n : ℤ)

/-! ### The homology of the filling with $`M_{\infty}` -/

/-- *The homology of the filling with $`M_{\infty}`.* When the horizontal arrows have positive
lengths and injective sources and targets, the homology of $`M_{\infty} \boxtimes N` has dimension
$`|G| - 2 |H|`, in every framing {lean}`n`: it is the homology of the horizontal complex
$`\eta s \mapsto \eta t`. -/
theorem finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card (hlen : ∀ h, 0 < C.horizLength h)
    (hs : Function.Injective C.horizSource) (ht : Function.Injective C.horizTarget) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero C n)) +
        2 * Fintype.card H = Fintype.card G := by
  set d := (C.typeD n).typeABoxTensorDifferential (isStrictlyUnital_torusRho₃Rho₂TypeA R)
    (fun _ ↦ matchedSummandDifferential_apply_of_le_one le_rfl _)
  set e := typeABoxTensorTorusRho₃Rho₂TypeAEquiv C n
  set P : Matrix G G R := ↑C.basisChange
  set T := Function.ExtendByZero.linearMap R R C.horizTarget
  -- Transported to the row vectors on `G`, the differential is `ψ ↦ T (ψ P⁻¹ ∘ s) P`: change to
  -- the basis `η`, restrict to the sources, extend by zero from the targets and change back.
  have hconj : (e : _ →ₗ[R] G → R) ∘ₗ d ∘ₗ (e.symm : (G → R) →ₗ[R] _) =
      P.vecMulLinear ∘ₗ T ∘ₗ LinearMap.funLeft R R C.horizSource ∘ₗ
        (↑C.basisChange⁻¹ : Matrix G G R).vecMulLinear := by
    refine LinearMap.ext fun ψ ↦ funext fun b ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have he : e (d (e.symm ψ)) b = (C.typeD n).typeABoxDifferential (torusRho₃Rho₂TypeA R)
        (Sum.elim ψ 0) (.inl b) := by
      simp [e, d, typeABoxTensorTorusRho₃Rho₂TypeAEquiv_apply,
        coe_typeABoxTensorTorusRho₃Rho₂TypeAEquiv_symm_apply]
    rw [he, typeABoxDifferential_torusRho₃Rho₂TypeA_typeD_apply_inl]
    have hT (w : H → R) : T w ᵥ* P = w ᵥ* P.submatrix C.horizTarget id :=
      Matrix.extend_zero_vecMul ht w P
    simp only [hlen, ite_true, Matrix.vecMulLinear_apply, hT]
    simp [P, Matrix.vecMul, dotProduct, LinearMap.funLeft_apply]
  -- So its image is the image of the injective extension `T`, transported by `P`.
  have := LinearMap.finrank_homology_add_two_mul_finrank_range_of_conj d
    (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero C n) e T
    (Matrix.vecMul_injective_of_isUnit C.basisChange.isUnit) (fun c ↦ ?_) hconj
  · rwa [LinearMap.finrank_range_of_inj (Function.extend_injective ht _),
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨ψ, rfl⟩ := LinearMap.funLeft_surjective_of_injective R R _ hs c
  exact ⟨ψ ᵥ* P, by simp [Matrix.vecMul_vecMul, P]⟩

/-- *Filling a knot complement with $`M_{\infty}` gives the rank of $`\widehat{HF}(S^3)`.* When the
horizontal arrows have positive lengths and pair off every element of the basis $`\eta` other than
$`\eta_0`, as for the horizontally simplified basis of a knot Floer complex, the homology of
$`M_{\infty} \boxtimes N` has rank $`1` in every framing. -/
theorem finrank_homology_torusRho₃Rho₂TypeA_typeD_eq_one (hlen : ∀ h, 0 < C.horizLength h)
    (hpair : Function.Bijective
      (Sum.elim (Sum.elim C.horizSource C.horizTarget) fun _ : Unit ↦ C.horizUnpaired)) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₃Rho₂TypeA_typeD_comp_self_eq_zero C n)) = 1 := by
  have h := finrank_homology_torusRho₃Rho₂TypeA_typeD_add_two_mul_card C n hlen
    (fun h h' hh ↦ Sum.inl_injective (Sum.inl_injective (hpair.injective (a₁ := .inl (.inl h))
      (a₂ := .inl (.inl h')) hh)))
    (fun h h' hh ↦ Sum.inr_injective (Sum.inl_injective (hpair.injective (a₁ := .inl (.inr h))
      (a₂ := .inl (.inr h')) hh)))
  rw [← Fintype.card_of_bijective hpair] at h
  simp only [Fintype.card_sum, Fintype.card_unit] at h
  omega

/-! ### The homology of the filling with $`M_0` away from the framing $`2\tau` -/

/-- *The homology of the filling with $`M_0`.* Away from the framing $`2\tau`, and when the vertical
and horizontal arrows have positive lengths, the homology of $`M_0 \boxtimes N` has dimension
$`\sum \ell(v) + \sum \ell(h) + |n - 2\tau| - 2 \operatorname{rank} D`, for the matrix $`D` of the
filling ({name}`TauCeti.SimplifiedKnotComplex.surgeryMatrix`): the chains have that many generators,
and the differential is $`D` read from the chain ends to the chain starts. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_typeD_add_two_mul_rank (hn : n ≠ 2 * C.tau)
    (hv : ∀ v, 0 < C.vertLength v) (hh : ∀ h, 0 < C.horizLength h) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero C n)) +
        2 * (C.surgeryMatrix n).rank =
      ∑ v, C.vertLength v + ∑ h, C.horizLength h + (n - 2 * C.tau).natAbs := by
  have h := LinearMap.finrank_homology_add_two_mul_rank_of_extend_vecMul _
    (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_typeD_comp_self_eq_zero C n)
    (typeABoxTensorTorusRho₂Rho₁TypeAEquiv C n) (C.surgeryMatrix n)
    (chainEnd_injective C n hh hn) (chainStart_injective C n hv hn) fun ψ ↦ by
      simp [typeABoxTensorTorusRho₂Rho₁TypeAEquiv_apply,
        coe_typeABoxTensorTorusRho₂Rho₁TypeAEquiv_symm_apply,
        typeABoxDifferential_torusRho₂Rho₁TypeA_typeD_elim_zero C n hn hv hh, Function.comp_def]
  simpa [ChainGen, add_assoc] using h

/-! ### The homology of the filling with $`M_0` at the framing $`2\tau` -/

/-- *The homology of the filling with $`M_0` at the framing $`2\tau`.* When the vertical and
horizontal arrows have positive lengths, the homology of the box tensor product $`M_0 \boxtimes N'`
with the bounded model $`N'` has dimension
$`\sum \ell(v) + \sum \ell(h) + 2 - 2 \operatorname{rank} D`, for the matrix $`D` of the filling
({name}`TauCeti.SimplifiedKnotComplex.surgeryMatrix`) at the framing $`2\tau`: the chains and
$`\nu_0`, $`\nu_1` have that many generators, and the differential is $`D` read from the chain ends
and $`\nu_0` to the chain starts and $`\nu_1`. -/
theorem finrank_homology_torusRho₂Rho₁TypeA_boundedTypeD_add_two_mul_rank
    (hv : ∀ v, 0 < C.vertLength v) (hh : ∀ h, 0 < C.horizLength h) :
    Module.finrank R (LinearMap.homology _
      (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero C)) +
        2 * (C.surgeryMatrix (2 * C.tau)).rank =
      ∑ v, C.vertLength v + ∑ h, C.horizLength h + 2 := by
  have h := LinearMap.finrank_homology_add_two_mul_rank_of_extend_vecMul _
    (typeABoxTensorDifferential_torusRho₂Rho₁TypeA_boundedTypeD_comp_self_eq_zero C)
    (typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv C) (C.surgeryMatrix (2 * C.tau))
    (boundedChainEnd_injective C hh) (boundedChainStart_injective C hv) fun ψ ↦ by
      simp [typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_apply,
        coe_typeABoxTensorTorusRho₂Rho₁TypeABoundedEquiv_symm_apply,
        typeABoxDifferential_torusRho₂Rho₁TypeA_boundedTypeD_boundedLift C hv hh, boundedLift_comp]
  simpa [BoundedChainGen, ChainGen] using h

end Homology

end SimplifiedKnotComplex

end TauCeti
