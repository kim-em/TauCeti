/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Bordered.Torus.TypeD
import TauCeti.Data.Matrix.Mul
import scripts.DocRoles

set_option doc.verso true

/-!
# The type $`D` structures of knot complements

Lipshitz, Ozsváth and Thurston compute the type $`D` structure over the torus algebra of the
complement of a knot $`K` in $`S^3` with framing $`n` from its knot Floer complex
$`\mathit{CFK}^-(K)`. Choose a vertically simplified basis $`\xi` and a horizontally simplified
basis $`\eta` of $`\mathit{CFK}^-(K)`: in the first the vertical differential pairs the basis
elements along _vertical arrows_ $`\xi s \to \xi t` of lengths $`\mathcal{l} \ge 1`, leaving one
element $`\xi_0` unpaired, and in the second the horizontal differential pairs them along
_horizontal arrows_ $`\eta s \to \eta t`, leaving $`\eta_0` unpaired. The type $`D` structure then
has the generators $`\xi` of the knot complex at the idempotent $`\iota_0` and the following chains
at $`\iota_1`, where an arrow $`x \to y` labelled $`a` means that $`a \otimes y` is a term of
$`\delta^1 x`, the points of the genus-one pointed matched circle are $`0, 1, 2, 3`, and
$`\rho_1, \rho_2, \rho_3, \rho_{12}, \rho_{23}, \rho_{123}` are the chords of
{module}`TauCeti.LowDimTopology.Bordered.Torus.TypeD`.

* For each vertical arrow $`\xi s \to \xi t` of length $`\mathcal{l}`, generators
  $`\kappa_0, \ldots, \kappa_{\mathcal{l}-1}` with $`\xi s \to \kappa_0` labelled $`\rho_1`,
  $`\kappa_{k+1} \to \kappa_k` labelled $`\rho_{23}` and $`\xi t \to \kappa_{\mathcal{l}-1}`
  labelled $`\rho_{123}`.
* For each horizontal arrow $`\eta s \to \eta t` of length $`\mathcal{l}`, generators
  $`\lambda_0, \ldots, \lambda_{\mathcal{l}-1}` with $`\eta s \to \lambda_0` labelled $`\rho_3`,
  $`\lambda_k \to \lambda_{k+1}` labelled $`\rho_{23}` and $`\lambda_{\mathcal{l}-1} \to \eta t`
  labelled $`\rho_2`.
* The unstable chain $`\mu_0, \ldots, \mu_{m-1}`, $`m = |n - 2\tau(K)|`: if $`n < 2\tau`, arrows
  $`\xi_0 \to \mu_0` labelled $`\rho_1`, $`\mu_{j+1} \to \mu_j` labelled $`\rho_{23}` and
  $`\eta_0 \to \mu_{m-1}` labelled $`\rho_3`; if $`n = 2\tau`, the single arrow $`\xi_0 \to \eta_0`
  labelled $`\rho_{12}`; if $`2\tau < n`, arrows $`\xi_0 \to \mu_0` labelled $`\rho_{123}`,
  $`\mu_j \to \mu_{j+1}` labelled $`\rho_{23}` and $`\mu_{m-1} \to \eta_0` labelled $`\rho_2`.

The two bases span the same module, related by an invertible matrix $`P`,
$`\eta c = \sum_b P(c, b) \cdot \xi b`; the arrows into and out of the $`\eta c` are written in the
basis $`\xi` through $`P` and $`P^{-1}`.

This file constructs this type $`D` structure from such data
({forward}`TauCeti.SimplifiedKnotComplex`), over any commutative ring. The data are abstract: they
record arrows, a change of basis and an integer $`\tau`, but not a differential, and nothing
requires them to be the simplified bases of the knot Floer complex of an actual knot or $`\tau` to
be its invariant $`\tau(K)`. The structure equation $`\delta \cdot \delta = 0` holds because the
only nonzero products of chords of the torus algebra are $`\rho_1 \rho_2 = \rho_{12}`,
$`\rho_2 \rho_3 = \rho_{23}` and $`\rho_1 \rho_{23} = \rho_{12} \rho_3 = \rho_{123}`. The chord
$`\rho_1` only leads to $`\kappa_0` and $`\mu_0`, out of which no coefficient leads; a coefficient
$`\rho_2` into some $`\eta t`, or $`\rho_{12}` into $`\eta_0`, followed by a coefficient $`\rho_3`
out of some $`\eta s` contributes $`(P P^{-1}) t s = 0`, because no horizontal arrow ends where
another starts and none starts or ends at $`\eta_0`. So the construction needs these conditions on
the horizontal arrows and none on the vertical ones.

When the two bases coincide, the coefficients increase a height function, so the type $`D` structure
is bounded and can be paired with any type $`A` module, unless $`2\tau \le n` and $`\xi_0 = \eta_0`.
That exception is genuine: for the unknot, with one generator $`\xi_0 = \eta_0` and $`\tau = 0`, the
framings $`-(n + 1)` and $`0` give the chain {name}`TauCeti.StrandsAlgebra.torusChainTypeD` of $`n`
and the type $`D` structure $`\delta^1 x = \rho_{12} \otimes x`
({name}`TauCeti.StrandsAlgebra.torusRho₁₂TypeD`) up to relabelling the generators, and the positive
framings give a cycle $`x \to \mu_0 \to \cdots \to \mu_n \to x` whose iterates never vanish.

These are algebraic structures: identifying them with the type $`D` structures of knot complements
defined by holomorphic curves is not part of this file.

## Main definitions

* {forward}`TauCeti.SimplifiedKnotComplex`: abstract simplified arrow data, the vertical and
  horizontal arrows, a change of basis between the two bases and an integer parameter $`\tau`, of
  the shape of a knot Floer complex in simplified bases.
* {forward}`TauCeti.SimplifiedKnotComplex.typeD`: the type $`D` structure with framing $`n` built
  from these data, on the generators {forward}`TauCeti.SimplifiedKnotComplex.Gen`, the basis of the
  knot complex together with the generators {forward}`TauCeti.SimplifiedKnotComplex.ChainGen` of the
  chains.
* {forward}`TauCeti.SimplifiedKnotComplex.unknot`: the data of the knot Floer complex of the unknot.

## Main results

* {forward}`TauCeti.SimplifiedKnotComplex.typeD_coeff_inl_inl` and the neighbouring coefficient
  lemmas: the coefficients of $`\delta^1` between the knot complex and the chains.
* {forward}`TauCeti.SimplifiedKnotComplex.isBounded_typeD`: the type $`D` structure is bounded when
  the two bases coincide, unless $`2\tau \le n` and $`\xi_0 = \eta_0`.
* {forward}`TauCeti.SimplifiedKnotComplex.exists_reindex_typeD_unknot_neg_eq_torusChainTypeD`,
  {forward}`TauCeti.SimplifiedKnotComplex.exists_reindex_typeD_unknot_zero_eq_torusRho₁₂TypeD`: the
  unknot complements with framings $`-(n + 1)` and $`0` are the existing solid-torus chains.
* {forward}`TauCeti.SimplifiedKnotComplex.not_isBounded_typeD_unknot`: the unknot complements with
  positive framing are not bounded.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, _Bordered Heegaard Floer homology_, Mem. Amer.
  Math. Soc. *254* (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 11 and Appendix A, Theorem A.11 (the type $`D` structures of knot complements).
* J. Hom, _Bordered Heegaard Floer homology and the tau-invariant of cable knots_, J. Topol. *7*
  (2014), [arXiv:1202.1463](https://arxiv.org/abs/1202.1463), §2.4 (a restatement of the
  construction, whose conventions this file follows).
-/

public section

noncomputable section

namespace TauCeti

open PointedMatchedCircle StrandsAlgebra

/-- *Simplified arrow data with an integer parameter $`\tau`*, of the shape of a knot Floer complex
in simplified bases, from which the type $`D` structure of a knot complement is built
({forward}`TauCeti.SimplifiedKnotComplex.typeD`): a basis $`\xi` indexed by {lean}`G`, the vertical
arrows $`\xi s \to \xi t` indexed by {lean}`V` and the horizontal arrows $`\eta s \to \eta t`
indexed by {lean}`H`, with their lengths, the elements $`\xi_0` and $`\eta_0`, the change of basis
from $`\eta` to $`\xi` and an integer $`\tau`.

The data are abstract: only the conditions on the horizontal arrows that the structure equation of
the type $`D` structure uses are imposed. There is no differential, vertical arrows may share
endpoints or have length $`0`, $`\xi_0` may be an endpoint of a vertical arrow, and $`\tau` is any
integer; that the data are the simplified bases of the knot Floer complex $`\mathit{CFK}^-(K)` of a
knot $`K` and that $`\tau = \tau(K)` is not encoded. -/
structure SimplifiedKnotComplex (R : Type*) [CommRing R] (G V H : Type*) [Fintype G]
    [DecidableEq G] where
  /-- The change of basis: the horizontally simplified basis is
  $`\eta c = \sum_b \operatorname{basisChange}(c, b) \cdot \xi b` in the vertically simplified basis
  $`\xi`. -/
  basisChange : (Matrix G G R)ˣ
  /-- The source of each vertical arrow. -/
  vertSource : V → G
  /-- The target of each vertical arrow. -/
  vertTarget : V → G
  /-- The length of each vertical arrow. -/
  vertLength : V → ℕ
  /-- The source of each horizontal arrow. -/
  horizSource : H → G
  /-- The target of each horizontal arrow. -/
  horizTarget : H → G
  /-- The length of each horizontal arrow. -/
  horizLength : H → ℕ
  /-- The element $`\xi_0` of the basis $`\xi` at which the unstable chain starts; for a knot Floer
  complex, the element left unpaired by the vertical arrows. -/
  vertUnpaired : G
  /-- The element $`\eta_0` of the basis $`\eta` at which the unstable chain ends, left unpaired by
  the horizontal arrows. -/
  horizUnpaired : G
  /-- An integer parameter $`\tau`, which determines the unstable chain; for the knot Floer complex
  of a knot $`K` it is meant to be the invariant $`\tau(K)`, which is not encoded. -/
  tau : ℤ
  /-- No horizontal arrow ends where a horizontal arrow starts. -/
  horizTarget_ne_horizSource (h h' : H) : horizTarget h ≠ horizSource h'
  /-- No horizontal arrow starts at $`\eta_0`. -/
  horizSource_ne_horizUnpaired (h : H) : horizSource h ≠ horizUnpaired
  /-- No horizontal arrow ends at $`\eta_0`. -/
  horizTarget_ne_horizUnpaired (h : H) : horizTarget h ≠ horizUnpaired

namespace SimplifiedKnotComplex

variable {R : Type*} [CommRing R] {G V H : Type*} [Fintype G] [DecidableEq G] [Fintype V]
  [DecidableEq V] [Fintype H] [DecidableEq H] (C : SimplifiedKnotComplex R G V H) (n : ℤ)

/-- The generators of the chains of the type $`D` structure of the complement with framing
{lean}`n`, those at the idempotent $`\iota_1`: the chains
$`\kappa_0, \ldots, \kappa_{\mathcal{l}-1}` of the vertical arrows and
$`\lambda_0, \ldots, \lambda_{\mathcal{l}-1}` of the horizontal arrows, and the unstable chain
$`\mu_0, \ldots, \mu_{m-1}`, $`m = |n - 2\tau|`. -/
abbrev ChainGen : Type _ :=
  (Σ v, Fin (C.vertLength v)) ⊕ (Σ h, Fin (C.horizLength h)) ⊕ Fin (n - 2 * C.tau).natAbs

/-- The generators of the type $`D` structure of the complement with framing {lean}`n`: the basis
$`\xi` of the knot complex, at the idempotent $`\iota_0`, and the generators {lean}`C.ChainGen n` of
the chains. -/
abbrev Gen : Type _ :=
  G ⊕ C.ChainGen n

/-- The coefficients of $`\rho_1`. -/
private def mat₁ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inl a, .inr (.inl ⟨v, k⟩) => if a = C.vertSource v ∧ (k : ℕ) = 0 then 1 else 0
  | .inl a, .inr (.inr (.inr j)) =>
    if n < 2 * C.tau ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0 then 1 else 0
  | _, _ => 0

/-- The coefficients of $`\rho_2`. -/
private def mat₂ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inr (.inr (.inl ⟨h, k⟩)), .inl b =>
    if (k : ℕ) + 1 = C.horizLength h then (C.basisChange : Matrix G G R) (C.horizTarget h) b
    else 0
  | .inr (.inr (.inr j)), .inl b =>
    if 2 * C.tau < n ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs then
      (C.basisChange : Matrix G G R) C.horizUnpaired b
    else 0
  | _, _ => 0

/-- The coefficients of $`\rho_3`. -/
private def mat₃ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inl a, .inr (.inr (.inl ⟨h, k⟩)) =>
    if (k : ℕ) = 0 then (↑C.basisChange⁻¹ : Matrix G G R) a (C.horizSource h) else 0
  | .inl a, .inr (.inr (.inr j)) =>
    if n < 2 * C.tau ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs then
      (↑C.basisChange⁻¹ : Matrix G G R) a C.horizUnpaired
    else 0
  | _, _ => 0

/-- The coefficients of $`\rho_{12}`. -/
private def mat₁₂ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inl a, .inl b =>
    if n = 2 * C.tau ∧ a = C.vertUnpaired then (C.basisChange : Matrix G G R) C.horizUnpaired b
    else 0
  | _, _ => 0

/-- The coefficients of $`\rho_{23}`. -/
private def mat₂₃ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inr (.inl ⟨v, k⟩), .inr (.inl ⟨v', k'⟩) => if v = v' ∧ (k : ℕ) = k' + 1 then 1 else 0
  | .inr (.inr (.inl ⟨h, k⟩)), .inr (.inr (.inl ⟨h', k'⟩)) =>
    if h = h' ∧ (k' : ℕ) = k + 1 then 1 else 0
  | .inr (.inr (.inr j)), .inr (.inr (.inr j')) =>
    if n < 2 * C.tau ∧ (j : ℕ) = j' + 1 ∨ 2 * C.tau < n ∧ (j' : ℕ) = j + 1 then 1 else 0
  | _, _ => 0

/-- The coefficients of $`\rho_{123}`. -/
private def mat₁₂₃ : Matrix (C.Gen n) (C.Gen n) R := Matrix.of fun
  | .inl a, .inr (.inl ⟨v, k⟩) =>
    if a = C.vertTarget v ∧ (k : ℕ) + 1 = C.vertLength v then 1 else 0
  | .inl a, .inr (.inr (.inr j)) =>
    if 2 * C.tau < n ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0 then 1 else 0
  | _, _ => 0

omit [DecidableEq V] [DecidableEq H] in
/-- Through a chain generator, $`\rho_1` is never followed by $`\rho_2`. -/
private theorem mat₁_mul_mat₂ : mat₁ C n * mat₂ C n = 0 := by
  ext x z
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    rcases z with c | ⟨v'', k''⟩ | ⟨h'', k''⟩ | j'' <;>
    simp only [mat₁, mat₂, Matrix.of_apply] <;> (try split_ifs) <;> first | omega | simp

/-- Through a chain generator, $`\rho_1` is never followed by $`\rho_{23}`. -/
private theorem mat₁_mul_mat₂₃ : mat₁ C n * mat₂₃ C n = 0 := by
  ext x z
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
    rcases z with c | ⟨v'', k''⟩ | ⟨h'', k''⟩ | j'' <;>
    simp only [mat₁, mat₂₃, Matrix.of_apply] <;> (try split_ifs) <;> first | omega | simp

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
/-- The products $`\sum_b P(c, b) \, P^{-1}(b, d)` of the change of basis with its inverse vanish
for $`c \ne d`. -/
private theorem sum_basisChange_mul_inv {c d : G} (hcd : c ≠ d) :
    ∑ b, (C.basisChange : Matrix G G R) c b * (↑C.basisChange⁻¹ : Matrix G G R) b d = 0 := by
  rw [← Matrix.mul_apply, Units.mul_inv, Matrix.one_apply_ne hcd]

omit [DecidableEq V] [DecidableEq H] in
/-- Through a generator of the knot complex, $`\rho_{12}` is never followed by $`\rho_3`: the
unstable chain of framing $`2\tau` ends at $`\eta_0`, where no horizontal arrow starts. -/
private theorem mat₁₂_mul_mat₃ : mat₁₂ C n * mat₃ C n = 0 := by
  ext x z
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply]
  rcases x with a | x
  · rcases z with c | ⟨v, k⟩ | ⟨h, k⟩ | j
    · simp [mat₃]
    · simp [mat₃]
    · by_cases hk : (k : ℕ) = 0
      · simp only [mat₁₂, mat₃, Matrix.of_apply, hk, ↓reduceIte]
        split_ifs
        · simp [sum_basisChange_mul_inv C (C.horizSource_ne_horizUnpaired h).symm]
        · simp
      · simp [mat₃, hk]
    · simp only [mat₁₂, mat₃, Matrix.of_apply]
      split_ifs <;> first | omega | simp
  · simp [mat₁₂]

omit [DecidableEq V] [DecidableEq H] in
/-- Through a generator of the knot complex, $`\rho_2` is never followed by $`\rho_3`: horizontal
arrows end where no horizontal arrow starts. -/
private theorem mat₂_mul_mat₃ : mat₂ C n * mat₃ C n = 0 := by
  ext x z
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.zero_apply]
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j
  · simp [mat₂]
  · simp [mat₂]
  · rcases z with c | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
    · simp [mat₃]
    · simp [mat₃]
    · simp only [mat₂, mat₃, Matrix.of_apply]
      split_ifs
      · simp [sum_basisChange_mul_inv C (C.horizTarget_ne_horizSource h h')]
      all_goals simp
    · simp only [mat₂, mat₃, Matrix.of_apply]
      split_ifs
      · simp [sum_basisChange_mul_inv C (C.horizTarget_ne_horizUnpaired h)]
      all_goals simp
  · rcases z with c | ⟨v', k'⟩ | ⟨h', k'⟩ | j'
    · simp [mat₃]
    · simp [mat₃]
    · simp only [mat₂, mat₃, Matrix.of_apply]
      split_ifs
      · simp [sum_basisChange_mul_inv C (C.horizSource_ne_horizUnpaired h').symm]
      all_goals simp
    · simp only [mat₂, mat₃, Matrix.of_apply]
      split_ifs <;> first | omega | simp

/-- *The type $`D` structure with framing {lean}`n` of the arrow data*, over the torus algebra: the
basis $`\xi` at $`\iota_0` and the chains at $`\iota_1`, with the coefficients described in the
module docstring and computed by {forward}`TauCeti.SimplifiedKnotComplex.typeD_coeff_inl_inl` and
the coefficient lemmas after it. When the data come from simplified bases of $`\mathit{CFK}^-(K)`
with $`\tau = \tau(K)`, these are the coefficients of the construction of Lipshitz, Ozsváth and
Thurston (Theorem A.11); the identification with the type $`D` structure of the complement of
$`K` is not proved here. -/
def typeD : TypeDStructure (matchedSummandDifferential R genusOne.pair 1)
    (oneStrandIdem R genusOne.pair) (C.Gen n) where
  idem := Sum.elim (fun _ ↦ Set.rangeFactorization genusOne.pair 0)
    fun _ ↦ Set.rangeFactorization genusOne.pair 1
  coeff := (mat₁ C n).map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1)) +
    (mat₂ C n).map (· • oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)) +
    (mat₃ C n).map (· • oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)) +
    (mat₁₂ C n).map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 2)) +
    (mat₂₃ C n).map (· • oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3)) +
    (mat₁₂₃ C n).map (· • oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 3))
  idem_mul_coeff x y := by
    rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
      simp [mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃, mul_add, genusOne_pair_zero,
        genusOne_pair_one]
  coeff_mul_idem x y := by
    rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j <;> rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;>
      simp [mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃, add_mul, genusOne_pair_zero,
        genusOne_pair_one, genusOne_pair_two, genusOne_pair_three]
  map_coeff_add_coeff_mul_coeff := by
    -- The torus algebra has no differential, and the only nonzero products of chords are
    -- `ρ₁ ρ₂ = ρ₁₂`, `ρ₂ ρ₃ = ρ₂₃` and `ρ₁ ρ₂₃ = ρ₁₂ ρ₃ = ρ₁₂₃`, whose coefficient matrices vanish.
    rw [Matrix.map_matchedSummandDifferential_of_le_one _ le_rfl, zero_add]
    simp (disch := decide) only [Matrix.add_mul, Matrix.mul_add, Matrix.map_smul_mul_map_smul,
      oneStrandChord_mul_oneStrandChord, oneStrandChord_mul_oneStrandChord_of_ne, mat₁_mul_mat₂,
      mat₁_mul_mat₂₃, mat₁₂_mul_mat₃, mat₂_mul_mat₃]
    ext
    simp


@[simp]
theorem typeD_idem_inl (a : G) :
    (C.typeD n).idem (.inl a) = Set.rangeFactorization genusOne.pair 0 :=
  (rfl)

@[simp]
theorem typeD_idem_inr (x : C.ChainGen n) :
    (C.typeD n).idem (.inr x) = Set.rangeFactorization genusOne.pair 1 :=
  (rfl)

/-- The coefficient of $`\xi b` in $`\delta^1 \xi a`: the unstable chain
$`\xi_0 \to \rho_{12} \otimes \eta_0` of framing $`2\tau`. -/
@[simp]
theorem typeD_coeff_inl_inl (a b : G) :
    (C.typeD n).coeff (.inl a) (.inl b) =
      if n = 2 * C.tau ∧ a = C.vertUnpaired then
        (C.basisChange : Matrix G G R) C.horizUnpaired b •
          oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 2)
      else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the knot complex to the chain of a vertical arrow $`\xi s \to \xi t` of
length $`\mathcal{l}`: $`\xi s \to \rho_1 \otimes \kappa_0` and
$`\xi t \to \rho_{123} \otimes \kappa_{\mathcal{l}-1}`. -/
@[simp]
theorem typeD_coeff_inl_vertChain (a : G) (v : V) (k : Fin (C.vertLength v)) :
    (C.typeD n).coeff (.inl a) (.inr (.inl ⟨v, k⟩)) =
      (if a = C.vertSource v ∧ (k : ℕ) = 0 then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1) else 0) +
      if a = C.vertTarget v ∧ (k : ℕ) + 1 = C.vertLength v then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients along the chain of a vertical arrow:
$`\kappa_{k+1} \to \rho_{23} \otimes \kappa_k`. -/
@[simp]
theorem typeD_coeff_vertChain_vertChain (v v' : V) (k : Fin (C.vertLength v))
    (k' : Fin (C.vertLength v')) :
    (C.typeD n).coeff (.inr (.inl ⟨v, k⟩)) (.inr (.inl ⟨v', k'⟩)) =
      if v = v' ∧ (k : ℕ) = k' + 1 then
        oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the knot complex to the chain of a horizontal arrow $`\eta s \to \eta t`:
$`\eta s \to \rho_3 \otimes \lambda_0`, written in the vertically simplified basis. -/
@[simp]
theorem typeD_coeff_inl_horizChain (a : G) (h : H) (k : Fin (C.horizLength h)) :
    (C.typeD n).coeff (.inl a) (.inr (.inr (.inl ⟨h, k⟩))) =
      if (k : ℕ) = 0 then
        (↑C.basisChange⁻¹ : Matrix G G R) a (C.horizSource h) •
          oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)
      else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients along the chain of a horizontal arrow:
$`\lambda_k \to \rho_{23} \otimes \lambda_{k+1}`. -/
@[simp]
theorem typeD_coeff_horizChain_horizChain (h h' : H) (k : Fin (C.horizLength h))
    (k' : Fin (C.horizLength h')) :
    (C.typeD n).coeff (.inr (.inr (.inl ⟨h, k⟩))) (.inr (.inr (.inl ⟨h', k'⟩))) =
      if h = h' ∧ (k' : ℕ) = k + 1 then
        oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the chain of a horizontal arrow $`\eta s \to \eta t` of length
$`\mathcal{l}` to the knot complex: $`\lambda_{\mathcal{l}-1} \to \rho_2 \otimes \eta t`, written in
the vertically simplified basis. -/
@[simp]
theorem typeD_coeff_horizChain_inl (h : H) (k : Fin (C.horizLength h)) (b : G) :
    (C.typeD n).coeff (.inr (.inr (.inl ⟨h, k⟩))) (.inl b) =
      if (k : ℕ) + 1 = C.horizLength h then
        (C.basisChange : Matrix G G R) (C.horizTarget h) b •
          oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)
      else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the knot complex to the unstable chain $`\mu_0, \ldots, \mu_{m-1}`,
$`m = |n - 2\tau|`: $`\xi_0 \to \rho_1 \otimes \mu_0` and $`\eta_0 \to \rho_3 \otimes \mu_{m-1}`
when $`n < 2\tau`, and $`\xi_0 \to \rho_{123} \otimes \mu_0` when $`2\tau < n`. -/
@[simp]
theorem typeD_coeff_inl_unstableChain (a : G) (j : Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).coeff (.inl a) (.inr (.inr (.inr j))) =
      (if n < 2 * C.tau ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0 then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 1) else 0) +
      (if n < 2 * C.tau ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs then
        (↑C.basisChange⁻¹ : Matrix G G R) a C.horizUnpaired •
          oneStrandChord R genusOne.pair (by decide : (2 : Fin 4) < 3)
      else 0) +
      if 2 * C.tau < n ∧ a = C.vertUnpaired ∧ (j : ℕ) = 0 then
        oneStrandChord R genusOne.pair (by decide : (0 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients along the unstable chain: $`\mu_{j+1} \to \rho_{23} \otimes \mu_j` when
$`n < 2\tau`, and $`\mu_j \to \rho_{23} \otimes \mu_{j+1}` when $`2\tau < n`. -/
@[simp]
theorem typeD_coeff_unstableChain_unstableChain (j j' : Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).coeff (.inr (.inr (.inr j))) (.inr (.inr (.inr j'))) =
      if n < 2 * C.tau ∧ (j : ℕ) = j' + 1 ∨ 2 * C.tau < n ∧ (j' : ℕ) = j + 1 then
        oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 3) else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-- The coefficients from the unstable chain to the knot complex:
$`\mu_{m-1} \to \rho_2 \otimes \eta_0` when $`2\tau < n`. -/
@[simp]
theorem typeD_coeff_unstableChain_inl (j : Fin (n - 2 * C.tau).natAbs) (b : G) :
    (C.typeD n).coeff (.inr (.inr (.inr j))) (.inl b) =
      if 2 * C.tau < n ∧ (j : ℕ) + 1 = (n - 2 * C.tau).natAbs then
        (C.basisChange : Matrix G G R) C.horizUnpaired b •
          oneStrandChord R genusOne.pair (by decide : (1 : Fin 4) < 2)
      else 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-! There are no coefficients from one chain to another, nor from the vertical chains to the
knot complex. -/

@[simp]
theorem typeD_coeff_vertChain_inl (v : V) (k : Fin (C.vertLength v)) (b : G) :
    (C.typeD n).coeff (.inr (.inl ⟨v, k⟩)) (.inl b) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_vertChain_horizChain (v : V) (k : Fin (C.vertLength v)) (h' : H)
    (k' : Fin (C.horizLength h')) :
    (C.typeD n).coeff (.inr (.inl ⟨v, k⟩)) (.inr (.inr (.inl ⟨h', k'⟩))) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_vertChain_unstableChain (v : V) (k : Fin (C.vertLength v))
    (j' : Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).coeff (.inr (.inl ⟨v, k⟩)) (.inr (.inr (.inr j'))) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_horizChain_vertChain (h : H) (k : Fin (C.horizLength h)) (v' : V)
    (k' : Fin (C.vertLength v')) :
    (C.typeD n).coeff (.inr (.inr (.inl ⟨h, k⟩))) (.inr (.inl ⟨v', k'⟩)) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_horizChain_unstableChain (h : H) (k : Fin (C.horizLength h))
    (j' : Fin (n - 2 * C.tau).natAbs) :
    (C.typeD n).coeff (.inr (.inr (.inl ⟨h, k⟩))) (.inr (.inr (.inr j'))) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_unstableChain_vertChain (j : Fin (n - 2 * C.tau).natAbs) (v' : V)
    (k' : Fin (C.vertLength v')) :
    (C.typeD n).coeff (.inr (.inr (.inr j))) (.inr (.inl ⟨v', k'⟩)) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

@[simp]
theorem typeD_coeff_unstableChain_horizChain (j : Fin (n - 2 * C.tau).natAbs) (h' : H)
    (k' : Fin (C.horizLength h')) :
    (C.typeD n).coeff (.inr (.inr (.inr j))) (.inr (.inr (.inl ⟨h', k'⟩))) = 0 := by
  simp [typeD, mat₁, mat₂, mat₃, mat₁₂, mat₂₃, mat₁₂₃]

/-! ### Boundedness -/

open scoped Classical in
/-- A height function on the generators which the coefficients increase when the two simplified
bases coincide. In increasing order: the sources of the horizontal arrows, the horizontal chains,
the other generators of the basis $`\xi`, the unstable chain when $`2\tau < n`, $`\eta_0`, and last
the vertical chains and the unstable chain when $`n < 2\tau`. -/
private def height : C.Gen n → ℕ
  | .inl a => if a ∈ Set.range C.horizSource then 0
      else if a = C.horizUnpaired then Finset.univ.sup C.horizLength + (n - 2 * C.tau).natAbs + 2
      else Finset.univ.sup C.horizLength + 1
  | .inr (.inl ⟨v, k⟩) =>
    Finset.univ.sup C.horizLength + (n - 2 * C.tau).natAbs + 3 + (C.vertLength v - k)
  | .inr (.inr (.inl ⟨_, k⟩)) => 1 + k
  | .inr (.inr (.inr j)) =>
    if 2 * C.tau < n then Finset.univ.sup C.horizLength + 2 + j
    else
      Finset.univ.sup C.horizLength + (n - 2 * C.tau).natAbs + 3 + ((n - 2 * C.tau).natAbs - 1 - j)

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem horizUnpaired_notMem_range : C.horizUnpaired ∉ Set.range C.horizSource := by
  rintro ⟨h, hh⟩
  exact C.horizSource_ne_horizUnpaired h hh

omit [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H] in
private theorem horizTarget_notMem_range (h : H) : C.horizTarget h ∉ Set.range C.horizSource := by
  rintro ⟨h', hh⟩
  exact C.horizTarget_ne_horizSource h h' hh.symm

/-- The coefficients out of the knot complex increase the height. -/
private theorem height_inl_lt (hP : C.basisChange = 1)
    (h : n < 2 * C.tau ∨ C.vertUnpaired ≠ C.horizUnpaired) {a : G} {y : C.Gen n}
    (hy : (C.typeD n).coeff (.inl a) y ≠ 0) : height C n (.inl a) < height C n y := by
  have hη := C.horizUnpaired_notMem_range
  have hξ : 2 * C.tau ≤ n → C.vertUnpaired ≠ C.horizUnpaired := fun hn ↦ h.resolve_left (by omega)
  contrapose! hy
  rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;> simp [hP, Matrix.one_apply] <;> grind [height]

/-- The coefficients out of the chains increase the height. -/
private theorem height_inr_lt (hP : C.basisChange = 1) {x y : C.Gen n} (hx : x.isRight)
    (hy : (C.typeD n).coeff x y ≠ 0) : height C n x < height C n y := by
  have hsup (h : H) := Finset.le_sup (f := C.horizLength) (Finset.mem_univ h)
  have hη := C.horizUnpaired_notMem_range
  have hT := C.horizTarget_notMem_range
  have hTη := C.horizTarget_ne_horizUnpaired
  contrapose! hy
  rcases x with a | ⟨v, k⟩ | ⟨h, k⟩ | j
  · simp at hx
  all_goals rcases y with b | ⟨v', k'⟩ | ⟨h', k'⟩ | j' <;> simp [hP, Matrix.one_apply] <;>
    grind [height]

/-- *The type $`D` structure is bounded* when the vertically and horizontally simplified bases
coincide, unless the framing is at least $`2\tau` and the distinguished elements $`\xi_0` and
$`\eta_0` agree. Its coefficients then increase a height function. -/
theorem isBounded_typeD (hP : C.basisChange = 1)
    (h : n < 2 * C.tau ∨ C.vertUnpaired ≠ C.horizUnpaired) : (C.typeD n).IsBounded :=
  (C.typeD n).isBounded_of_lt (height C n) fun x _ hxy ↦ by
    rcases x with a | x
    · exact height_inl_lt C n hP h hxy
    · exact height_inr_lt C n hP rfl hxy

/-! ### The unknot -/

variable (R) in
/-- *The unknot*: the arrow data of its knot Floer complex, with a single generator, which is both
$`\xi_0` and $`\eta_0`, no arrows, and $`\tau = 0`, the invariant $`\tau` of the unknot. -/
def unknot : SimplifiedKnotComplex R Unit Empty Empty where
  basisChange := 1
  vertSource := Empty.elim
  vertTarget := Empty.elim
  vertLength := Empty.elim
  horizSource := Empty.elim
  horizTarget := Empty.elim
  horizLength := Empty.elim
  vertUnpaired := ()
  horizUnpaired := ()
  tau := 0
  horizTarget_ne_horizSource h := h.elim
  horizSource_ne_horizUnpaired h := h.elim
  horizTarget_ne_horizUnpaired h := h.elim

@[simp]
theorem unknot_basisChange : (unknot R).basisChange = 1 :=
  (rfl)

@[simp]
theorem unknot_tau : (unknot R).tau = 0 :=
  (rfl)

/-- *The unknot complement with framing $`-(n + 1)`* is the chain
$`\operatorname{torusChainTypeD}(n)`. -/
theorem exists_reindex_typeD_unknot_neg_eq_torusChainTypeD (n : ℕ) :
    ∃ e : (unknot R).Gen (-(n + 1)) ≃ Option (Fin (n + 1)),
      ((unknot R).typeD (-(n + 1))).reindex e = torusChainTypeD R n := by
  have hK : n + 1 = (-((n : ℤ) + 1) - 2 * (unknot R).tau).natAbs := by simp; omega
  let f : Option (Fin (n + 1)) ≃ (unknot R).Gen (-(n + 1)) :=
    { toFun
        | none => .inl ()
        | some l => .inr (.inr (.inr (Fin.cast hK l)))
      invFun
        | .inl _ => none
        | .inr (.inl ⟨v, _⟩) => v.elim
        | .inr (.inr (.inl ⟨h, _⟩)) => h.elim
        | .inr (.inr (.inr j)) => some (Fin.cast hK.symm j)
      left_inv x := by cases x <;> rfl
      right_inv x := by
        rcases x with _ | ⟨v, _⟩ | ⟨h, _⟩ | j
        · rfl
        · exact v.elim
        · exact h.elim
        · rfl }
  refine ⟨f.symm, TypeDStructure.ext (funext fun x ↦ ?_) (Matrix.ext fun x y ↦ ?_)⟩
  · cases x <;> simp [f]
  · rcases x with _ | l <;> rcases y with _ | l' <;> simp [f] <;> grind

/-- *The unknot complement with framing $`0`* is the type $`D` structure
$`\delta^1 x = \rho_{12} \otimes x`. -/
theorem exists_reindex_typeD_unknot_zero_eq_torusRho₁₂TypeD :
    ∃ e : (unknot R).Gen 0 ≃ Unit, ((unknot R).typeD 0).reindex e = torusRho₁₂TypeD R := by
  let f : Unit ≃ (unknot R).Gen 0 :=
    { toFun _ := .inl ()
      invFun _ := ()
      left_inv _ := rfl
      right_inv x := by
        rcases x with _ | ⟨v, _⟩ | ⟨h, _⟩ | j
        · rfl
        · exact v.elim
        · exact h.elim
        · exact absurd j.isLt (by simp) }
  refine ⟨f.symm, TypeDStructure.ext (funext fun x ↦ ?_) (Matrix.ext fun x y ↦ ?_)⟩
  · simp [f]
  · simp [f]

variable (R) in
/-- The cycle of generators of the unknot complement with framing $`n + 1`: the {lean}`i`-th
generator is $`x` when $`i \equiv 0` and $`\mu_{r - 1}` when $`i \equiv r \ne 0` modulo $`n + 2`. -/
private def unknotCycle (n i : ℕ) : (unknot R).Gen (n + 1) :=
  if i % (n + 2) = 0 then .inl ()
  else .inr (.inr (.inr ⟨i % (n + 2) - 1, by
    have := Nat.mod_lt i (show 0 < n + 2 by omega)
    simp only [unknot_tau]
    omega⟩))

variable (R) in
/-- The cycle passes from $`x` to $`\mu_0`, from $`\mu_{r - 1}` to $`\mu_r` and from $`\mu_n` back
to $`x`. -/
private theorem unknotCycle_cases (n i : ℕ) :
    (unknotCycle R n i = .inl () ∧
      unknotCycle R n (i + 1) = .inr (.inr (.inr ⟨0, by simp only [unknot_tau]; omega⟩))) ∨
    (∃ r, ∃ h₁ : 0 < r, ∃ h₂ : r < n + 1,
      unknotCycle R n i = .inr (.inr (.inr ⟨r - 1, by simp only [unknot_tau]; omega⟩)) ∧
      unknotCycle R n (i + 1) = .inr (.inr (.inr ⟨r, by simp only [unknot_tau]; omega⟩))) ∨
    (unknotCycle R n i = .inr (.inr (.inr ⟨n, by simp only [unknot_tau]; omega⟩)) ∧
      unknotCycle R n (i + 1) = .inl ()) := by
  have hm := Nat.mod_lt i (show 0 < n + 2 by omega)
  -- The residue of `i + 1` is the successor of that of `i`, or `0` after `n + 1`.
  have hsucc : (i + 1) % (n + 2) = if i % (n + 2) = n + 1 then 0 else i % (n + 2) + 1 := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n + 2 by omega)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  generalize hr : i % (n + 2) = r at hm hsucc
  rcases (show r = 0 ∨ 0 < r ∧ r < n + 1 ∨ r = n + 1 by omega) with rfl | ⟨h₁, h₂⟩ | rfl
  · refine .inl ⟨by simp [unknotCycle, hr], ?_⟩
    simp only [unknotCycle, hsucc]
    split_ifs <;> first | omega | rfl
  · refine .inr (.inl ⟨r, h₁, h₂, by simp [unknotCycle, hr, h₁.ne'], ?_⟩)
    simp only [unknotCycle, hsucc]
    split_ifs <;> first | omega | simp
  · exact .inr (.inr ⟨by simp [unknotCycle, hr], by simp [unknotCycle, hsucc]⟩)

/-- The only coefficient out of a generator of the cycle is to the next one. -/
private theorem coeff_unknotCycle_eq_zero (n i : ℕ) {y : (unknot R).Gen (n + 1)}
    (hy : y ≠ unknotCycle R n (i + 1)) :
    ((unknot R).typeD (n + 1)).coeff (unknotCycle R n i) y = 0 := by
  rcases unknotCycle_cases R n i with ⟨hi, hi'⟩ | ⟨r, h₁, h₂, hi, hi'⟩ | ⟨hi, hi'⟩ <;>
    rw [hi] <;> rw [hi'] at hy <;> rcases y with _ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | j
  · simp [show (n : ℤ) + 1 ≠ 0 by omega]
  · simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff] at hy
    simp [hy, show ¬(n : ℤ) + 1 < 0 by omega]
  · simp only [typeD_coeff_unstableChain_inl, unknot_tau, mul_zero, sub_zero]
    split_ifs <;> first | omega | rfl
  · simp only [ne_eq, Sum.inr.injEq, Fin.ext_iff] at hy
    simp only [typeD_coeff_unstableChain_unstableChain, unknot_tau, mul_zero]
    split_ifs <;> first | omega | rfl
  · exact absurd rfl hy
  · have := j.isLt
    simp only [unknot_tau, mul_zero, sub_zero] at this
    simp only [typeD_coeff_unstableChain_unstableChain, unknot_tau, mul_zero]
    split_ifs <;> first | omega | rfl

/-- The coefficient from a generator of the cycle to the next one is a chord: $`\rho_{123}`,
$`\rho_{23}` or $`\rho_2`. -/
private theorem exists_coeff_unknotCycle_eq_oneStrandChord (n i : ℕ) :
    ∃ u v : Fin 4, ∃ huv : u < v,
      ((unknot R).typeD (n + 1)).coeff (unknotCycle R n i) (unknotCycle R n (i + 1)) =
        oneStrandChord R genusOne.pair huv := by
  rcases unknotCycle_cases R n i with ⟨hi, hi'⟩ | ⟨r, h₁, h₂, hi, hi'⟩ | ⟨hi, hi'⟩ <;>
    rw [hi, hi']
  · exact ⟨0, 3, by decide, by
      simp [show ¬(n : ℤ) + 1 < 0 by omega, show (0 : ℤ) < n + 1 by omega]⟩
  · refine ⟨1, 3, by decide, ?_⟩
    simp only [typeD_coeff_unstableChain_unstableChain, unknot_tau, mul_zero]
    split_ifs <;> first | omega | rfl
  · refine ⟨1, 2, by decide, ?_⟩
    simp only [typeD_coeff_unstableChain_inl, unknot_tau, unknot_basisChange, mul_zero,
      sub_zero, Units.val_one, Matrix.one_apply_eq, one_smul]
    split_ifs <;> first | omega | rfl

/-- *The unknot complement with positive framing $`n + 1` is not bounded*: its generators form the
cycle
$`x \to \rho_{123} \otimes \mu_0 \to \rho_{23} \otimes \mu_1 \to \cdots \to \rho_{23} \otimes \mu_n \to \rho_2 \otimes x`,
along which the iterates of $`\delta^1` never vanish. So
{name}`TauCeti.SimplifiedKnotComplex.isBounded_typeD` needs its hypothesis that the framing is below
$`2\tau` when $`\xi_0 = \eta_0`. -/
theorem not_isBounded_typeD_unknot [Nontrivial R] (n : ℕ) :
    ¬((unknot R).typeD (n + 1)).IsBounded :=
  TypeDStructure.not_isBounded_of_forall_coeff_eq_zero_of_tprod_ne_zero _ (unknotCycle R n)
    (fun i _ ↦ coeff_unknotCycle_eq_zero n i) fun _ ↦
      tprod_ne_zero_of_forall_eq_oneStrandChord _ _ fun t ↦ by
        simpa using exists_coeff_unknotCycle_eq_oneStrandChord n t

end SimplifiedKnotComplex

end TauCeti
