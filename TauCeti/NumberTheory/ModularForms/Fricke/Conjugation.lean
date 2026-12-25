/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating $`\Gamma_0(N)` and $`\Gamma_1(N)` by the Fricke matrix

Over a field in which $`N` is invertible, and for
$`\sigma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \Gamma_0(N)`, so $`N \mid c`,
conjugating by the Fricke matrix {forward_lean}`W = !![0, -1; N, 0]` of
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Matrix` gives

$`W \cdot \sigma \cdot W^{-1} = \begin{pmatrix} d & -c/N \\ -N \cdot b & a \end{pmatrix}`,

which is again integral, again of determinant one, and again in $`\Gamma_0(N)`. This file builds the
right-hand side as an honest $`\operatorname{SL}(2, \mathbb{Z})` matrix —
{forward (full := TauCeti.frickeConjSL)}`frickeConjSL` — reading it off the entries of $`\sigma`, so
that it is defined at every level; records that a $`\Gamma_0(N)` input stays inside $`\Gamma_0(N)`
and that a $`\Gamma_1(N)` input stays inside $`\Gamma_1(N)`, again at every level; and proves, over
a field in which $`N` is invertible, the two matrix identities that move $`W` past $`\sigma` and are
what make {forward_lean (ns := TauCeti)}`frickeConjSL σ` the conjugate
$`W \cdot \sigma \cdot W^{-1}`.

{forward (full := TauCeti.frickeConjSL)}`frickeConjSL` is defined directly by its entries rather
than as a product $`W \cdot \sigma \cdot W^{-1}`: the latter lives in $`\operatorname{GL}_2(K)` and
is only _incidentally_ integral, so reading an $`\operatorname{SL}(2, \mathbb{Z})` element back out
of it would need the divisibility argument anyway. Defining it by entries and proving the product
identities afterwards keeps the divisibility in one place.

## Level

$`(N : K) \ne 0` is what makes $`W` invertible, and so what makes conjugation by $`W` mean
anything. Over the arbitrary field $`K` of the identities below that is strictly stronger than
$`N \ne 0`: a nonzero level casts to zero whenever the characteristic of $`K` divides it. It is
needed for the _conjugation_, not for the entry formula that computes it, so it is stated where
$`W` itself appears: as the instance argument {name}`NeZero` $`(N : K)` on the two normalization
identities over $`K`, which are the statements that exhibit
{forward_lean (ns := TauCeti)}`frickeConjSL σ` as a conjugate.

The formula itself needs no level hypothesis:
$`\begin{pmatrix} d & -c' \\ -N \cdot b & a \end{pmatrix}` has determinant $`1`, lies in
$`\Gamma_0(N)` for every $`N`, lies in $`\Gamma_1(N)` whenever $`\sigma` does, and is multiplicative
in $`\sigma`, $`c = N \cdot (c / N)` holding at $`N = 0` as well, both sides being zero. At $`N = 0`
the value is junk rather than a conjugation: $`\Gamma_0(0)` is the upper-triangular subgroup, the
quotient $`c / N` is $`0`, the formula collapses to
$`\begin{pmatrix} a & b \\ 0 & d \end{pmatrix} \mapsto \begin{pmatrix} d & 0 \\ 0 & a \end{pmatrix}`,
which forgets $`b`, and $`\operatorname{frickeGL}(K, 0)` does not exist for it to be a conjugation
by.

The names follow the intended meaning rather than that degenerate value, as mathlib's do for
{name}`Matrix.inv` at a singular matrix, for {name}`Int.ediv` by $`0`, and for
{lean}`CongruenceSubgroup.Gamma0 0` itself: {forward (full := TauCeti.frickeConjSL)}`frickeConjSL`,
{forward (full := TauCeti.frickeConjGamma0)}`frickeConjGamma0` and
{forward (full := TauCeti.frickeConjGamma1)}`frickeConjGamma1` are named for the Fricke conjugation
they compute. The level hypothesis then appears only on the declarations that need it —
{name}`NeZero` $`N` on the two {name}`MulEquiv`s and the involution lemmas,
{name}`NeZero` $`(N : K)` on the identities over $`K` — and not on the all-level
declarations, where the {name}`Batteries.Linter.unusedArguments` linter would reject it as an
argument the definition never uses.

{name}`NeZero` $`N` is a hypothesis on the natural number $`N`, not on its image in a field: what
fails at level zero is the integer division $`c / N`. The entry map is a homomorphism at every level
but an isomorphism only at nonzero level, so {name}`NeZero` $`N` is what the two involution lemmas
and the two automorphisms take.

## Base field

The conjugation identities are stated over an arbitrary field $`K` in which $`N` is invertible,
matching the parameterization of {forward_lean (ns := TauCeti)}`frickeGL`. The weight-$`k` slash
action needs them over $`\mathbb{R}` while the {lean}`GL (Fin 2) ℚ` Hecke-ring stack needs them over
$`\mathbb{Q}`; stating them over $`K` serves both directly, with no transport lemma between the two,
since {name}`Matrix.SpecialLinearGroup.mapGL` is itself defined at an arbitrary algebra.

## Main definitions

* {forward}`TauCeti.frickeConjSL`: the matrix
  $`\begin{pmatrix} d & -c/N \\ -N \cdot b & a \end{pmatrix}` as an element of
  $`\operatorname{SL}(2, \mathbb{Z})`, read off the entries of $`\sigma` at every level; over a
  field in which $`N` is invertible it is the conjugate $`W \cdot \sigma \cdot W^{-1}`.
* {forward}`TauCeti.frickeConjGamma0`, {forward}`TauCeti.frickeConjGamma1`: that map bundled as a
  group endomorphism from $`\Gamma_0(N)` to itself, and its restriction from $`\Gamma_1(N)` to
  itself. Like the map itself these exist at every level, so what they record is that the entry
  formula preserves the subgroup — not, on its own, that $`W` normalizes it.
* {forward}`TauCeti.frickeConjGamma0MulEquiv`, {forward}`TauCeti.frickeConjGamma1MulEquiv`: for
  {name}`NeZero` $`N`, the same maps as automorphisms of $`\Gamma_0(N)` with itself, as a
  multiplicative equivalence and of $`\Gamma_1(N)` with itself, as a multiplicative equivalence,
  each its own inverse. These are the declarations that say $`W` _normalizes_ the subgroup.

## Main results

* {forward}`TauCeti.coe_frickeConjSL`: the entries of
  {forward_lean (ns := TauCeti)}`frickeConjSL σ`, namely
  $`\begin{pmatrix} d & -c/N \\ -N \cdot b & a \end{pmatrix}`.
* {forward}`TauCeti.frickeConjSL_mem_Gamma0`: a $`\Gamma_0(N)` input has
  $`\operatorname{frickeConjSL}(\sigma) \in \Gamma_0(N)`, at every level.
* {forward}`TauCeti.frickeConjSL_mem_Gamma1`: a $`\Gamma_1(N)` input has
  $`\operatorname{frickeConjSL}(\sigma) \in \Gamma_1(N)`, at every level. This is a second
  hypothesis on $`\sigma`, not a consequence of the previous line.
* {forward}`TauCeti.frickeConjSL_mul`, {forward}`TauCeti.frickeConjSL_one`: the entry map is
  multiplicative and unital, at every level. These are what the bundled endomorphisms above are
  built from.
* {forward}`TauCeti.frickeConjGamma0_frickeConjGamma0`,
  {forward}`TauCeti.frickeConjGamma1_frickeConjGamma1`: for {name}`NeZero` $`N`, applying the entry
  map twice is the identity.
* {forward}`TauCeti.gamma0Map_frickeConjGamma0_mul`: the
  {name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map` images of
  {forward_lean (ns := TauCeti)}`frickeConjGamma0 σ` and of $`\sigma` are inverse in
  {forward_lean}`ZMod N`, at every level. This is the {name}`ZMod`-level content of AINTLIB's
  diamond-character companion; see the Provenance section.
* {forward}`TauCeti.frickeConjGamma0MulEquiv_apply`,
  {forward}`TauCeti.frickeConjGamma0MulEquiv_symm`, and their $`\Gamma_1` twins: the automorphisms
  act as the endomorphisms and are their own inverses. These, with
  {forward (full := TauCeti.coe_frickeConjGamma0)}`coe_frickeConjGamma0` and
  {forward (full := TauCeti.coe_frickeConjGamma1)}`coe_frickeConjGamma1`, are the intended interface
  for the bundled declarations: a consumer works through these simp lemmas rather than through the
  bodies.
* {forward}`TauCeti.frickeGL_mul_mapGL`, {forward}`TauCeti.mapGL_mul_frickeGL`: for
  $`(N : K) \ne 0`, the two normalization identities $`W \cdot \sigma = (W \sigma W^{-1}) \cdot W`
  and $`\sigma \cdot W = W \cdot (W \sigma W^{-1})` in $`\operatorname{GL}_2(K)`. These are the
  statements that exhibit {forward_lean (ns := TauCeti)}`frickeConjSL σ` as the conjugate
  $`W \sigma W^{-1}`; that $`W` normalizes the subgroup is the two {name}`MulEquiv`s.
* {forward}`TauCeti.frickeGL_one`, {forward}`TauCeti.frickeGL_one_mem`: at level one the Fricke
  matrix {lean}`!![0, -1; 1, 0]` over $`\mathbb{R}` is the image of
  $`S \in \operatorname{SL}(2, \mathbb{Z})`, so it lies in the image of $`\Gamma_1(1)`.
* {forward}`TauCeti.frickeGL_eq_mapGL_S_mul_scaleGL`: at every level $`N \ne 0` the Fricke matrix
  over $`\mathbb{R}` factors as $`W_N = S \cdot \operatorname{diag}(N, 1)`, with
  $`\operatorname{diag}(N, 1)` the scaling matrix {name}`TauCeti.scaleGL` of $`N`.

## Relation to the Atkin–Lehner anti-involution

{module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner` also carries $`\Gamma_0(N)`
into itself, so the two results look superficially alike. They are different maps. That one is
$`g \mapsto w \cdot g^T \cdot w^{-1}` for the diagonal $`w = \operatorname{natDiagGL}(2, [1, N])`:
it transposes, and it is an _anti_-homomorphism, bundled as
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner")}`TauCeti.HeckeRing.GL2.atkinLehnerAntiInvolution_bar`
on the Hecke ring $`\Delta_0(N)`. {forward (full := TauCeti.frickeConjSL)}`frickeConjSL` is the
entry formula for plain conjugation by {forward_lean}`!![0, -1; N, 0]`, with no transpose, and lives
on $`\Gamma_0(N)` itself. The two _matrices_ are already distinguished in
{module}`TauCeti.NumberTheory.ModularForms.Fricke.Matrix`; this is the corresponding note for the
two conjugation maps.

## Provenance

Ported from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/Fricke.lean](https://github.com/CBirkbeck/AINTLIB),
commit [340875adfb2][AINTLIB-340875a], Apache-2.0, Chris Birkbeck).

Ported from there: the divisibility witness and its spec (botLeftDiv,
[botLeftDiv\_spec][AINTLIB-Fricke-115] upstream,
{forward (full := TauCeti.natCast_mul_lowerLeft_ediv)}`natCast_mul_lowerLeft_ediv` here),
{forward (full := TauCeti.frickeConjSL)}`frickeConjSL` with its coercion lemma,
{forward (full := TauCeti.frickeConjSL_mem_Gamma0)}`frickeConjSL_mem_Gamma0` and
{forward (full := TauCeti.frickeConjSL_mem_Gamma1)}`frickeConjSL_mem_Gamma1`, and the two
normalization identities {forward (full := TauCeti.frickeGL_mul_mapGL)}`frickeGL_mul_mapGL` and
{forward (full := TauCeti.mapGL_mul_frickeGL)}`mapGL_mul_frickeGL`. Added here, with no counterpart
upstream: {forward (full := TauCeti.frickeConjSL_one)}`frickeConjSL_one`,
{forward (full := TauCeti.frickeConjSL_mul)}`frickeConjSL_mul`,
{forward (full := TauCeti.lowerLeft_ediv_mul)}`lowerLeft_ediv_mul`,
{forward (full := TauCeti.mapGL_frickeConjSL)}`mapGL_frickeConjSL`, the bundled
{forward (full := TauCeti.frickeConjGamma0)}`frickeConjGamma0` and
{forward (full := TauCeti.frickeConjGamma1)}`frickeConjGamma1` with their involution lemmas, and the
two {name}`MulEquiv`s {forward (full := TauCeti.frickeConjGamma0MulEquiv)}`frickeConjGamma0MulEquiv`
and {forward (full := TauCeti.frickeConjGamma1MulEquiv)}`frickeConjGamma1MulEquiv` with their
lemmas {forward}`TauCeti.frickeConjGamma0MulEquiv_apply` and
{forward}`TauCeti.frickeConjGamma0MulEquiv_symm` and the $`\Gamma_1` twins of these.

AINTLIB names the divisibility witness botLeftDiv and keeps it private. Here its spec is *public*,
as {forward (full := TauCeti.natCast_mul_lowerLeft_ediv)}`natCast_mul_lowerLeft_ediv`, and it is
{attr}`@[simp]`: {forward (full := TauCeti.coe_frickeConjSL)}`coe_frickeConjSL` writes the quotient
$`c / N` out as an {name}`Int.ediv`, so a consumer of that {tactic}`simp` lemma needs the spec to
make progress, and keeping it private would force every use site to re-derive
$`(N : \mathbb{Z}) \mid c` from {name (full := CongruenceSubgroup.Gamma0_mem)}`Gamma0_mem`. The
public API is therefore the matrix formula together with that one normalization rule.

AINTLIB obtains the witness as the {name}`Exists.choose` of the $`\Gamma_0(N)` divisibility, which
makes it and {forward (full := TauCeti.frickeConjSL)}`frickeConjSL`
{name (full := Lean.Parser.Command.noncomputable)}`noncomputable` and their entries opaque; here it
is the honest quotient $`c / N`, exact because $`N \mid c`, so both definitions are computable and
reduce entrywise. AINTLIB states the two normalization identities over $`\mathbb{Q}` and then
transports each along $`\mathbb{Q} \to \mathbb{R}` by hand, in the source's left transport lemma and
its right transport lemma; stating them over $`K` as below makes both transports the corresponding
instance, so those two lemmas have no counterpart here.

The diamond-character companion lemma of AINTLIB is ported in both of its halves. Its
{name}`ZMod`-level content is
{forward (full := TauCeti.gamma0Map_frickeConjGamma0_mul)}`gamma0Map_frickeConjGamma0_mul` below,
and its unit-valued content is
{forward (full := TauCeti.toHomUnits_gamma0Map_frickeConjGamma0_eq_inv)}`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv`.
The two differ from upstream in how they reach the units: AINTLIB states the refinement in terms of
its own Gamma0MapUnits, a unit-valued refinement of mathlib's {name}`CongruenceSubgroup.Gamma0Map`,
whereas here the same content is obtained from the {name}`ZMod` identity through mathlib's
{name}`MonoidHom.toHomUnits`. What is _not_ ported is that Gamma0MapUnits definition itself: TauCeti
does not have it, and it belongs with the {name (full := CongruenceSubgroup.Gamma0Map)}`Gamma0Map`
API rather than with the Fricke conjugation.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A First Course in Modular Forms_], §5.

[AINTLIB-340875a]: https://github.com/CBirkbeck/AINTLIB/tree/340875adfb298c189bc2c86e514981c264d7bbbd
[AINTLIB-Fricke-115]: https://github.com/CBirkbeck/AINTLIB/blob/340875adfb298c189bc2c86e514981c264d7bbbd/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Fricke.lean#L115
-/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup

open scoped MatrixGroups

namespace TauCeti

variable {N : ℕ}

/-- *The $`\Gamma_0(N)` divisibility, in the exact form the entry formula needs*: the lower-left
entry $`c` of {lean}`σ` is {lean}`N` times the quotient $`c / N`, that quotient being exact because
$`N \mid c`.

Public because {forward}`coe_frickeConjSL` displays $`c / N`, an {name}`Int.ediv`: without this a
consumer of that {tactic}`simp` lemma is left with an opaque quotient and has to re-derive
$`(N : \mathbb{Z}) \mid c` from {name}`Gamma0_mem` at every use site. This is the only place the
$`\Gamma_0(N)` divisibility is used. -/
@[simp]
public theorem natCast_mul_lowerLeft_ediv (σ : ↥(Gamma0 N)) :
    (N : ℤ) * ((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 / (N : ℤ)) =
      (σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
  Int.mul_ediv_cancel' (mem_Gamma0_iff_dvd.mp σ.property)

/-- *The Fricke conjugate* of
$`\sigma = \begin{pmatrix} a & b \\ N \cdot c' & d \end{pmatrix} \in \Gamma_0(N)`, as an element of
$`\operatorname{SL}(2, \mathbb{Z})`: the matrix
$`\begin{pmatrix} d & -c' \\ -N \cdot b & a \end{pmatrix}`.

It is defined by its entries rather than as a product, so it exists at every level; the
conjugation it computes exists only at nonzero level, and at $`N = 0` the value is junk — see the
_Level_ section of the module docstring.

Over a field $`K` with $`(N : K) \ne 0` this is $`W \cdot \sigma \cdot W^{-1}`, and equally
$`W^{-1} \cdot \sigma \cdot W` since $`W^2 = (-N) \cdot 1` is central; that is the content of
{forward}`frickeGL_mul_mapGL` and {forward}`mapGL_mul_frickeGL`, which carry the invertibility
hypothesis. At $`N = 0` the formula still defines a matrix, but a degenerate one; see the _Level_
section of the module docstring. -/
public def frickeConjSL (σ : ↥(Gamma0 N)) : SL(2, ℤ) :=
  .mk !![(σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1, -((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 / (N : ℤ));
      -(N : ℤ) * (σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, (σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0] (by
    have hc := (natCast_mul_lowerLeft_ediv σ).symm
    set M := (σ : Matrix (Fin 2) (Fin 2) ℤ)
    have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := fin_two_mul_sub_mul_eq_one (σ : SL(2, ℤ))
    rw [det_fin_two_of]
    linear_combination hdet + M 0 1 * hc)

/-- The underlying matrix of {lean}`frickeConjSL σ`, with the exact quotient $`c / N` of the
lower-left entry $`c` written out. -/
@[simp]
public theorem coe_frickeConjSL (σ : ↥(Gamma0 N)) :
    (frickeConjSL σ : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1, -((σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 / (N : ℤ));
         -(N : ℤ) * (σ : Matrix (Fin 2) (Fin 2) ℤ) 0 1, (σ : Matrix (Fin 2) (Fin 2) ℤ) 0 0] := by
  simp [frickeConjSL]

/-- *{name}`frickeConjSL` preserves $`\Gamma_0(N)`*: its lower-left entry $`-N\cdot b` is visibly
divisible by {lean}`N`. This maps $`\Gamma_0(N)` into $`\Gamma_0(N)` at every level; that $`W`
_normalizes_ the subgroup is {forward}`frickeConjGamma0MulEquiv`, which needs {lean}`[NeZero N]`. -/
public theorem frickeConjSL_mem_Gamma0 (σ : ↥(Gamma0 N)) :
    frickeConjSL σ ∈ Gamma0 N := by
  rw [Gamma0_mem, coe_frickeConjSL]
  simp

/-- *{name}`frickeConjSL` preserves $`\Gamma_1(N)`*: the formula swaps the two diagonal entries, so
both remain $`\equiv 1 (\operatorname{mod}(N))`. Note that this needs $`\sigma \in \Gamma_1(N)`, not
merely $`\sigma \in \Gamma_0(N)`. As for $`\Gamma_0(N)` it maps the subgroup into itself at every
level; normalization is {forward}`frickeConjGamma1MulEquiv`. -/
public theorem frickeConjSL_mem_Gamma1 (σ : SL(2, ℤ)) (hσ : σ ∈ Gamma1 N) :
    frickeConjSL ⟨σ, Gamma1_le_Gamma0 N hσ⟩ ∈ Gamma1 N := by
  obtain ⟨ha, hd, -⟩ := (Gamma1_mem N σ).mp hσ
  rw [Gamma1_mem, coe_frickeConjSL]
  exact ⟨by simpa using hd, by simpa using ha, by simp⟩

/-- The lower-left quotient of a product, from the quotients of the two factors. At level zero
both sides are $`0`, the quotient being division by $`0` there. -/
private theorem lowerLeft_ediv_mul (σ τ : ↥(Gamma0 N)) :
    ((σ * τ : ↥(Gamma0 N)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 / (N : ℤ) =
      (σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 / (N : ℤ) * (τ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
        (σ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * ((τ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 / (N : ℤ)) := by
  have hσ := mem_Gamma0_iff_dvd.mp σ.property
  have hτ := mem_Gamma0_iff_dvd.mp τ.property
  simp only [Subgroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Int.add_ediv_of_dvd_left (dvd_mul_of_dvd_left hσ _),
    Int.mul_ediv_assoc' _ hσ, Int.mul_ediv_assoc _ hτ]

/-- *{name}`frickeConjSL` sends $`1` to $`1`*. -/
@[simp]
public theorem frickeConjSL_one : frickeConjSL (1 : ↥(Gamma0 N)) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [frickeConjSL]

/-- *{name}`frickeConjSL` is multiplicative.* Conjugation by $`W` is a group homomorphism, and the
entry formula records that at every level — including $`N = 0`, where it is not a conjugation. -/
@[simp]
public theorem frickeConjSL_mul (σ τ : ↥(Gamma0 N)) :
    frickeConjSL (σ * τ) = frickeConjSL σ * frickeConjSL τ := by
  have hmul := lowerLeft_ediv_mul σ τ
  ext i j
  rw [SpecialLinearGroup.coe_mul, coe_frickeConjSL, coe_frickeConjSL, coe_frickeConjSL,
    Matrix.mul_fin_two]
  -- Name the two quotients once the entries are in place. They are then opaque, so the exactness
  -- lemma can be used in the expanding direction `c = N * c'` without rewriting inside the
  -- quotients themselves — which is what makes the entrywise computation terminate.
  set c := (σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 / (N : ℤ)
  set e := (τ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 / (N : ℤ)
  have hσ : (σ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (N : ℤ) * c :=
    (natCast_mul_lowerLeft_ediv σ).symm
  have hτ : (τ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (N : ℤ) * e :=
    (natCast_mul_lowerLeft_ediv τ).symm
  -- Discharge the product's own quotient first. Left to `simp`, the entry `(σ * τ) 1 0` is
  -- expanded by `Matrix.mul_apply` instead, and the quotient that remains needs `N ≠ 0` to
  -- cancel — which this lemma does not assume, since it holds at every level.
  rw [hmul]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hσ, hτ] <;>
    ring

/-- *The Fricke entry formula as a group endomorphism from $`\Gamma_0(N)` to itself.* This is the
bundled form of {name}`frickeConjSL_mem_Gamma0`, and it is what a consumer needs in order to
transport a subgroup along the map.

Like {name}`frickeConjSL` it exists at every level, so on its own it records that the entry formula
preserves $`\Gamma_0(N)` rather than that $`W` normalizes it. At nonzero level it is an isomorphism,
{forward}`frickeConjGamma0MulEquiv`, and that is the declaration that states the normalization. -/
public def frickeConjGamma0 : ↥(Gamma0 N) →* ↥(Gamma0 N) where
  toFun σ := ⟨frickeConjSL σ, frickeConjSL_mem_Gamma0 σ⟩
  map_one' := Subtype.ext frickeConjSL_one
  map_mul' σ τ := Subtype.ext (frickeConjSL_mul σ τ)

/-- The $`\operatorname{SL}(2, \mathbb{Z})` matrix underlying {lean}`frickeConjGamma0 σ` is
{lean}`frickeConjSL σ`: the characterizing lemma for the bundled map. -/
@[simp]
public theorem coe_frickeConjGamma0 (σ : ↥(Gamma0 N)) :
    (frickeConjGamma0 σ : SL(2, ℤ)) = frickeConjSL σ :=
  (rfl)

/-- *The Fricke entry formula restricted to $`\Gamma_1(N)`*, as a group endomorphism
from $`\Gamma_1(N)` to itself; the $`\Gamma_1` counterpart of {name}`frickeConjGamma0`, bundling
{name}`frickeConjSL_mem_Gamma1`, and like it defined at every level. -/
public def frickeConjGamma1 : ↥(Gamma1 N) →* ↥(Gamma1 N) where
  toFun σ := ⟨frickeConjSL ⟨σ, Gamma1_le_Gamma0 N σ.property⟩,
    frickeConjSL_mem_Gamma1 (σ : SL(2, ℤ)) σ.property⟩
  map_one' := Subtype.ext frickeConjSL_one
  map_mul' σ τ := Subtype.ext (frickeConjSL_mul ⟨σ, Gamma1_le_Gamma0 N σ.property⟩
    ⟨τ, Gamma1_le_Gamma0 N τ.property⟩)

/-- The $`\operatorname{SL}(2, \mathbb{Z})` matrix underlying {lean}`frickeConjGamma1 σ` is
{forward_lean}`frickeConjSL σ`: the characterizing lemma for the bundled map, as
{name}`coe_frickeConjGamma0` is at level $`\Gamma_0(N)`. -/
@[simp]
public theorem coe_frickeConjGamma1 (σ : ↥(Gamma1 N)) :
    (frickeConjGamma1 σ : SL(2, ℤ)) = frickeConjSL ⟨σ, Gamma1_le_Gamma0 N σ.property⟩ :=
  (rfl)

section NeZero

/-- *The Fricke conjugation inverts the diamond label.* {name}`Gamma0Map` reads the lower-right
entry mod {lean}`N`; conjugation swaps the two diagonal entries, so it reads $`a` where it read
$`d`, and $`a \cdot d \equiv 1 (\operatorname{mod}(N))` because $`\det \sigma = 1` and $`N \mid c`.

Stated at the {name}`ZMod` level, which is where {name}`Gamma0Map` lands; the unit-valued form is
{forward}`toHomUnits_gamma0Map_frickeConjGamma0_eq_inv`, derived from this one. Without it a
consumer computing a nebentypus along the Fricke involution has to redo the determinant argument. -/
public theorem gamma0Map_frickeConjGamma0_mul (σ : ↥(Gamma0 N)) :
    Gamma0Map N (frickeConjGamma0 σ) * Gamma0Map N σ = 1 := by
  have hcast := intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 (M := N) σ.property
  simp only [Gamma0Map_apply, coe_frickeConjGamma0, coe_frickeConjSL]
  simpa using hcast

/-- *The unit-valued form of {name}`gamma0Map_frickeConjGamma0_mul`*: on units, the
{name}`Gamma0Map` image of {lean}`frickeConjGamma0 σ` is the inverse of that of {lean}`σ`. This is
the shape the diamond-character and nebentypus consumers work in, obtained from the {name}`ZMod`
identity through Mathlib's {name}`MonoidHom.toHomUnits`. -/
@[simp]
public theorem toHomUnits_gamma0Map_frickeConjGamma0_eq_inv (σ : ↥(Gamma0 N)) :
    (Gamma0Map N).toHomUnits (frickeConjGamma0 σ) = ((Gamma0Map N).toHomUnits σ)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left (Units.ext ?_)
  simpa [MonoidHom.coe_toHomUnits] using gamma0Map_frickeConjGamma0_mul σ

variable [NeZero N]

/-- *Applying the entry map twice is the identity, at nonzero level*, on
$`\operatorname{SL}(2, \mathbb{Z})` itself: this is the entrywise content of the involution, stated
where a consumer holding a plain {lean}`frickeConjSL σ` can use it without wrapping into
$`\Gamma_0(N)`. The two bundled involutions below are {name}`Subtype.ext` of this.

This genuinely needs $`N \ne 0`. At level zero the lower-left entry $`-N\cdot b` of
{lean}`frickeConjSL σ` is $`0` whatever $`b` is, so the formula forgets $`b` and cannot be undone;
see the _Level_ section of the module docstring. -/
-- The reason is that `W² = (-N) • 1` is central, so conjugating twice does nothing; the proof
-- below is the entrywise form of that over `ℤ`, with no `W` in sight.
public theorem frickeConjSL_frickeConjSL (σ : ↥(Gamma0 N)) :
    frickeConjSL ⟨frickeConjSL σ, frickeConjSL_mem_Gamma0 σ⟩ = (σ : SL(2, ℤ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_frickeConjSL, ← mul_neg, Int.mul_ediv_cancel_left _ (NeZero.ne (N : ℤ))]

/-- *The Fricke conjugation is an involution at nonzero level*: applying it twice is the identity on
$`\Gamma_0(N)`. This is {name}`frickeConjSL_frickeConjSL` read through {name}`Subtype.ext`. -/
@[simp]
public theorem frickeConjGamma0_frickeConjGamma0 (σ : ↥(Gamma0 N)) :
    frickeConjGamma0 (frickeConjGamma0 σ) = σ :=
  Subtype.ext (frickeConjSL_frickeConjSL σ)

/-- {name}`frickeConjGamma0` is involutive, in the form {name}`Function.Involutive` consumes. -/
public theorem frickeConjGamma0_involutive :
    Function.Involutive (frickeConjGamma0 (N := N)) :=
  frickeConjGamma0_frickeConjGamma0

/-- *The Fricke conjugation as an automorphism of $`\Gamma_0(N)`*, for nonzero level: the
isomorphism of $`\Gamma_0(N)` with itself, as a multiplicative equivalence that
{name}`frickeConjGamma0` becomes once it is known to be involutive. It is its own inverse.

This is the declaration that expresses that $`W` _normalizes_ $`\Gamma_0(N)`:
{name}`frickeConjGamma0` maps the subgroup into itself at every level, and the level hypothesis is
what upgrades that to an isomorphism. -/
public def frickeConjGamma0MulEquiv : ↥(Gamma0 N) ≃* ↥(Gamma0 N) :=
  -- Mathlib's `Function.Involutive.toPerm` already supplies the `toFun = invFun`
  -- scaffolding; only multiplicativity is ours to add.
  { frickeConjGamma0_involutive.toPerm (frickeConjGamma0 (N := N)) with
    map_mul' := map_mul frickeConjGamma0 }

/-- {name}`frickeConjGamma0MulEquiv` acts as {name}`frickeConjGamma0`. This is its defining lemma
and, with {forward}`frickeConjGamma0MulEquiv_symm`, the intended interface: a consumer simplifies
through these rather than through the body of the bundled definition. -/
@[simp]
public theorem frickeConjGamma0MulEquiv_apply (σ : ↥(Gamma0 N)) :
    frickeConjGamma0MulEquiv σ = frickeConjGamma0 σ :=
  (rfl)

/-- *{name}`frickeConjGamma0MulEquiv` is its own inverse.* The underlying map is an involution, so
{name}`symm` returns the automorphism unchanged; this is the simp lemma that normalizes
{name}`MulEquiv.symm` applied to $`e`. -/
@[simp]
public theorem frickeConjGamma0MulEquiv_symm :
    (frickeConjGamma0MulEquiv (N := N)).symm = frickeConjGamma0MulEquiv :=
  (rfl)

/-- The $`\Gamma_1(N)` counterpart of {name}`frickeConjGamma0_frickeConjGamma0`. -/
@[simp]
-- Read off the value of `frickeConjGamma1` through `coe_frickeConjGamma1` and closed by the
-- `SL(2, ℤ)`-level involution, so this leans on no identification between two different bundled
-- maps. The one remaining definitional step is `coe_frickeConjGamma1` itself, which is `(rfl)`.
public theorem frickeConjGamma1_frickeConjGamma1 (σ : ↥(Gamma1 N)) :
    frickeConjGamma1 (frickeConjGamma1 σ) = σ :=
  Subtype.ext (frickeConjSL_frickeConjSL ⟨σ, Gamma1_le_Gamma0 N σ.property⟩)

/-- {name}`frickeConjGamma1` is involutive, in the form {name}`Function.Involutive` consumes. -/
public theorem frickeConjGamma1_involutive :
    Function.Involutive (frickeConjGamma1 (N := N)) :=
  frickeConjGamma1_frickeConjGamma1

/-- *The Fricke conjugation as an automorphism of $`\Gamma_1(N)`*, for nonzero level; the
$`\Gamma_1` counterpart of {name}`frickeConjGamma0MulEquiv`. -/
public def frickeConjGamma1MulEquiv : ↥(Gamma1 N) ≃* ↥(Gamma1 N) :=
  -- Mathlib's `Function.Involutive.toPerm` already supplies the `toFun = invFun`
  -- scaffolding; only multiplicativity is ours to add.
  { frickeConjGamma1_involutive.toPerm (frickeConjGamma1 (N := N)) with
    map_mul' := map_mul frickeConjGamma1 }

/-- {name}`frickeConjGamma1MulEquiv` acts as {name}`frickeConjGamma1`; the $`\Gamma_1(N)`
counterpart of {name}`frickeConjGamma0MulEquiv_apply`. -/
@[simp]
public theorem frickeConjGamma1MulEquiv_apply (σ : ↥(Gamma1 N)) :
    frickeConjGamma1MulEquiv σ = frickeConjGamma1 σ :=
  (rfl)

/-- The $`\Gamma_1(N)` counterpart of {name}`frickeConjGamma0MulEquiv_symm`. -/
@[simp]
public theorem frickeConjGamma1MulEquiv_symm :
    (frickeConjGamma1MulEquiv (N := N)).symm = frickeConjGamma1MulEquiv :=
  (rfl)

end NeZero

section Field

variable (K : Type*) [Field K]

variable [NeZero (N : K)]

/-- *The normalization identity* $`W \cdot \sigma = (W \sigma W^{-1}) \cdot W` in
{lean}`GL (Fin 2) K`, for $`\sigma \in \Gamma_0(N)`. This is the form that moves $`W` from the left
of {lean}`σ` to its right, which is what a slash-action computation needs. -/
public theorem frickeGL_mul_mapGL (σ : ↥(Gamma0 N)) :
    frickeGL K N * mapGL K (σ : SL(2, ℤ)) = mapGL K (frickeConjSL σ) * frickeGL K N := by
  apply Units.ext
  have hc := congrArg (Int.cast : ℤ → K) (natCast_mul_lowerLeft_ediv σ).symm
  push_cast at hc
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
    coe_mapGL_fin_two, coe_mapGL_fin_two, coe_frickeGL]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc] <;>
    ring

/-- *{lean}`frickeConjSL σ` is the Fricke conjugate*, in the form the name asserts:
$`\operatorname{mapGL}(K, \operatorname{frickeConjSL}(\sigma)) = W \cdot \sigma \cdot W^{-1}`. This
is {name}`frickeGL_mul_mapGL` with $`W` moved across, and it is the characterization the names
{name}`frickeConjSL`, {name}`frickeConjGamma0` and {name}`frickeConjGamma1` advertise. -/
public theorem mapGL_frickeConjSL (σ : ↥(Gamma0 N)) :
    mapGL K (frickeConjSL σ) = frickeGL K N * mapGL K (σ : SL(2, ℤ)) * (frickeGL K N)⁻¹ :=
  eq_mul_inv_of_mul_eq (frickeGL_mul_mapGL K σ).symm

/-- *The mirror normalization identity* $`\sigma \cdot W = W \cdot (W \sigma W^{-1})` in
{lean}`GL (Fin 2) K`, for $`\sigma \in \Gamma_0(N)`; equivalently
$`\operatorname{frickeConjSL}(\sigma) = W^{-1} \cdot \sigma \cdot W`. -/
public theorem mapGL_mul_frickeGL (σ : ↥(Gamma0 N)) :
    mapGL K (σ : SL(2, ℤ)) * frickeGL K N = frickeGL K N * mapGL K (frickeConjSL σ) := by
  have : NeZero N := NeZero.of_neZero_natCast K
  simpa only [← coe_frickeConjGamma0, frickeConjGamma0_frickeConjGamma0] using
    (frickeGL_mul_mapGL K (frickeConjGamma0 σ)).symm

end Field

/-! ### Level one and the factorization through $`S` -/

/-- At level one the Fricke matrix {lean}`!![0, -1; 1, 0]` is the image of
$`S \in \operatorname{SL}(2, \mathbb{Z})`. -/
public theorem frickeGL_one : frickeGL ℝ 1 = mapGL ℝ ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.S]

/-- At level one the Fricke matrix lies in the image of $`\Gamma_1(1)` in {lean}`GL (Fin 2) ℝ`. -/
public theorem frickeGL_one_mem : frickeGL ℝ 1 ∈ (Gamma1 1).map (mapGL ℝ) := by
  rw [Gamma1_one_map_eq_SL, frickeGL_one]
  exact ⟨_, rfl⟩

/-- *The Fricke matrix factors through $`S`*: $`W_N = S \cdot \operatorname{diag}(N, 1)` in
{lean}`GL (Fin 2) ℝ`, both sides being {forward_lean}`!![0, -1; N, 0]`. At $`N = 1` the scaling
matrix is trivial and this is {name}`frickeGL_one`. -/
public theorem frickeGL_eq_mapGL_S_mul_scaleGL [NeZero N] :
    frickeGL ℝ N = mapGL ℝ ModularGroup.S * scaleGL N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_frickeGL, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

end TauCeti
