/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Algebra.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
public import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.PurelyInseparable.Tower
-- witnesses inside the proofs below; it appears in no statement here.
import TauCeti.FieldTheory.IntermediateField.FieldRange
import scripts.DocRoles

set_option doc.verso true

/-!
# Separable and inseparable degrees of an isogeny

{name}`TauCeti.Isogeny.degree` is the dimension of $`F(W_1)` over the image of
{name (full := TauCeti.Isogeny.fieldPullback)}`fieldPullback`. That extension is finite, so it
splits the degree into a separable and an inseparable part, and this file names those two parts and
records that they multiply to the degree.

## Main definitions

* {forward}`TauCeti.Isogeny.separableDegree`: the separable degree of the function-field extension.
* {forward}`TauCeti.Isogeny.inseparableDegree`: its inseparable degree.

## Main results

* {forward}`TauCeti.Isogeny.separableDegree_eq_finSepDegree` and
  {forward}`TauCeti.Isogeny.inseparableDegree_eq_finInsepDegree`: the two degrees read off an
  arbitrary algebra structure induced by the pullback, rather than over the field range — the
  separable analogues of {name (full := TauCeti.Isogeny.degree_eq_finrank)}`degree_eq_finrank`, and
  how a caller relates these numbers to $`F(W_2)`.
* {forward}`TauCeti.Isogeny.isSeparable_functionField`: separability of $`\varphi`, which is stated
  over the field range, read over $`F(W_2)` itself — the separability counterpart of
  {name (full := TauCeti.Isogeny.finiteDimensional_functionField)}`Isogeny.finiteDimensional_functionField`.
* {forward}`TauCeti.Isogeny.separableDegree_mul_inseparableDegree`: the two multiply to
  {name (full := TauCeti.Isogeny.degree)}`degree`.
* {forward}`TauCeti.Isogeny.separableDegree_pos` and
  {forward}`TauCeti.Isogeny.inseparableDegree_pos`: both are positive, so neither factor is
  degenerate.
* {forward}`TauCeti.Isogeny.separableDegree_id` and {forward}`TauCeti.Isogeny.inseparableDegree_id`:
  both are $`1` for the identity isogeny.
* {forward}`TauCeti.Isogeny.separableDegree_comp` and
  {forward}`TauCeti.Isogeny.inseparableDegree_comp`: both are multiplicative under composition,
  matching {name (full := TauCeti.Isogeny.degree_comp)}`degree_comp`.
* {forward}`TauCeti.Isogeny.isSeparable_comp`: a composite of separable isogenies is separable.
* {forward}`TauCeti.Isogeny.isSeparable_comp_iff`: a composite is separable exactly when both
  factors are.
* {forward}`TauCeti.Isogeny.separableDegree_eq_degree_of_isSeparable` and
  {forward}`TauCeti.Isogeny.inseparableDegree_eq_one_of_isSeparable`: a separable isogeny carries
  its whole degree in the separable part.
* {forward}`TauCeti.Isogeny.separableDegree_eq_one_of_isPurelyInseparable` and
  {forward}`TauCeti.Isogeny.inseparableDegree_eq_degree_of_isPurelyInseparable`: the purely
  inseparable case, consumed by
  {name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.separableDegree_frobeniusIsogeny`
  and
  {name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.inseparableDegree_frobeniusIsogeny`
  to compute the purely inseparable degree of Frobenius.
* {forward}`TauCeti.Isogeny.separableDegree_eq_one_iff_isPurelyInseparable`,
  {forward}`TauCeti.Isogeny.inseparableDegree_eq_one_iff_isSeparable` and
  {forward}`TauCeti.Isogeny.separableDegree_eq_degree_iff_isSeparable`: the biconditional forms, for
  a consumer holding a computed degree rather than an assumed class.

## Design

There is deliberately no {lit}`Isogeny.IsSeparable` predicate. Separability of $`\varphi` is the
class {name}`Algebra.IsSeparable` for $`F(W_1)` over the {name}`AlgHom.fieldRange` of
{name}`TauCeti.Isogeny.fieldPullback` of $`\varphi` — an existing Mathlib class applied to the
extension {name (full := TauCeti.Isogeny.degree)}`degree` already measures — and a wrapper around it
would add a second name for one notion without adding a fact. The same holds for pure
inseparability, which is {name}`IsPurelyInseparable` on the same extension. What is _not_ already
sayable is the pair of numbers, so that is what this file adds.

Both definitions are unconditional: no separability hypothesis, so purely inseparable isogenies such
as Frobenius are covered, matching
{name (full := TauCeti.Isogeny.finiteDimensional)}`Isogeny.finiteDimensional`.

Multiplicativity under composition is
{forward (full := TauCeti.Isogeny.separableDegree_comp)}`separableDegree_comp` and
{forward (full := TauCeti.Isogeny.inseparableDegree_comp)}`inseparableDegree_comp`, matching
{name (full := TauCeti.Isogeny.degree_comp)}`degree_comp`. Both run the tower
$`F(W_3) \subseteq F(W_2) \subseteq F(W_1)` against their own Mathlib tower law, through the
transports off {name}`AlgHom.fieldRange` beside
{name (full := AlgHom.finrank_fieldRange)}`finrank_fieldRange`. The two are not quite symmetric: the
separable law's algebraicity side condition is on the upper extension and the inseparable law's is
on the lower one, so they call
{name (full := AlgHom.finiteDimensional_of_fieldRange)}`finiteDimensional_of_fieldRange` on
$`\varphi` and on $`\psi` respectively.

## Provenance

The degrees follow D. Angdinata's isogeny development in its function-field form; here they are
written in the coordinate-ring form this repository's {name}`TauCeti.Isogeny` uses.

The arithmetic content is Mathlib's — {name}`Field.finSepDegree_mul_finInsepDegree` and the tower
laws; this file transports it to isogenies along
{name (full := TauCeti.Isogeny.degree_def)}`degree_def`. No AINTLIB material is used: that source's
isogeny development carries separability as a hypothesis rather than measuring it.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], II.2.
-/

public section

namespace TauCeti

namespace Isogeny

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- *The separable degree of an isogeny*: the separable degree of {lean}`W₁.FunctionField` over the
pulled-back copy of the target's function field. -/
noncomputable def separableDegree (φ : Isogeny W₁ W₂) : ℕ :=
  Field.finSepDegree φ.fieldPullback.fieldRange W₁.FunctionField

/-- *The inseparable degree of an isogeny*, of the same extension. -/
noncomputable def inseparableDegree (φ : Isogeny W₁ W₂) : ℕ :=
  Field.finInsepDegree φ.fieldPullback.fieldRange W₁.FunctionField

/-- The defining formula for {name}`separableDegree`. The definition's body is not exposed across
the module boundary, so this is how downstream modules compute with it. -/
theorem separableDegree_def (φ : Isogeny W₁ W₂) :
    φ.separableDegree = Field.finSepDegree φ.fieldPullback.fieldRange W₁.FunctionField := (rfl)

/-- The defining formula for {name}`inseparableDegree`. -/
theorem inseparableDegree_def (φ : Isogeny W₁ W₂) :
    φ.inseparableDegree = Field.finInsepDegree φ.fieldPullback.fieldRange W₁.FunctionField := (rfl)

/-- *The separable degree read off any algebra structure induced by the pullback*, the
separable analogue of {name}`degree_eq_finrank`. Stated for an arbitrary structure whose map is
{name}`fieldPullback`, since registering one globally would be a diamond. -/
theorem separableDegree_eq_finSepDegree (φ : Isogeny W₁ W₂)
    [Algebra W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z) :
    φ.separableDegree = Field.finSepDegree W₂.FunctionField W₁.FunctionField :=
  (φ.separableDegree_def).trans (φ.fieldPullback.finSepDegree_fieldRange h)

/-- *The inseparable degree read off any algebra structure induced by the pullback.* -/
theorem inseparableDegree_eq_finInsepDegree (φ : Isogeny W₁ W₂)
    [Algebra W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z) :
    φ.inseparableDegree = Field.finInsepDegree W₂.FunctionField W₁.FunctionField :=
  (φ.inseparableDegree_def).trans (φ.fieldPullback.finInsepDegree_fieldRange h)

/-- *A separable isogeny induces a separable extension of function fields*, for any algebra
structure whose structure map is the pullback.

Separability of {lean}`φ` is stated over {lean}`φ.fieldPullback.fieldRange`, but the theorems about
the extension $`F(W_1)/F(W_2)` — the fundamental identity, the different divisor, the Hurwitz genus
formula — take it over {lean}`W₂.FunctionField` itself. This is the transport between the two, the
separability counterpart of {name}`Isogeny.finiteDimensional_functionField`. -/
theorem isSeparable_functionField (φ : Isogeny W₁ W₂)
    [Algebra W₂.FunctionField W₁.FunctionField]
    (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Algebra.IsSeparable W₂.FunctionField W₁.FunctionField :=
  φ.fieldPullback.isSeparable_of_fieldRange h

/-- *The degree factors as separable times inseparable.* This is the field-theoretic
factorisation transported to isogenies; it is what makes "the inseparable part is a Frobenius
power" a statement about {name}`inseparableDegree`. -/
@[simp]
theorem separableDegree_mul_inseparableDegree (φ : Isogeny W₁ W₂) :
    φ.separableDegree * φ.inseparableDegree = φ.degree :=
  (Field.finSepDegree_mul_finInsepDegree _ _).trans φ.degree_def.symm

/-- *Every isogeny has a strictly positive separable degree* — in particular never zero, so this
factor of {name}`separableDegree_mul_inseparableDegree` can be cancelled against {name}`degree`. It
is frequently $`1`, which is nondegenerate: by
{forward}`separableDegree_eq_one_iff_isPurelyInseparable` it characterises the _purely inseparable_
case. Separability is characterised by inseparable degree $`1`. -/
theorem separableDegree_pos (φ : Isogeny W₁ W₂) : 0 < φ.separableDegree := by
  simpa [separableDegree_def] using
    NeZero.pos (Field.finSepDegree φ.fieldPullback.fieldRange W₁.FunctionField)

/-- *Every isogeny has a strictly positive inseparable degree*, likewise never zero, so either
factor of {name}`separableDegree_mul_inseparableDegree` may be cancelled against {name}`degree`. -/
theorem inseparableDegree_pos (φ : Isogeny W₁ W₂) : 0 < φ.inseparableDegree := by
  simpa [inseparableDegree_def] using
    NeZero.pos (Field.finInsepDegree φ.fieldPullback.fieldRange W₁.FunctionField)

/-- The separable degree of an isogeny is nonzero. -/
@[simp]
theorem separableDegree_ne_zero (φ : Isogeny W₁ W₂) : φ.separableDegree ≠ 0 :=
  φ.separableDegree_pos.ne'

/-- The inseparable degree of an isogeny is nonzero. -/
@[simp]
theorem inseparableDegree_ne_zero (φ : Isogeny W₁ W₂) : φ.inseparableDegree ≠ 0 :=
  φ.inseparableDegree_pos.ne'

/-- *The identity isogeny has separable degree one.* -/
@[simp]
theorem separableDegree_id (W : WeierstrassCurve.Affine F) : (id W).separableDegree = 1 := by
  have h : (id W).separableDegree * (id W).inseparableDegree = 1 :=
    ((id W).separableDegree_mul_inseparableDegree.trans (degree_id W))
  exact Nat.eq_one_of_mul_eq_one_right h

/-- *The identity isogeny has inseparable degree one.* -/
@[simp]
theorem inseparableDegree_id (W : WeierstrassCurve.Affine F) : (id W).inseparableDegree = 1 := by
  have h : (id W).separableDegree * (id W).inseparableDegree = 1 :=
    ((id W).separableDegree_mul_inseparableDegree.trans (degree_id W))
  exact Nat.eq_one_of_mul_eq_one_left h

/-! The four lemmas below eliminate an assumed separability or pure-inseparability instance. They
are deliberately not {attr}`@[simp]`: as simp lemmas they make every {tactic}`simp` that meets a
{forward}`separableDegree` or {forward}`inseparableDegree` run a failing {name}`Algebra.IsSeparable`
or {name}`IsPurelyInseparable` instance search on the function-field extension, and that search sits
at the typeclass heartbeat budget, so it times out rather than failing. Concrete isogenies whose
class is an instance state the specialisations as {attr}`@[simp]` lemmas instead, as
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Basic")}`TauCeti.Isogeny.separableDegree_frobeniusIsogeny`
does. -/

/-- *A separable isogeny has separable degree equal to its degree.* -/
theorem separableDegree_eq_degree_of_isSeparable (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    φ.separableDegree = φ.degree := by
  rw [separableDegree_def, degree_def, Field.finSepDegree_eq_finrank_of_isSeparable]

/-- *A separable isogeny has inseparable degree one.* -/
theorem inseparableDegree_eq_one_of_isSeparable (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    φ.inseparableDegree = 1 := by
  rw [inseparableDegree_def, Algebra.IsSeparable.finInsepDegree_eq]

/-- *A purely inseparable isogeny has separable degree one.* -/
theorem separableDegree_eq_one_of_isPurelyInseparable (φ : Isogeny W₁ W₂)
    [IsPurelyInseparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    φ.separableDegree = 1 := by
  rw [separableDegree_def, IsPurelyInseparable.finSepDegree_eq_one]

/-- *A purely inseparable isogeny carries its whole degree in the inseparable part.* -/
theorem inseparableDegree_eq_degree_of_isPurelyInseparable (φ : Isogeny W₁ W₂)
    [IsPurelyInseparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    φ.inseparableDegree = φ.degree := by
  rw [inseparableDegree_def, degree_def, IsPurelyInseparable.finInsepDegree_eq]

/-- *A separable degree of $`1` characterises pure inseparability*, not merely follows from it.

The lemmas above eliminate an assumed instance; this is the way back, for a consumer
holding a computed degree and wanting the class. Both directions matter once $`[n]` and Frobenius
are in play, where the degree is what gets calculated. -/
theorem separableDegree_eq_one_iff_isPurelyInseparable (φ : Isogeny W₁ W₂) :
    φ.separableDegree = 1 ↔
      IsPurelyInseparable φ.fieldPullback.fieldRange W₁.FunctionField :=
  φ.separableDegree_def ▸ (isPurelyInseparable_iff_finSepDegree_eq_one _ _).symm

/-- *An inseparable degree of $`1` characterises separability*, the companion of
{name}`separableDegree_eq_one_iff_isPurelyInseparable`. -/
theorem inseparableDegree_eq_one_iff_isSeparable (φ : Isogeny W₁ W₂) :
    φ.inseparableDegree = 1 ↔
      Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField :=
  φ.inseparableDegree_def ▸ (isSeparable_iff_finInsepDegree_eq_one _ _).symm

/-- *A separable degree equal to the degree characterises separability*, the converse of
{name}`separableDegree_eq_degree_of_isSeparable`. -/
theorem separableDegree_eq_degree_iff_isSeparable (φ : Isogeny W₁ W₂) :
    φ.separableDegree = φ.degree ↔
      Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField := by
  rw [separableDegree_def, degree_def]
  exact Field.finSepDegree_eq_finrank_iff _ _

variable {W₃ : WeierstrassCurve.Affine F}

/-- *The separable degree is multiplicative under composition*, by the tower formula for
$`F(W_3) \subseteq F(W_2) \subseteq F(W_1)`, exactly as {name}`degree_comp`. -/
@[simp]
theorem separableDegree_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).separableDegree = ψ.separableDegree * φ.separableDegree := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := ψ.fieldPullback.toRingHom.toAlgebra
  let _ := (ψ.comp φ).fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₃.FunctionField W₂.FunctionField W₁.FunctionField :=
    isScalarTower_fieldPullback ψ φ
  have hφ : ∀ z, algebraMap _ _ z = φ.fieldPullback z :=
    φ.fieldPullback.algebraMap_toAlgebra_apply
  have hψ : ∀ z, algebraMap _ _ z = ψ.fieldPullback z :=
    ψ.fieldPullback.algebraMap_toAlgebra_apply
  have hc : ∀ z, algebraMap _ _ z = (ψ.comp φ).fieldPullback z :=
    (ψ.comp φ).fieldPullback.algebraMap_toAlgebra_apply
  -- discharges the tower law's `[Algebra.IsAlgebraic E K]` side condition
  have _ := φ.fieldPullback.finiteDimensional_of_fieldRange hφ
  rw [(ψ.comp φ).separableDegree_eq_finSepDegree hc, ψ.separableDegree_eq_finSepDegree hψ,
    φ.separableDegree_eq_finSepDegree hφ]
  exact (Field.finSepDegree_mul_finSepDegree_of_isAlgebraic W₃.FunctionField W₂.FunctionField
    W₁.FunctionField).symm

/-- *The inseparable degree is multiplicative under composition*, by the inseparable tower formula
for $`F(W_3) \subseteq F(W_2) \subseteq F(W_1)` — the inseparable counterpart of
{name}`separableDegree_comp`, and the second factor of {name}`degree_comp`. -/
@[simp]
theorem inseparableDegree_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    (ψ.comp φ).inseparableDegree = ψ.inseparableDegree * φ.inseparableDegree := by
  let _ := φ.fieldPullback.toRingHom.toAlgebra
  let _ := ψ.fieldPullback.toRingHom.toAlgebra
  let _ := (ψ.comp φ).fieldPullback.toRingHom.toAlgebra
  have : IsScalarTower W₃.FunctionField W₂.FunctionField W₁.FunctionField :=
    isScalarTower_fieldPullback ψ φ
  have hφ : ∀ z, algebraMap _ _ z = φ.fieldPullback z :=
    φ.fieldPullback.algebraMap_toAlgebra_apply
  have hψ : ∀ z, algebraMap _ _ z = ψ.fieldPullback z :=
    ψ.fieldPullback.algebraMap_toAlgebra_apply
  have hc : ∀ z, algebraMap _ _ z = (ψ.comp φ).fieldPullback z :=
    (ψ.comp φ).fieldPullback.algebraMap_toAlgebra_apply
  -- the inseparable tower law needs `[Algebra.IsAlgebraic F E]`, the *lower* extension — so the
  -- finiteness required here is `ψ`'s, unlike `separableDegree_comp`, which needs `φ`'s
  have _ := ψ.fieldPullback.finiteDimensional_of_fieldRange hψ
  rw [(ψ.comp φ).inseparableDegree_eq_finInsepDegree hc,
    ψ.inseparableDegree_eq_finInsepDegree hψ, φ.inseparableDegree_eq_finInsepDegree hφ]
  exact (Field.finInsepDegree_mul_finInsepDegree_of_isAlgebraic W₃.FunctionField
    W₂.FunctionField W₁.FunctionField).symm

/-- A composite isogeny is separable if and only if both factors are separable. -/
@[simp]
theorem isSeparable_comp_iff (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂) :
    Algebra.IsSeparable (ψ.comp φ).fieldPullback.fieldRange W₁.FunctionField ↔
      Algebra.IsSeparable ψ.fieldPullback.fieldRange W₂.FunctionField ∧
        Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField := by
  rw [← inseparableDegree_eq_one_iff_isSeparable,
    ← inseparableDegree_eq_one_iff_isSeparable,
    ← inseparableDegree_eq_one_iff_isSeparable, inseparableDegree_comp, mul_eq_one]

-- Deliberately a theorem rather than a global instance: as an instance it adds two
-- `Algebra.IsSeparable` subgoals to every failing search for the separability of a composite,
-- which then exceeds the typeclass heartbeat budget instead of failing.
/-- *A composite of separable isogenies is separable.* This is a theorem, not a global instance;
a consumer that needs the composite's separability as an instance activates it with
{syntax command}`attribute [local instance] isSeparable_comp`. -/
theorem isSeparable_comp (ψ : Isogeny W₂ W₃) (φ : Isogeny W₁ W₂)
    [Algebra.IsSeparable ψ.fieldPullback.fieldRange W₂.FunctionField]
    [Algebra.IsSeparable φ.fieldPullback.fieldRange W₁.FunctionField] :
    Algebra.IsSeparable (ψ.comp φ).fieldPullback.fieldRange W₁.FunctionField :=
  (isSeparable_comp_iff ψ φ).2 ⟨inferInstance, inferInstance⟩

end Isogeny

end TauCeti
