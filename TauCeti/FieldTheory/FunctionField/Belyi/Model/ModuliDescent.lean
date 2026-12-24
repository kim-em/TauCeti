/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Belyi.CoefficientDescent
public import TauCeti.FieldTheory.FunctionField.Belyi.Model.Basic
import TauCeti.FieldTheory.FunctionField.Belyi.Model.AdjoinSimple
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of Belyi pairs to the pointed field of moduli

Let $`X = (F, k(t) \hookrightarrow F)` be an algebraic Belyi pair of degree $`d` over a field $`k`
of characteristic zero — possibly transcendental over $`\mathbb{Q}`, such as $`\mathbb{C}` — and let
$`P` be a place of $`F` of degree one lying over a finite point $`t = q` with $`q : \mathbb{Q}` and
$`q \ne 0, 1`. In {module}`TauCeti.FieldTheory.FunctionField.Belyi.CoefficientDescent` a
Laurent-normalized primitive element $`z` of $`F / k(t)` at $`P` is shown to have minimal polynomial
over $`k(t)` with coefficients in $`K(t)`, where $`K` :=
{name}`TauCeti.AlgebraicBelyiPair.pointedFieldOfModuli` of $`X` at $`P` is the fixed field of the
pointed stabilizer $`U(X, P) \le \operatorname{Aut}(k)`, with $`[K(t)(z) : K(t)] = [F : k(t)]`
({name}`TauCeti.AlgebraicBelyiPair.exists_generator_finrank_adjoin_eq`).

This file promotes that descended equation to a *model* of $`X` over $`K`
({forward}`TauCeti.AlgebraicBelyiPair.modelOverPointedFieldOfModuli`) via
{name}`TauCeti.AlgebraicBelyiPair.modelOfAdjoinSimple`, derives
{forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_pointedFieldOfModuli`, and proves *Köck's
Theorem 2.2*:

1. Because $`[K(t)(z) : K(t)] = [F : k(t)]` and $`K(t)(z) \cdot k = F`, the image of $`k` is
   linearly disjoint from $`K(t)(z)` over $`K`
   ({name (scope := "TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint")}`TauCeti.linearDisjoint_of_finrank_ratFunc_eq`),
   with no algebraicity assumption on $`k / K`.
2. Degree-preserving base-change descent ({name}`TauCeti.IsAlgebraicBelyiPair.of_finrank_eq`, via
   {name}`TauCeti.isAlgebraicBelyiPair_iff_of_constantCompositum_eq_top`) therefore descends both
   exactness of the constant field and unramifiedness outside $`\{0, 1, \infty\}` from $`F / k(t)`
   to $`K(t)(z) / K(t)`, making $`K(t)(z)` a model of $`X` over $`K` of degree $`d`.
3. When $`k` is algebraically closed (such as $`\mathbb{C}` or {lean}`AlgebraicClosure ℚ`), choosing
   any place $`P` above $`t = 2` yields a place of degree one whose pointed field of moduli has
   degree at most $`d` over the field of moduli of $`X`. Every isomorphism class $`c` of Belyi pairs
   over $`k` is thus defined over a finite extension of $`\operatorname{fieldOfModuli}(c)` of degree
   at most {name}`TauCeti.AlgebraicBelyiPair.IsoClass.degree` of $`c`
   ({forward}`TauCeti.AlgebraicBelyiPair.IsoClass.exists_finrank_le_degree_and_isDefinedOver`,
   *Köck's Theorem 2.2(a)*).
4. When $`F / k(t)` is Galois, $`U(X, P) = U(X)`
   ({name (full := TauCeti.AlgebraicBelyiPair.pointedStabilizer_eq_stabilizer_of_isGalois_of_restrict_eq_adicOfIrreducible)}`pointedStabilizer_eq_stabilizer_of_isGalois_of_restrict_eq_adicOfIrreducible`),
   so $`K` is the field of moduli itself
   ({name (full := TauCeti.AlgebraicBelyiPair.pointedFieldOfModuli_eq_fieldOfModuli_of_isGalois_of_restrict_eq_adicOfIrreducible)}`pointedFieldOfModuli_eq_fieldOfModuli_of_isGalois_of_restrict_eq_adicOfIrreducible`
   in {module}`TauCeti.FieldTheory.FunctionField.Belyi.CoefficientDescent`), and over an
   algebraically closed field $`X` is defined over its field of moduli
   ({forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_fieldOfModuli_of_isGalois`, *Köck's Theorem
   2.2(b)*).

## Main definitions

* {forward}`TauCeti.AlgebraicBelyiPair.modelOverPointedFieldOfModuli`: a model of $`X` over
  {name}`TauCeti.AlgebraicBelyiPair.pointedFieldOfModuli` of $`X` at $`P` attached to a degree-one
  place $`P` over a finite point $`t = q` with $`q : \mathbb{Q}` and $`q \ne 0, 1`.

## Main results

* {forward}`TauCeti.AlgebraicBelyiPair.exists_generator_fieldRange_modelOverPointedFieldOfModuli`
  and {forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_pointedFieldOfModuli`: existence and
  generator properties of the model over the pointed field of moduli.
* {forward}`TauCeti.AlgebraicBelyiPair.exists_relfinrank_le_finrank_and_nonempty_model` and
  {forward}`TauCeti.AlgebraicBelyiPair.IsoClass.exists_finrank_le_degree_and_isDefinedOver`: *Köck's
  Theorem 2.2(a)*, every Belyi pair over an algebraically closed field of characteristic zero is
  defined over a finite extension of its field of moduli of degree at most the Belyi degree.
* {forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_fieldOfModuli_of_isGalois_of_degree_eq_one`
  and {forward}`TauCeti.AlgebraicBelyiPair.nonempty_model_fieldOfModuli_of_isGalois`: *Köck's
  Theorem 2.2(b)*, every Galois Belyi pair over an algebraically closed field of characteristic zero
  has a model over its field of moduli.

## References

* B. Köck, _Belyi's theorem revisited_, Beiträge zur Algebra und Geometrie 45 (2004), 253–265,
  (2.2) Theorem.
-/

public section

universe u

open Polynomial IntermediateField

namespace TauCeti.AlgebraicBelyiPair

variable {k : Type u} [Field k] [CharZero k]

section PointedModel

variable (X : AlgebraicBelyiPair k)

/-- Auxiliary packaging of the model over $`K` :=
{name}`TauCeti.AlgebraicBelyiPair.pointedFieldOfModuli` of $`X` at $`P` together with its defining
generator over $`K(t)`, using the canonical coefficient-extension map
{name}`TauCeti.ratFuncMapRingHom` applied to $`K` and $`k` (which respects constants and fixes $`t`)
and the induced $`K(t)`-action on {name}`X` factoring through $`k(t)`. -/
private noncomputable def modelOverPointedFieldOfModuliAux {P : Place k X} {q : ℚ}
    (hq₀ : (q : k) ≠ 0) (hq₁ : (q : k) ≠ 1)
    (hPa : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (q : k)))
    (hP : P.degree = 1) :
    letI := ratFuncMapAlgebra (X.pointedFieldOfModuli P) k
    letI := X.ratFuncAlgebra (X.pointedFieldOfModuli P)
    { M : Model (X.pointedFieldOfModuli P) X //
      ∃ z : X, (RatFunc k)⟮z⟯ = ⊤ ∧
        IsIntegral (RatFunc (X.pointedFieldOfModuli P)) z ∧
        (minpoly (RatFunc (X.pointedFieldOfModuli P)) z).map
          (algebraMap (RatFunc (X.pointedFieldOfModuli P)) (RatFunc k)) = minpoly (RatFunc k) z ∧
        M.embedding.fieldRange = ((RatFunc (X.pointedFieldOfModuli P))⟮z⟯).toSubfield } := by
  letI := ratFuncMapAlgebra (X.pointedFieldOfModuli P) k
  letI := X.ratFuncAlgebra (X.pointedFieldOfModuli P)
  haveI : IsScalarTower (RatFunc (X.pointedFieldOfModuli P)) (RatFunc k) X :=
    X.isScalarTower_ratFuncAlgebra (X.pointedFieldOfModuli P)
  have h := X.exists_generator_finrank_adjoin_eq hq₀ hq₁ hPa hP
    (ratFuncMapRingHom_C (X.pointedFieldOfModuli P) k)
    (ratFuncMapRingHom_X (X.pointedFieldOfModuli P) k)
  set z := h.choose
  obtain ⟨hgen, hint, hmap, hfin⟩ := h.choose_spec
  exact ⟨X.modelOfAdjoinSimple hgen hfin,
    ⟨z, hgen, hint, hmap, X.fieldRange_modelOfAdjoinSimple_embedding hgen hfin⟩⟩

/-- *Pointed-field model descent*: at a place {lean}`P` of {name}`X` of degree one over a finite
point $`t = q` with $`q : \mathbb{Q}` and $`q \ne 0, 1`, {name}`X` admits a model over
{lean}`X.pointedFieldOfModuli P`. No algebraicity of {lean}`k` over {lean}`X.pointedFieldOfModuli P`
is required. -/
noncomputable def modelOverPointedFieldOfModuli {P : Place k X} {q : ℚ}
    (hq₀ : (q : k) ≠ 0) (hq₁ : (q : k) ≠ 1)
    (hPa : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (q : k)))
    (hP : P.degree = 1) : Model (X.pointedFieldOfModuli P) X :=
  (X.modelOverPointedFieldOfModuliAux hq₀ hq₁ hPa hP).val

/-- The embedding image of {lean}`X.modelOverPointedFieldOfModuli hq₀ hq₁ hPa hP` is $`K(t)(z)` for
a primitive element $`z` of $`X / k(t)` whose minimal polynomial over $`k(t)` descends to $`K(t)`,
where $`K` := {name}`TauCeti.AlgebraicBelyiPair.pointedFieldOfModuli` of $`X` at $`P`, using the
canonical coefficient-extension map {name}`TauCeti.ratFuncMapRingHom` applied to $`K` and $`k`, a
ring homomorphism from $`K(t)` to $`k(t)` (which respects constants and fixes $`t`) and the induced
$`K(t)`-action on {name}`X` factoring through $`k(t)`. -/
theorem exists_generator_fieldRange_modelOverPointedFieldOfModuli {P : Place k X} {q : ℚ}
    (hq₀ : (q : k) ≠ 0) (hq₁ : (q : k) ≠ 1)
    (hPa : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (q : k)))
    (hP : P.degree = 1) :
    letI := ratFuncMapAlgebra (X.pointedFieldOfModuli P) k
    letI := X.ratFuncAlgebra (X.pointedFieldOfModuli P)
    ∃ z : X, (RatFunc k)⟮z⟯ = ⊤ ∧
      IsIntegral (RatFunc (X.pointedFieldOfModuli P)) z ∧
      (minpoly (RatFunc (X.pointedFieldOfModuli P)) z).map
        (algebraMap (RatFunc (X.pointedFieldOfModuli P)) (RatFunc k)) = minpoly (RatFunc k) z ∧
      (X.modelOverPointedFieldOfModuli hq₀ hq₁ hPa hP).embedding.fieldRange =
        ((RatFunc (X.pointedFieldOfModuli P))⟮z⟯).toSubfield :=
  (X.modelOverPointedFieldOfModuliAux hq₀ hq₁ hPa hP).property

/-- *A pointed Belyi pair is defined over its pointed fixed field.* Let {lean}`P` be a place of
degree one of an algebraic Belyi pair $`X = (F, t)` over {lean}`k`, lying over the place $`t = q`
for a rational $`q \ne 0, 1`. Then {name}`X` has a model over the fixed field of the pointed
stabilizer of {lean}`P`, even when {lean}`k` is transcendental over this fixed field, as for
$`k = \mathbb{C}`. -/
theorem nonempty_model_pointedFieldOfModuli {P : Place k X} {q : ℚ}
    (hq₀ : (q : k) ≠ 0) (hq₁ : (q : k) ≠ 1)
    (hPa : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (q : k)))
    (hP : P.degree = 1) : Nonempty (Model (X.pointedFieldOfModuli P) X) :=
  ⟨X.modelOverPointedFieldOfModuli hq₀ hq₁ hPa hP⟩

end PointedModel

/-! ### Köck's Theorem 2.2(a): descent to a bounded extension of the field of moduli -/

section AlgClosed

private theorem exists_place_over_two_and_degree_eq_one [IsAlgClosed k]
    (X : AlgebraicBelyiPair k) :
    ∃ P : Place k X,
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C ((2 : ℚ) : k)) ∧
      P.degree = 1 := by
  have hF : IsFunctionField k X := (IsFunctionField.ratFunc k).finite_extension
  obtain ⟨P, hPa⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc k) hF (Place.adicOfIrreducible (irreducible_X_sub_C ((2 : ℚ) : k)))
  exact ⟨P, hPa, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF⟩

/-- *Köck's Theorem 2.2(a), pair form*: over an algebraically closed field {lean}`k` of
characteristic zero (such as $`\mathbb{C}` or {lean}`AlgebraicClosure ℚ`), every algebraic Belyi
pair {name}`X` has a model over a finite extension $`K` of its field of moduli inside {lean}`k` of
degree at most $`[X : k(t)]`. -/
theorem exists_relfinrank_le_finrank_and_nonempty_model [IsAlgClosed k]
    (X : AlgebraicBelyiPair k) :
    ∃ K : IntermediateField ℚ k,
      (IsoClass.mk X).fieldOfModuli ≤ K ∧
      0 < (IsoClass.mk X).fieldOfModuli.relfinrank K ∧
      (IsoClass.mk X).fieldOfModuli.relfinrank K ≤ Module.finrank (RatFunc k) X ∧
      Nonempty (Model K X) := by
  obtain ⟨P, hPa, hP⟩ := exists_place_over_two_and_degree_eq_one X
  exact ⟨X.pointedFieldOfModuli P, X.fieldOfModuli_le_pointedFieldOfModuli P,
    X.relfinrank_pointedFieldOfModuli_pos hPa, X.relfinrank_pointedFieldOfModuli_le hPa,
    X.nonempty_model_pointedFieldOfModuli (q := 2) (by norm_num) (by norm_num) hPa hP⟩

namespace IsoClass

/-- *Köck's Theorem 2.2(a)*: over an algebraically closed field {lean}`k` of characteristic zero,
every isomorphism class {lean}`c` of algebraic Belyi pairs is defined over a finite extension $`K`
of its field of moduli {lean}`c.fieldOfModuli` inside {lean}`k` with
{name}`Module.finrank` of $`K` over {lean}`c.fieldOfModuli` at most {lean}`c.degree`. -/
theorem exists_finrank_le_degree_and_isDefinedOver [IsAlgClosed k] (c : IsoClass k) :
    ∃ K : IntermediateField c.fieldOfModuli k,
      FiniteDimensional c.fieldOfModuli K ∧
      Module.finrank c.fieldOfModuli K ≤ c.degree ∧
      c.IsDefinedOver K := by
  induction c using ind with
  | h X =>
    obtain ⟨K₀, hle, hpos, hdeg, hM⟩ := X.exists_relfinrank_le_finrank_and_nonempty_model
    let K : IntermediateField (mk X).fieldOfModuli k := IntermediateField.extendScalars hle
    have hfinrank : Module.finrank (mk X).fieldOfModuli K = (mk X).fieldOfModuli.relfinrank K₀ :=
      (IntermediateField.relfinrank_eq_finrank_of_le hle).symm
    have : FiniteDimensional (mk X).fieldOfModuli K :=
      FiniteDimensional.of_finrank_pos (hfinrank ▸ hpos)
    exact ⟨K, inferInstance, hfinrank.trans_le (hdeg.trans_eq (degree_mk X).symm),
      (isDefinedOver_mk_iff.mpr hM).extendScalars hle⟩

end IsoClass

end AlgClosed

/-! ### Köck's Theorem 2.2(b): Galois Belyi pairs descend to the field of moduli -/

section Galois

variable (X : AlgebraicBelyiPair k) [IsGalois (RatFunc k) X]

/-- A Galois Belyi pair admitting a degree-one place over a finite point $`t = q` with
$`q : \mathbb{Q}` and $`q \ne 0, 1` has a model over its field of moduli. -/
theorem nonempty_model_fieldOfModuli_of_isGalois_of_degree_eq_one
    {P : Place k X} {q : ℚ}
    (hq₀ : (q : k) ≠ 0) (hq₁ : (q : k) ≠ 1)
    (hPa : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C (q : k)))
    (hP : P.degree = 1) :
    Nonempty (Model (IsoClass.mk X).fieldOfModuli X) := by
  rw [← X.pointedFieldOfModuli_eq_fieldOfModuli_of_isGalois_of_restrict_eq_adicOfIrreducible hPa]
  exact X.nonempty_model_pointedFieldOfModuli hq₀ hq₁ hPa hP

/-- *Köck's Theorem 2.2(b), model form*: over an algebraically closed field {lean}`k` of
characteristic zero (such as $`\mathbb{C}` or {lean}`AlgebraicClosure ℚ`), every Galois algebraic
Belyi pair {name}`X` has a model over its field of moduli. -/
theorem nonempty_model_fieldOfModuli_of_isGalois [IsAlgClosed k] :
    Nonempty (Model (IsoClass.mk X).fieldOfModuli X) :=
  (exists_place_over_two_and_degree_eq_one X).elim fun P ⟨hPa, hP⟩ ↦
  nonempty_model_fieldOfModuli_of_isGalois_of_degree_eq_one
    X (q := 2) (by norm_num) (by norm_num) hPa hP

end Galois

end TauCeti.AlgebraicBelyiPair
