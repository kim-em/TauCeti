/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.DistinguishedSquare.Pointwise
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.Etale.StandardEtale.Quotient
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Example: an elementary distinguished square over the affine line

Let $`X = \mathbb{A}^1_{\mathbb{Q}} = \operatorname{Spec} \mathbb{Q}[t]`,
$`U = \mathbb{A}^1 \setminus \{0\} = \operatorname{Spec} \mathbb{Q}[t, t^{-1}]` and
$`V = \mathbb{A}^1 \setminus \{-1, -2\}` with coordinate $`s`, mapping to $`X` by
$`p(s) = s^2 + 2s`. Then
{forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.p)}`p` is étale,
since $`p'(s) = 2(s + 1)` is invertible on $`V`, and the only point of $`V` over the origin is
$`s = 0`, with residue field $`\mathbb{Q}`: the other root $`s = -2` of $`s^2 + 2s` is removed. So
$`(U \subset X, p)` is an elementary distinguished square
({forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.affineLineSquare)}`affineLineSquare`),
by the pointwise criterion
{name}`TauCeti.AlgebraicGeometry.Scheme.ElementaryDistinguishedSquare.ofPointwise`.

$`V` is written as the standard étale $`\mathbb{Q}[t]`-algebra $`\mathbb{Q}[t][s][1/g]/(f)` of the
pair $`f = s^2 + 2s - t`, $`g = 2(s + 1)(s + 2)`
({forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.pair)}`pair`);
eliminating $`t = s^2 + 2s`, this is $`\mathbb{Q}[s][1/((s + 1)(s + 2))]`. Since $`s \equiv 0`
modulo $`t = s(s + 2)` and the equations of
{forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.pair)}`pair` hold
at $`s = 0` modulo
{forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.t)}`t`, Tau Ceti's
{name}`StandardEtalePair.algebraMap_quotient_bijective_iff_hasMap` identifies the fibre of
{forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.p)}`p` over the
origin with the origin itself
({forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.bijective_algebraMap_quotient)}`bijective_algebraMap_quotient`):
it is the single closed point
{forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.zeroPoint)}`zeroPoint`,
with the same residue field.

## Main declarations

* {forward}`TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.affineLineSquare`: the
  elementary distinguished square over $`\mathbb{A}^1_{\mathbb{Q}}`.
* {forward}`TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.existsUnique_p_eq`:
  exactly one point of $`V` lies over each point outside $`U`.
* {forward}`TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.isIso_residueFieldMap_p`:
  {forward (full := TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample.p)}`p` induces an
  isomorphism of residue fields at it.
-/

public section

open CategoryTheory AlgebraicGeometry Polynomial

namespace TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample

open TauCeti.AlgebraicGeometry.Scheme


/-- The coordinate {name}`t` of the base
$`\mathbb{A}^1_{\mathbb{Q}} = \operatorname{Spec} \mathbb{Q}[t]`. -/
noncomputable abbrev t : ℚ[X] := X

/-- The standard étale pair $`f = s^2 + 2s - t`, $`g = 2(s + 1)(s + 2)` over $`\mathbb{Q}[t]`: its
algebra is the coordinate ring of $`V = \mathbb{A}^1 \setminus \{-1, -2\}`, mapping to
$`\mathbb{A}^1` by $`s \mapsto s^2 + 2s`. -/
noncomputable def pair : StandardEtalePair ℚ[X] where
  f := X ^ 2 + (2 * X - C t)
  monic_f := monic_X_pow_add (by compute_degree!)
  g := 2 * (X + 1) * (X + 2)
  cond := ⟨X + 2, 0, 1, by
    simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_mul, derivative_ofNat,
      derivative_X, derivative_C, mul_zero, add_zero, pow_one, zero_mul, sub_zero, Nat.cast_ofNat,
      map_ofNat]
    ring⟩

/-- The monic polynomial of {name}`pair`. -/
theorem pair_f : pair.f = X ^ 2 + (2 * X - C t) :=
  (rfl)

/-- The localizing polynomial of {name}`pair`. -/
theorem pair_g : pair.g = 2 * (X + 1) * (X + 2) :=
  (rfl)

/-- The base $`X = \mathbb{A}^1_{\mathbb{Q}}`. -/
noncomputable abbrev base : Scheme := Spec (.of ℚ[X])

/-- The open immersion $`j : \mathbb{A}^1 \setminus \{0\} \to \mathbb{A}^1`. -/
noncomputable abbrev j : Spec (.of (Localization.Away t)) ⟶ base :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] (Localization.Away t)))

/-- The étale morphism $`p : \mathbb{A}^1 \setminus \{-1, -2\} \to \mathbb{A}^1`,
$`s \mapsto s^2 + 2s`. -/
noncomputable abbrev p : Spec (.of pair.Ring) ⟶ base :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] pair.Ring))

/-- {name}`p` is étale: $`\mathbb{Q}[t][s][1/g]/(f)` is a standard étale $`\mathbb{Q}[t]`-algebra.
-/
instance etale_p : Etale p := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- In the algebra of {name}`pair`, $`t = s(s + 2)`. -/
theorem algebraMap_t : algebraMap ℚ[X] pair.Ring t = pair.X * (pair.X + 2) := by
  have h := pair.hasMap_X.1
  rw [pair_f] at h
  simp only [map_add, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_ofNat] at h
  linear_combination -h

/-- $`s + 2` is a unit in the algebra of {name}`pair`. -/
theorem isUnit_X_add_two : IsUnit (pair.X + 2) := by
  have h := pair.hasMap_X.2
  rw [pair_g] at h
  simp only [map_add, map_mul, aeval_X, map_one, map_ofNat] at h
  exact isUnit_of_mul_isUnit_right h

/-- $`s` lies in the ideal generated by {name}`t`, since $`t = s(s + 2)` with $`s + 2` a unit. -/
theorem X_mem_map_span_t :
    pair.X ∈ (Ideal.span {t}).map (algebraMap ℚ[X] pair.Ring) := by
  rw [← Ideal.mul_unit_mem_iff_mem _ isUnit_X_add_two, ← algebraMap_t]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self t)

/-- The equations of {name}`pair` hold at $`s = 0` modulo {name}`t`: $`f(0) = -t` and $`g(0) = 4`.
-/
theorem hasMap_zero : pair.HasMap (Ideal.Quotient.mk (Ideal.span {t}) 0) := by
  refine ⟨?_, ?_⟩
  · simp [pair_f]
  · simpa only [pair_g, map_mul, map_add, aeval_X, map_one, map_ofNat, map_zero, zero_add,
      mul_one] using (Ne.isUnit (by norm_num : (2 * 2 : ℚ) ≠ 0)).map
        (algebraMap ℚ (ℚ[X] ⧸ Ideal.span {t}))

/-- {name}`p` does not change the fibre over the origin:
$`\mathbb{Q}[t] / (t) \to \mathbb{Q}[t][s][1/g]/(f) / (t)` is bijective. -/
theorem bijective_algebraMap_quotient :
    Function.Bijective (algebraMap (ℚ[X] ⧸ Ideal.span {t})
      (pair.Ring ⧸ (Ideal.span {t}).map (algebraMap ℚ[X] pair.Ring))) :=
  (pair.algebraMap_quotient_bijective_iff_hasMap _ (by simpa using X_mem_map_span_t)).mpr
    hasMap_zero

/-- The origin $`(t)` of $`\mathbb{A}^1_{\mathbb{Q}}` is a closed point. -/
theorem isMaximal_span_t : (Ideal.span {t}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X (R := ℚ))

/-- The fibre of {name}`p` over the origin is a closed point. -/
theorem isMaximal_map_span_t : ((Ideal.span {t}).map (algebraMap ℚ[X] pair.Ring)).IsMaximal :=
  -- Its quotient is isomorphic to the field `ℚ[t] ⧸ (t)`.
  (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mpr <|
    (RingEquiv.ofBijective _ bijective_algebraMap_quotient).toMulEquiv.isField_congr.mp
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp isMaximal_span_t)

/-- The point $`s = 0` of $`V`, the fibre of {name}`p` over the origin. -/
noncomputable def zeroPoint : Spec (.of pair.Ring) :=
  ⟨(Ideal.span {t}).map (algebraMap ℚ[X] pair.Ring), isMaximal_map_span_t.isPrime⟩

/-- The prime of {name}`zeroPoint` is generated by {name}`t`. -/
@[simp]
theorem zeroPoint_asIdeal :
    zeroPoint.asIdeal = (Ideal.span {t}).map (algebraMap ℚ[X] pair.Ring) :=
  (rfl)

/-- A prime of $`\mathbb{Q}[t]` containing {name}`t` is $`(t)`. -/
theorem eq_span_t (x : base) (hx : t ∈ x.asIdeal) : x.asIdeal = Ideal.span {t} :=
  isMaximal_span_t.eq_of_le x.isPrime.ne_top (Ideal.span_le.mpr (by simpa using hx)) |>.symm

/-- The points outside $`U` are those whose prime contains {name}`t`. -/
theorem mem_range_j_iff (x : base) : x ∈ Set.range j ↔ t ∉ x.asIdeal := by
  -- The range of `j` is the basic open set of `t` (`Scheme.Hom.opensRange_localizationAway`).
  rw [← Scheme.Hom.coe_opensRange, SetLike.mem_coe,
    Scheme.Hom.opensRange_localizationAway (R := .of ℚ[X]) t]
  exact PrimeSpectrum.mem_basicOpen _ _

/-- The image under {name}`p` of a point {lean}`v` of $`V` is the prime of $`\mathbb{Q}[t]` obtained
by pulling {lean}`v` back along $`\mathbb{Q}[t] \to \mathbb{Q}[t][s][1/g]/(f)`. -/
theorem p_apply (v : Spec (.of pair.Ring)) :
    (p v).asIdeal = v.asIdeal.comap (algebraMap ℚ[X] pair.Ring) :=
  (congrArg PrimeSpectrum.asIdeal (Spec.map_apply _ v)).trans (PrimeSpectrum.comap_asIdeal _ _)

/-- A point of $`V` over a point outside $`U` is $`s = 0`. -/
theorem eq_zeroPoint (v : Spec (.of pair.Ring)) (hv : t ∈ (p v).asIdeal) : v = zeroPoint := by
  rw [p_apply] at hv
  exact PrimeSpectrum.ext (isMaximal_map_span_t.eq_of_le v.isPrime.ne_top
    (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv)))).symm

/-- The point $`s = 0` lies over the origin $`t = 0`. -/
theorem t_mem_p_zeroPoint : t ∈ (p zeroPoint).asIdeal := by
  rw [p_apply, zeroPoint_asIdeal]
  exact Ideal.le_comap_map (Ideal.mem_span_singleton_self t)

/-- *Exactly one point of $`V` lies over each point outside $`U`*: the origin has the single
preimage $`s = 0`, the root $`s = -2` of $`s^2 + 2s` being removed from $`V`. -/
theorem existsUnique_p_eq (x : base) (hx : x ∉ Set.range j) : ∃! v, p v = x := by
  rw [mem_range_j_iff, not_not] at hx
  refine ⟨zeroPoint, PrimeSpectrum.ext ?_, fun v hv ↦ eq_zeroPoint v (hv ▸ hx)⟩
  rw [eq_span_t x hx]
  exact eq_span_t _ t_mem_p_zeroPoint

/-- *{name}`p` induces an isomorphism of residue fields over the complement of $`U`*: at $`s = 0`
the residue field is $`\mathbb{Q}`, the residue field of the origin. -/
theorem isIso_residueFieldMap_p (v : Spec (.of pair.Ring)) (hv : p v ∉ Set.range j) :
    IsIso (p.residueFieldMap v) := by
  rw [mem_range_j_iff, not_not] at hv
  obtain rfl := eq_zeroPoint v hv
  have := isMaximal_span_t
  have := isMaximal_map_span_t
  have hp : Ideal.span {t} =
      ((Ideal.span {t}).map (algebraMap ℚ[X] pair.Ring)).comap (algebraMap ℚ[X] pair.Ring) := by
    rw [← zeroPoint_asIdeal, ← p_apply, eq_span_t _ t_mem_p_zeroPoint]
  -- At the closed points `(t)` and `s = 0`, the residue fields are the quotients, and the map of
  -- quotients `ℚ[t] ⧸ (t) → ℚ[t][s][1/g]/(f) ⧸ (t)` (the `Ideal.quotientMap` defining its algebra
  -- structure) is `bijective_algebraMap_quotient`.
  have h := (Ideal.ResidueField.map_bijective_iff_quotientMap_bijective _ _ _ hp).mpr
    bijective_algebraMap_quotient
  -- `zeroPoint.asIdeal` is by definition the ideal generated by `t` (`zeroPoint_asIdeal`).
  exact (RingHom.isIso_SpecMap_residueFieldMap_iff _ zeroPoint _ hp).mpr h

/-- *The square of the affine line.* $`X = \mathbb{A}^1_{\mathbb{Q}}`,
$`U = \mathbb{A}^1 \setminus \{0\}`, $`V = \mathbb{A}^1 \setminus \{-1, -2\}` with
$`p(s) = s^2 + 2s` form an elementary distinguished square. -/
noncomputable def affineLineSquare : ElementaryDistinguishedSquare base :=
  ElementaryDistinguishedSquare.ofPointwise j p existsUnique_p_eq isIso_residueFieldMap_p

end TauCeti.AlgebraicGeometry.DistinguishedSquareAffineLineExample
