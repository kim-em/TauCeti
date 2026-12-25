/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ChangeOfSigns
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The change of signs permutes the orbits of marked triples

Let $`E` be a number field, $`X` a set with an action of $`\operatorname{GL}_n(\mathbb{A}_f)`
(typically the cosets $`\operatorname{GL}_n(\mathbb{A}_f) / K` of a subgroup $`K`) and $`Z` a set of
marks. A _marked triple_ $`(q, y, \mu)` consists of a point $`q \in X`, a matrix
$`y \in \operatorname{GL}_n(E)` and a mark $`\mu \in Z`; the group $`\operatorname{GL}_n(E)` acts on
them by $`z \cdot (q, y, \mu) = (z q, z y z^{-1}, \mu)`, through the diagonal embedding
$`\operatorname{GL}_n(E) \to \operatorname{GL}_n(\mathbb{A}_f)` on the point.

Moving the point of every triple by a frame $`V \mu y \in \operatorname{GL}_n(\mathbb{A}_f)` is
compatible with this action as soon as the frames of conjugate matrices are conjugate, and then
permutes the orbits. For a CM field $`E` the frames of the change of signs
({name}`Matrix.exists_hasSignType_mul_iff_hasSignType_mul_and_commute`) depend only on the
characteristic polynomial, so they have this property: for every family of signs $`\eta \mu` of
product $`1`, the change of signs by $`\eta \mu` on the triples of mark $`\mu` is a permutation of
the $`\operatorname{GL}_n(E)`-orbits of marked triples.

## Main definitions

* {forward}`TauCeti.MarkedTriple` of $`n`, $`E`, $`X` and $`Z`: the marked triples, with their
  action of $`\operatorname{GL}(n, E)`.
* {forward}`TauCeti.MarkedTriple.moveFrame` applied to $`V`: the permutation
  $`(q, y, \mu) \mapsto (V \mu y \cdot q, y, \mu)`.
* {forward}`TauCeti.MarkedTriple.moveFrameOrbits` applied to $`V` and a proof that the frames $`V`
  are compatible with conjugation: the permutation it induces on the orbits.

## Main results

* {forward}`TauCeti.MarkedTriple.moveFrame_smul`: {forward}`TauCeti.MarkedTriple.moveFrame` applied
  to $`V` is equivariant.
* {forward}`TauCeti.MarkedTriple.exists_perm_hasSignType_mul_iff`: *the change of signs permutes the
  orbits of marked triples*.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
[src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData] and
[src/Lib/Adelic/TraceFormula/ChangingSigns.lean][ChangingSigns], declarations the source's structure
of marked triples, MarkedTriple in the namespace New.Variety and the source's change-of-signs
theorem, in the namespace New.Variety.

[HeckeData]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/HeckeTower/HeckeData.lean
[ChangingSigns]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/TraceFormula/ChangingSigns.lean
-/

public section

open Polynomial Matrix NumberField NumberField.InfinitePlace
open scoped NumberField.AdeleRing

namespace TauCeti

variable (n : Type*) [Fintype n] [DecidableEq n] (E : Type*) [Field E] (X Z : Type*)

/-- A *marked triple* $`(q, y, \mu)`: a point $`q` of a set {name}`X` with an action of
$`\operatorname{GL}_n(\mathbb{A}_f)` (typically a coset $`xK` of
$`\operatorname{GL}_n(\mathbb{A}_f) / K`), a matrix $`y \in \operatorname{GL}_n(E)` and a mark
$`\mu \in Z`. The group $`\operatorname{GL}_n(E)` acts by
$`z \cdot (q, y, \mu) = (z q, z y z^{-1}, \mu)`. -/
@[ext]
structure MarkedTriple where
  /-- The point $`q`, on which $`\operatorname{GL}_n(E)` acts through
  $`\operatorname{GL}_n(E) \to \operatorname{GL}_n(\mathbb{A}_f)`. -/
  pt : X
  /-- The matrix $`y`, on which $`\operatorname{GL}_n(E)` acts by conjugation. -/
  elt : GL n E
  /-- The mark $`\mu`, fixed by $`\operatorname{GL}_n(E)`. -/
  mark : Z

namespace MarkedTriple

variable {n E X Z} [NumberField E] [MulAction (GL n 𝔸ᶠ[E]) X]

/-- $`\operatorname{GL}_n(E)` acts on marked triples by
$`z \cdot (q, y, \mu) = (z q, z y z^{-1}, \mu)`. -/
noncomputable instance : SMul (GL n E) (MarkedTriple n E X Z) where
  smul z t := ⟨GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z • t.pt, z * t.elt * z⁻¹, t.mark⟩

@[simp]
theorem smul_pt (z : GL n E) (t : MarkedTriple n E X Z) :
    (z • t).pt = GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z • t.pt :=
  (rfl)

@[simp]
theorem smul_elt (z : GL n E) (t : MarkedTriple n E X Z) : (z • t).elt = z * t.elt * z⁻¹ :=
  (rfl)

@[simp]
theorem smul_mark (z : GL n E) (t : MarkedTriple n E X Z) : (z • t).mark = t.mark :=
  (rfl)

noncomputable instance : MulAction (GL n E) (MarkedTriple n E X Z) where
  one_smul t := by ext <;> simp
  mul_smul a b t := by ext <;> simp [mul_smul, mul_assoc]

/-- *Moving the points by frames*: the permutation $`(q, y, \mu) \mapsto (V \mu y \cdot q, y, \mu)`
of the marked triples, for frames $`V \mu y \in \operatorname{GL}_n(\mathbb{A}_f)` depending on the
matrix and the mark. -/
noncomputable def moveFrame (V : Z → GL n E → GL n 𝔸ᶠ[E]) : Equiv.Perm (MarkedTriple n E X Z) where
  toFun t := ⟨V t.mark t.elt • t.pt, t.elt, t.mark⟩
  invFun t := ⟨(V t.mark t.elt)⁻¹ • t.pt, t.elt, t.mark⟩
  left_inv t := by simp
  right_inv t := by simp

@[simp]
theorem moveFrame_pt (V : Z → GL n E → GL n 𝔸ᶠ[E]) (t : MarkedTriple n E X Z) :
    (moveFrame V t).pt = V t.mark t.elt • t.pt :=
  (rfl)

@[simp]
theorem moveFrame_elt (V : Z → GL n E → GL n 𝔸ᶠ[E]) (t : MarkedTriple n E X Z) :
    (moveFrame V t).elt = t.elt :=
  (rfl)

@[simp]
theorem moveFrame_mark (V : Z → GL n E → GL n 𝔸ᶠ[E]) (t : MarkedTriple n E X Z) :
    (moveFrame V t).mark = t.mark :=
  (rfl)

@[simp]
theorem moveFrame_symm_pt (V : Z → GL n E → GL n 𝔸ᶠ[E]) (t : MarkedTriple n E X Z) :
    ((moveFrame V).symm t).pt = (V t.mark t.elt)⁻¹ • t.pt :=
  (rfl)

@[simp]
theorem moveFrame_symm_elt (V : Z → GL n E → GL n 𝔸ᶠ[E]) (t : MarkedTriple n E X Z) :
    ((moveFrame V).symm t).elt = t.elt :=
  (rfl)

@[simp]
theorem moveFrame_symm_mark (V : Z → GL n E → GL n 𝔸ᶠ[E]) (t : MarkedTriple n E X Z) :
    ((moveFrame V).symm t).mark = t.mark :=
  (rfl)

/-- *Moving the points is equivariant* when the frames of conjugate matrices are conjugate: if
$`z V(\mu, y) = V(\mu, z y z^{-1}) z` for all rational {lean}`z`, then
{forward}`TauCeti.MarkedTriple.moveFrame` applied to $`V` commutes with the action of
$`\operatorname{GL}_n(E)`. -/
theorem moveFrame_smul {V : Z → GL n E → GL n 𝔸ᶠ[E]}
    (hV : ∀ μ (z y : GL n E),
      SemiconjBy (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z) (V μ y) (V μ (z * y * z⁻¹)))
    (z : GL n E) (t : MarkedTriple n E X Z) : moveFrame V (z • t) = z • moveFrame V t := by
  ext <;> simp [← mul_smul, (hV t.mark z t.elt).eq]

/-- *The orbit permutation of moving the points*: when the frames of conjugate matrices are
conjugate, {forward}`TauCeti.MarkedTriple.moveFrame` applied to $`V` induces a permutation of the
$`\operatorname{GL}_n(E)`-orbits of marked triples. -/
noncomputable def moveFrameOrbits (V : Z → GL n E → GL n 𝔸ᶠ[E])
    (hV : ∀ μ (z y : GL n E),
      SemiconjBy (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z) (V μ y) (V μ (z * y * z⁻¹))) :
    Equiv.Perm (MulAction.orbitRel.Quotient (GL n E) (MarkedTriple n E X Z)) :=
  MulAction.orbitRelQuotientCongr (MulEquiv.refl _) (moveFrame V) (moveFrame_smul hV)

@[simp]
theorem moveFrameOrbits_mk {V : Z → GL n E → GL n 𝔸ᶠ[E]}
    (hV : ∀ μ (z y : GL n E),
      SemiconjBy (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z) (V μ y) (V μ (z * y * z⁻¹)))
    (t : MarkedTriple n E X Z) :
    moveFrameOrbits V hV (Quotient.mk'' t) = Quotient.mk'' (moveFrame V t) :=
  MulAction.orbitRelQuotientCongr_mk _ _ _ t

@[simp]
theorem moveFrameOrbits_symm_mk {V : Z → GL n E → GL n 𝔸ᶠ[E]}
    (hV : ∀ μ (z y : GL n E),
      SemiconjBy (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z) (V μ y) (V μ (z * y * z⁻¹)))
    (t : MarkedTriple n E X Z) :
    (moveFrameOrbits V hV).symm (Quotient.mk'' t) = Quotient.mk'' ((moveFrame V).symm t) :=
  MulAction.orbitRelQuotientCongr_symm_mk _ _ _ t

/-- *The change of signs permutes the orbits of marked triples.* Let {lean}`E` be a CM field with a
CM type {lean}`Φ`, and $`\eta \mu` signs at the numbered complex roots, of product $`1` for every
mark $`\mu`. There is a permutation $`e` of the $`\operatorname{GL}_n(E)`-orbits of marked triples
such that for every $`y \in \operatorname{GL}_n(E)` and mark $`\mu` some
$`U \in \operatorname{GL}_n(\mathbb{A}_f)` satisfies: (a) for all $`\nu`, $`\varepsilon`, $`F` and
$`x`, the pair $`(y, x)` has type $`(\varepsilon \cdot \eta(\mu), \nu, F)` if and only if
$`(y, U x)` has type $`(\varepsilon, \nu, F)`; (b) $`U` commutes with the image of every
$`z \in \operatorname{GL}_n(E)` commuting with $`y`; (c) $`e` maps the orbit of $`(q, y, \mu)` to
that of $`(U q, y, \mu)`. -/
theorem exists_perm_hasSignType_mul_iff [IsCMField E] (Φ : CMType E)
    {η : Z → InfinitePlace E → n → SignType} (hη : ∀ μ, ∏ w, ∏ i, η μ w i = 1) :
    ∃ e : Equiv.Perm (MulAction.orbitRel.Quotient (GL n E) (MarkedTriple n E X Z)),
      ∀ (y : GL n E) (μ : Z), ∃ U : GL n 𝔸ᶠ[E],
        (∀ (ν : ℚ) (ε : InfinitePlace E → n → SignType) (F : Set (Matrix n n 𝔸ᶠ[E]))
          (x : GL n 𝔸ᶠ[E]), (y : Matrix n n E).HasSignType x Φ (ε * η μ) ν F ↔
            (y : Matrix n n E).HasSignType (U * x) Φ ε ν F) ∧
        (∀ z : GL n E, Commute y z →
          Commute (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z) U) ∧
        ∀ q : X, e (Quotient.mk'' ⟨q, y, μ⟩) = Quotient.mk'' ⟨U • q, y, μ⟩ := by
  -- One polynomial `g μ P` per mark and characteristic polynomial gives the frames `g μ P (y)`.
  choose g hg using fun (μ : Z) (P : E[X]) ↦
    exists_hasSignType_mul_iff_hasSignType_mul_and_commute P Φ (hη μ)
  choose U hU hsign _ using hg
  let V (μ : Z) (y : GL n E) : GL n 𝔸ᶠ[E] := U μ _ (y : Matrix n n E) rfl
  -- Frames that are polynomials in `y`, indexed by its characteristic polynomial, are
  -- compatible with conjugation.
  have hV (μ : Z) (z y : GL n E) :
      SemiconjBy (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z) (V μ y) (V μ (z * y * z⁻¹)) :=
    Units.ext <| by
      have hz : (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) z : Matrix n n 𝔸ᶠ[E]) =
          (z : Matrix n n E).map (algebraMap E 𝔸ᶠ[E]) := by
        ext
        simp
      rw [Units.val_mul, Units.val_mul, hU μ _ _ rfl, hU μ _ _ rfl, Units.val_mul, Units.val_mul,
        hz]
      exact semiconjBy_aeval_map_charpoly_units_conj _ (g μ) z y
  refine ⟨moveFrameOrbits V hV, fun y μ ↦ ⟨V μ y, hsign μ _ _ rfl, fun z hz ↦ ?_, fun q ↦ ?_⟩⟩
  · -- For `z` commuting with `y`, the compatibility with conjugation is commutation.
    have h := hV μ z y
    rw [← hz.eq, mul_inv_cancel_right] at h
    exact h
  · -- `moveFrame V (q, y, μ)` is the triple `(V μ y • q, y, μ)` by definition.
    exact moveFrameOrbits_mk hV _

end MarkedTriple

end TauCeti
