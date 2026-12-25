/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.NeatPoint
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LevelArithmetic
import TauCeti.Algebra.AlgebraicGroup.Representation.UnipotentPoint.Naturality
import scripts.DocRoles

set_option doc.verso true

/-!
# Neat levels

Let $`R` be a Dedekind domain with fraction field $`K`, let $`G = \operatorname{Spec} H` be an
affine group over $`K` and let $`L` be a field over $`K`, in the intended use $`\mathbb{C}` through
an embedding $`K \to \mathbb{C}`, or an algebraic closure of $`K`. A level
$`U \le G(\mathbb{A}_{K,f})` is *neat* ({forward}`TauCeti.AdelicPoints.IsNeatLevel`) when every
arithmetic group $`\Gamma_{x,U} = G(K) \cap x U x^{-1}` of the level
({name}`TauCeti.AdelicPoints.levelArithmetic`) consists of neat points
({name}`TauCeti.HopfAlgebra.IsNeatPoint`) over $`L`: on every finite-dimensional representation of
$`G`, the eigenvalues in $`L` of each $`\gamma \in \Gamma_{x,U}` generate a torsion-free subgroup of
$`L^x`. All $`x \in G(\mathbb{A}_{K,f})` are quantified over, not just $`x = 1`, so that the part of
the level quotient $`G(K)\backslash G(\mathbb{A}_K)/K_\infty U` over every double coset $`G(K) x U`
is a quotient by a neat group.

Neatness passes to smaller levels ({forward}`TauCeti.AdelicPoints.IsNeatLevel.mono`) and to
conjugate levels ({forward}`TauCeti.AdelicPoints.isNeatLevel_map_conj_iff`), since conjugating the
level only moves $`x`. Over an algebraically closed field of characteristic zero and for $`G` of
finite type, a neat point of finite order is the identity, so the arithmetic groups of a neat level
are torsion free ({forward}`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`), the property for
which neat levels are introduced. For a group all of whose rational points are unipotent, such as
$`\mathbb{G}_a`, every level is neat
({forward}`TauCeti.AdelicPoints.isNeatLevel_of_forall_isUnipotentPoint`).

## Main declarations

* {forward}`TauCeti.AdelicPoints.IsNeatLevel`: every $`\Gamma_{x,U}` consists of neat points.
* {forward}`TauCeti.AdelicPoints.IsNeatLevel.mono`: a subgroup of a neat level is a neat level.
* {forward}`TauCeti.AdelicPoints.isNeatLevel_map_conj_iff`: a conjugate $`y U y^{-1}` is a neat
  level exactly when $`U` is.
* {forward}`TauCeti.AdelicPoints.IsNeatLevel.eq_one_of_isOfFinOrder`,
  {forward}`TauCeti.AdelicPoints.IsNeatLevel.isMulTorsionFree`: the arithmetic groups of a neat
  level are torsion free.
* {forward}`TauCeti.AdelicPoints.isNeatLevel_of_forall_isUnipotentPoint`: every level of a group
  with only unipotent rational points is neat.

## References

* A. Borel, _Introduction aux groupes arithmétiques_, §17.1.
* J. S. Milne, _Introduction to Shimura varieties_, revision of 16 September 2017, §3, p. 34 and
  §5, p. 58.
-/

public section

namespace TauCeti.AdelicPoints

open TauCeti.HopfAlgebra

section Semiring

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H] (L : Type*) [Field L] [Algebra K L]

/-- A level $`U \le G(\mathbb{A}_{K,f})` is *neat* over the field {lean}`L` when, for every finite
adelic point $`x`, every rational point of $`\Gamma_{x,U} = G(K) \cap x U x^{-1}` is a neat point
over {lean}`L`: its eigenvalues in {lean}`L` on every finite-dimensional representation generate a
torsion-free subgroup of $`L^x`. -/
def IsNeatLevel (U : Subgroup (FiniteAdelicPoints R K H)) : Prop :=
  ∀ x : FiniteAdelicPoints R K H, ∀ γ ∈ levelArithmetic x U,
    IsNeatPoint (AlgHom.mapValue (Algebra.ofId K L) γ)

variable {L}

/-- Unfolding {name}`TauCeti.AdelicPoints.IsNeatLevel`. -/
theorem isNeatLevel_iff {U : Subgroup (FiniteAdelicPoints R K H)} :
    IsNeatLevel L U ↔ ∀ x : FiniteAdelicPoints R K H, ∀ γ ∈ levelArithmetic x U,
      IsNeatPoint (AlgHom.mapValue (Algebra.ofId K L) γ) :=
  Iff.rfl

/-- *Smaller levels of a neat level are neat.* No compactness or openness of {lean}`U'` is needed.
-/
theorem IsNeatLevel.mono {U U' : Subgroup (FiniteAdelicPoints R K H)} (hU : IsNeatLevel L U)
    (h : U' ≤ U) : IsNeatLevel L U' :=
  fun x γ hγ ↦ hU x γ (levelArithmetic_mono x h hγ)

/-- *Conjugates of neat levels are neat.* $`y U y^{-1}` is a neat level exactly when {lean}`U` is,
since $`\Gamma_{x, yUy^{-1}} = \Gamma_{xy,U}`. -/
@[simp]
theorem isNeatLevel_map_conj_iff (y : FiniteAdelicPoints R K H)
    {U : Subgroup (FiniteAdelicPoints R K H)} :
    IsNeatLevel L (U.map (MulAut.conj y : FiniteAdelicPoints R K H →* FiniteAdelicPoints R K H)) ↔
      IsNeatLevel L U := by
  refine ⟨fun h x γ hγ ↦ ?_, fun h x γ hγ ↦ ?_⟩
  · rw [← inv_mul_cancel_right x y, ← levelArithmetic_map_conj] at hγ
    exact h _ γ hγ
  · rw [levelArithmetic_map_conj] at hγ
    exact h _ γ hγ

/-- *Levels of unipotent groups are neat.* If every rational point of $`G` is unipotent, as for
the additive group, then every level is neat over every field: unipotent points have the single
eigenvalue $`1`. -/
theorem isNeatLevel_of_forall_isUnipotentPoint
    (hG : ∀ γ : WithConv (H →ₐ[K] K), IsUnipotentPoint γ)
    (U : Subgroup (FiniteAdelicPoints R K H)) : IsNeatLevel L U :=
  fun _ γ _ ↦ ((hG γ).mapValue (Algebra.ofId K L)).isNeatPoint

end Semiring

section Torsion

universe u

variable {R : Type*} {K H : Type u} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [CommRing H] [HopfAlgebra K H] [Algebra.FiniteType K H]
  {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [CharZero L]

/-- *The arithmetic groups of a neat level are torsion free*, elementwise: over an algebraically
closed field of characteristic zero, an element of finite order of some $`\Gamma_{x,U}` is the
identity. -/
theorem IsNeatLevel.eq_one_of_isOfFinOrder {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : IsNeatLevel L U) {x : FiniteAdelicPoints R K H} {γ : WithConv (H →ₐ[K] K)}
    (hγ : γ ∈ levelArithmetic x U) (hfin : IsOfFinOrder γ) : γ = 1 := by
  refine AlgHom.mapValue_injective (Algebra.ofId K L).toRingHom.injective ?_
  rw [map_one]
  exact (hU x γ hγ).eq_one_of_isOfFinOrder ((AlgHom.mapValue _).isOfFinOrder hfin)

/-- *The arithmetic groups of a neat level are torsion free*: over an algebraically closed field of
characteristic zero, every $`\Gamma_{x,U}` of a neat level {lean}`U` is a torsion-free group. -/
theorem IsNeatLevel.isMulTorsionFree {U : Subgroup (FiniteAdelicPoints R K H)}
    (hU : IsNeatLevel L U) (x : FiniteAdelicPoints R K H) :
    IsMulTorsionFree (levelArithmetic x U) := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro γ hγ hfin
  exact hγ (Subtype.ext (hU.eq_one_of_isOfFinOrder γ.property
    ((levelArithmetic x U).subtype.isOfFinOrder hfin)))

end Torsion

end TauCeti.AdelicPoints
