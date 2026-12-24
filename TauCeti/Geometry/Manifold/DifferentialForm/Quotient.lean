/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Instances.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Descending invariant forms to quotient manifolds

Let a group $`G` act freely and properly discontinuously by $`C^n` maps on a $`C^n` manifold $`M`,
with $`n \ne 0`. The orbit projection $`q : M \to M / G` is then a surjective $`C^n` local
diffeomorphism ({name}`TauCeti.isLocalDiffeomorph_quotientMk`). A form $`\alpha` on $`M` that is
invariant under every element of $`G` descends to the orbit space: there is exactly one form
$`\beta` on $`M / G` with $`q^* \beta = \alpha`. At the orbit of $`x` it is $`\alpha_x` read through
the inverse of the derivative of $`q` at $`x`; invariance makes this independent of the
representative.

The descended form {forward}`TauCeti.RoughForm.descend` of $`\alpha` under $`G` is defined for any
form, through a chosen representative of each orbit. An invariant form is basic for the orbit
projection ({forward}`TauCeti.RoughForm.isBasic_quotientMk`), so
{forward}`TauCeti.RoughForm.mpullback_quotientMk_descend` shows that its descent pulls back to
$`\alpha`, with the values given by {forward}`TauCeti.RoughForm.descend_apply_mfderiv`. For a smooth
action, the descent of an invariant smooth form is smooth, which gives
{forward}`TauCeti.SmoothForm.descend`. It is the unique form pulling back to $`\alpha`, it commutes
with the exterior derivative, and it is closed exactly when $`\alpha` is.

This is how forms are put on quotients of covering spaces, such as the mapping torus of a
diffeomorphism, whose forms are the forms on $`\mathbb{R} \times M` invariant under the deck group.
Every statement has a version for an additive group acting additively, such as a lattice acting by
translations, with orbit space {name}`AddAction.orbitRel.Quotient` of $`G` acting on $`M`
({forward}`TauCeti.SmoothForm.addDescend`, {forward}`TauCeti.SmoothForm.eq_addDescend_iff`).

## Main definitions

* {forward}`TauCeti.RoughForm.descend`: the descent of a form $`\alpha` on $`M` to the orbit space
  of $`G`.
* {forward}`TauCeti.SmoothForm.descend`: the descent of a $`G`-invariant smooth form, as a smooth
  form.

## Main results

* {forward}`TauCeti.RoughForm.isBasic_quotientMk`: an invariant form is basic for the orbit
  projection.
* {forward}`TauCeti.RoughForm.mpullback_quotientMk_descend`: an invariant form is the pullback of
  its descent along the orbit projection.
* {forward}`TauCeti.SmoothForm.eq_descend_iff`: the descent is the unique form pulling back to
  $`\alpha`.
* {forward}`TauCeti.SmoothForm.mextDerivₗ_descend`: the exterior derivative of the descent of
  $`\alpha` is the descent of the exterior derivative of $`\alpha`.
* {forward}`TauCeti.SmoothForm.isClosed_descend_iff`: the descent of $`\alpha` is closed exactly
  when $`\alpha` is.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions) and
  Chapter 14 (pullbacks of differential forms).
-/

public section

noncomputable section

open Bundle Set Filter
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
  {G : Type*} [Group G] [MulAction G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M]
  [LocallyCompactSpace M]

namespace RoughForm

variable (G) in
/-- The descent of a form {lean}`α` on {lean}`M` to the orbit space of {lean}`G`: the descent
{name}`TauCeti.RoughForm.descendedForm` along the orbit projection. At an orbit it is {lean}`α` at a
chosen representative, read through the inverse of the derivative of the orbit projection there.
When {lean}`α` is invariant under {lean}`G` this does not depend on the choice of representatives,
and the descent pulls back to {lean}`α` along the orbit projection
({forward}`TauCeti.RoughForm.mpullback_quotientMk_descend`). -/
@[to_additive addDescend /-- The descent of a form {lean}`α` on {lean}`M` to the orbit space of an
additive group {lean}`G`: the descent {name}`TauCeti.RoughForm.descendedForm` along the orbit
projection. When {lean}`α` is invariant under {lean}`G` it pulls back to {lean}`α` along the orbit
projection ({forward}`TauCeti.RoughForm.mpullback_addQuotientMk_addDescend`). -/]
def descend (α : RoughForm I M F k) : RoughForm I (MulAction.orbitRel.Quotient G M) F k :=
  descendedForm I I (Quotient.mk (MulAction.orbitRel G M)) α

variable {n : WithTop ℕ∞} [IsManifold I n M] [ContMDiffConstSMul I n G M]

/-- A form invariant under {lean}`G` is basic for the orbit projection. -/
@[to_additive isBasic_addQuotientMk
/-- A form invariant under an additive group `G` is basic for the orbit projection. -/]
theorem isBasic_quotientMk (hn : n ≠ 0) {α : RoughForm I M F k}
    (hα : ∀ g : G, mpullback I I (g • ·) α = α) :
    IsBasic I (Quotient.mk (MulAction.orbitRel G M)) α :=
  (isLocalDiffeomorph_quotientMk (n := n)).isBasic_of_mpullback_eq hn (σ := fun g : G ↦ (g • ·))
    (fun g ↦ funext fun x ↦ Quotient.sound (MulAction.mem_orbit x g))
    (fun _ _ h ↦ Or.inr (MulAction.mem_orbit_iff.mp (Quotient.exact h.symm))) hα

/-- A form invariant under {lean}`G` is the pullback of its descent along the orbit projection. -/
@[to_additive mpullback_addQuotientMk_addDescend /-- A form invariant under an additive group
{lean}`G` is the pullback of its descent along the orbit projection. -/]
theorem mpullback_quotientMk_descend (hn : n ≠ 0) {α : RoughForm I M F k}
    (hα : ∀ g : G, mpullback I I (g • ·) α = α) :
    mpullback I I (Quotient.mk (MulAction.orbitRel G M)) (descend G α) = α :=
  (isBasic_quotientMk hn hα).mpullback_descendedForm fun x ↦
    .of_isInvertible ((isLocalDiffeomorph_quotientMk (n := n)).isInvertible_mfderiv hn x)

/-- The descent of a form {lean}`α` invariant under {lean}`G` evaluates on images under the
derivative of the orbit projection $`q` as {lean}`α`:
$`(\operatorname{descend}(G, \alpha))_{q(x)}(dq_x v_1, \ldots, dq_x v_k) = \alpha_x(v_1, \ldots, v_k)`.
-/
@[to_additive addDescend_apply_mfderiv /-- The descent of a form {lean}`α` invariant under an
additive group {lean}`G` evaluates on images under the derivative of the orbit projection $`q` as
{lean}`α`. -/]
theorem descend_apply_mfderiv (hn : n ≠ 0) {α : RoughForm I M F k}
    (hα : ∀ g : G, mpullback I I (g • ·) α = α) (x : M) (v : Fin k → TangentSpace I x) :
    descend G α (Quotient.mk (MulAction.orbitRel G M) x)
        (fun i ↦ mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x (v i)) = α x v :=
  (isBasic_quotientMk hn hα).descendedForm_apply_mfderiv
    (fun x ↦ .of_isInvertible ((isLocalDiffeomorph_quotientMk (n := n)).isInvertible_mfderiv hn x))
    x v

end RoughForm

namespace SmoothForm

variable [IsManifold I ∞ M] [ContMDiffConstSMul I ∞ G M]

omit [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M]
  [LocallyCompactSpace M] in
/-- A smooth form invariant under {lean}`G` is invariant as a rough form. -/
@[to_additive coe_addInvariant
/-- A smooth form invariant under an additive group `G` is invariant as a rough form. -/]
private theorem coe_invariant {α : SmoothForm I M F k}
    (hα : ∀ g : G, mpullback (g • ·) (contMDiff_const_smul g) α = α) (g : G) :
    TauCeti.mpullback (F := F) I I (g • ·) α.val = α.val := by
  rw [← coe_mpullback _ (contMDiff_const_smul g), hα g]

variable {α : SmoothForm I M F k}

/-- The descent of a smooth form {lean}`α` invariant under {lean}`G` to the orbit space of
{lean}`G`: the unique smooth form whose pullback along the orbit projection is {lean}`α`
({forward}`TauCeti.SmoothForm.eq_descend_iff`).
-/
@[to_additive addDescend /-- The descent of a smooth form {lean}`α` invariant under an additive
group {lean}`G` to the orbit space of {lean}`G`: the unique smooth form whose pullback along the
orbit projection is {lean}`α` ({forward}`TauCeti.SmoothForm.eq_addDescend_iff`). -/]
def descend (α : SmoothForm I M F k)
    (hα : ∀ g : G, mpullback (g • ·) (contMDiff_const_smul g) α = α) :
    SmoothForm I (MulAction.orbitRel.Quotient G M) F k :=
  ⟨RoughForm.descend G α.val, IsSmoothForm.mem_smoothBundleForms <|
    ((isLocalDiffeomorph_quotientMk (n := ∞)).isSmoothForm_mpullback_iff (m := ∞)
      Quotient.mk_surjective (by simp)).mp <| by
      rw [RoughForm.mpullback_quotientMk_descend (n := ∞) (by simp) (coe_invariant hα)]
      exact α.isSmoothForm⟩

variable {hα : ∀ g : G, mpullback (g • ·) (contMDiff_const_smul g) α = α}

/-- The underlying rough form of the descent of a smooth form is its rough descent. -/
@[to_additive (attr := simp) coe_addDescend
/-- The underlying rough form of the additive descent of a smooth form is its rough descent. -/]
theorem coe_descend : (descend α hα).val = RoughForm.descend G α.val := (rfl)

/-- An invariant smooth form is the pullback of its descent along the orbit projection. -/
@[to_additive (attr := simp) mpullback_addQuotientMk_addDescend /-- A smooth form invariant under an
additive group is the pullback of its descent along the orbit projection. -/]
theorem mpullback_quotientMk_descend :
    mpullback (Quotient.mk (MulAction.orbitRel G M)) isLocalDiffeomorph_quotientMk.contMDiff
      (descend α hα) = α :=
  Subtype.ext <| (coe_mpullback _ _ _).trans <|
    RoughForm.mpullback_quotientMk_descend (n := ∞) (by simp) (coe_invariant hα)

/-- Pullback of smooth forms along the orbit projection is injective. -/
@[to_additive mpullback_addQuotientMk_injective /-- Pullback of smooth forms along the orbit
projection of an additive group action is injective. -/]
theorem mpullback_quotientMk_injective :
    Function.Injective (mpullback (F := F) (k := k)
      (Quotient.mk (MulAction.orbitRel G M)) (isLocalDiffeomorph_quotientMk (I := I)).contMDiff) :=
  mpullback_injective_of_surjective _ Quotient.mk_surjective fun x ↦
    ((isLocalDiffeomorph_quotientMk (n := ∞)).isInvertible_mfderiv (by simp) x).surjective

/-- The descent of an invariant smooth form {lean}`α` is the unique smooth form on the orbit space
whose pullback along the orbit projection is {lean}`α`. -/
@[to_additive eq_addDescend_iff /-- The descent of a smooth form {lean}`α` invariant under an
additive group is the unique smooth form on the orbit space whose pullback along the orbit
projection is {lean}`α`. -/]
theorem eq_descend_iff {β : SmoothForm I (MulAction.orbitRel.Quotient G M) F k} :
    β = descend α hα ↔
      mpullback (Quotient.mk (MulAction.orbitRel G M)) isLocalDiffeomorph_quotientMk.contMDiff β =
        α :=
  ⟨fun h ↦ h ▸ mpullback_quotientMk_descend, fun h ↦
    mpullback_quotientMk_injective (h.trans mpullback_quotientMk_descend.symm)⟩

/-- The exterior derivative of the descent of an invariant smooth form is the descent of its
exterior derivative. -/
@[to_additive mextDerivₗ_addDescend /-- The exterior derivative of the descent of a smooth form
invariant under an additive group is the descent of its exterior derivative. -/]
theorem mextDerivₗ_descend :
    mextDerivₗ I k (descend α hα) = descend (mextDerivₗ I k α)
      (fun g ↦ by rw [← mextDerivₗ_mpullback, hα g]) := by
  rw [eq_descend_iff, ← mextDerivₗ_mpullback, mpullback_quotientMk_descend]

/-- The descent of an invariant smooth form is closed exactly when the form is closed. -/
@[to_additive (attr := simp) isClosed_addDescend_iff /-- The descent of a smooth form invariant
under an additive group is closed exactly when the form is closed. -/]
theorem isClosed_descend_iff : (descend α hα).IsClosed ↔ α.IsClosed := by
  rw [← (isLocalDiffeomorph_quotientMk (n := ∞)).isClosed_mpullback_iff Quotient.mk_surjective]
  exact iff_of_eq (congrArg IsClosed mpullback_quotientMk_descend)

end SmoothForm

end TauCeti
