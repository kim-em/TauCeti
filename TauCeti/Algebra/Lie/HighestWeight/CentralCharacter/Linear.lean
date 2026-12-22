/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.DotOrbit
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Translation
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic
public import TauCeti.RepresentationTheory.SymmetricAlgebra.FiniteType
-- Non-public: an element of `S(H)` is determined by its values over the infinite field `K`, used
-- only in the comparison with the invariants of the coroot representation.
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation
import scripts.DocRoles

set_option doc.verso true

/-!
# The linear Harish-Chandra projection and the Weyl invariants

Let $`L` be a finite-dimensional Lie algebra with non-degenerate Killing form over a field $`K` of
characteristic zero, $`H` a splitting Cartan subalgebra and $`b` a base of its root system, with
Weyl vector $`\rho`. The Harish-Chandra projection {name}`TauCeti.hcProjection`, a $`K`-algebra
homomorphism $`Z(U(L)) \to S(H)` depending on $`b`, reads the central character
$`\chi_\lambda` as the polynomial function $`\lambda \mapsto \chi_\lambda(z)` on the weights, and
these functions are invariant under the *dot action* $`w \cdot \lambda = w(\lambda + \rho) - \rho`
of the Weyl group ({name}`TauCeti.hcProjection_mem_dotInvariants`). This file passes to the
*linear* normalization, in which the invariance is under the ordinary linear action of the Weyl
group on the weights.

The passage is translation by $`-\rho`, {name}`SymmetricAlgebra.translation`, the automorphism of
$`S(H)` with $`(\operatorname{translation}(\mu, p))(\lambda) = p(\lambda + \mu)`. Since
$`w \cdot (\lambda - \rho) = w\,\lambda - \rho`, translation by $`-\rho` carries the dot-invariants
$`S(H)^{W\cdot}` ({name}`TauCeti.dotInvariants`) onto the linear invariants $`S(H)^W`
({forward}`TauCeti.linearInvariants`), the polynomial functions $`p` with
$`p(w\,\lambda) = p(\lambda)`; this is {forward}`TauCeti.dotInvariantsEquivLinearInvariants`. Like
the dot-invariants, $`S(H)^W` is defined by evaluation at the weights; since the action is now
linear, it is also the invariant subalgebra of the action of the Weyl group on $`H`, the coroot
space ({forward}`TauCeti.linearInvariants_eq_symmetricAlgebraInvariants`). The *linear
Harish-Chandra projection*

$`\operatorname{hcProjectionLinear}(b) = \operatorname{translation}(-\rho) \circ \operatorname{hcProjection}(b)`,
a $`K`-algebra homomorphism from $`Z(U(L))` to $`S(H)`

therefore lands in $`S(H)^W`, and the central character is its value at the $`\rho`-shifted weight:

$`\chi_\lambda(z) = (\operatorname{hcProjection}(b, z))(\lambda) = (\operatorname{hcProjectionLinear}(b, z))(\lambda + \rho)`.

These two equations fix the sign of the shift. The linear normalization is the one in which the
Harish-Chandra isomorphism $`Z(U(L)) \simeq S(H)^W` is compared with the Chevalley restriction
theorem for $`S(L)^L`: there the Weyl group acts linearly, so this is the form in which the two are
matched. Over an algebraically closed field the projection is onto the Weyl invariants
({name (scope := "TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Surjective")}`TauCeti.range_hcProjectionLinear`).

## Main definitions

* {forward}`TauCeti.linearInvariants` $`H`: the Weyl invariants $`S(H)^W`, the elements $`p` of
  $`S(H)` with $`p(w\,\lambda) = p(\lambda)` for every Weyl group element $`w` and weight
  $`\lambda`.
* {forward}`TauCeti.dotInvariantsEquivLinearInvariants` $`b`: translation by $`-\rho`, as an algebra
  isomorphism from the dot-invariants onto the Weyl invariants.
* {forward}`TauCeti.hcProjectionLinear` $`b`: the linear Harish-Chandra projection a $`K`-algebra
  homomorphism from $`Z(U(L))` to $`S(H)`, the Harish-Chandra projection followed by translation by
  $`-\rho`.

## Main results

* {forward}`TauCeti.linearInvariants_eq_symmetricAlgebraInvariants`: the Weyl invariants are the
  invariants of the coroot representation {name}`RootPairing.weylGroupCorootRep` on $`H`.
* {forward}`TauCeti.isHomogeneous_linearInvariants`: every homogeneous component of a Weyl invariant
  is a Weyl invariant.
* {forward}`TauCeti.isIntegral_linearInvariants`: $`S(H)` is integral over the Weyl invariants
  $`S(H)^W`.
* {forward}`TauCeti.translation_neg_weylVector_mem_linearInvariants_iff`: translation by $`-\rho`
  takes an element of $`S(H)` to a Weyl invariant exactly when the element is dot-invariant.
* {forward}`TauCeti.lift_hcProjectionLinear` and
  {forward}`TauCeti.lift_add_weylVector_hcProjectionLinear`: the value of the linear projection at
  $`\lambda` is the central character of $`\lambda - \rho`; equivalently, $`\chi_\lambda(z)` is its
  value at $`\lambda + \rho`.
* {forward}`TauCeti.hcProjectionLinear_mem_linearInvariants`: the linear projection takes values in
  the Weyl invariants.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §23.3, where
  the Harish-Chandra homomorphism is the projection followed by the translation by $`-\rho`.
* J. E. Humphreys, _Representations of Semisimple Lie Algebras in the BGG Category $`O`_, Chapter 1,
  on Harish-Chandra's theorem.
-/

public section

namespace TauCeti

open LieAlgebra LieModule Module _root_.SymmetricAlgebra TauCeti.SymmetricAlgebra

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

local notation "U" => _root_.UniversalEnvelopingAlgebra K

/-! ### The Weyl invariants -/

variable (H) in
/-- *The Weyl invariants* $`S(H)^W`: the elements $`p` of the symmetric algebra $`S(H)`, read as
polynomial functions on the weights $`H^*`, with $`p(w\,\mathrm{lam}) = p(\mathrm{lam})` for every
Weyl group element $`w` and every weight $`\mathrm{lam}`, where $`w\,\mathrm{lam}` is the linear
action. -/
noncomputable def linearInvariants : Subalgebra K (_root_.SymmetricAlgebra K H) where
  carrier := {p | ∀ (w : (IsKilling.rootSystem H).weylGroup) (lam : Dual K H),
    _root_.SymmetricAlgebra.lift (w • lam) p = _root_.SymmetricAlgebra.lift lam p}
  mul_mem' hp hq w lam := by simp only [map_mul, hp w lam, hq w lam]
  add_mem' hp hq w lam := by simp only [map_add, hp w lam, hq w lam]
  algebraMap_mem' r w lam := by simp only [AlgHom.commutes]

/-- Membership in the Weyl invariants: $`p(w\,\mathrm{lam}) = p(\mathrm{lam})` for every Weyl group
element $`w` and every weight $`\mathrm{lam}`. -/
@[simp]
theorem mem_linearInvariants_iff {p : _root_.SymmetricAlgebra K H} :
    p ∈ linearInvariants H ↔ ∀ (w : (IsKilling.rootSystem H).weylGroup) (lam : Dual K H),
      _root_.SymmetricAlgebra.lift (w • lam) p = _root_.SymmetricAlgebra.lift lam p :=
  Iff.rfl

/-! ### Comparison with the invariants of the coroot representation -/

/-- The linear action of a Weyl group element {lean}`w` on a weight is the transpose of the action
of its opposite on {lean}`H`, the coroot space of the root system:
$`(w\,\mathrm{lam})(h) = \mathrm{lam}(w\,h)`. The two actions are Mathlib's actions of the
automorphisms of a root pairing, through {name (full := RootPairing.Equiv.weightEquiv)}`weightEquiv`
on weights and {name (full := RootPairing.Equiv.coweightEquiv)}`coweightEquiv` on coweights, so this
is their transposition law {name}`RootPairing.Equiv.toLinearMap_weightEquiv`, read through the
defining equations of those actions and the evaluation pairing of
{lean}`LieAlgebra.IsKilling.rootSystem H` (Mathlib states no separate lemma unfolding either
action). -/
private theorem smul_apply_eq_apply_op_smul (w : (IsKilling.rootSystem H).weylGroup)
    (lam : Dual K H) (h : H) :
    (w • lam) h = lam ((⟨MulOpposite.op (w : (IsKilling.rootSystem H).Aut), w.property⟩ :
      (IsKilling.rootSystem H).weylGroup.op) • h) :=
  RootPairing.Equiv.toLinearMap_weightEquiv (w : (IsKilling.rootSystem H).Aut) lam h

/-- *The Weyl invariants are the invariants of the coroot representation*: $`S(H)^W`, defined by
evaluation at the weights, is the invariant subalgebra of $`S(H)` under the representation
{name}`RootPairing.weylGroupCorootRep` of the Weyl group on {lean}`H`. In particular it inherits the
invariant-theoretic API of {name}`Representation.symmetricAlgebraInvariants`, such as its
homogeneity. -/
theorem linearInvariants_eq_symmetricAlgebraInvariants :
    linearInvariants H =
      (IsKilling.rootSystem H).weylGroupCorootRep.symmetricAlgebraInvariants := by
  -- evaluating the coroot translate by `w` at `lam` is evaluating at the weight translate `w lam`
  have key (w : (IsKilling.rootSystem H).weylGroup) (lam : Dual K H)
      (p : _root_.SymmetricAlgebra K H) :
      _root_.SymmetricAlgebra.lift lam
          ((IsKilling.rootSystem H).weylGroupCorootRep.symmetricAlgebra
            ⟨MulOpposite.op (w : (IsKilling.rootSystem H).Aut), w.property⟩ p) =
        _root_.SymmetricAlgebra.lift (w • lam) p := by
    rw [Representation.symmetricAlgebra_apply, ← AlgHom.comp_apply]
    congr 1
    refine _root_.SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ ?_
    simp [RootPairing.weylGroupCorootRep, smul_apply_eq_apply_op_smul]
  ext p
  rw [mem_linearInvariants_iff, Representation.mem_symmetricAlgebraInvariants]
  refine ⟨fun hp g ↦ ?_, fun hp w lam ↦ ?_⟩
  · obtain ⟨g, hg⟩ := g
    exact eq_of_forall_lift_apply_eq fun lam ↦ (key ⟨g.unop, hg⟩ lam p).trans (hp _ lam)
  · rw [← key, hp]

/-- *The Weyl invariants are homogeneous*: every homogeneous component of a Weyl invariant is a
Weyl invariant, since the Weyl group acts on $`S(H)` by graded automorphisms. -/
theorem isHomogeneous_linearInvariants :
    DirectSum.SetLike.IsHomogeneous (homogeneousSubmodule K H) (linearInvariants H) :=
  linearInvariants_eq_symmetricAlgebraInvariants (H := H) ▸
    Representation.isHomogeneous_symmetricAlgebraInvariants _

/-- $`S(H)` is integral over the Weyl invariants $`S(H)^W`: it is a finite module over them. -/
instance isIntegral_linearInvariants :
    Algebra.IsIntegral (linearInvariants H) (_root_.SymmetricAlgebra K H) := by
  have : Finite (IsKilling.rootSystem H).weylGroup :=
    RootPairing.finite_weylGroup (IsKilling.rootSystem H)
  have : Finite (IsKilling.rootSystem H).weylGroup.op := Finite.of_equiv _ (Subgroup.equivOp _)
  rw [linearInvariants_eq_symmetricAlgebraInvariants]
  infer_instance

/-! ### From dot-invariants to Weyl invariants -/

variable (b : (IsKilling.rootSystem H).Base)

/-- *Translation by $`-\rho` turns dot-invariance into Weyl invariance*:
$`\operatorname{translation}(-\rho, p)` is a Weyl invariant exactly when {lean}`p` is dot-invariant.
The reason is the identity $`w \cdot (\mathrm{lam} - \rho) = w\,\mathrm{lam} - \rho`. -/
theorem translation_neg_weylVector_mem_linearInvariants_iff {p : _root_.SymmetricAlgebra K H} :
    translation (-weylVector (IsKilling.rootSystem H) b) p ∈ linearInvariants H ↔
      p ∈ dotInvariants b := by
  simp only [mem_linearInvariants_iff, mem_dotInvariants_iff, lift_translation,
    Algebra.linearMap_self, LinearMap.id_comp, ← sub_eq_add_neg]
  refine ⟨fun h w lam ↦ ?_, fun h w lam ↦ ?_⟩
  · simpa [dotAction_def] using h w (lam + weylVector (IsKilling.rootSystem H) b)
  · simpa [dotAction_def] using h w (lam - weylVector (IsKilling.rootSystem H) b)

/-- Translation by $`-\rho` carries the dot-invariants onto the Weyl invariants. -/
theorem map_translation_neg_weylVector_dotInvariants :
    (dotInvariants b).map
        (translation (-weylVector (IsKilling.rootSystem H) b) :
          _root_.SymmetricAlgebra K H →ₐ[K] _root_.SymmetricAlgebra K H) =
      linearInvariants H := by
  ext q
  refine ⟨?_, fun hq ↦ ⟨(translation (-weylVector (IsKilling.rootSystem H) b)).symm q, ?_, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    exact (translation_neg_weylVector_mem_linearInvariants_iff b).2 hp
  · exact (translation_neg_weylVector_mem_linearInvariants_iff b).1 <| by
      rwa [AlgEquiv.apply_symm_apply]
  · exact AlgEquiv.apply_symm_apply _ q

/-- *The dot-invariants are isomorphic to the Weyl invariants*, by translation by $`-\rho`:
$`p \mapsto (\mathrm{lam} \mapsto p(\mathrm{lam} - \rho))`. -/
noncomputable def dotInvariantsEquivLinearInvariants :
    dotInvariants b ≃ₐ[K] linearInvariants H :=
  ((translation (-weylVector (IsKilling.rootSystem H) b)).subalgebraMap (dotInvariants b)).trans
    (Subalgebra.equivOfEq _ _ (map_translation_neg_weylVector_dotInvariants b))

/-- The isomorphism from the dot-invariants to the Weyl invariants is translation by $`-\rho`. -/
@[simp]
theorem coe_dotInvariantsEquivLinearInvariants_apply (p : dotInvariants b) :
    (dotInvariantsEquivLinearInvariants b p : _root_.SymmetricAlgebra K H) =
      translation (-weylVector (IsKilling.rootSystem H) b) p :=
  (rfl)

/-- The inverse isomorphism, from the Weyl invariants to the dot-invariants, is translation by
$`\rho`. -/
@[simp]
theorem coe_dotInvariantsEquivLinearInvariants_symm_apply (q : linearInvariants H) :
    ((dotInvariantsEquivLinearInvariants b).symm q : _root_.SymmetricAlgebra K H) =
      translation (weylVector (IsKilling.rootSystem H) b) q := by
  have h := congrArg Subtype.val ((dotInvariantsEquivLinearInvariants b).apply_symm_apply q)
  rw [coe_dotInvariantsEquivLinearInvariants_apply] at h
  rw [← h, translation_translation, neg_add_cancel, translation_zero]
  rfl

/-! ### The linear Harish-Chandra projection -/

/-- *The linear Harish-Chandra projection* a $`K`-algebra homomorphism from $`Z(U(L))` to $`S(H)`:
the Harish-Chandra projection {lean}`TauCeti.hcProjection b` followed by translation by $`-\rho`, so
that its value at a central element $`z` is the polynomial function
$`\mathrm{lam} \mapsto \chi_{\mathrm{lam} - \rho}(z)` ({forward}`TauCeti.lift_hcProjectionLinear`).
It takes values in the Weyl invariants ({forward}`TauCeti.hcProjectionLinear_mem_linearInvariants`).
-/
noncomputable def hcProjectionLinear :
    Subalgebra.center K (U L) →ₐ[K] _root_.SymmetricAlgebra K H :=
  (translation (-weylVector (IsKilling.rootSystem H) b)).toAlgHom.comp (hcProjection b)

/-- The linear Harish-Chandra projection is the Harish-Chandra projection translated by $`-\rho`. -/
theorem hcProjectionLinear_apply (z : Subalgebra.center K (U L)) :
    hcProjectionLinear b z =
      translation (-weylVector (IsKilling.rootSystem H) b) (hcProjection b z) :=
  (rfl)

/-- *The value of the linear Harish-Chandra projection* at a weight {lean}`lam` is the central
character of $`\mathrm{lam} - \rho`. -/
@[simp]
theorem lift_hcProjectionLinear (lam : Dual K H) (z : Subalgebra.center K (U L)) :
    _root_.SymmetricAlgebra.lift lam (hcProjectionLinear b z) =
      vermaCentralCharacter b (lam - weylVector (IsKilling.rootSystem H) b) z := by
  rw [hcProjectionLinear_apply, lift_translation, Algebra.linearMap_self, LinearMap.id_comp,
    ← sub_eq_add_neg, lift_hcProjection]

/-- *The central character through the linear Harish-Chandra projection*: $`\chi_{\mathrm{lam}}(z)`
is the value of {lean}`hcProjectionLinear b z` at $`\mathrm{lam} + \rho`. -/
theorem lift_add_weylVector_hcProjectionLinear (lam : Dual K H) (z : Subalgebra.center K (U L)) :
    _root_.SymmetricAlgebra.lift (lam + weylVector (IsKilling.rootSystem H) b)
        (hcProjectionLinear b z) =
      vermaCentralCharacter b lam z := by
  rw [lift_hcProjectionLinear, add_sub_cancel_right]

/-- *The linear Harish-Chandra projection takes values in the Weyl invariants.* -/
theorem hcProjectionLinear_mem_linearInvariants (z : Subalgebra.center K (U L)) :
    hcProjectionLinear b z ∈ linearInvariants H :=
  (translation_neg_weylVector_mem_linearInvariants_iff b).2 (hcProjection_mem_dotInvariants z)

end TauCeti
