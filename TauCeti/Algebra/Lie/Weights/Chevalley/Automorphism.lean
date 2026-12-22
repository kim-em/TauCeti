/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Weights.Automorphism
public import TauCeti.Algebra.Lie.Weights.Chevalley.System
import scripts.DocRoles

set_option doc.verso true

/-!
# What an automorphism does to a Chevalley system

Let $`x` be a family of root vectors normalised against the coroots, and let $`\sigma` be an
automorphism of $`L` normalising the splitting Cartan subalgebra $`H`. Then $`\sigma` permutes the
roots, and since the root spaces are lines it carries $`x \alpha` to a nonzero multiple of
$`x (\sigma \alpha)`:

$$`\sigma(x\,\alpha) = \varepsilon(\alpha) \cdot x(\sigma\,\alpha).`

Two constraints pin the scalars. The normalisation
$`\lbrack x \alpha, x (-\alpha) \rbrack = \alpha^\vee` is preserved by $`\sigma`, because $`\sigma`
sends $`\alpha^\vee` to $`(\sigma \alpha)^\vee`, and this forces
$`\varepsilon(\alpha) \cdot \varepsilon(-\alpha) = 1`. If $`\sigma` moreover commutes with the
Chevalley involution $`\omega` of the system, then applying both sides of
$`\omega (x \alpha) = -x (-\alpha)` gives $`\varepsilon \alpha = \varepsilon (-\alpha)`. Together
$`\varepsilon \alpha^2 = 1`, so *every scalar is $`1` or $`-1`*.

That conclusion is the general-root form of a diagram automorphism of a split semisimple Lie
algebra. A graph symmetry of the Dynkin diagram is pinned by its action on the simple root vectors,
where the parameter is unchanged; on a general root vector a sign appears, and the signs cannot all
be normalised away. The type-$`A` graph automorphism $`X \mapsto -J X^T J^{-1}` of
$`\operatorname{sl}(n)` already exhibits them. What is proved here is that a sign is all that
appears.

The hypothesis that $`\sigma` commutes with $`\omega` is not automatic and is not a weakening: the
Chevalley involution attached to a normalised family is unique
({name (scope := "TauCeti.Algebra.Lie.Weights.Chevalley.Involution")}`TauCeti.IsChevalleySystem.unique`),
but $`\sigma` moves the family, so nothing forces the two automorphisms to commute. For the diagram
automorphism of a Serre presentation the commutation is visible on the generators, and it is
available as
{name (scope := "TauCeti.GroupTheory.SpecificGroups.CFSG.SerreGraphAutomorphism")}`TauCeti.GraphTwistedIndex.serreChevalleyInvolution_comm_serreGraphAut`.

Nothing here identifies the signs, and nothing here constructs an automorphism: the input is an
automorphism already in hand.

The transport of the underlying normalised family lives one file up, in
{module}`TauCeti.Algebra.Lie.Weights.Automorphism`; only the consequences of the Chevalley
involution are proved here. Throughout this file {lit}`map_` is reserved, as elsewhere in the
{name}`TauCeti.IsChevalleySystem` namespace, for the involution $`\omega`, and the automorphism
$`\sigma` is called {lit}`aut`.

## Main results

* {forward}`TauCeti.IsChevalleySystem.eq_of_aut_apply_eq_smul`: commuting with the Chevalley
  involution makes the scalars at $`\alpha` and $`-\alpha` equal, which together with
  {name}`TauCeti.IsSl2System.mul_eq_one_of_map_eq_smul` makes each a square root of one.
* {forward}`TauCeti.IsChevalleySystem.aut_apply_eq_or_eq_neg`: hence a root vector is carried to the
  root vector of the permuted root, up to sign.
* {forward}`TauCeti.IsChevalleySystem.exists_sign_aut_apply`: the same statement with the signs
  collected into a single function.

## References

* R. W. Carter, _Simple Groups of Lie Type_, §12.2.
* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, §16.5.
* N. Bourbaki, _Lie Groups and Lie Algebras_, Chapter VIII, §5, no. 3.
-/

public section

namespace TauCeti

open LieAlgebra LieModule LieAlgebra.IsKilling

universe u v

variable {K : Type u} {L : Type v} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]

variable (σ : L ≃ₗ⁅K⁆ L) (hσ : H.map (σ : L →ₗ⁅K⁆ L) = H)

namespace IsChevalleySystem

variable {ω : L ≃ₗ⁅K⁆ L} {x : Weight K H L → L} (hx : IsChevalleySystem ω x)

include hx

/-- If a normalising automorphism commutes with the Chevalley involution of the system, the scalars
it produces at {lean}`α` and at $`-\alpha` agree. Applying {lean}`σ` to {lean}`ω (x α) = -x (-α)`
and {lean}`ω` to $`\sigma (x \alpha) = c \cdot x (\sigma \alpha)` gives two expressions for the same
vector. -/
theorem eq_of_aut_apply_eq_smul (hcomm : ∀ z : L, σ (ω z) = ω (σ z)) {α : Weight K H L}
    (hα : α.IsNonZero) {c d : K} (hc : σ (x α) = c • x (weightPerm σ hσ α))
    (hd : σ (x (-α)) = d • x (-weightPerm σ hσ α)) : c = d := by
  have key : (-c) • x (-weightPerm σ hσ α) = (-d) • x (-weightPerm σ hσ α) := by
    calc (-c) • x (-weightPerm σ hσ α)
        = ω (c • x (weightPerm σ hσ α)) := by
          rw [map_smul, hx.map_root, smul_neg, neg_smul]
      _ = ω (σ (x α)) := by rw [hc]
      _ = σ (ω (x α)) := (hcomm (x α)).symm
      _ = σ (-x (-α)) := by rw [hx.map_root]
      _ = (-d) • x (-weightPerm σ hσ α) := by rw [map_neg, hd, neg_smul]
  have hne : x (-weightPerm σ hσ α) ≠ 0 :=
    hx.toIsSl2System.ne_zero _ (weightPerm_isNonZero σ hσ hα).neg
  simpa using smul_left_injective K hne key

/-- *A normalising automorphism commuting with the Chevalley involution moves each root vector to
the root vector of the permuted root, up to sign.*

The two scalars attached to {lean}`α` and $`-\alpha` multiply to one and are equal, so each is a
square root of one in a field. No sign is claimed for any particular root: the type-$`A` graph
automorphism already shows that they cannot all be made $`+1`. -/
theorem aut_apply_eq_or_eq_neg (hcomm : ∀ z : L, σ (ω z) = ω (σ z)) (α : Weight K H L) :
    σ (x α) = x (weightPerm σ hσ α) ∨ σ (x α) = -x (weightPerm σ hσ α) := by
  by_cases hα : α.IsNonZero
  · obtain ⟨c, _, hc⟩ := hx.toIsSl2System.exists_map_eq_smul σ hσ hα
    obtain ⟨d, _, hd⟩ := hx.toIsSl2System.exists_map_eq_smul σ hσ hα.neg
    rw [weightPerm_neg] at hd
    have hcd : c * d = 1 := hx.toIsSl2System.mul_eq_one_of_map_eq_smul σ hσ hα hc hd
    have hceq : c = d := hx.eq_of_aut_apply_eq_smul σ hσ hcomm hα hc hd
    have hsq : c * c = 1 := by rwa [← hceq] at hcd
    rcases mul_self_eq_one_iff.mp hsq with h | h
    · exact Or.inl (by rw [hc, h, one_smul])
    · exact Or.inr (by rw [hc, h, neg_smul, one_smul])
  · rw [not_not] at hα
    rw [hx.toIsSl2System.eq_zero_of_isZero α hα,
      hx.toIsSl2System.eq_zero_of_isZero _ ((weightPerm_isZero_iff σ hσ).mpr hα), map_zero]
    exact Or.inl rfl

/-- The signs of {name}`TauCeti.IsChevalleySystem.aut_apply_eq_or_eq_neg`, collected into one
function. This is the form $`\gamma (x_{\alpha}) = \varepsilon_{\alpha} \cdot x_{\gamma \alpha}` in
which a graph automorphism of a pinned group is usually stated. -/
theorem exists_sign_aut_apply (hcomm : ∀ z : L, σ (ω z) = ω (σ z)) :
    ∃ ε : Weight K H L → K, (∀ α, ε α = 1 ∨ ε α = -1) ∧
      ∀ α, σ (x α) = ε α • x (weightPerm σ hσ α) := by
  classical
  refine ⟨fun α => if σ (x α) = x (weightPerm σ hσ α) then 1 else -1, fun α => ?_, fun α => ?_⟩
  · by_cases h : σ (x α) = x (weightPerm σ hσ α) <;> simp [h]
  · by_cases h : σ (x α) = x (weightPerm σ hσ α)
    · simp [h]
    · rcases hx.aut_apply_eq_or_eq_neg σ hσ hcomm α with h' | h'
      · exact absurd h' h
      · simp [h']

end IsChevalleySystem

end TauCeti
