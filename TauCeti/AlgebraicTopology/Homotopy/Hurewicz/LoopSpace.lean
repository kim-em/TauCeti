/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Comparison
import TauCeti.Algebra.Group.ZMultiples
import scripts.DocRoles

set_option doc.verso true

/-!
# Hurewicz generators of loop spaces in every positive degree

Let $`\Omega X` be a loop space whose homotopy groups vanish below degree $`n + 1`. The Hurewicz
class of a generalized loop $`p` of $`\Omega X` of degree $`n + 1` is an isomorphism
$`\mathbb{Z} \cong H_{n+1}(\Omega X; \mathbb{Z})` exactly when the class of $`p` generates
$`\pi_{n+1}(\Omega X)` freely
({forward}`HomotopyGroup.isIso_hurewicz_loopSpace_iff_bijective_zmultiplesHom`).

For $`n \ge 1` this is the Hurewicz theorem
({name}`HomotopyGroup.isIso_hurewicz_iff_bijective_zmultiplesHom`), which needs nothing of
$`\Omega X` beyond its connectivity. In degree one the Hurewicz map identifies $`H_1` only with the
abelianization of $`\pi_1`, and the statement holds because the fundamental group of a loop space is
commutative: the loop-space shift identifies it with $`\pi_2(X, x)`
({name}`HomotopyGroup.mul_comm_pathLoopSpace`,
{name}`HomotopyGroup.isIso_hurewicz_iff_bijective_zmultiplesHom_of_commute`). So the criterion holds
uniformly in the degree for loop spaces, which is the form in which it applies to iterated loop
spaces, such as the double loop spaces of spheres.

Combined with the Hurewicz theorem for $`X`, the criterion shows that the loop-space shift
$`\pi_{n+1}(\Omega_x X) \cong \pi_{n+2}(X, x)` matches generating Hurewicz classes of $`\Omega_x X`
and of $`X` ({forward}`HomotopyGroup.isIso_hurewicz_genLoopLoopHomeomorph_iff`), in every degree
$`n + 1 \ge 1`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Theorem 2A.1 and
  Theorem 4.32.
-/

public section

open CategoryTheory
open scoped Topology Topology.Homotopy

namespace HomotopyGroup

variable {X : Type} [TopologicalSpace X] {x : X}

/-- *The Hurewicz class of a generalized loop of a loop space generates exactly when its homotopy
class does.* For a loop space $`\Omega X` whose homotopy groups vanish below degree $`n + 1`, the
Hurewicz class of {lean}`p` is an isomorphism $`\mathbb{Z} \cong H_{n+1}(\Omega X; \mathbb{Z})`
exactly when the class of {lean}`p` generates $`\pi_{n+1}(\Omega X)` freely. In degree one,
$`n = 0`, the fundamental group of the loop space is commutative, so the abelianization in the
degree-one Hurewicz theorem is not needed. -/
theorem isIso_hurewicz_loopSpace_iff_bijective_zmultiplesHom {n : ℕ}
    (hX : ∀ k < n + 1, Subsingleton (HomotopyGroup (Fin k) (Ω X x) (Path.refl x)))
    (p : Ω^ (Fin (n + 1)) (Ω X x) (Path.refl x)) :
    IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p) ↔
      Function.Bijective
        (zmultiplesHom (Additive (HomotopyGroup (Fin (n + 1)) (Ω X x) (Path.refl x)))
          (Additive.ofMul ⟦p⟧)) := by
  cases n with
  | zero =>
    have := (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (Path.refl x)).2
      (hX 0 one_pos)
    exact isIso_hurewicz_iff_bijective_zmultiplesHom_of_commute (mul_comm_pathLoopSpace 0) p
  | succ n => exact isIso_hurewicz_iff_bijective_zmultiplesHom hX p

/-- *The loop-space shift preserves generating Hurewicz classes.* If $`\pi_k(X, x)` vanishes for
$`k < n + 2`, a generalized loop {lean}`g` of the loop space $`\Omega_x X` at the constant loop has
a Hurewicz class generating $`H_{n+1}(\Omega_x X; \mathbb{Z})` exactly when the generalized loop
{lean}`GenLoop.genLoopLoopHomeomorph x (n + 1) g` of {lean}`X` it corresponds to has one generating
$`H_{n+2}(X; \mathbb{Z})`. -/
theorem isIso_hurewicz_genLoopLoopHomeomorph_iff {n : ℕ}
    (hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) X x))
    (g : Ω^ (Fin (n + 1)) (Ω X x) (Path.refl x)) :
    IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) (GenLoop.genLoopLoopHomeomorph x (n + 1) g)) ↔
      IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) g) := by
  have hΩ : ∀ k < n + 1, Subsingleton (HomotopyGroup (Fin k) (Ω X x) (Path.refl x)) :=
    fun k hk ↦ (TauCeti.subsingleton_homotopyGroup_loopSpace_iff x k).2 (hX (k + 1) (by omega))
  -- The shift sends the class of `g` to the class of the corresponding loop of `X`.
  have hF : (pathLoopSpaceMulEquiv n).toAdditive
      (Additive.ofMul (α := HomotopyGroup (Fin (n + 1)) (Ω X x) (Path.refl x)) ⟦g⟧) =
      Additive.ofMul (α := HomotopyGroup (Fin (n + 2)) X x)
        ⟦GenLoop.genLoopLoopHomeomorph x (n + 1) g⟧ := by
    rw [MulEquiv.toAdditive_apply_apply]
    exact congrArg Additive.ofMul (pathLoopSpaceMulEquiv_mk_eq_genLoopLoopHomeomorph n g)
  rw [isIso_hurewicz_iff_bijective_zmultiplesHom hX,
    isIso_hurewicz_loopSpace_iff_bijective_zmultiplesHom hΩ, ← hF]
  exact AddEquiv.bijective_zmultiplesHom_apply_iff _ _

end HomotopyGroup
