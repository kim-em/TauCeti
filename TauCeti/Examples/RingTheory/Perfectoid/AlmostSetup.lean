/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Perfectoid.AlmostSetup
import TauCeti.RingTheory.Perfectoid.Padic
import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

set_option doc.verso true

/-!
# Examples of the almost setup of a perfectoid Tate ring

These examples test the almost setup $`(R^{\circ}, R^{\circ\circ})` on the perfectoid field
$`\mathbb{C}_p`:

* the setup is found for $`\mathbb{C}_p` from its perfectoid structure alone, and its ideal is the
  ideal of topologically nilpotent elements of $`\mathcal{O}_{\mathbb{C}_p}`;
* the residue module $`\mathcal{O}_{\mathbb{C}_p} / \mathcal{O}_{\mathbb{C}_p}^{\circ\circ}` is
  almost zero, and so every root $`\varpi^{1 / p^n}` of a pseudouniformiser with compatible roots,
  and every pseudouniformiser, acts on it by zero;
* $`\mathcal{O}_{\mathbb{C}_p}` itself is not almost zero, since a pseudouniformiser does not kill
  $`1`;
* for any ring of integral elements $`P^{+}` of $`\mathbb{C}_p`, the almost setup
  $`(P^{+}, \mathbb{C}_p^{\circ\circ})` exists, $`\mathbb{C}_p^{\circ} / P^{+}` is almost zero, and
  the inclusion (a linear map from $`P^{+}` to $`\mathbb{C}_p^{\circ}`) is an almost isomorphism.

## References

* P. Scholze, _Étale cohomology of diamonds_, §3, Definition 3.21 and Example 3.22(i).
-/

open TauCeti.Huber TauCeti.Almost TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime]

-- The almost setup of `ℂ_p` exists, and its ideal is `𝓞_{ℂ_p}°°`.
example : (almostSetup p ℂ_[p]).ideal = topologicallyNilpotentIdeal ℂ_[p] :=
  almostSetup_ideal p ℂ_[p]

-- The residue module `𝓞_{ℂ_p} ⧸ 𝓞_{ℂ_p}°°` is almost zero.
example : (almostSetup p ℂ_[p]).IsAlmostZero
    (powerBoundedSubring ℂ_[p] ⧸ (almostSetup p ℂ_[p]).ideal) :=
  (almostSetup p ℂ_[p]).isAlmostZero_quotient

-- Every root `ϖ ^ (1 / p ^ n)` acts by zero on the residue module.
example (ϖ : PseudoUniformizerRoots p ℂ_[p]) (n : ℕ)
    (x : powerBoundedSubring ℂ_[p] ⧸ (almostSetup p ℂ_[p]).ideal) :
    ϖ.rootPB n • x = 0 :=
  (almostSetup_isAlmostZero_iff_rootPB ϖ).mp (almostSetup p ℂ_[p]).isAlmostZero_quotient n x

-- `𝓞_{ℂ_p}` is not almost zero: a pseudouniformiser does not kill `1`.
example : ¬ (almostSetup p ℂ_[p]).IsAlmostZero (powerBoundedSubring ℂ_[p]) := by
  intro h
  obtain ⟨ϖ⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p ℂ_[p]))
  have h1 := (almostSetup_isAlmostZero_iff_rootPB ϖ).mp h 0 1
  rw [smul_eq_mul, mul_one] at h1
  have h2 := congrArg Subtype.val h1
  rw [PseudoUniformizerRoots.coe_rootPB, ZeroMemClass.coe_zero] at h2
  exact (ϖ.isPseudoUniformizer_root 0).isUnit.ne_zero h2

-- For any ring of integral elements `P.plus` of `ℂ_p`, the almost setup `(P.plus, ℂ_p°°)` exists,
-- the quotient `ℂ_p° ⧸ P.plus` is almost zero, and the inclusion `P.plus →ₗ ℂ_p°` is an almost
-- isomorphism.
example (P : Pair ℂ_[p]) :
    letI : Algebra P.plus (powerBoundedSubring ℂ_[p]) :=
      (Subring.inclusion P.isRingOfIntegralElements.le_powerBoundedSubring).toAlgebra
    letI : IsScalarTower P.plus (powerBoundedSubring ℂ_[p]) ℂ_[p] :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    (almostSetupPlus p ℂ_[p] P.isRingOfIntegralElements).IsAlmostZero
        (powerBoundedSubring ℂ_[p] ⧸
          LinearMap.range (Algebra.linearMap P.plus (powerBoundedSubring ℂ_[p]))) ∧
      (almostSetupPlus p ℂ_[p] P.isRingOfIntegralElements).IsAlmostIso
        (Algebra.linearMap P.plus (powerBoundedSubring ℂ_[p])) := by
  let : Algebra P.plus (powerBoundedSubring ℂ_[p]) :=
    (Subring.inclusion P.isRingOfIntegralElements.le_powerBoundedSubring).toAlgebra
  have : IsScalarTower P.plus (powerBoundedSubring ℂ_[p]) ℂ_[p] :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact ⟨almostSetupPlus_isAlmostZero_powerBounded_quotient P.isRingOfIntegralElements,
    almostSetupPlus_isAlmostIso_algebraLinearMap P.isRingOfIntegralElements⟩
