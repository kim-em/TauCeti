/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker.ModTwo
public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Basic

set_option doc.verso true

/-!
# Mod-two classes of the real projective plane on integral classes

The evaluation $`\langle w, \rho -\rangle`, an additive map from $`H_2(X; \mathbb{Z})` to
$`\mathbb{Z}/2`, of a mod-two class $`w \in H^2(X; \mathbb{F}_2)` on integral classes
({name}`TopCat.modTwoKronecker`) determines $`w` exactly when multiplication by two is injective on
$`H_1(X; \mathbb{Z})` ({name}`TopCat.injective_modTwoKronecker_succ_iff`). On the real projective
plane $`\mathbb{RP}^2` this fails, as $`H_1(\mathbb{RP}^2; \mathbb{Z}) \cong \mathbb{Z}/2` has
two-torsion. Here it is seen directly: $`H_2(\mathbb{RP}^2; \mathbb{Z})` vanishes, so every
evaluation is zero, while $`H^2(\mathbb{RP}^2; \mathbb{F}_2)` has rank one.

In particular, on $`\mathbb{RP}^2` the torus sign $`(-1)^{\langle w, \Gamma_*[T^2] \rangle}` of
every mod-two class $`w`, including the nonzero second Stiefel–Whitney class of $`\mathbb{RP}^2`, is
trivial.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TauCeti.RealProjectiveSpace

/-- *Mod-two classes of $`\mathbb{RP}^2` vanish on integral classes*:
$`H_2(\mathbb{RP}^2; \mathbb{Z}) = 0`, so the evaluation $`\langle w, \rho -\rangle` of every
$`w \in H^2(\mathbb{RP}^2; \mathbb{F}_2)` on integral classes is zero. -/
theorem modTwoKronecker_two_eq_zero
    (w : (TopCat.of (RealProjectiveSpace 2)).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2)))
      (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 2) :
    (TopCat.of (RealProjectiveSpace 2)).modTwoKronecker 2 w = 0 := by
  ext x
  rw [(ModuleCat.isZero_iff_subsingleton.1
    (isZero_singularHomology_int_of_even (N := 2) even_two two_ne_zero)).elim x 0, map_zero,
    AddMonoidHom.zero_apply]

/-- *The evaluation on integral classes does not determine mod-two classes of $`\mathbb{RP}^2`*:
$`H^2(\mathbb{RP}^2; \mathbb{F}_2)` is nonzero while every evaluation vanishes. -/
theorem not_injective_modTwoKronecker_two :
    ¬ Function.Injective ((TopCat.of (RealProjectiveSpace 2)).modTwoKronecker 2) := by
  intro h
  -- `H²(RP²; 𝔽₂)` has rank one; the unit coefficient module over `𝔽₂` is `𝔽₂` itself
  have hrank : 0 < Module.finrank (ZMod 2) ((TopCat.of (RealProjectiveSpace 2)).singularCohomology
      (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 2) := by
    have := finrank_singularCohomology_of_two_eq_zero (k := ZMod 2) (N := 2) (by decide) 2
    simp only [le_refl, ↓reduceIte] at this
    exact this.symm ▸ one_pos
  have := Module.nontrivial_of_finrank_pos hrank
  obtain ⟨w, hw⟩ := exists_ne (0 : (TopCat.of (RealProjectiveSpace 2)).singularCohomology
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) 2)
  exact hw (h ((modTwoKronecker_two_eq_zero w).trans (map_zero _).symm))

end TauCeti.RealProjectiveSpace
