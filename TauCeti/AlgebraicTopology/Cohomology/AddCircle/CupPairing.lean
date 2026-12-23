/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.AddCircle
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing
import scripts.DocRoles

set_option doc.verso true

/-!
# The cup pairing of $`(\mathbb{R} / p\mathbb{Z}) \times Y` is even

Let $`N` be a compact oriented four-manifold with a continuous map
$`f : N \to (\mathbb{R} / p\mathbb{Z}) \times Y` whose image of the integral fundamental class is a
cross product, $`f_*[N]_{\mathbb{Z}} = [\mathbb{R} / p\mathbb{Z}] \times y` for a class
$`y \in H_3(Y; \mathbb{Z})`. Through
{name}`TauCeti.HomologicalOrientation.cupPairing_apply_eq_singularCupPairing` the cup pairing
{name}`TauCeti.HomologicalOrientation.cupPairing` against $`f_*[N]` is the cup pairing with unit
coefficients against $`[\mathbb{R} / p\mathbb{Z}] \times y`, whose squares are even
({name}`TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross`). Hence the cup pairing
on $`H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` is even.

## Main results

* {forward}`TauCeti.HomologicalOrientation.even_cupPairing_self_addCircleProd`: against a class
  $`f_*[N]_{\mathbb{Z}} = [\mathbb{R} / p\mathbb{Z}] \times y`, the cup pairing of
  $`(\mathbb{R} / p\mathbb{Z}) \times Y` on $`H^2` is even.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TauCeti

namespace HomologicalOrientation

variable {N E : Type} [TopologicalSpace N] [T2Space N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E N]
  [CompactSpace N]

/- Cohomology and homology with unit coefficients are taken with the `ℤ`-linear structure
`ModuleCat.instLinear` of a category of modules, as in `TopCat.singularCupPairing`. -/
attribute [local instance 1100] ModuleCat.instLinear in
/-- *The cup pairing of $`(\mathbb{R} / p\mathbb{Z}) \times Y` is even.* For a compact oriented
four-manifold $`f : N \to (\mathbb{R} / p\mathbb{Z}) \times Y` with
$`f_*[N]_{\mathbb{Z}} = [\mathbb{R} / p\mathbb{Z}] \times y` for a class
$`y \in H_3(Y; \mathbb{Z})`, every class
$`x \in H^2((\mathbb{R} / p\mathbb{Z}) \times Y; \mathbb{Z})` has even square
$`\langle x \smile x, f_*[N] \rangle`. -/
theorem even_cupPairing_self_addCircleProd (o : HomologicalOrientation N E 4)
    (hn : Module.finrank ℝ E = 4) {p : ℝ} [Fact (0 < p)] {Y : TopCat.{0}}
    (f : C(N, ((TopCat.of (AddCircle p) ⊗ Y : TopCat.{0}) : Type)))
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 3).obj (𝟙_ (ModuleCat.{0} ℤ))).obj Y)
    (hf : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 4).obj (𝟙_ (ModuleCat.{0} ℤ))).map
        (TopCat.ofHom f)).hom (o.intFundamentalClass hn) =
      TopCat.singularHomologyCrossBilinear ℤ (TopCat.of (AddCircle p)) Y 1 3 4 rfl
        (AddCircle.fundamentalClass p) y)
    (x : (TopCat.of (AddCircle p) ⊗ Y).integralCohomology 2) :
    Even (o.cupPairing hn f 2 rfl x x) := by
  rw [cupPairing_apply_eq_singularCupPairing,
    hf.trans (TopCat.singularHomologyCrossBilinear_apply ℤ _ _ 1 3 4 rfl _ _)]
  exact TopCat.even_singularCupPairing_self_addCircle_singularHomologyCross _ _

end HomologicalOrientation

end TauCeti
