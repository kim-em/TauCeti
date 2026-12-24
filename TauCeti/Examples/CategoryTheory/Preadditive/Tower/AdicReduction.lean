/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Reduction
public import TauCeti.Algebra.Category.ModuleCat.Tower.TowerLim
public import TauCeti.NumberTheory.Padics.PadicInt.AdicCompletion

set_option doc.verso true

/-!
# Check: the tower $`\mathbb{Z}/\mathcal{l} \leftarrow \mathbb{Z}/\mathcal{l}^2 \leftarrow \cdots`
has $`\lim = \mathbb{Z}_{\mathcal{l}}` and $`\lim^1 = 0`

The reduction $`n \mapsto \mathbb{Z} / (\mathcal{l})^{n+1}` of $`\mathbb{Z}` along the ideal
$`(\mathcal{l})` ({name}`TauCeti.ModuleTower.reduction`) is the tower
$`\mathbb{Z}/\mathcal{l} \leftarrow \mathbb{Z}/\mathcal{l}^2 \leftarrow \cdots` with the quotient
maps as transitions, which are surjective. In {lean}`ModuleCat ℤ`, with $`\lim` and $`\lim^1` the
kernel and cokernel of the product–difference map:

* $`\lim \cong \mathbb{Z}_{\mathcal{l}}`, through the limit of the reduction (the
  $`(\mathcal{l})`-adic completion of $`\mathbb{Z}`, {name}`TauCeti.ModuleTower.limReductionEquiv`)
  and {name}`PadicInt.adicCompletionRingEquiv`;
* $`\lim^1 = 0`, so the product–difference map $`1 - s` is onto $`\prod_{n} \mathbb{Z}/\ell^{n+1}`:
  the tower is Mittag–Leffler, its transitions being surjective;
* every projection $`\lim \longrightarrow \mathbb{Z}/\mathcal{l}^{n+1}` is surjective, since
  {lean}`ModuleCat ℤ` is replete ({name}`TauCeti.IsReplete.epi_π_app`).
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.Examples.AdicReductionTower

variable (ℓ : ℕ)

/-- The tower $`\mathbb{Z}/\mathcal{l} \leftarrow \mathbb{Z}/\mathcal{l}^2 \leftarrow \cdots`: the
reduction of $`\mathbb{Z}` along $`(\mathcal{l})`, with terms $`\mathbb{Z} / (\mathcal{l})^{n+1}`.
-/
noncomputable abbrev zmodPowTower : ModuleTower.{0} ℤ :=
  ModuleTower.reduction (Ideal.span {(ℓ : ℤ)}) ℤ

/-- The transitions of
$`\mathbb{Z}/\mathcal{l} \leftarrow \mathbb{Z}/\mathcal{l}^2 \leftarrow \cdots` are surjective. -/
theorem transition_surjective (n : ℕ) : Function.Surjective ((zmodPowTower ℓ).transition n) :=
  (ModuleTower.isAdicSystem_reduction _ ℤ).transition_surjective n

/-- The tower $`\mathbb{Z}/\mathcal{l} \leftarrow \mathbb{Z}/\mathcal{l}^2 \leftarrow \cdots` has
$`\lim \cong \mathbb{Z}_{\mathcal{l}}`. -/
noncomputable def towerLimIsoPadicInt [Fact ℓ.Prime] :
    (zmodPowTower ℓ).towerLim ≅ ModuleCat.of ℤ ℤ_[ℓ] :=
  ModuleTower.towerLimIso _ ≪≫ (ModuleTower.limReductionEquiv _ ℤ ≪≫ₗ
    (PadicInt.adicCompletionRingEquiv ℓ).symm.toAddEquiv.toIntLinearEquiv).toModuleIso

/-- The tower $`\mathbb{Z}/\mathcal{l} \leftarrow \mathbb{Z}/\mathcal{l}^2 \leftarrow \cdots` has
$`\lim^1 = 0`. -/
theorem isZero_towerLimOne : IsZero (zmodPowTower ℓ).towerLimOne := by
  have := (zmodPowTower ℓ).subsingleton_limOne_of_isMittagLeffler
    ((zmodPowTower ℓ).isMittagLeffler_of_surjective (transition_surjective ℓ))
  exact (ModuleCat.isZero_of_subsingleton _).of_iso (ModuleTower.towerLimOneIso _)

/-- The product–difference map $`1 - s` of
$`\mathbb{Z}/\mathcal{l} \leftarrow \mathbb{Z}/\mathcal{l}^2 \leftarrow \cdots` is onto
$`\prod_{n} \mathbb{Z}/\ell^{n+1}`. -/
theorem epi_towerDifference : Epi (zmodPowTower ℓ).towerDifference :=
  Preadditive.epi_of_isZero_cokernel _ (isZero_towerLimOne ℓ)

/-- Every projection $`\lim \longrightarrow \mathbb{Z}/\mathcal{l}^{n+1}` of
$`\mathbb{Z}/\mathcal{l} \leftarrow \mathbb{Z}/\mathcal{l}^2 \leftarrow \cdots` is surjective. -/
theorem towerLimCone_π_app_surjective (n : ℕ) :
    Function.Surjective ((zmodPowTower ℓ).towerLimCone.π.app (op n)) :=
  (ModuleCat.epi_iff_surjective _).1 <| IsReplete.epi_π_app
    (fun n ↦ (ModuleCat.epi_iff_surjective _).2 <| by
      simpa only [ModuleTower.transition_def] using transition_surjective ℓ n)
    (zmodPowTower ℓ).isLimitTowerLimCone n

end TauCeti.Examples.AdicReductionTower
