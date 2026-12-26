/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.RepresentationTheory.MulDefectTwist
import scripts.DocRoles

set_option doc.verso true

/-!
# Selmer modules of twists by maps that are multiplicative only modulo an ideal

Let $`G` be a group, $`R` a commutative ring, $`\rho` a monoid homomorphism from $`G` to $`M_n(R)`
and $`\psi : G \to R` a map that need not be multiplicative, with multiplicativity defect ideal
$`\mathfrak{d} = (\psi(g)\psi(h) - \psi(gh) : g, h \in G)` ($`\operatorname{mulDefectIdeal}(\psi)`).
Every map $`z : G \to M^n` with $`z(gh) = z(g) + \psi(g)\rho(g) z(h)` takes values in $`B^n`, for
$`B` the submodule of the $`R`-module $`M` killed by $`\mathfrak{d}`
({name}`TauCeti.apply_apply_mem_torsionBySet_mulDefectIdeal`). So the Selmer module of the cocycles
$`G \to M^n` for the twist is that of the cocycles $`G \to B^n`
({forward}`TauCeti.cocycleSelmerModuleTwistEquiv`). When moreover $`\psi(1) = 1`, the twist on
$`B^n` is the representation {name}`TauCeti.twistRepresentationPi`.

## Main definitions

* {forward}`TauCeti.cocycleSelmerModuleTwistEquiv`: the Selmer modules of the twist with
  coefficients $`B^n` and $`M^n` are isomorphic.

## References

* B. Mazur and K. Rubin, _Organizing the arithmetic of elliptic curves_, Adv. Math. 198 (2005),
  504–546, and J. Nekovář, _Selmer complexes_, Astérisque 310 (2006), §6.1 and Theorem 7.8.6:
  Selmer modules presented by a matrix, the setting in which these statements are used; they do
  not treat the defect ideal itself.
* The formal proof of the one-matrix presentation of these Selmer modules,
  the source's theorem giving a matrix presentation of the Selmer module at a point in the file
  [New/Congruences/Selmer/OneSystem.lean][OneSystem] of the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.

[OneSystem]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/Selmer/OneSystem.lean
-/

public section

noncomputable section

open Submodule
open scoped Matrix.Module

namespace TauCeti

section Matrix

variable {G R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {n : Type*} [Fintype n] [DecidableEq n] [Group G] [TopologicalSpace G]

/-- Composition with the inclusion $`B^n \to M^n` is bijective on the Selmer modules of the twist.
-/
private theorem bijective_cocycleSelmerModuleMap_twist (ψ : G → R) (ρ : G →* Matrix n n R)
    (X : Set G) (L : Set (G →₀ Matrix n n R)) :
    Function.Bijective (cocycleSelmerModuleMap R (fun g ↦ ψ g • ρ g) X L
      ((torsionBySet R M (mulDefectIdeal ψ)).subtype.mapMatrixModule n)) := by
  have hinj := LinearMap.mapMatrixModule_injective (ι := n)
    (torsionBySet R M (mulDefectIdeal ψ)).injective_subtype
  refine ⟨cocycleSelmerModuleMap_injective R hinj, fun c ↦ ⟨⟨fun g p ↦
    ⟨_, apply_apply_mem_torsionBySet_mulDefectIdeal
      (apply_mul_of_mem_cocycleSelmerModule c.property) g p⟩,
    (comp_mem_cocycleSelmerModule_iff hinj).1 c.property⟩, Subtype.ext ?_⟩⟩
  -- composing with `Bⁿ → Mⁿ` forgets the membership proofs, giving back `c`
  ext
  simp

/-- *Selmer modules of a twist.* For $`\rho` a monoid homomorphism from $`G` to $`M_n(R)` and
$`\psi : G \to R`, composition with the inclusion $`B^n \to M^n`, $`B` the submodule of {lean}`M`
killed by the defect ideal of {lean}`ψ`, is an isomorphism from the Selmer module of the cocycles
$`G \to B^n` for $`g \mapsto \psi(g)\rho(g)` vanishing on {lean}`X` and obeying {lean}`L` onto that
of the cocycles $`G \to M^n`: every cocycle with values in $`M^n` takes values in $`B^n`. When
$`\psi(1) = 1`, the matrices $`\psi(g)\rho(g)` act on $`B^n` as
{name}`TauCeti.twistRepresentationPi` does. -/
def cocycleSelmerModuleTwistEquiv (ψ : G → R) (ρ : G →* Matrix n n R) (X : Set G)
    (L : Set (G →₀ Matrix n n R)) :
    cocycleSelmerModule R (n → torsionBySet R M (mulDefectIdeal ψ)) (fun g ↦ ψ g • ρ g) X L ≃ₗ[R]
      cocycleSelmerModule R (n → M) (fun g ↦ ψ g • ρ g) X L :=
  LinearEquiv.ofBijective _ (bijective_cocycleSelmerModuleMap_twist ψ ρ X L)

/-- The isomorphism composes a cocycle with the inclusion $`B^n \to M^n`. -/
@[simp]
theorem coe_cocycleSelmerModuleTwistEquiv_apply (ψ : G → R) (ρ : G →* Matrix n n R) (X : Set G)
    (L : Set (G →₀ Matrix n n R))
    (c : cocycleSelmerModule R (n → torsionBySet R M (mulDefectIdeal ψ)) (fun g ↦ ψ g • ρ g) X L)
    (g : G) (p : n) :
    (cocycleSelmerModuleTwistEquiv ψ ρ X L c : G → n → M) g p =
      ((c : G → n → torsionBySet R M (mulDefectIdeal ψ)) g p : M) := by
  rw [cocycleSelmerModuleTwistEquiv, LinearEquiv.ofBijective_apply]
  exact congr_fun (congr_fun (coe_cocycleSelmerModuleMap_apply R c) g) p

/-- The inverse isomorphism reads a cocycle with values in $`M^n` as one with values in $`B^n`. -/
@[simp]
theorem coe_cocycleSelmerModuleTwistEquiv_symm_apply (ψ : G → R) (ρ : G →* Matrix n n R)
    (X : Set G) (L : Set (G →₀ Matrix n n R))
    (c : cocycleSelmerModule R (n → M) (fun g ↦ ψ g • ρ g) X L) (g : G) (p : n) :
    (((cocycleSelmerModuleTwistEquiv ψ ρ X L).symm c :
      G → n → torsionBySet R M (mulDefectIdeal ψ)) g p : M) = (c : G → n → M) g p := by
  rw [← coe_cocycleSelmerModuleTwistEquiv_apply, LinearEquiv.apply_symm_apply]

end Matrix

end TauCeti
