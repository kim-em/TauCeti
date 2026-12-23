/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating mod-two cohomology classes on integral homology classes

Let $`X` be a space and $`w \in H^n(X; \mathbb{F}_2)` a mod-two singular cohomology class, for
instance a Stiefel–Whitney class
({name (scope := "TauCeti.Topology.VectorBundle.Projectivization.StiefelWhitney")}`TauCeti.stiefelWhitneyClass`).
Evaluating $`w` on the reduction modulo two of integral classes gives an additive map

the additive map $`\langle w, \rho(-)\rangle` from $`H_n(X; \mathbb{Z})` to $`\mathbb{Z}/2`

({forward}`TopCat.modTwoKronecker`), where $`\rho : H_n(X; \mathbb{Z}) \to H_n(X; \mathbb{F}_2)` is
the reduction modulo two with values in homology over the field $`\mathbb{F}_2`
({name}`TopCat.singularHomologyReductionModTwo` of
{module}`TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo`), and the evaluation is the
Kronecker map of singular cohomology ({name}`TopCat.singularKronecker`). This is how a mod-two class
is paired with the integral classes of surfaces mapped into $`X`: the sign
$`(-1)^{\langle w_2(TQ), \Gamma_*[T^2]\rangle}` along a loop of free loops $`\Gamma` of a manifold
$`Q`, which enters the Viterbo isomorphism with DG coefficients of Barraud–Damian–Humilière–Oancea,
is the torus sign
({name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.TorusSign")}`TauCeti.RankOneLocalSystem.torusSign`)
of $`\langle w_2(TQ), \rho(-)\rangle`.

The pairing is linear in $`w` and natural:
$`\langle f^*w, \rho(x)\rangle = \langle w, \rho(f_*x)\rangle` for a continuous map $`f`
({forward}`TopCat.modTwoKronecker_singularCohomologyMap`), since the reduction modulo two and the
Kronecker map are natural.

The pairing determines $`w` exactly when the reduction modulo two is onto
({forward}`TopCat.injective_modTwoKronecker_iff_surjective`): over the field $`\mathbb{F}_2` a class
is determined by its values on homology, and every linear form on homology is the value of a class,
by the universal coefficient theorem. By the coefficient long exact sequence of
$`0 \to \mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/2 \to 0`, in degree $`n + 1` this holds exactly
when multiplication by two is injective on $`H_n(X; \mathbb{Z})`
({forward}`TopCat.injective_modTwoKronecker_succ_iff`). For instance on the real projective plane,
$`H_1(\mathrm{RP}^2; \mathbb{Z}) \cong \mathbb{Z}/2` has two-torsion:
$`H_2(\mathrm{RP}^2; \mathbb{Z}) = 0`, so every pairing vanishes, while
$`H^2(\mathrm{RP}^2; \mathbb{F}_2) \cong \mathbb{F}_2`
({name (scope := "TauCeti.Examples.AlgebraicTopology.Cohomology.Kronecker.ModTwo")}`TauCeti.RealProjectiveSpace.not_injective_modTwoKronecker_two`).

The space lives in the lowest universe, as the field {forward_lean}`𝔽₂ = ZMod 2` does.

## Main definitions

* {forward}`TopCat.modTwoKronecker`: the evaluation $`w \mapsto \langle w, \rho -\rangle` of mod-two
  cohomology classes on integral homology classes.

## Main results

* {forward}`TopCat.modTwoKronecker_singularCohomologyMap`: naturality in the space.
* {forward}`TopCat.injective_modTwoKronecker_iff_surjective`: a class is determined by its values on
  integral classes exactly when the reduction modulo two is onto.
* {forward}`TopCat.injective_modTwoKronecker_succ_iff`: a class of degree $`n + 1` is determined by
  its values on integral classes exactly when multiplication by two is injective on
  $`H_n(X; \mathbb{Z})`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1 (the universal coefficient theorem) and Section 3.A (change of coefficients).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §§1.5 and 4.1 (the sign
  $`(-1)^{\langle w_2(TQ), \Gamma_*[T^2]\rangle}`).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology

namespace TopCat

variable (X : TopCat.{0}) (n : ℕ)

/-- *The evaluation of mod-two cohomology classes on integral homology classes*: a class
$`w \in H^n(X; \mathbb{F}_2)` gives the additive map $`x \mapsto \langle w, \rho x\rangle` from
$`H_n(X; \mathbb{Z})` to $`\mathbb{Z}/2`, the Kronecker map ({name}`TopCat.singularKronecker`) after
the reduction modulo two ({name}`TopCat.singularHomologyReductionModTwo`). It is
$`\mathbb{F}_2`-linear in $`w`. -/
def modTwoKronecker :
    X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2) (𝟙_ (ModuleCat.{0} (ZMod 2))) n
      →ₗ[ZMod 2]
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X →+ ZMod 2) where
  toFun w := (X.singularKronecker (ZMod 2) n w).hom.toAddMonoidHom.comp
    (X.singularHomologyReductionModTwo n)
  map_add' w w' := by ext x; simp
  map_smul' a w := by ext x; simp

variable {X n}

/-- The pairing of a mod-two class {lean}`w` with an integral class {lean}`x` is
$`\langle w, \rho x\rangle`. -/
theorem modTwoKronecker_apply
    (w : X.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :
    X.modTwoKronecker n w x =
      X.singularKronecker (ZMod 2) n w (X.singularHomologyReductionModTwo n x) :=
  (rfl)

/-- *Naturality of the pairing*, $`\langle f^*w, \rho(x)\rangle = \langle w, \rho(f_*x)\rangle`: for
a continuous map {lean}`f`, the pairing of the pull-back of {lean}`w` is the pairing of {lean}`w`
after the push-forward along {lean}`f`. -/
theorem modTwoKronecker_singularCohomologyMap {Y : TopCat.{0}} (f : X ⟶ Y)
    (w : Y.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) n) :
    X.modTwoKronecker n (TopCat.singularCohomologyMap f n w) =
      (Y.modTwoKronecker n w).comp
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ ℤ)).map f).hom.toAddMonoidHom := by
  ext x
  simp [modTwoKronecker_apply, singularHomologyReductionModTwo_naturality,
    singularKronecker_naturality]

variable (X n) in
/-- *A mod-two class is determined by its values on integral classes* exactly when the reduction
modulo two is onto: over the field $`\mathbb{F}_2` a class is determined by its values on homology,
and every linear form on homology is the value of a class. -/
theorem injective_modTwoKronecker_iff_surjective :
    Function.Injective (X.modTwoKronecker n) ↔
      Function.Surjective (X.singularHomologyReductionModTwo n) := by
  -- over the field `𝔽₂` every homology module is projective, so the Kronecker map is bijective
  have hX : ∀ m, Projective (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) m).obj
      (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj X) := fun _ ↦
    ModuleCat.projective_of_categoryTheory_projective _
  have hκ := X.singularKronecker_bijective_of_projective_homology
    (𝟙_ (ModuleCat.{0} (ZMod 2))) (𝟙_ (ModuleCat.{0} (ZMod 2))) n
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · -- a class vanishing on the image of the reduction is the value of a nonzero linear form
    intro h y
    by_contra hy
    obtain ⟨φ, hφy, hφ⟩ := Submodule.exists_le_ker_of_notMem
      (p := AddSubgroup.toZModSubmodule 2 (X.singularHomologyReductionModTwo n).range)
      (v := y) fun hy' ↦ hy (by simpa using hy')
    obtain ⟨w, hw⟩ := hκ.2 (ModuleCat.ofHom φ)
    -- `ModuleCat.ofHom φ`, with values in the unit coefficient module `𝔽₂`, applies as `φ`
    have hw0 : w = 0 := h w <| AddMonoidHom.ext fun x ↦ by
      rw [modTwoKronecker_apply, hw]
      exact hφ (show X.singularHomologyReductionModTwo n x ∈ _ by simp)
    rw [hw0, map_zero] at hw
    have hy0 := congr(ModuleCat.Hom.hom $hw y)
    rw [ModuleCat.hom_zero, LinearMap.zero_apply] at hy0
    exact hφy hy0.symm
  · intro h w hw
    refine hκ.1 ?_
    rw [map_zero]
    ext y
    obtain ⟨x, rfl⟩ := h y
    simpa [modTwoKronecker_apply] using DFunLike.congr_fun hw x

variable (X n) in
/-- *A mod-two class of degree $`n + 1` is determined by its values on integral classes* exactly
when multiplication by two is injective on $`H_n(X; \mathbb{Z})`: then and only then is the
reduction modulo two onto $`H_{n+1}(X; \mathbb{F}_2)`. -/
theorem injective_modTwoKronecker_succ_iff :
    Function.Injective (X.modTwoKronecker (n + 1)) ↔
      Function.Injective fun y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj X ↦ (2 : ℤ) • y := by
  rw [X.injective_modTwoKronecker_iff_surjective,
    X.surjective_singularHomologyReductionModTwo_succ_iff]

end TopCat
