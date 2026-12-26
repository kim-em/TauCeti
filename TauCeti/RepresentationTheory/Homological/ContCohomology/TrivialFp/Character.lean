/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialFp.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit
import scripts.DocRoles

set_option doc.verso true

/-!
# The homogeneous cocycle of a character and its cup products

A continuous character $`\chi : G \to \mathbb{F}_p` of a topological group $`G` is a homogeneous
one-cocycle $`(g_0, g_1) \mapsto \chi(g_0^{-1} g_1)` with trivial $`\mathbb{F}_p` coefficients
({forward}`TauCeti.characterCocycle`), and its class is the class attached to $`\chi` by the
identification {name}`TauCeti.cohomFpLinearEquivContinuousZModDual` of $`H^1(G, \mathbb{F}_p)` with
the continuous $`\mathbb{F}_p`-dual of $`G`
({forward}`TauCeti.cohomFpLinearEquivContinuousZModDual_symm_apply`). This gives every class of
$`H^1(G, \mathbb{F}_p)` an explicit representative on Mathlib's homogeneous cochains, on which the
cup product $`H^1 \times H^1 \to H^2` of {name}`TauCeti.cupFp` is computed by the Alexander–Whitney
formula $`(\chi \smile \psi)(g_0, g_1, g_2) = \chi(g_0^{-1} g_1) \psi(g_1^{-1} g_2)`.

The one consequence drawn here is a *symmetry test for the vanishing of a cup product*: the
coboundary of an invariant one-cochain $`w`, evaluated at $`(1, x, xy)`, is
$`w(1, y) - w(1, xy) + w(1, x)`, which is unchanged by exchanging $`x` and $`y` when they commute.
So if $`a \smile b = 0` in $`H^2(G, \mathbb{F}_p)` for classes $`a, b` of $`H^1(G, \mathbb{F}_p)`
with characters $`\chi, \psi`, then $`\chi(x) \psi(y) = \chi(y) \psi(x)` for all commuting
$`x, y \in G` ({forward}`TauCeti.mul_eq_mul_of_cupFp_eq_zero`). Contrapositively, two characters
that are not proportional on a pair of commuting elements have a nonzero cup product; this is how
the cup product of an abelian pro-$`p` group such as $`\mathbb{Z}_p \times \mathbb{Z}_p` is shown to
be nondegenerate.

## Main definitions

* {forward}`TauCeti.characterCochain`, {forward}`TauCeti.characterCocycle`: the homogeneous
  one-cocycle $`(g_0, g_1) \mapsto \chi(g_0^{-1} g_1)` of a continuous character $`\chi`.

## Main results

* {forward}`TauCeti.cohomFpLinearEquivContinuousZModDual_symm_apply`: the class attached to a
  character is the class of its homogeneous cocycle.
* {forward}`TauCeti.cohomFpLinearEquivContinuousZModDual_cohomFpMap`: pullback of degree-one classes
  is precomposition of their characters.
* {forward}`TauCeti.mul_eq_mul_of_cupFp_eq_zero`: if $`a \smile b = 0` then the characters
  $`\chi, \psi` of $`a, b` satisfy $`\chi(x) \psi(y) = \chi(y) \psi(x)` for commuting $`x` and $`y`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., I §1.4.
* J.-P. Serre, _Galois Cohomology_, Springer (1997), Chapter I, §4.5.
-/

public section

namespace TauCeti

open CategoryTheory _root_.ContinuousCohomology TopRep

universe u

variable (p : ℕ) {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Homogeneous cochains with trivial coefficients -/

/-- A homogeneous one-cochain with trivial coefficients is determined by its values at $`(1, g)`:
$`a g_0 g_1 = a 1 (g_0^{-1} g_1)`. -/
theorem homogeneousCochains_trivialFp_one_apply_eq (a : (homogeneousCochains (trivialFp p G)).X 1)
    (g₀ g₁ : G) : a.val g₀ g₁ = a.val 1 (g₀⁻¹ * g₁) := by
  rw [homogeneousCochains.apply_eq_ρ_apply_one, trivialFp_ρ_apply_apply]

/-! ### The cocycle of a character -/

/-- The homogeneous one-cochain $`(g_0, g_1) \mapsto \chi(g_0^{-1} g_1)` of a continuous character
$`\chi : G \to \mathbb{F}_p`, with trivial $`\mathbb{F}_p` coefficients. -/
noncomputable def characterCochain (χ : continuousZModDual p G) :
    (homogeneousCochains (trivialFp p G)).X 1 :=
  ⟨ContinuousMap.curry ⟨fun q : G × G ↦
      (trivialFpEquiv p G).symm (Multiplicative.toAdd (Additive.toMul χ (q.1⁻¹ * q.2))),
      continuous_of_discreteTopology.comp (continuous_toAdd.comp
        ((Additive.toMul χ).continuous.comp (continuous_fst.inv.mul continuous_snd)))⟩,
    fun g ↦ by
      ext h k
      simp only [ContRepresentation.coind₁_apply_apply, trivialFp_ρ_apply_apply,
        ContinuousMap.curry_apply, ContinuousMap.coe_mk]
      rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]⟩

/-- The value of the cochain of {lean}`χ` at $`(g_0, g_1)` is $`\chi(g_0^{-1} g_1)`, lifted to the
coefficients. -/
-- Not a `simp` lemma: the carrier of the homogeneous cochains is the iterated function space
-- `C(G, C(G, X.V))` only after unfolding the coinduction, which `simp` does not do when matching
-- the left-hand side; use it with `rw`.
theorem characterCochain_apply (χ : continuousZModDual p G) (g₀ g₁ : G) :
    (characterCochain p χ).val g₀ g₁ =
      (trivialFpEquiv p G).symm (Multiplicative.toAdd (Additive.toMul χ (g₀⁻¹ * g₁))) :=
  (rfl)

/-- The cochain of a character is a cocycle. -/
theorem d_characterCochain (χ : continuousZModDual p G) :
    ((homogeneousCochains (trivialFp p G)).d 1 (1 + 1)).hom (characterCochain p χ) = 0 := by
  apply Subtype.ext
  ext g₀ g₁ g₂
  rw [homogeneousCochains.d_one_apply, characterCochain_apply, characterCochain_apply,
    characterCochain_apply, ← map_sub, ← map_sub, Submodule.coe_zero, zero_apply,
    zero_apply, zero_apply, ← map_zero (trivialFpEquiv p G).symm]
  congr 1
  have h : Additive.toMul χ (g₀⁻¹ * g₂) =
      Additive.toMul χ (g₀⁻¹ * g₁) * Additive.toMul χ (g₁⁻¹ * g₂) := by
    rw [← map_mul, mul_assoc, mul_inv_cancel_left]
  rw [h, toAdd_mul]
  abel

/-- The homogeneous one-cocycle $`(g_0, g_1) \mapsto \chi(g_0^{-1} g_1)` of a continuous character
$`\chi : G \to \mathbb{F}_p`. -/
noncomputable def characterCocycle (χ : continuousZModDual p G) : cocycles (trivialFp p G) 1 :=
  (homogeneousCochains (trivialFp p G)).cyclesMkOfEq (characterCochain p χ) (1 + 1)
    (CochainComplex.next ℕ 1) (d_characterCochain p χ)

/-- The underlying cochain of the cocycle of {lean}`χ` is {lean}`characterCochain p χ`. -/
-- Not a `simp` lemma: `simp` rewrites the ambient object
-- `(homogeneousCochains (trivialFp p G)).X 1` on the left-hand side through
-- `CategoryTheory.Functor.mapHomologicalComplex_obj_X`, so the statement is not in `simp`-normal
-- form; use it with `rw` or `simp only`.
theorem iCycles_characterCocycle (χ : continuousZModDual p G) :
    (homogeneousCochains (trivialFp p G)).iCycles 1 (characterCocycle p χ) =
      characterCochain p χ :=
  HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _

/-! ### The class of a character -/

/-- The character attached to the class of the homogeneous cocycle of {lean}`χ` is {lean}`χ`. -/
@[simp]
theorem cohomFpLinearEquivContinuousZModDual_π_characterCocycle (χ : continuousZModDual p G) :
    cohomFpLinearEquivContinuousZModDual p G (π (trivialFp p G) 1 (characterCocycle p χ)) = χ := by
  apply Additive.toMul.injective
  ext g
  apply Multiplicative.toAdd.injective
  rw [cohomFpLinearEquivContinuousZModDual_π_apply, iCycles_characterCocycle,
    characterCochain_apply, inv_one, one_mul, LinearEquiv.apply_symm_apply]

/-- *The class of a character* is the class of its homogeneous cocycle
$`(g_0, g_1) \mapsto \chi(g_0^{-1} g_1)`: the inverse of
{name}`TauCeti.cohomFpLinearEquivContinuousZModDual`, computed on Mathlib's homogeneous cochains,
which is the form a cup-product computation consumes. -/
-- Not a `simp` lemma: the inverse identification is the intended normal form of the class of a
-- character, and this lemma unfolds it to a representative.
theorem cohomFpLinearEquivContinuousZModDual_symm_apply (χ : continuousZModDual p G) :
    (cohomFpLinearEquivContinuousZModDual p G).symm χ =
      π (trivialFp p G) 1 (characterCocycle p χ) :=
  (cohomFpLinearEquivContinuousZModDual p G).symm_apply_eq.2
    (cohomFpLinearEquivContinuousZModDual_π_characterCocycle p χ).symm

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- The identification of degree-one cohomology with continuous characters is natural in the
group: pullback of cohomology classes corresponds to precomposition of characters. -/
theorem cohomFpLinearEquivContinuousZModDual_cohomFpMap (f : H →ₜ* G)
    (x : cohomFp p G 1) :
    cohomFpLinearEquivContinuousZModDual p H (cohomFpMap p f 1 x) =
      f.continuousZModDualMap (cohomFpLinearEquivContinuousZModDual p G x) := by
  let χ := cohomFpLinearEquivContinuousZModDual p G x
  apply (cohomFpLinearEquivContinuousZModDual p H).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  calc
    cohomFpMap p f 1 x =
        cohomFpMap p f 1 ((cohomFpLinearEquivContinuousZModDual p G).symm χ) := by
      simp only [χ, LinearEquiv.symm_apply_apply]
    _ = cohomFpMap p f 1 (π (trivialFp p G) 1 (characterCocycle p χ)) := by
      rw [cohomFpLinearEquivContinuousZModDual_symm_apply]
    _ = π (trivialFp p H) 1
        (_root_.ContinuousCohomology.cocyclesResMap f
          (eqToHom (res_trivialFp_hom p f.toMonoidHom)) 1 (characterCocycle p χ)) := by
      rw [cohomFpMap_def, ContinuousCohomology.map_π_apply]
    _ = π (trivialFp p H) 1 (characterCocycle p (f.continuousZModDualMap χ)) := by
      congr 1
      apply (TopRep.homogeneousCochains (trivialFp p H)).iCycles_injective 1
      let f' : (trivialFp p G).V →+ (trivialFp p H).V :=
        ((trivialFpEquiv p H).symm.toLinearMap ∘ₗ
          (trivialFpEquiv p G).toLinearMap).toAddMonoidHom
      have hf (m : (trivialFp p G).V) :
          (eqToHom (res_trivialFp_hom p f.toMonoidHom)).hom m = f' m :=
        (trivialFpEquiv p H).injective <| by
          simpa [f'] using trivialFpEquiv_eqToHom_res_trivialFp_hom p f.toMonoidHom m
      have hf'_symm_apply (z : ZMod p) :
          f' ((trivialFpEquiv p G).symm z) = (trivialFpEquiv p H).symm z := by
        apply (trivialFpEquiv p H).injective
        simp [f']
      apply Subtype.ext
      ext h₀ h₁
      refine (ContinuousCohomology.iCycles_cocyclesMap_one_apply f
        (eqToHom (res_trivialFp_hom p f.toMonoidHom)) (characterCocycle p χ) f' hf h₀ h₁).trans ?_
      rw [iCycles_characterCocycle, iCycles_characterCocycle,
        characterCochain_apply, characterCochain_apply, hf'_symm_apply]
      apply (trivialFpEquiv p H).injective
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rw [ContinuousMonoidHom.toMul_continuousZModDualMap_apply]
      rw [map_mul f, map_inv f]
    _ = (cohomFpLinearEquivContinuousZModDual p H).symm
        (f.continuousZModDualMap χ) :=
      (cohomFpLinearEquivContinuousZModDual_symm_apply p _).symm

/-! ### The symmetry test for the cup product -/

/-- *A vanishing cup product forces a symmetry on commuting elements.* Let $`\chi` and $`\psi` be
the characters of the classes {lean}`a` and {lean}`b` of $`H^1(G, \mathbb{F}_p)`. If
$`a \smile b = 0` in $`H^2(G, \mathbb{F}_p)`, then $`\chi(x) \psi(y) = \chi(y) \psi(x)` for every
pair of commuting elements $`x, y` of {lean}`G`. Indeed the cup product is then the coboundary of an
invariant one-cochain $`w`, whose value at $`(1, x, xy)` is $`w(1, y) - w(1, xy) + w(1, x)`, which
is symmetric in {lean}`x` and {lean}`y` when $`xy = yx`. -/
theorem mul_eq_mul_of_cupFp_eq_zero {a b : cohomFp p G 1} (h : cupFp p G a b = 0) {x y : G}
    (hxy : Commute x y) :
    Multiplicative.toAdd (Additive.toMul (cohomFpLinearEquivContinuousZModDual p G a) x) *
        Multiplicative.toAdd (Additive.toMul (cohomFpLinearEquivContinuousZModDual p G b) y) =
      Multiplicative.toAdd (Additive.toMul (cohomFpLinearEquivContinuousZModDual p G a) y) *
        Multiplicative.toAdd (Additive.toMul (cohomFpLinearEquivContinuousZModDual p G b) x) := by
  -- `a` and `b` are the classes of the homogeneous cocycles of their characters.
  rw [← (cohomFpLinearEquivContinuousZModDual p G).symm_apply_apply a,
    ← (cohomFpLinearEquivContinuousZModDual p G).symm_apply_apply b,
    cohomFpLinearEquivContinuousZModDual_symm_apply,
    cohomFpLinearEquivContinuousZModDual_symm_apply, cupFp_π] at h
  obtain ⟨w, hw⟩ := ((homogeneousCochains (trivialFp p G)).homologyπ_eq_zero_iff 2 (m := 1)
    (CochainComplex.prev_nat_succ 1)).1 h
  -- The coboundary of `w` is the cup product of the two cocycles, as homogeneous two-cochains.
  have hw' := congrArg ((homogeneousCochains (trivialFp p G)).iCycles (1 + 1)) hw
  rw [HomologicalComplex.iCycles_toCycles_apply, TopPairing.iCycles_cupCocycles,
    iCycles_characterCocycle, iCycles_characterCocycle] at hw'
  -- Evaluate at `(1, x, x * y)` and at `(1, y, y * x)`.
  have h₁ := ContinuousMap.congr_fun (ContinuousMap.congr_fun (ContinuousMap.congr_fun
    (congrArg Subtype.val hw') 1) x) (x * y)
  have h₂ := ContinuousMap.congr_fun (ContinuousMap.congr_fun (ContinuousMap.congr_fun
    (congrArg Subtype.val hw') 1) y) (y * x)
  -- The evaluation lemmas are stated on the carriers `C(G, C(G, C(G, X.V)))` of the resolution,
  -- which are the carriers of the homogeneous cochains only after unfolding the coinduction; `rw`
  -- unfolds that much, `simp` does not.
  rw [homogeneousCochains.d_one_apply, TopPairing.cupCochain_one_one_apply, characterCochain_apply,
    characterCochain_apply] at h₁ h₂
  simp only [fpPairing_bil_apply, LinearEquiv.apply_symm_apply, inv_one, one_mul,
    inv_mul_cancel_left] at h₁ h₂
  apply (trivialFpEquiv p G).symm.injective
  rw [← h₁, ← h₂, homogeneousCochains_trivialFp_one_apply_eq p w x (x * y),
    homogeneousCochains_trivialFp_one_apply_eq p w y (y * x), inv_mul_cancel_left,
    inv_mul_cancel_left, hxy.eq]
  abel

end TauCeti
