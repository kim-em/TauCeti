/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.LinearAlgebra.Alternating.Derivation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie module of alternating maps

Let $`M` and $`N` be modules over a Lie algebra $`L`. Then $`L` acts on the $`R`-linear
alternating maps $`\omega` from $`M` to $`N` in arguments indexed by $`\iota`
({name}`AlternatingMap`) by
$`[x, \omega](v) = [x, \omega(v)] - \sum_i \omega(\operatorname{update}(v, i, [x, v(i)]))`,
extending Mathlib's action {name}`LinearMap.instLieRingModule` on linear maps. The first term is the
action on the values and the second is the derivation induced by the action on the arguments
({name}`LinearMap.alternatingDerivation`). For $`M = L` acting on itself by the adjoint action,
these are the cochains of the Chevalley–Eilenberg complex of $`L` with coefficients in $`N`, and
$`[x, \omega]` is the Lie derivative of $`\omega` along $`x`.

Inserting a first argument intertwines the action up to the action on that argument
({forward}`AlternatingMap.curryLeft_lie`); this is the identity $`[L_x, \iota_y] = \iota_{[x, y]}`
between Lie derivatives and interior products.

If a second Lie algebra $`L'` acts on $`M`, $`N` and $`L` through derivations of the action of $`L`
({name}`IsLieTower` for $`L'`, $`L`, $`M` and {name}`IsLieTower` for $`L'`, $`L`, $`N`), then it
also acts on alternating maps through derivations of the action of $`L`
({forward}`AlternatingMap.instIsLieTower`). For an ideal $`L` of $`L'`, this is how $`L'` acts on
the Chevalley–Eilenberg cochains of $`L`.

The action is natural: maps of arguments and values intertwining the action of $`y` with that of
$`x` intertwine $`[y, -]` with $`[x, -]` on alternating maps
({forward}`AlternatingMap.compLinearMap_lie_eq_compAlternatingMap_lie`).

## References

* C. Chevalley and S. Eilenberg, _Cohomology theory of Lie groups and Lie algebras_,
  Trans. Amer. Math. Soc. 63 (1948), 85–124.
-/

public section

open Function

namespace AlternatingMap

variable {R L M N ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [Fintype ι] [DecidableEq ι]

/-- A Lie algebra acting on {lean}`M` and {lean}`N` acts on alternating maps from {lean}`M` to
{lean}`N`, on the values and, as a derivation, on the arguments. -/
instance instBracket : Bracket L (M [⋀^ι]→ₗ[R] N) where
  bracket x ω := LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N x) ω -
    (LieModule.toEnd R L M x).alternatingDerivation ω

/-- The action splits into the action on values and the derivation on arguments. -/
theorem lie_def (x : L) (ω : M [⋀^ι]→ₗ[R] N) :
    ⁅x, ω⁆ = LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N x) ω -
      (LieModule.toEnd R L M x).alternatingDerivation ω :=
  (rfl)

/-- The value of {lean}`⁅x, ω⁆`: the action on the value of {lean}`ω`, minus the values of {lean}`ω`
with {lean}`x` acting on one argument at a time. -/
@[simp]
theorem lie_apply (x : L) (ω : M [⋀^ι]→ₗ[R] N) (v : ι → M) :
    ⁅x, ω⁆ v = ⁅x, ω v⁆ - ∑ i, ω (update v i ⁅x, v i⁆) := by
  simp [lie_def, LinearMap.alternatingDerivation_apply]

/-- The action on alternating maps is a Lie ring module: the actions on values commute with the
derivations, and both are representations. -/
instance instLieRingModule : LieRingModule L (M [⋀^ι]→ₗ[R] N) where
  add_lie x y ω := by
    simp only [lie_def, map_add, LinearMap.compAlternatingMapₗ_apply,
      LinearMap.add_compAlternatingMap, LinearMap.add_apply, LinearMap.alternatingDerivation_add]
    abel
  lie_add x ω ω' := by
    simp only [lie_def, map_add]
    abel
  leibniz_lie x y ω := by
    set X := LieModule.toEnd R L M x
    set Y := LieModule.toEnd R L M y
    set ρ := fun a : L ↦ LinearMap.compAlternatingMapₗ (ι := ι) (M := M) R (LieModule.toEnd R L N a)
    -- The actions on values commute with the derivations, so only the commutators of the actions
    -- on values and of the derivations remain.
    have hcomm (a : L) (f : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] N) :
        ρ a (f.alternatingDerivation ω) = f.alternatingDerivation (ρ a ω) :=
      (f.alternatingDerivation_compAlternatingMap _ ω).symm
    have hval : ρ ⁅x, y⁆ ω = ρ x (ρ y ω) - ρ y (ρ x ω) := by
      ext v
      simp [ρ]
    have hXY : LieModule.toEnd R L M ⁅x, y⁆ = X ∘ₗ Y - Y ∘ₗ X := by
      ext m
      simp [X, Y]
    have hder := X.alternatingDerivation_alternatingDerivation_sub Y ω
    rw [sub_eq_iff_eq_add] at hder
    simp only [lie_def, map_sub, LinearMap.sub_apply, hXY, LinearMap.alternatingDerivation_sub]
    rw [hval, hcomm, hcomm, hder]
    abel

/-- The action on alternating maps is {lean}`R`-bilinear. -/
instance instLieModule : LieModule R L (M [⋀^ι]→ₗ[R] N) where
  smul_lie t x ω := by
    ext v
    simp [Finset.smul_sum, smul_sub]
  lie_smul t x ω := by
    ext v
    simp [Finset.smul_sum, smul_sub]

/-- If a second Lie algebra {lean}`L'` acts on {lean}`L`, {lean}`M` and {lean}`N` so that {lean}`L'`
acts on {lean}`M` and on {lean}`N` through derivations of the action of {lean}`L`
({lean}`IsLieTower L' L M`, {lean}`IsLieTower L' L N`), then it acts on alternating maps from
{lean}`M` to {lean}`N` through derivations of the action of {lean}`L`. For an ideal {lean}`L` of a
Lie algebra {lean}`L'`, this is the action of {lean}`L'` on the Chevalley–Eilenberg cochains of
{lean}`L`. -/
instance instIsLieTower {L' : Type*} [LieRing L'] [LieAlgebra R L'] [Bracket L' L]
    [LieRingModule L' M] [LieModule R L' M] [LieRingModule L' N] [LieModule R L' N]
    [IsLieTower L' L M] [IsLieTower L' L N] : IsLieTower L' L (M [⋀^ι]→ₗ[R] N) where
  leibniz_lie x y ω := by
    -- As for `instLieRingModule`, the actions on values commute with the derivations, so only the
    -- commutators of the actions on values and of the derivations remain.
    have hcomm (g : N →ₗ[R] N) (f : M →ₗ[R] M) (ω : M [⋀^ι]→ₗ[R] N) :
        LinearMap.compAlternatingMapₗ R g (f.alternatingDerivation ω) =
          f.alternatingDerivation (LinearMap.compAlternatingMapₗ R g ω) :=
      (f.alternatingDerivation_compAlternatingMap _ ω).symm
    have hval : LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L' N x)
        (LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N y) ω) =
          LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N ⁅x, y⁆) ω +
            LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L N y)
              (LinearMap.compAlternatingMapₗ R (LieModule.toEnd R L' N x) ω) := by
      ext v
      simp [leibniz_lie x y]
    have hXY : LieModule.toEnd R L M ⁅x, y⁆ =
        LieModule.toEnd R L' M x ∘ₗ LieModule.toEnd R L M y -
          LieModule.toEnd R L M y ∘ₗ LieModule.toEnd R L' M x := by
      ext m
      simp [leibniz_lie x y m]
    have hder := (LieModule.toEnd R L' M x).alternatingDerivation_alternatingDerivation_sub
      (LieModule.toEnd R L M y) ω
    rw [sub_eq_iff_eq_add] at hder
    simp only [lie_def, map_sub, hXY, LinearMap.alternatingDerivation_sub, LinearMap.sub_apply,
      hcomm, hval, hder]
    abel

/-- Inserting {lean}`y` as the first argument of {lean}`⁅x, ω⁆` is the action of {lean}`x` on
{lean}`ω.curryLeft y`, corrected by inserting {lean}`⁅x, y⁆` instead. -/
theorem curryLeft_lie {n : ℕ} (x : L) (ω : M [⋀^Fin (n + 1)]→ₗ[R] N) (y : M) :
    ⁅x, ω⁆.curryLeft y = ⁅x, ω.curryLeft y⁆ - ω.curryLeft ⁅x, y⁆ := by
  ext v
  simp [Fin.sum_univ_succ, Matrix.vecCons, ← Fin.cons_update, Fin.update_cons_zero]
  abel

/-- Naturality of the action: if $`g : M' \to M` and $`f : N' \to N` intertwine the action of
{lean}`y` with that of {lean}`x`, then $`\omega \circ g = f \circ \omega'` implies
{lean}`(⁅x, ω⁆).compLinearMap g = f.compAlternatingMap ⁅y, ω'⁆`. -/
theorem compLinearMap_lie_eq_compAlternatingMap_lie {L' M' N' : Type*} [LieRing L']
    [LieAlgebra R L']
    [AddCommGroup M'] [Module R M'] [LieRingModule L' M'] [LieModule R L' M']
    [AddCommGroup N'] [Module R N'] [LieRingModule L' N'] [LieModule R L' N']
    {g : M' →ₗ[R] M} {f : N' →ₗ[R] N} {x : L} {y : L'} (hg : ∀ m, g ⁅y, m⁆ = ⁅x, g m⁆)
    (hf : ∀ n, f ⁅y, n⁆ = ⁅x, f n⁆) {ω : M [⋀^ι]→ₗ[R] N} {ω' : M' [⋀^ι]→ₗ[R] N'}
    (h : ω.compLinearMap g = f.compAlternatingMap ω') :
    ⁅x, ω⁆.compLinearMap g = f.compAlternatingMap ⁅y, ω'⁆ := by
  have h' (w : ι → M') : ω (fun i ↦ g (w i)) = f (ω' w) := by simpa using congr($h w)
  ext v
  simp [← h', hf, apply_update (fun _ ↦ ⇑g), hg]

end AlternatingMap
