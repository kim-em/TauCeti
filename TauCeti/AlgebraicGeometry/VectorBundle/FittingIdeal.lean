/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.IdealSheaf.Piecewise
public import TauCeti.AlgebraicGeometry.Modules.FittingIdeal.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.IdealSheaf.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.RingTheory.FittingIdeal.Projective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fitting ideals and the rank of finite locally free sheaves

The Fitting ideal sheaves of a finite locally free sheaf $`E` detect its rank:
$`\operatorname{Fitt}_k(E)` is zero exactly when $`E` has rank greater than $`k` at every point, and
it is the unit ideal exactly when $`E` has rank at most $`k` at every point.

Let $`M` be a quasi-coherent module of finite type on a scheme $`X` whose pullback along a morphism
$`j : V \longrightarrow X` is finite locally free. Its rank on $`V` decides in the same way whether
$`\operatorname{Fitt}_k(M)` pulls back to the zero ideal or to the unit ideal on $`V`. If $`j` is
scheme-theoretically dominant, for instance the inclusion of a scheme-theoretically dense open,
$`\operatorname{Fitt}_k(M)` is zero as soon as it pulls back to zero on $`V`, so the rank on $`V`
also decides whether $`\operatorname{Fitt}_k(M)` is zero.

The rank may vary. For a locally constant function $`\rho` on $`X`, the ideal sheaf that is
$`\operatorname{Fitt}_r(M)` on $`\rho^{-1}(r)`
({name}`AlgebraicGeometry.Scheme.IdealSheafData.piecewise`) pulls back to the unit ideal on $`V`
exactly when the rank of $`M` on $`V` is at most $`\rho`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fittingIdeal_eq_bot_iff`,
  {forward}`TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.fittingIdeal_eq_top_iff`: the Fitting
  ideals of a finite locally free sheaf in terms of its rank.
* {forward}`AlgebraicGeometry.Scheme.Modules.comap_fittingIdeal_eq_bot_iff`,
  {forward}`AlgebraicGeometry.Scheme.Modules.comap_fittingIdeal_eq_top_iff`: the pullback of
  $`\operatorname{Fitt}_k(M)` to $`V` in terms of the rank of $`M` on $`V`.
* {forward}`AlgebraicGeometry.Scheme.Modules.fittingIdeal_eq_bot_iff_of_isSchemeTheoreticallyDominant`:
  the vanishing of $`\operatorname{Fitt}_k(M)` on $`X` in terms of the rank of $`M` on $`V`.
* {forward}`AlgebraicGeometry.Scheme.Modules.comap_piecewise_fittingIdeal_eq_top_iff`,
  {forward}`AlgebraicGeometry.Scheme.Modules.comap_fiberClopens_ι_fittingIdeal_eq_bot_iff`: the same
  criteria for a locally constant function $`\rho` in place of one rank.

## References

* [The Stacks Project, Tag 0C3G](https://stacks.math.columbia.edu/tag/0C3G): finite locally free
  modules of rank $`r` and their Fitting ideals.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
  (hE : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E.obj, U)) {k : ℕ}

/-- The {lean}`k`-th Fitting ideal of a finite locally free sheaf is zero if and only if the rank of
the sheaf is greater than {lean}`k` at every point. -/
theorem fittingIdeal_eq_bot_iff : E.obj.fittingIdeal hE k = ⊥ ↔ ∀ x, k < E.rank x := by
  rw [← E.forall_rankAtStalk_sections_iff (P := (k < ·)), Scheme.IdealSheafData.ext_iff,
    funext_iff]
  refine forall_congr' fun U ↦ ?_
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 E.property U U.property
  rw [Scheme.Modules.fittingIdeal_ideal, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  exact fittingIdeal_eq_bot_iff_forall_lt_rankAtStalk

/-- The {lean}`k`-th Fitting ideal of a finite locally free sheaf is the unit ideal if and only if
the rank of the sheaf is at most {lean}`k` at every point. -/
theorem fittingIdeal_eq_top_iff : E.obj.fittingIdeal hE k = ⊤ ↔ ∀ x, E.rank x ≤ k := by
  rw [← E.forall_rankAtStalk_sections_iff (P := (· ≤ k)), Scheme.IdealSheafData.ext_iff,
    funext_iff]
  refine forall_congr' fun U ↦ ?_
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.1 E.property U U.property
  rw [Scheme.Modules.fittingIdeal_ideal, Scheme.IdealSheafData.ideal_top, Pi.top_apply]
  exact fittingIdeal_eq_top_iff_forall_rankAtStalk_le

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X V : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
  (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (j : V ⟶ X)
  (h : isFiniteLocallyFree V ((pullback j).obj M)) {k : ℕ}

/-- Let {lean}`M` be quasi-coherent of finite type on {lean}`X` and $`j : V \longrightarrow X` a
morphism along which {lean}`M` pulls back to a finite locally free sheaf. Then
$`\operatorname{Fitt}_k(M)` pulls back to the zero ideal on {lean}`V` if and only if that sheaf has
rank greater than {lean}`k` at every point. -/
theorem comap_fittingIdeal_eq_bot_iff :
    (M.fittingIdeal hM k).comap j = ⊥ ↔ ∀ v, k < FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  rw [← fittingIdeal_pullback]
  exact FiniteLocallyFreeSheaf.fittingIdeal_eq_bot_iff ⟨_, h⟩ _

/-- Let {lean}`M` be quasi-coherent of finite type on {lean}`X` and $`j : V \longrightarrow X` a
morphism along which {lean}`M` pulls back to a finite locally free sheaf. Then
$`\operatorname{Fitt}_k(M)` pulls back to the unit ideal on {lean}`V`, that is, the image of
{lean}`V` misses the closed subscheme cut out by $`\operatorname{Fitt}_k(M)`, if and only if that
sheaf has rank at most {lean}`k` at every point. -/
theorem comap_fittingIdeal_eq_top_iff :
    (M.fittingIdeal hM k).comap j = ⊤ ↔ ∀ v, FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v ≤ k := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  rw [← fittingIdeal_pullback]
  exact FiniteLocallyFreeSheaf.fittingIdeal_eq_top_iff ⟨_, h⟩ _

/-- Let {lean}`M` be quasi-coherent of finite type on {lean}`X` and $`j : V \longrightarrow X` a
scheme-theoretically dominant morphism along which {lean}`M` pulls back to a finite locally free
sheaf. Then $`\operatorname{Fitt}_k(M)` is zero on {lean}`X` if and only if that sheaf has rank
greater than {lean}`k` at every point of {lean}`V`. -/
theorem fittingIdeal_eq_bot_iff_of_isSchemeTheoreticallyDominant
    [IsSchemeTheoreticallyDominant j] :
    M.fittingIdeal hM k = ⊥ ↔ ∀ v, k < FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v := by
  rw [← M.comap_fittingIdeal_eq_bot_iff hM j h,
    IdealSheafData.comap_eq_bot_iff_of_isSchemeTheoreticallyDominant]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable {X T : Scheme.{u}} (E : FiniteLocallyFreeSheaf X)
  (hE : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(E.obj, U)) {k : ℕ} (g : T ⟶ X)

/-- The {lean}`k`-th Fitting ideal of a finite locally free sheaf {lean}`E` pulls back to zero along
{lean}`g` if and only if {lean}`E` has rank greater than {lean}`k` at every point of the image of
{lean}`g`. -/
theorem comap_fittingIdeal_eq_bot_iff :
    (E.obj.fittingIdeal hE k).comap g = ⊥ ↔ ∀ t, k < E.rank (g t) := by
  rw [E.obj.comap_fittingIdeal_eq_bot_iff hE g
    (Scheme.Modules.isFiniteLocallyFree_pullback g E.property)]
  simp only [rank_mk_pullback_obj_apply]

/-- The {lean}`k`-th Fitting ideal of a finite locally free sheaf {lean}`E` pulls back to the unit
ideal along {lean}`g` if and only if {lean}`E` has rank at most {lean}`k` at every point of the
image of {lean}`g`. -/
theorem comap_fittingIdeal_eq_top_iff :
    (E.obj.fittingIdeal hE k).comap g = ⊤ ↔ ∀ t, E.rank (g t) ≤ k := by
  rw [E.obj.comap_fittingIdeal_eq_top_iff hE g
    (Scheme.Modules.isFiniteLocallyFree_pullback g E.property)]
  simp only [rank_mk_pullback_obj_apply]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry

variable {X V : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
  (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)) (ρ : LocallyConstant X ℕ)
  (j : V ⟶ X) (h : isFiniteLocallyFree V ((pullback j).obj M))

/-- The ideal sheaf given by $`\operatorname{Fitt}_r(M)` on $`\rho^{-1}(r)` pulls back to the unit
ideal on {lean}`V` if and only if the rank of {lean}`M` on {lean}`V` is at most {lean}`ρ`. -/
theorem comap_piecewise_fittingIdeal_eq_top_iff :
    (IdealSheafData.piecewise ρ (M.fittingIdeal hM)).comap j = ⊤ ↔
      ∀ v, FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v ≤ ρ (j v) := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  have key (r : ℕ) : ((M.fittingIdeal hM r).comap j).comap
      (Scheme.Opens.ι ((ρ.comap j.base.hom).fiberClopens r).toOpens) = ⊤ ↔
        ∀ v, ρ (j v) = r → FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v ≤ r := by
    rw [← fittingIdeal_pullback, FiniteLocallyFreeSheaf.comap_fittingIdeal_eq_top_iff ⟨_, h⟩]
    exact LocallyConstant.forall_fiberClopens_iff
      (P := fun v ↦ FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v ≤ r)
  simp only [IdealSheafData.comap_piecewise, IdealSheafData.piecewise_eq_iff,
    IdealSheafData.comap_top, key]
  exact ⟨fun H v ↦ H _ v rfl, fun H r v hv ↦ (H v).trans_eq hv⟩

/-- Let $`j : V \longrightarrow X` be scheme-theoretically dominant. Then
$`\operatorname{Fitt}_k(M)` vanishes on $`\rho^{-1}(r)` if and only if the rank of {lean}`M` is
greater than {lean}`k` at every point of {lean}`V` over $`\rho^{-1}(r)`. -/
theorem comap_fiberClopens_ι_fittingIdeal_eq_bot_iff [IsSchemeTheoreticallyDominant j] {r k : ℕ} :
    (M.fittingIdeal hM k).comap (Scheme.Opens.ι (ρ.fiberClopens r).toOpens) = ⊥ ↔
      ∀ v, ρ (j v) = r → k < FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v := by
  have := isFiniteType_of_finite_sections M fun U hU ↦ hM ⟨U, hU⟩
  rw [IdealSheafData.comap_fiberClopens_ι_eq_bot_iff_of_isSchemeTheoreticallyDominant ρ j,
    ← fittingIdeal_pullback, FiniteLocallyFreeSheaf.comap_fittingIdeal_eq_bot_iff ⟨_, h⟩]
  exact LocallyConstant.forall_fiberClopens_iff
    (P := fun v ↦ k < FiniteLocallyFreeSheaf.rank ⟨_, h⟩ v)

end AlgebraicGeometry.Scheme.Modules
