/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.Zariski.SheafEquivLimit
import TauCeti.AlgebraicGeometry.Scheme.RangeBasicOpen

/-!
# Examples for the Zariski sheaf comparison

This file checks the comparison `TauCeti.CommAlgCat.zariskiSheafEquiv` between Zariski sheaves of
sets on LRS-schemes over `Spec R` and algebraic Zariski sheaves of sets on three examples.

* The restriction of the sheaf represented by the affine line `𝔸¹ = Spec R[X]` has `A`-points `A`,
  and that of the open subscheme `𝔾ₘ = D(X) ⊆ 𝔸¹` has `A`-points `Aˣ`: a point of `𝔸¹` lands in
  `D(X)` exactly when its coordinate is a unit.
* The inverse of `zariskiSheafEquiv` extends an algebraic Zariski sheaf `F` by a limit of the
  values `F(Γ(U))` over the affine opens `U` (`TauCeti.CommAlgCat.zariskiSheafEquivInverseObjIso`).
  On the disjoint union `X = ∐ₙ Spec R` of countably many copies of `Spec R`, which is not
  quasi-compact for `R ≠ 0`, and on the sheaf represented by an LRS-scheme `Y` over `Spec R`, this
  limit is the infinite product `∏ₙ Y(R)` of the `R`-points of `Y`. This agrees with the morphisms
  `X ⟶ Y` computed in `Over (Spec R)`.

## Main declarations

* `TauCeti.CommAlgCat.zariskiSheafEquivYonedaAffineLineEquiv`,
  `TauCeti.CommAlgCat.zariskiSheafEquivYonedaMultiplicativeGroupEquiv`: the points of `𝔸¹` and
  of `𝔾ₘ`.
* `CategoryTheory.Over.limitAffineOpensSigmaSpecOverEquiv`: the affine-open limit at `∐ₙ Spec R`,
  which is not quasi-compact for `R ≠ 0` (`TauCeti.CommAlgCat.not_compactSpace_sigmaSpecOver`).
-/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace TauCeti.CommAlgCat

variable (R : Type u) [CommRing R]

/-- `Spec R` over itself, as the relative spectrum of the `R`-algebra `R`. -/
noncomputable abbrev specSelfOver : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (_root_.CommAlgCat.of R R))

/-- The disjoint union `∐ₙ Spec R` of countably many copies of `Spec R`, over `Spec R`. It is not
quasi-compact when `R ≠ 0`. -/
noncomputable abbrev sigmaSpecOver : Over (Spec (CommRingCat.of R)) :=
  ∐ fun _ : ℕ ↦ specSelfOver R

/-- For `R ≠ 0`, the disjoint union `∐ₙ Spec R` is not quasi-compact: its points over the
infinitely many summands cannot lie in finitely many of them. -/
theorem not_compactSpace_sigmaSpecOver [Nontrivial R] : ¬ CompactSpace (sigmaSpecOver R).left := by
  intro h
  let g : ℕ → Scheme.{u} := fun _ ↦ Spec (CommRingCat.of R)
  -- The underlying scheme of the coproduct in `Over (Spec R)` is the coproduct of schemes.
  have : CompactSpace ↑(∐ g : Scheme.{u}) := by
    have : CompactSpace ((Over.forget (Spec (CommRingCat.of R))).obj (sigmaSpecOver R)) := h
    exact (Scheme.homeoOfIso (PreservesCoproduct.iso (Over.forget (Spec (CommRingCat.of R)))
      (fun _ : ℕ ↦ specSelfOver R))).compactSpace
  -- Finitely many of the disjoint summands cover it, but a point of another summand is missed.
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun n ↦ ((Sigma.ι g n).opensRange : Set ↑(∐ g : Scheme.{u})))
    (fun n ↦ (Sigma.ι g n).opensRange.isOpen)
    fun x _ ↦ by
      obtain ⟨n, y, rfl⟩ := (sigmaOpenCover g).exists_eq x
      exact Set.mem_iUnion.2 ⟨n, y, rfl⟩
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset s
  obtain ⟨x⟩ := (inferInstance : Nonempty (Spec (CommRingCat.of R)))
  obtain ⟨n, hn, hx⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (Sigma.ι g m x)))
  have hd := disjoint_opensRange_sigmaι g n m (ne_of_mem_of_not_mem hn hm)
  exact absurd (hd.le_bot ⟨hx, ⟨x, rfl⟩⟩) (by simp)

variable {R}

/-- Morphisms out of `∐ₙ Spec R` over `Spec R` are sequences of `R`-points. -/
noncomputable def _root_.CategoryTheory.Over.sigmaSpecOverHomEquiv
    (Y : Over (Spec (CommRingCat.of R))) :
    (sigmaSpecOver R ⟶ Y) ≃ (ℕ → ((pointsFunctor R).obj Y).obj (op (op (.of R R)))) where
  toFun f n := Sigma.ι (fun _ : ℕ ↦ specSelfOver R) n ≫ f
  invFun g := Sigma.desc (f := fun _ : ℕ ↦ specSelfOver R) g
  left_inv _ := Sigma.hom_ext _ _ fun n ↦ Sigma.ι_comp_desc _ n
  right_inv g := funext fun n ↦ Sigma.ι_comp_desc (f := fun _ : ℕ ↦ specSelfOver R) g n

/-- **The affine-open limit on a non-quasi-compact scheme.** For an LRS-scheme `Y` over `Spec R`,
the limit over the affine opens `U` of `∐ₙ Spec R` of the `Γ(U)`-points of `Y`, which computes the
inverse of `zariskiSheafEquiv` on the restricted Yoneda sheaf of `Y`, is the infinite product
`∏ₙ Y(R)` of the `R`-points of `Y`: it agrees with the morphisms `∐ₙ Spec R ⟶ Y` over `Spec R`. -/
noncomputable def _root_.CategoryTheory.Over.limitAffineOpensSigmaSpecOverEquiv
    (Y : Over (Spec (CommRingCat.of R))) :
    limit ((affineOpensAlgΓ (sigmaSpecOver R)).op ⋙ ((zariskiSheafEquiv R).functor.obj
        ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj Y)).obj) ≃
      (ℕ → ((pointsFunctor R).obj Y).obj (op (op (.of R R)))) :=
  ((zariskiSheafEquivInverseObjIso (sigmaSpecOver R) _).symm ≪≫
      (((sheafToPresheaf _ _).mapIso ((zariskiSheafEquiv R).unitIso.app
        ((Scheme.zariskiTopology.over (Spec (CommRingCat.of R))).yoneda.obj Y))).app
          (op (sigmaSpecOver R))).symm).toEquiv.trans
    Y.sigmaSpecOverHomEquiv

section Gm

variable (R)

/-- The affine line `𝔸¹ = Spec R[X]` over `Spec R`. -/
noncomputable abbrev affineLineOver : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj (op (_root_.CommAlgCat.of R (Polynomial R)))

/-- The coordinate function of `𝔸¹`. -/
noncomputable abbrev affineLineCoord : Γ((affineLineOver R).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv Polynomial.X

/-- The multiplicative group `𝔾ₘ`, the open subscheme `D(X)` of `𝔸¹` over `Spec R` where the
coordinate is invertible. -/
noncomputable abbrev multiplicativeGroupOver : Over (Spec (CommRingCat.of R)) :=
  (Scheme.overOpensFunctor (affineLineOver R)).obj
    ((affineLineOver R).left.basicOpen (affineLineCoord R))

variable {R}

/-- **Points of the affine line.** The `A`-valued points of `𝔸¹` over `Spec R` are the elements
of `A`. -/
noncomputable def pointsFunctorAffineLineEquiv (A : _root_.CommAlgCat.{u} R) :
    ((pointsFunctor R).obj (affineLineOver R)).obj (op (op A)) ≃ A :=
  (AlgebraicGeometry.algSpecHomEquivAlgHom (R := CommRingCat.of R) (.of R (Polynomial R)) A).trans
    (Polynomial.aevalEquiv R A).symm

/-- The image of the `A`-point `x` of `𝔸¹` is the pullback of the coordinate along `x`. -/
theorem pointsFunctorAffineLineEquiv_apply (A : _root_.CommAlgCat.{u} R)
    (x : ((pointsFunctor R).obj (affineLineOver R)).obj (op (op A))) :
    pointsFunctorAffineLineEquiv A x =
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom (x.left.appTop (affineLineCoord R)) :=
  AlgebraicGeometry.algSpecHomEquivAlgHom_eq_appTop x Polynomial.X

/-- **Points of the multiplicative group.** The `A`-valued points of the open subscheme
`𝔾ₘ = D(X)` of `𝔸¹` over `Spec R` are the units of `A`: a point of `𝔸¹` lands in `D(X)` exactly
when its coordinate is a unit. -/
noncomputable def pointsFunctorMultiplicativeGroupEquiv (A : _root_.CommAlgCat.{u} R) :
    ((pointsFunctor R).obj (multiplicativeGroupOver R)).obj (op (op A)) ≃ Aˣ :=
  (Scheme.overOpensFunctorHomEquiv _).trans <|
    ((pointsFunctorAffineLineEquiv A).subtypeEquiv fun x ↦ by
      rw [@Scheme.Hom.range_subset_basicOpen_iff _ _
        (inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))), pointsFunctorAffineLineEquiv_apply]
      exact (isUnit_map_iff
        (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv _).symm).trans
    { toFun a := a.property.unit
      invFun u := ⟨u, u.isUnit⟩
      left_inv _ := rfl
      right_inv _ := Units.ext rfl }

/-- The restriction to affines of the Zariski sheaf represented by `𝔸¹` has `A`-points `A`
(`CategoryTheory.Over.zariskiSheafEquiv_yoneda` and `pointsFunctorAffineLineEquiv`). -/
noncomputable def zariskiSheafEquivYonedaAffineLineEquiv (A : _root_.CommAlgCat.{u} R) :
    ((zariskiSheafEquiv R).functor.obj ((Scheme.zariskiTopology.over
      (Spec (CommRingCat.of R))).yoneda.obj (affineLineOver R))).obj.obj (op (op A)) ≃ A :=
  (Equiv.cast (congrArg (fun P ↦ P.obj (op (op A))) (Over.zariskiSheafEquiv_yoneda _))).trans
    (pointsFunctorAffineLineEquiv A)

/-- The restriction to affines of the Zariski sheaf represented by `𝔾ₘ ⊆ 𝔸¹` has `A`-points `Aˣ`
(`CategoryTheory.Over.zariskiSheafEquiv_yoneda` and `pointsFunctorMultiplicativeGroupEquiv`). -/
noncomputable def zariskiSheafEquivYonedaMultiplicativeGroupEquiv (A : _root_.CommAlgCat.{u} R) :
    ((zariskiSheafEquiv R).functor.obj ((Scheme.zariskiTopology.over
      (Spec (CommRingCat.of R))).yoneda.obj (multiplicativeGroupOver R))).obj.obj (op (op A)) ≃
      Aˣ :=
  (Equiv.cast (congrArg (fun P ↦ P.obj (op (op A))) (Over.zariskiSheafEquiv_yoneda _))).trans
    (pointsFunctorMultiplicativeGroupEquiv A)

end Gm

end TauCeti.CommAlgCat
