/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
-- Proof-only: `Point.cast_some`, the coordinates of a point transported along `AddEquiv.cast`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restriction of the Galois cohomology of an elliptic curve along a field extension

Let $`W` be a Weierstrass curve over a field $`K`, let $`L/K` be an arbitrary field extension, and
let $`\tau` (a $`K`-algebra homomorphism from $`K^s` to $`L^s`) be a $`K`-embedding of separable
closures. Applying $`\tau` to coordinates maps the points of $`W` over $`K^s` to the points of
$`W/L` over $`L^s`,

```
W.pointCoeffBaseChange τ : E(Kˢ) → E(Lˢ),
```

and this map is equivariant along the induced map of absolute Galois groups
$`\operatorname{absoluteGaloisGroupMap}(\tau) : G_L \to G_K`
({forward}`WeierstrassCurve.pointCoeffBaseChange_smul`). It therefore induces restriction maps

```
W.pointRes τ : H¹(G_K, E(Kˢ)) → H¹(G_L, E(Lˢ)),
W.torsionRes τ m : H¹(G_K, E(Kˢ)[m]) → H¹(G_L, E(Lˢ)[m]),
```

which commute with the map induced by the inclusion $`E[m] \to E`
({forward}`WeierstrassCurve.pointRes_torsionCoeffIncl`). When $`L` is a completion $`K_v` of a
global field, these are the localisation maps at $`v`, out of which the Selmer and Shafarevich–Tate
groups are cut.

The group and coordinate maps depend on $`\tau`, but their induced cohomology maps do not:
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.EmbeddingIndependence")}`WeierstrassCurve.pointRes_eq_pointRes`
and
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.EmbeddingIndependence")}`WeierstrassCurve.torsionRes_eq_torsionRes`
in {module -checked}`TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.EmbeddingIndependence`
prove independence of this choice.

The main result is that restriction is compatible with the Kummer maps
({forward}`WeierstrassCurve.torsionRes_kummerMap`): the restriction of the Kummer class of
$`P \in E(K)` is the Kummer class over $`L` of the image of $`P` in $`E(L)`. This is what lets the
image of a local Kummer map serve as the local condition at $`L` of the $`m`-Selmer group.

## Main definitions

* {forward}`WeierstrassCurve.pointCoeffBaseChange`: the equivariant map $`E(K^s) \to E(L^s)` along
  $`\tau`.
* {forward}`WeierstrassCurve.torsionCoeffBaseChange`: its restriction $`E(K^s)[m] \to E(L^s)[m]`.
* {forward}`WeierstrassCurve.pointRes`: restriction $`H^1(G_K, E(K^s)) \to H^1(G_L, E(L^s))`.
* {forward}`WeierstrassCurve.torsionRes`: restriction
  $`H^1(G_K, E(K^s)[m]) \to H^1(G_L, E(L^s)[m])`.

## Main results

* {forward}`WeierstrassCurve.pointCoeffBaseChange_smul`:
  $`\operatorname{pointCoeffBaseChange}(\tau)` is equivariant along
  $`\operatorname{absoluteGaloisGroupMap}(\tau)`.
* {forward}`WeierstrassCurve.pointCoeffBaseChange_pointCoeffEquiv`: it is Mathlib's point map along
  $`\tau`.
* {forward}`WeierstrassCurve.pointCoeffBaseChange_basePointCoeff`: on points of $`E(K)` it is base
  change to $`L`.
* {forward}`WeierstrassCurve.pointCoeffBaseChange_pointCoeffBaseChange`,
  {forward}`WeierstrassCurve.torsionCoeffBaseChange_torsionCoeffBaseChange`: the maps compose in a
  tower $`K \to L \to M`, up to the identification of $`(W/L)/M` with $`W/M`.
* {forward}`WeierstrassCurve.pointCoeffBaseChange_bijective`,
  {forward}`WeierstrassCurve.torsionCoeffBaseChange_bijective`: the coordinate maps along a
  bijective embedding of separable closures are bijective.
* {forward}`WeierstrassCurve.forall_smul_eq_torsionCoeff_baseChange`: along a bijective embedding,
  $`G_L` acts trivially on $`E(L^s)[m]` once it acts trivially on $`E(K^s)[m]`.
* {forward}`WeierstrassCurve.pointRes_torsionCoeffIncl`: restriction commutes with
  $`H^1(G, E[m]) \to H^1(G, E)`.
* {forward}`WeierstrassCurve.torsionRes_kummerMap`: restriction commutes with the Kummer maps.

## Implementation notes

The restriction maps follow the pullback of the Kummer classes of the multiplicative group along an
arbitrary field extension,
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic")}`TauCeti.kummerCoeffBaseChange`
and
{name (scope := "TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic")}`TauCeti.explicitMap1_kummerMap`
in {module -checked}`TauCeti.FieldTheory.GaloisCohomology.Kummer.Basic`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], X.4.
-/

public section

noncomputable section

namespace WeierstrassCurve

open TauCeti TauCeti.ContCohomology

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L] (W : WeierstrassCurve K)
  (τ : SeparableClosure K →ₐ[K] SeparableClosure L)

/-! ### The map on points over the separable closures -/

/-- Applying {lean}`τ` to the coordinates of a nonsingular point of {lean}`W` over $`K^s` gives a
nonsingular point of {lean}`W⁄L` over $`L^s`. -/
theorem nonsingular_baseChange_separableClosure {x y : SeparableClosure K}
    (h : (W⁄(SeparableClosure K)).toAffine.Nonsingular x y) :
    ((W⁄L)⁄(SeparableClosure L)).toAffine.Nonsingular (τ x) (τ y) :=
  (show (W⁄L)⁄(SeparableClosure L) = W⁄(SeparableClosure L) from
    W.map_baseChange (IsScalarTower.toAlgHom K L (SeparableClosure L))).symm ▸
    (W.toAffine.baseChange_nonsingular (S := K) (f := τ) τ.injective x y).2 h

open scoped Classical in
/-- *The map $`E(K^s) \to E(L^s)` along an embedding $`\tau` (a $`K`-algebra homomorphism from
$`K^s` to $`L^s`)* of separable closures: it applies {lean}`τ` to the coordinates of a point. -/
def pointCoeffBaseChange : W.PointCoeff →+ (W⁄L).PointCoeff :=
  (W⁄L).pointCoeffEquiv.toAddMonoidHom.comp <|
    (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure L) => V.toAffine.Point)
      (show (W⁄L)⁄(SeparableClosure L) = W⁄(SeparableClosure L) from
        W.map_baseChange
          (IsScalarTower.toAlgHom K L (SeparableClosure L))).symm).toAddMonoidHom.comp <|
    (Affine.Point.map (W' := W.toAffine) τ).comp W.pointCoeffEquiv.symm.toAddMonoidHom

open scoped Classical in
/-- {lean}`W.pointCoeffBaseChange τ` is Mathlib's point map along {lean}`τ`, read on {lean}`W⁄L`
through the identification of $`W/L^s` with $`(W/L)/L^s`. -/
theorem pointCoeffBaseChange_pointCoeffEquiv (P : (W⁄(SeparableClosure K)).toAffine.Point) :
    W.pointCoeffBaseChange τ (W.pointCoeffEquiv P) =
      (W⁄L).pointCoeffEquiv
        (AddEquiv.cast (M := fun V : WeierstrassCurve (SeparableClosure L) => V.toAffine.Point)
          (show (W⁄L)⁄(SeparableClosure L) = W⁄(SeparableClosure L) from
            W.map_baseChange (IsScalarTower.toAlgHom K L (SeparableClosure L))).symm
          (Affine.Point.map τ P)) := by
  simp only [pointCoeffBaseChange, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply]

open scoped Classical in
/-- {lean}`W.pointCoeffBaseChange τ` applies {lean}`τ` to both coordinates of an affine point. -/
@[simp]
theorem pointCoeffBaseChange_pointCoeffEquiv_some {x y : SeparableClosure K}
    (h : (W⁄(SeparableClosure K)).toAffine.Nonsingular x y) :
    W.pointCoeffBaseChange τ (W.pointCoeffEquiv (.some x y h)) =
      (W⁄L).pointCoeffEquiv (.some _ _ (W.nonsingular_baseChange_separableClosure τ h)) := by
  simp only [pointCoeffBaseChange, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, Affine.Point.map_some, AddEquiv.cast_apply]
  rw [Affine.Point.cast_some (show (W⁄L)⁄(SeparableClosure L) = W⁄(SeparableClosure L) from
    W.map_baseChange (IsScalarTower.toAlgHom K L (SeparableClosure L))).symm]

open scoped Classical in
/-- *{lean}`W.pointCoeffBaseChange τ` is equivariant* along
$`\operatorname{absoluteGaloisGroupMap}(\tau) : G_L \to G_K`. -/
@[simp]
theorem pointCoeffBaseChange_smul (g : AbsoluteGaloisGroup L) (P : W.PointCoeff) :
    W.pointCoeffBaseChange τ (absoluteGaloisGroupMap τ g • P) = g • W.pointCoeffBaseChange τ P := by
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, smul_zero, map_zero, smul_zero]
  · rw [smul_pointCoeffEquiv, Affine.Point.map_some, pointCoeffBaseChange_pointCoeffEquiv_some,
      pointCoeffBaseChange_pointCoeffEquiv_some, smul_pointCoeffEquiv, Affine.Point.map_some]
    simp only [AlgEquiv.coe_toAlgHom, absoluteGaloisGroupMap_commutes]

open scoped Classical in
/-- Precomposing an embedding by a Galois automorphism composes the coordinate map with
the same automorphism's action on points. -/
theorem pointCoeffBaseChange_comp (σ : AbsoluteGaloisGroup K) (P : W.PointCoeff) :
    W.pointCoeffBaseChange (τ.comp σ.toAlgHom) P = W.pointCoeffBaseChange τ (σ • P) := by
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero, smul_zero]
  · rw [smul_pointCoeffEquiv, Affine.Point.map_some,
      pointCoeffBaseChange_pointCoeffEquiv_some, pointCoeffBaseChange_pointCoeffEquiv_some]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]

variable [DecidableEq K] [DecidableEq L] in
/-- *On points of $`E(K)`, {lean}`W.pointCoeffBaseChange τ` is base change to {lean}`L`*: the image
in $`E(L^s)` of a point of $`E(K)` is the image of its base change in $`E(L)`. -/
@[simp]
theorem pointCoeffBaseChange_basePointCoeff (P : W.toAffine.Point) :
    W.pointCoeffBaseChange τ (W.basePointCoeff P) =
      (W⁄L).basePointCoeff (W.toAffine.pointMap L P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, map_zero, map_zero, map_zero, map_zero]
  · rw [basePointCoeff_some, Affine.pointMap_some, basePointCoeff_some]
    -- The certificates `basePointCoeff_some` produces are stated against `W` rather than `W⁄K`,
    -- so they only typecheck after unfolding; abstracting them lets the coordinate lemma fire.
    generalize_proofs h₁ h₂
    rw [pointCoeffBaseChange_pointCoeffEquiv_some]
    simp only [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

/-! ### The map on $`m`-torsion -/

variable (m : ℕ)

/-- *The map $`E(K^s)[m] \to E(L^s)[m]`* along {lean}`τ`, the restriction of
{lean}`W.pointCoeffBaseChange τ`. -/
def torsionCoeffBaseChange : W.TorsionCoeff m →+ (W⁄L).TorsionCoeff m :=
  ((W.pointCoeffBaseChange τ).comp (AddSubgroup.torsionBy W.PointCoeff m).subtype).codRestrict _
    fun P => by
      rw [AddSubgroup.torsionBy.nsmul_iff, AddMonoidHom.comp_apply, ← map_nsmul,
        AddSubgroup.coe_subtype, AddSubgroup.torsionBy.nsmul_iff.1 P.property, map_zero]

@[simp]
theorem coe_torsionCoeffBaseChange (P : W.TorsionCoeff m) :
    (W.torsionCoeffBaseChange τ m P : (W⁄L).PointCoeff) = W.pointCoeffBaseChange τ P :=
  (rfl)

/-- *{lean}`W.torsionCoeffBaseChange τ m` is equivariant* along
$`\operatorname{absoluteGaloisGroupMap}(\tau) : G_L \to G_K`. -/
@[simp]
theorem torsionCoeffBaseChange_smul (g : AbsoluteGaloisGroup L) (P : W.TorsionCoeff m) :
    W.torsionCoeffBaseChange τ m (absoluteGaloisGroupMap τ g • P) =
      g • W.torsionCoeffBaseChange τ m P :=
  Subtype.ext <| by
    rw [coe_torsionCoeffBaseChange, coe_smul_torsionCoeff, coe_smul_torsionCoeff,
      coe_torsionCoeffBaseChange, pointCoeffBaseChange_smul]

/-- Precomposing an embedding by a Galois automorphism composes its map on torsion points
with the same automorphism's action. -/
theorem torsionCoeffBaseChange_comp (σ : AbsoluteGaloisGroup K) (m : ℕ)
    (P : W.TorsionCoeff m) :
    W.torsionCoeffBaseChange (τ.comp σ.toAlgHom) m P =
      W.torsionCoeffBaseChange τ m (σ • P) := by
  apply Subtype.ext
  rw [coe_torsionCoeffBaseChange, coe_torsionCoeffBaseChange, coe_smul_torsionCoeff,
    pointCoeffBaseChange_comp]

/-! ### Bijectivity along a bijective embedding -/

variable {τ} in
open scoped Classical in
/-- *Along a bijective embedding of separable closures, $`E(K^s) \to E(L^s)` is bijective.* -/
theorem pointCoeffBaseChange_bijective (hτ : Function.Bijective τ) :
    Function.Bijective (W.pointCoeffBaseChange τ) := by
  let e : SeparableClosure K ≃ₐ[K] SeparableClosure L := AlgEquiv.ofBijective τ hτ
  -- The point map along `τ` is injective, with right inverse the point map along `e.symm`.
  have hmap : Function.Bijective (Affine.Point.map (W' := W.toAffine) τ) := by
    refine ⟨Affine.Point.map_injective _, fun Q ↦ ⟨Affine.Point.map e.symm.toAlgHom Q, ?_⟩⟩
    rcases Q with _ | ⟨x, y, h⟩
    · rfl
    · simp only [Affine.Point.map_some]
      congr <;> exact e.apply_symm_apply _
  simp only [pointCoeffBaseChange, AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom]
  exact (W⁄L).pointCoeffEquiv.bijective.comp <| (AddEquiv.cast _).bijective.comp <|
    hmap.comp W.pointCoeffEquiv.symm.bijective

variable {τ} in
/-- *Along a bijective embedding of separable closures, $`E(K^s)[m] \to E(L^s)[m]` is bijective.* -/
theorem torsionCoeffBaseChange_bijective (hτ : Function.Bijective τ) :
    Function.Bijective (W.torsionCoeffBaseChange τ m) := by
  -- `torsionCoeffBaseChange τ m` is the transport of `m`-torsion along `pointCoeffBaseChange τ`.
  let e := AddEquiv.ofBijective (W.pointCoeffBaseChange τ) (W.pointCoeffBaseChange_bijective hτ)
  have h : ⇑(W.torsionCoeffBaseChange τ m) = e.torsionByCongr m := funext fun _ ↦ Subtype.ext <| by
    rw [coe_torsionCoeffBaseChange, AddEquiv.torsionByCongr_apply_coe, AddEquiv.ofBijective_apply]
  exact h ▸ (e.torsionByCongr m).bijective

variable {τ} in
/-- *Rational {lean}`m`-torsion descends along a bijective embedding of separable closures*: if
$`G_L` acts trivially on $`E(K^s)[m]` through {lean}`absoluteGaloisGroupMap τ`, then it acts
trivially on $`E(L^s)[m]`. -/
theorem forall_smul_eq_torsionCoeff_baseChange (hτ : Function.Bijective τ)
    (h : ∀ (g : AbsoluteGaloisGroup L) (Q : W.TorsionCoeff m), absoluteGaloisGroupMap τ g • Q = Q)
    (g : AbsoluteGaloisGroup L) (P : (W⁄L).TorsionCoeff m) : g • P = P := by
  obtain ⟨Q, rfl⟩ := (W.torsionCoeffBaseChange_bijective m hτ).2 P
  rw [← W.torsionCoeffBaseChange_smul, h]

/-! ### Towers of extensions

The identification of $`(W/L)/M` with $`W/M` is Mathlib's {name}`WeierstrassCurve.map_baseChange` at
{name}`IsScalarTower.toAlgHom` for $`K`, $`L`, $`M`, whose underlying ring homomorphism is
{name}`algebraMap` from $`L` to $`M`; the {tactic}`show` in the statements below only restates it in
terms of base change. -/

section Tower

variable {M : Type*} [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  (τ' : SeparableClosure L →ₐ[L] SeparableClosure M)
  (τ'' : SeparableClosure K →ₐ[K] SeparableClosure M)

open scoped Classical in
/-- *The coordinate maps compose in a tower* $`K \to L \to M`: if $`\tau'' : K^s \to M^s` is the
composite of $`\tau : K^s \to L^s` and $`\tau' : L^s \to M^s`, mapping
$`E(K^s) \to E(L^s) \to E(M^s)` along {lean}`τ` and {lean}`τ'` is mapping along {lean}`τ''`,
followed by the identification of {lean}`(W⁄L)⁄M` with {lean}`W⁄M`. -/
theorem pointCoeffBaseChange_pointCoeffBaseChange (hτ : ∀ x, τ'' x = τ' (τ x))
    (P : W.PointCoeff) :
    (W⁄L).pointCoeffBaseChange τ' (W.pointCoeffBaseChange τ P) =
      AddEquiv.cast (M := PointCoeff) (show (W⁄L)⁄M = W⁄M from
        W.map_baseChange (IsScalarTower.toAlgHom K L M)).symm
        (W.pointCoeffBaseChange τ'' P) := by
  obtain ⟨P, rfl⟩ := W.pointCoeffEquiv.surjective P
  rcases P with _ | ⟨x, y, h⟩
  · simp only [← Affine.Point.zero_def, map_zero]
  · rw [pointCoeffBaseChange_pointCoeffEquiv_some, pointCoeffBaseChange_pointCoeffEquiv_some,
      pointCoeffBaseChange_pointCoeffEquiv_some, cast_pointCoeffEquiv_some]
    simp only [hτ]

/-- *The maps on {lean}`m`-torsion compose in a tower* $`K \to L \to M`, as in
{name}`WeierstrassCurve.pointCoeffBaseChange_pointCoeffBaseChange`. -/
theorem torsionCoeffBaseChange_torsionCoeffBaseChange (hτ : ∀ x, τ'' x = τ' (τ x)) (m : ℕ)
    (P : W.TorsionCoeff m) :
    (W⁄L).torsionCoeffBaseChange τ' m (W.torsionCoeffBaseChange τ m P) =
      AddEquiv.cast (M := fun V : WeierstrassCurve M ↦ V.TorsionCoeff m)
        (show (W⁄L)⁄M = W⁄M from
          W.map_baseChange (IsScalarTower.toAlgHom K L M)).symm
        (W.torsionCoeffBaseChange τ'' m P) :=
  Subtype.ext <| by
    rw [coe_torsionCoeffBaseChange, coe_torsionCoeffBaseChange, coe_cast_torsionCoeff,
      coe_torsionCoeffBaseChange, pointCoeffBaseChange_pointCoeffBaseChange W τ τ' τ'' hτ]

end Tower

/-! ### Restriction on first cohomology -/

/-- *Restriction $`H^1(G_K, E(K^s)) \to H^1(G_L, E(L^s))`* along {lean}`τ`: pullback along the
compatible pair
$`(\operatorname{absoluteGaloisGroupMap}(\tau), \operatorname{pointCoeffBaseChange}(\tau))`. -/
def pointRes :
    H1 (AbsoluteGaloisGroup K) W.PointCoeff →+ H1 (AbsoluteGaloisGroup L) (W⁄L).PointCoeff :=
  explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (W.pointCoeffBaseChange τ)
    continuous_of_discreteTopology (W.pointCoeffBaseChange_smul τ)

/-- {lean}`W.pointRes τ` is the pullback along
$`(\operatorname{absoluteGaloisGroupMap}(\tau), \operatorname{pointCoeffBaseChange}(\tau))`. -/
theorem pointRes_eq_explicitMap1 :
    W.pointRes τ = explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (W.pointCoeffBaseChange τ)
      continuous_of_discreteTopology (W.pointCoeffBaseChange_smul τ) :=
  (rfl)

/-- *Restriction $`H^1(G_K, E(K^s)[m]) \to H^1(G_L, E(L^s)[m])`* along {lean}`τ`: pullback along the
compatible pair
$`(\operatorname{absoluteGaloisGroupMap}(\tau), \operatorname{torsionCoeffBaseChange}(\tau, m))`. -/
def torsionRes :
    H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m) →+
      H1 (AbsoluteGaloisGroup L) ((W⁄L).TorsionCoeff m) :=
  explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (W.torsionCoeffBaseChange τ m)
    continuous_of_discreteTopology (W.torsionCoeffBaseChange_smul τ m)

/-- {lean}`W.torsionRes τ m` is the pullback along
$`(\operatorname{absoluteGaloisGroupMap}(\tau), \operatorname{torsionCoeffBaseChange}(\tau, m))`. -/
theorem torsionRes_eq_explicitMap1 :
    W.torsionRes τ m =
      explicitMap1 _ _ _ _ (absoluteGaloisGroupMap τ) (W.torsionCoeffBaseChange τ m)
        continuous_of_discreteTopology (W.torsionCoeffBaseChange_smul τ m) :=
  (rfl)

/-- *Restriction commutes with $`H^1(G, E[m]) \to H^1(G, E)`*, the map induced by the inclusion
$`E[m] \to E`. -/
@[simp]
theorem pointRes_torsionCoeffIncl (c : H1 (AbsoluteGaloisGroup K) (W.TorsionCoeff m)) :
    W.pointRes τ (explicitCoeff1 _ _ (W.torsionCoeffIncl m) continuous_of_discreteTopology c) =
      explicitCoeff1 _ _ ((W⁄L).torsionCoeffIncl m) continuous_of_discreteTopology
        (W.torsionRes τ m c) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1, pointRes, torsionRes]
  exact explicitMap1_explicitMap1_of_comp_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by ext; rfl) (by ext; simp) c

/-! ### Compatibility with the Kummer maps -/

variable [DecidableEq K] [DecidableEq L] [W.IsElliptic] {m} (hm : IsUnit (m : K))

/-- *Restriction carries Kummer classes to Kummer classes*: the restriction to {lean}`L` of the
Kummer class of $`P \in E(K)` is the Kummer class of the image of {lean}`P` in $`E(L)`. -/
theorem torsionRes_kummerMap (P : W.toAffine.Point) :
    W.torsionRes τ m (W.kummerMap m hm P) =
      (W⁄L).kummerMap m (by simpa using hm.map (algebraMap K L)) (W.toAffine.pointMap L P) := by
  obtain ⟨Q, hQ⟩ := (W.kummerShortExact m hm).proj_surjective (W.basePointCoeff P)
  rw [kummerShortExact_proj, nsmulAddMonoidHom_apply] at hQ
  have hQ' : m • W.pointCoeffBaseChange τ Q = (W⁄L).basePointCoeff (W.toAffine.pointMap L P) := by
    rw [← map_nsmul, hQ, pointCoeffBaseChange_basePointCoeff]
  rw [kummerMap_eq_H1pi hm hQ, kummerMap_eq_H1pi _ hQ', torsionRes, H1pi,
    QuotientAddGroup.mk'_apply, explicitMap1_mk]
  congr 1
  refine Subtype.ext <| funext fun g => Subtype.ext ?_
  rw [cocyclesMap1_apply, coe_torsionCoeffBaseChange, coe_kummerCocycle, coe_kummerCocycle, map_sub,
    pointCoeffBaseChange_smul]

end WeierstrassCurve
