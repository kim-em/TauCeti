/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Lefschetz
public import TauCeti.AlgebraicTopology.Cohomology.Shriek
import scripts.DocRoles

set_option doc.verso true

/-!
# Shriek maps through Lefschetz duality

Let $`X` be a compact Hausdorff space and $`\iota : M \to X` an open embedding of an oriented
$`m`-manifold whose complement $`\partial X = X \setminus \iota(M)` is collared, such as the closure
{forward_lean}`Ū` of a relatively compact open set $`U` with smooth boundary in a manifold. Capping
absolute cohomology with the fundamental class $`[X, \partial X]` relative to the boundary is a map
$`D_X : H^p(X; L) \to H_{m-p}(X, \partial X; L)`
({name}`TauCeti.HomologicalOrientation.absoluteCapFundamentalClassRel`), which is bijective by
Lefschetz duality when $`\partial X` is itself a manifold
({name}`TauCeti.HomologicalOrientation.bijective_absoluteCapFundamentalClassRel`). Shriek maps
between $`X` and closed oriented manifolds are defined from it exactly as between closed manifolds
({name}`TauCeti.HomologicalOrientation.shriek`), with $`D_X` in place of a Poincaré duality map.

* For a continuous map $`\pi : X \to Q` to a closed oriented $`n`-manifold, the shriek map
  ({forward}`TauCeti.HomologicalOrientation.shriekIntoRel`)

  $`\pi_! = D_X \circ \pi^* \circ D_Q^{-1} : H_q(Q; L) \to H_{q'}(X, \partial X; L)`, $`p + q = n`,
  $`p + q' = m`,

  is characterized by $`\pi_!([Q] \frown \alpha) = [X, \partial X] \frown \pi^*\alpha`
  ({forward}`TauCeti.HomologicalOrientation.shriekIntoRel_singularCapAddHom`). Only Poincaré duality
  of $`Q` enters its definition.
* For a continuous map $`\varphi : S \to X` from a closed oriented $`l`-manifold, the shriek map
  ({forward}`TauCeti.HomologicalOrientation.shriekFromRel`)

  $`\varphi_! = D_S \circ \varphi^* \circ D_X^{-1} : H_q(X, \partial X; L) \to H_{q'}(S; L)`,
  $`p + q = m`, $`p + q' = l`,

  is characterized by $`\varphi_!([X, \partial X] \frown \beta) = [S] \frown \varphi^*\beta`
  ({forward}`TauCeti.HomologicalOrientation.shriekFromRel_absoluteCapFundamentalClassRel`). It
  inverts $`D_X`, so it needs the boundary to be a manifold.

Both are compatible with the shriek maps of closed manifolds: $`(g \circ \pi)_! = \pi_! \circ g_!`
({forward}`TauCeti.HomologicalOrientation.shriekIntoRel_comp`),
$`(\varphi \circ \psi)_! = \psi_! \circ \varphi_!`
({forward}`TauCeti.HomologicalOrientation.shriekFromRel_comp`), and the composite through $`X` is
the shriek map of the composite map,

$`\varphi_! \circ \pi_! = (\pi \circ \varphi)_!`

({forward}`TauCeti.HomologicalOrientation.shriekFromRel_comp_shriekIntoRel`).

This gives the singular-homology form of Proposition 5.13 of Barraud, Damian, Humilière and Oancea.
Let $`S` and $`Q` both have dimension $`n`, and suppose $`(\pi \circ \varphi)_*[S] = d \cdot [Q]`.
The kernel of $`\pi_!` lies in that of $`(\pi \circ \varphi)_!`, and
$`(\pi \circ \varphi)_* \circ (\pi \circ \varphi)_! = d \cdot \operatorname{id}`
({name}`TauCeti.HomologicalOrientation.map_shriek`). So every class killed by $`\pi_!` is killed by
$`d` ({forward}`TauCeti.HomologicalOrientation.zsmul_eq_zero_of_shriekIntoRel_eq_zero`); in
particular $`\pi_!` is injective when $`d = \pm1`
({forward}`TauCeti.HomologicalOrientation.injective_shriekIntoRel_of_isUnit`). For a preconnected
$`Q`, $`d` is the degree of $`\pi \circ \varphi`
({forward}`TauCeti.HomologicalOrientation.degree_smul_eq_zero_of_shriekIntoRel_eq_zero`). In the
source, {forward_lean}`X = Ū` for a domain $`U` in the cotangent bundle $`T\cdot Q`, $`\pi` is the
bundle projection and $`\varphi` a map of a closed oriented manifold into $`U`; this kernel controls
which closed characteristics of $`\partial U` the cotangent criterion detects.

## Main definitions

* {forward}`TauCeti.HomologicalOrientation.shriekIntoRel`: the shriek map
  $`H_q(Q; L) \to H_{q'}(X, \partial X; L)` of a map $`X \to Q`.
* {forward}`TauCeti.HomologicalOrientation.shriekFromRel`: the shriek map
  $`H_q(X, \partial X; L) \to H_{q'}(S; L)` of a map $`S \to X`.

## Main results

* {forward}`TauCeti.HomologicalOrientation.shriekIntoRel_singularCapAddHom`,
  {forward}`TauCeti.HomologicalOrientation.shriekFromRel_absoluteCapFundamentalClassRel`: the
  characteristic properties, and {forward}`TauCeti.HomologicalOrientation.shriekIntoRel_unique`,
  {forward}`TauCeti.HomologicalOrientation.shriekFromRel_unique`: the shriek maps are determined by
  them.
* {forward}`TauCeti.HomologicalOrientation.shriekFromRel_comp_shriekIntoRel`:
  $`\varphi_! \circ \pi_! = (\pi \circ \varphi)_!`.
* {forward}`TauCeti.HomologicalOrientation.bijective_shriekIntoRel`: $`\pi_!` is bijective when
  $`\pi` induces a bijection on cohomology and $`\partial X` is a manifold.
* {forward}`TauCeti.HomologicalOrientation.zsmul_eq_zero_of_shriekIntoRel_eq_zero`: if
  $`(\pi \circ \varphi)_*[S] = d \cdot [Q]`, the kernel of $`\pi_!` is $`d`-torsion.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.13 and its proof.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.43 (Lefschetz duality).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Module Topology Set AlgebraicTopology

namespace TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HomologicalOrientation

variable {X M : Type} {N : Type*} [TopologicalSpace X] [TopologicalSpace N] {ι : M → X}
  {f : N → X} [TopologicalSpace M] [T2Space X] [CompactSpace X] [T2Space M] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] {m : ℕ}
  (o : HomologicalOrientation M E m) (hm : finrank ℝ E = m) (hι : IsOpenEmbedding ι)
  (hιf : range ι = (range f)ᶜ) (hf : IsCollared f)
  {Q S S' : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q]
  [TopologicalSpace S] [T2Space S] [CompactSpace S] [TopologicalSpace S'] [T2Space S']
  [CompactSpace S'] {F H H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F Q] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [ChartedSpace H S] [NormedAddCommGroup H'] [NormedSpace ℝ H'] [FiniteDimensional ℝ H']
  [ChartedSpace H' S'] {n l l' : ℕ}
  (oQ : HomologicalOrientation Q F n) (hn : finrank ℝ F = n)
  (oS : HomologicalOrientation S H l) (hl : finrank ℝ H = l) (L : ModuleCat.{0} ℤ)
  {p q q' q'' : ℕ}

/-! ### The shriek map of a map to a closed manifold -/

/-- *The shriek map*
$`\pi_! = D_X \circ \pi^* \circ D_Q^{-1} : H_q(Q; L) \to_{+} H_{q'}(X, \partial X; L)`
of a continuous map $`\pi : X \to Q` to a closed oriented {lean}`n`-manifold, for
$`p + q = n` and $`p + q' = m`. Here $`D_Q` caps with the fundamental class of {lean}`Q`,
invertible by Poincaré duality
({name}`TauCeti.HomologicalOrientation.bijective_singularCapAddHom_fundamentalClass`), and $`D_X`
caps absolute cohomology with the fundamental class $`[X, \partial X]` relative to the boundary
({name}`TauCeti.HomologicalOrientation.absoluteCapFundamentalClassRel`). -/
def shriekIntoRel (π : C(X, Q)) (hq : p + q = n) (hq' : p + q' = m) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q) →+
      (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomology
        (C := ModuleCat.{0} ℤ) L q' :=
  (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q' hq').hom.toAddMonoidHom.comp <|
    (TopCat.singularCohomologyMap (TopCat.ofHom π) p).hom.toAddMonoidHom.comp
      (AddEquiv.ofBijective _
        (oQ.bijective_singularCapAddHom_fundamentalClass hn L p q hq)).symm.toAddMonoidHom

/-- *Characteristic property of the shriek map* of $`\pi : X \to Q`:
$`\pi_!([Q] \frown \alpha) = [X, \partial X] \frown \pi^*\alpha`. -/
@[simp]
theorem shriekIntoRel_singularCapAddHom (π : C(X, Q)) (hq : p + q = n) (hq' : p + q' = m)
    (α : (TopCat.of Q).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq'
        ((TopCat.of Q).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq (oQ.fundamentalClass hn) α) =
      o.absoluteCapFundamentalClassRel hm hι hιf hf L p q' hq'
        ((TopCat.singularCohomologyMap (TopCat.ofHom π) p).hom α) := by
  have hα : (AddEquiv.ofBijective _
      (oQ.bijective_singularCapAddHom_fundamentalClass hn L p q hq)).symm
      ((TopCat.of Q).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq (oQ.fundamentalClass hn) α) = α :=
    (AddEquiv.ofBijective _ _).symm_apply_apply α
  -- Unfolded, `π_!([Q] ⌢ α)` is `D_X(π^*(D_Q⁻¹([Q] ⌢ α)))`.
  exact congrArg (fun a ↦ o.absoluteCapFundamentalClassRel hm hι hιf hf L p q' hq'
    ((TopCat.singularCohomologyMap (TopCat.ofHom π) p).hom a)) hα

/-- The shriek map of $`\pi : X \to Q` is determined by its characteristic property: an additive map
{lean}`g` with $`g([Q] \frown \alpha) = [X, \partial X] \frown \pi^*\alpha` for every $`\alpha` is
$`\pi_!`. -/
theorem shriekIntoRel_unique (π : C(X, Q)) (hq : p + q = n) (hq' : p + q' = m)
    {g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q) →+
      (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomology
        (C := ModuleCat.{0} ℤ) L q'}
    (hg : ∀ α : (TopCat.of Q).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p,
      g ((TopCat.of Q).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq (oQ.fundamentalClass hn) α) =
        o.absoluteCapFundamentalClassRel hm hι hιf hf L p q' hq'
          ((TopCat.singularCohomologyMap (TopCat.ofHom π) p).hom α)) :
    g = o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq' := by
  ext y
  obtain ⟨α, rfl⟩ := (oQ.bijective_singularCapAddHom_fundamentalClass hn L p q hq).2 y
  rw [hg, shriekIntoRel_singularCapAddHom]

/-- *Functoriality*: $`(g \circ \pi)_! = \pi_! \circ g_!` for a continuous map $`\pi : X \to Q` and
a continuous map $`g : Q \to S` of closed oriented manifolds. -/
theorem shriekIntoRel_comp (π : C(X, Q)) (g : C(Q, S)) (hq : p + q = l) (hq' : p + q' = n)
    (hq'' : p + q'' = m) :
    o.shriekIntoRel hm hι hιf hf oS hl L (g.comp π) hq hq'' =
      (o.shriekIntoRel hm hι hιf hf oQ hn L π hq' hq'').comp (oQ.shriek hn oS hl L g hq hq') := by
  refine (shriekIntoRel_unique o hm hι hιf hf oS hl L (g.comp π) hq hq'' fun α ↦ ?_).symm
  rw [AddMonoidHom.comp_apply, shriek_singularCapAddHom, shriekIntoRel_singularCapAddHom,
    TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply]

/-! ### The shriek map of a map from a closed manifold -/

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [ChartedSpace G N] (hG : finrank ℝ G + 1 = m)

/-- *The shriek map*
$`\varphi_! = D_S \circ \varphi^* \circ D_X^{-1} : H_q(X, \partial X; L) \to_{+} H_{q'}(S; L)`
of a continuous map $`\varphi : S \to X` from a closed oriented {lean}`l`-manifold, for $`p + q = m`
and $`p + q' = l`. Here $`D_X` caps absolute cohomology with the fundamental class
$`[X, \partial X]` relative to the boundary, invertible by Lefschetz duality since the boundary is a
manifold of dimension $`m - 1`
({name}`TauCeti.HomologicalOrientation.bijective_absoluteCapFundamentalClassRel`), and $`D_S` caps
with the fundamental class of {lean}`S`. -/
def shriekFromRel (φ : C(S, X)) (hq : p + q = m) (hq' : p + q' = l) :
    (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomology
        (C := ModuleCat.{0} ℤ) L q →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).obj (TopCat.of S) :=
  ((TopCat.of S).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq' (oS.fundamentalClass hl)).comp <|
    (TopCat.singularCohomologyMap (TopCat.ofHom φ) p).hom.toAddMonoidHom.comp
      (AddEquiv.ofBijective (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq).hom
        (o.bijective_absoluteCapFundamentalClassRel hm hι hιf hf L hG p q hq)).symm.toAddMonoidHom

/-- *Characteristic property of the shriek map* of $`\varphi : S \to X`:
$`\varphi_!([X, \partial X] \frown \beta) = [S] \frown \varphi^*\beta`. -/
@[simp]
theorem shriekFromRel_absoluteCapFundamentalClassRel (φ : C(S, X)) (hq : p + q = m)
    (hq' : p + q' = l)
    (β : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p) :
    o.shriekFromRel hm hι hιf hf oS hl L hG φ hq hq'
        (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq β) =
      (TopCat.of S).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq' (oS.fundamentalClass hl)
        ((TopCat.singularCohomologyMap (TopCat.ofHom φ) p).hom β) := by
  have hβ : (AddEquiv.ofBijective (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq).hom
      (o.bijective_absoluteCapFundamentalClassRel hm hι hιf hf L hG p q hq)).symm
      (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq β) = β :=
    (AddEquiv.ofBijective _ _).symm_apply_apply β
  -- Unfolded, `φ_!([X, ∂X] ⌢ β)` is `D_S(φ^*(D_X⁻¹([X, ∂X] ⌢ β)))`.
  exact congrArg (fun b ↦ (TopCat.of S).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq'
    (oS.fundamentalClass hl) ((TopCat.singularCohomologyMap (TopCat.ofHom φ) p).hom b)) hβ

/-- The shriek map of $`\varphi : S \to X` is determined by its characteristic property: an additive
map {lean}`g` with $`g([X, \partial X] \frown \beta) = [S] \frown \varphi^*\beta` for every $`\beta`
is $`\varphi_!`. -/
theorem shriekFromRel_unique (φ : C(S, X)) (hq : p + q = m) (hq' : p + q' = l)
    {g : (TopPair.ofSubset ((range ι)ᶜ : Set (TopCat.of X))).singularHomology
        (C := ModuleCat.{0} ℤ) L q →+
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q').obj L).obj (TopCat.of S)}
    (hg : ∀ β : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p,
      g (o.absoluteCapFundamentalClassRel hm hι hιf hf L p q hq β) =
        (TopCat.of S).singularCapAddHom ℤ (ρ_ _).inv (ρ_ L).hom hq' (oS.fundamentalClass hl)
          ((TopCat.singularCohomologyMap (TopCat.ofHom φ) p).hom β)) :
    g = o.shriekFromRel hm hι hιf hf oS hl L hG φ hq hq' := by
  ext y
  obtain ⟨β, rfl⟩ := (o.bijective_absoluteCapFundamentalClassRel hm hι hιf hf L hG p q hq).2 y
  exact (hg β).trans
    (o.shriekFromRel_absoluteCapFundamentalClassRel hm hι hιf hf oS hl L hG φ hq hq' β).symm

/-- *Functoriality*: $`(\varphi \circ \psi)_! = \psi_! \circ \varphi_!` for a continuous map
$`\varphi : S \to X` and a continuous map $`\psi : S' \to S` of closed oriented manifolds. -/
theorem shriekFromRel_comp (oS' : HomologicalOrientation S' H' l') (hl' : finrank ℝ H' = l')
    (φ : C(S, X)) (ψ : C(S', S)) (hq : p + q = m) (hq' : p + q' = l) (hq'' : p + q'' = l') :
    o.shriekFromRel hm hι hιf hf oS' hl' L hG (φ.comp ψ) hq hq'' =
      (oS'.shriek hl' oS hl L ψ hq' hq'').comp
        (o.shriekFromRel hm hι hιf hf oS hl L hG φ hq hq') := by
  refine (shriekFromRel_unique o hm hι hιf hf oS' hl' L hG (φ.comp ψ) hq hq'' fun β ↦ ?_).symm
  rw [AddMonoidHom.comp_apply, shriekFromRel_absoluteCapFundamentalClassRel,
    shriek_singularCapAddHom, ← ModuleCat.comp_apply, ← TopCat.singularCohomologyMap_comp,
    TopCat.ofHom_comp]

/-! ### The composite through $`X` -/

/-- *The composite through {lean}`X`*: for continuous maps $`\varphi : S \to X` and
$`\pi : X \to Q`, with {lean}`S` and {lean}`Q` closed oriented manifolds,
$`\varphi_! \circ \pi_! = (\pi \circ \varphi)_!`.
-/
theorem shriekFromRel_comp_shriekIntoRel (π : C(X, Q)) (φ : C(S, X)) (hq : p + q = n)
    (hq' : p + q' = m) (hq'' : p + q'' = l) :
    (o.shriekFromRel hm hι hιf hf oS hl L hG φ hq' hq'').comp
        (o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq') =
      oS.shriek hl oQ hn L (π.comp φ) hq hq'' := by
  refine shriek_unique oS hl oQ hn L (π.comp φ) hq hq'' fun α ↦ ?_
  rw [AddMonoidHom.comp_apply, shriekIntoRel_singularCapAddHom,
    shriekFromRel_absoluteCapFundamentalClassRel, ← ModuleCat.comp_apply,
    ← TopCat.singularCohomologyMap_comp, TopCat.ofHom_comp]

include hG in
/-- The kernel of $`\pi_!` lies in the kernel of $`(\pi \circ \varphi)_!`: if $`\pi_!(y) = 0`, then
$`(\pi \circ \varphi)_!(y) = \varphi_!(\pi_!(y)) = 0`. -/
theorem shriek_comp_eq_zero_of_shriekIntoRel_eq_zero (π : C(X, Q)) (φ : C(S, X)) (hq : p + q = n)
    (hq' : p + q' = m) (hq'' : p + q'' = l)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q)}
    (hy : o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq' y = 0) :
    oS.shriek hl oQ hn L (π.comp φ) hq hq'' y = 0 := by
  rw [← o.shriekFromRel_comp_shriekIntoRel hm hι hιf hf oQ hn oS hl L hG π φ hq hq' hq'',
    AddMonoidHom.comp_apply, hy, map_zero]

/-! ### Bijectivity of $`\pi_!` -/

include hG in
/-- *The shriek map of a cohomology equivalence is bijective.* If $`\pi : X \to Q` induces a
bijection $`\pi^* : H^p(Q; L) \to H^p(X; L)`, as a homotopy equivalence does, then
$`\pi_! = D_X \circ \pi^* \circ D_Q^{-1} : H_q(Q; L) \to H_{q'}(X, \partial X; L)` is bijective:
$`D_Q` is Poincaré duality of {lean}`Q`, and $`D_X` is Lefschetz duality of {lean}`X`, since
$`\partial X` is a manifold. For the projection of the unit codisc bundle $`D\cdot Q \to Q` of a
closed oriented manifold this is the Thom isomorphism through which Barraud, Damian, Humilière and
Oancea read the shriek maps of the cotangent criterion. -/
theorem bijective_shriekIntoRel (π : C(X, Q)) (hq : p + q = n) (hq' : p + q' = m)
    (hπ : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ))
      (k := ℤ) (M := L) (TopCat.ofHom π) p)) :
    Function.Bijective (o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq') :=
  (o.bijective_absoluteCapFundamentalClassRel hm hι hιf hf L hG p q' hq').comp
    (hπ.comp (AddEquiv.ofBijective _
      (oQ.bijective_singularCapAddHom_fundamentalClass hn L p q hq)).symm.bijective)

/-! ### Proposition 5.13: the kernel of $`\pi_!` is torsion -/

section Torsion

variable (oS : HomologicalOrientation S H n) (hl : finrank ℝ H = n)

include hG

/-- *The kernel of $`\pi_!` is {lean}`d`-torsion* (Barraud–Damian–Humilière–Oancea, Proposition
5.13): for continuous maps $`\varphi : S \to X` and $`\pi : X \to Q` with {lean}`S` and {lean}`Q`
closed oriented {lean}`n`-manifolds and $`(\pi \circ \varphi)_*[S] = d \cdot [Q]`, every class
$`y \in H_q(Q; L)` with $`\pi_!(y) = 0` satisfies $`d \cdot y = 0`. -/
theorem zsmul_eq_zero_of_shriekIntoRel_eq_zero (π : C(X, Q)) (φ : C(S, X)) (hq : p + q = n)
    (hq' : p + q' = m) {d : ℤ}
    (hd : oS.mapFundamentalClass hl (π.comp φ) = d • oQ.fundamentalClass hn)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q)}
    (hy : o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq' y = 0) :
    d • y = 0 :=
  oS.zsmul_eq_zero_of_shriek_eq_zero hl oQ hn L (π.comp φ) hq hd
    (o.shriek_comp_eq_zero_of_shriekIntoRel_eq_zero hm hι hιf hf oQ hn oS hl L hG π φ hq hq' hq hy)

/-- *The kernel of $`\pi_!` is $`\deg(\pi \circ \varphi)`-torsion*: for continuous maps
$`\varphi : S \to X` and $`\pi : X \to Q` with {lean}`S` and {lean}`Q` closed oriented
{lean}`n`-manifolds and {lean}`Q` preconnected, every class $`y \in H_q(Q; L)` with $`\pi_!(y) = 0`
is killed by the degree of $`\pi \circ \varphi`. -/
theorem degree_smul_eq_zero_of_shriekIntoRel_eq_zero [PreconnectedSpace Q] (π : C(X, Q))
    (φ : C(S, X)) (hq : p + q = n) (hq' : p + q' = m)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q)}
    (hy : o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq' y = 0) :
    oS.degree oQ hl (π.comp φ) • y = 0 :=
  o.zsmul_eq_zero_of_shriekIntoRel_eq_zero hm hι hιf hf oQ hn L hG oS hl π φ hq hq'
    (oS.mapFundamentalClass_eq_degree_smul oQ hl hn (π.comp φ)) hy

/-- If some $`\varphi : S \to X` makes $`\pi \circ \varphi` of degree $`\pm1`, that is
$`(\pi \circ \varphi)_*[S] = d \cdot [Q]` with {lean}`d` a unit, then $`\pi_!` is injective. -/
theorem injective_shriekIntoRel_of_isUnit (π : C(X, Q)) (φ : C(S, X)) (hq : p + q = n)
    (hq' : p + q' = m) {d : ℤ} (hd₁ : IsUnit d)
    (hd : oS.mapFundamentalClass hl (π.comp φ) = d • oQ.fundamentalClass hn) :
    Function.Injective (o.shriekIntoRel hm hι hιf hf oQ hn L π hq hq') := by
  -- `φ_! ∘ π_! = (π ∘ φ)_!` is injective, since `π ∘ φ` has degree `±1`.
  refine Function.Injective.of_comp (f := o.shriekFromRel hm hι hιf hf oS hl L hG φ hq' hq) ?_
  rw [← AddMonoidHom.coe_comp, o.shriekFromRel_comp_shriekIntoRel hm hι hιf hf oQ hn oS hl L hG π φ
    hq hq' hq]
  exact oS.injective_shriek_of_isUnit hl oQ hn L (π.comp φ) hq hd₁ hd

end Torsion

end HomologicalOrientation

end TauCeti
