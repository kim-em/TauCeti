/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Infinitesimal.Coordinates
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Lie charts of a commutative group scheme with an action of a ring

Let $`G` be a commutative group scheme over $`S` with an action of a ring $`O`, that is a ring
homomorphism $`\rho : O \longrightarrow \operatorname{End}(G)` into the endomorphisms of $`G` as a
commutative group object, as for abelian schemes (see
{name (scope := "TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange")}`TauCeti.AlgebraicGeometry.AbelianScheme.endBaseChange`),
and $`s : \operatorname{Spec} B \longrightarrow S` a point. A _Lie chart_ of $`G` over $`s` with
matrices $`m(a)` (for $`a : O`) is an open $`U` of $`G` with étale coordinates $`z` on it, such that
for every ring homomorphism $`\varphi : B \longrightarrow C` the unit point of $`G` over
$`s \circ \operatorname{Spec}(\varphi)` factors through $`U`, and on points infinitesimal for a
surjective $`\psi : C \longrightarrow C'` whose kernel has square zero the coordinates relative to
the unit $`\operatorname{dz}` are additive,
$`\operatorname{dz}(y \cdot x) = \operatorname{dz}(y) + \operatorname{dz}(x)`, and the action is
linear, $`\operatorname{dz}(\rho(a)(y)) = \varphi(m(a)) \cdot \operatorname{dz}(y)`. These are the
coordinates in which the Lie algebra of $`G` and the action of $`O` on it are read on points with
values in square-zero extensions.

Every chart of étale coordinates around the unit point over $`s` is a Lie chart with unique
matrices: by {name}`TauCeti.GroupScheme.exists_unitCoordinates_mul_comp_eq` the coordinates of
$`\rho(a, y \cdot x)` are linear forms over $`B` in those of $`y` and $`x`, and the matrices are
read off on a universal infinitesimal point over $`B \oplus B^n`.

## Main definitions

* {forward}`TauCeti.GroupScheme.IsLieChart`: étale coordinates $`z` on an open $`U` of a commutative
  group scheme with an action $`\rho` of $`O`, forming a Lie chart over
  $`s : \operatorname{Spec} B \longrightarrow S` with the matrices $`m(a)`.

## Main results

* {forward}`TauCeti.GroupScheme.IsLieChart.specMap_comp`: a Lie chart over $`s` is a Lie chart over
  $`s \circ \operatorname{Spec}(\varphi)` with the matrices $`\varphi(m(a))`.
* {forward}`TauCeti.GroupScheme.IsLieChart.unique`: the matrices of a Lie chart are unique.
* {forward}`TauCeti.GroupScheme.existsUnique_isLieChart_of_isEtaleCoordinates`: étale coordinates on
  an open through which the unit point over $`s` factors form a Lie chart, with unique matrices.
* {forward}`TauCeti.GroupScheme.exists_isLieChart`: a commutative group scheme with an action of
  $`O`, smooth of relative dimension $`g`, has a Lie chart with $`g` coordinates over every point
  with values in a local ring.

## References

* Compare the source's definition of Lie charts and the source's existence theorem for Lie charts in
  https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/AbelianScheme/TangentCoordinates.lean
  (Apache 2.0, Copyright 2026 Anthropic, PBC).
* M. Demazure, P. Gabriel, _Groupes algébriques_, Tome I, Chapitre II, §4 (the Lie algebra of a
  group scheme, read on points with values in dual numbers); SGA 3, Exposé II.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

open scoped Matrix

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} {G : Over S} {C C' : CommRingCat.{u}} {ψ : C ⟶ C'} {t : Spec C ⟶ S}

/-! ### Lie charts -/

section LieChart

variable (G) [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
  (ρ : O →+* End (CommGrp.mk G)) {n : Type u} [Fintype n] {B : CommRingCat.{u}}

/-- *Lie charts.* Let {lean}`G` be a commutative group scheme over {lean}`S` with an action
{lean}`ρ : O →+* End (CommGrp.mk G)` of a semiring {lean}`O`, and {lean}`s : Spec B ⟶ S`. Regular
functions {lean}`z` on an open {lean}`U` of {lean}`G` form a _Lie chart_ over {lean}`s` with the
matrices $`m(a)` (for $`a : O`) if the $`z_i` are étale coordinates on {lean}`U`, and for every ring
homomorphism $`\varphi : B \longrightarrow C` the unit point over {forward_lean}`Spec.map φ ≫ s`
factors through {lean}`U`, and on points infinitesimal for a surjective
$`\psi : C \longrightarrow C'` whose kernel has square zero, the coordinates relative to the unit
$`\operatorname{dz}` satisfy
$`\operatorname{dz}(y \cdot x) = \operatorname{dz}(y) + \operatorname{dz}(x)` and
$`\operatorname{dz}(\rho(a)(y)) = \varphi(m(a)) \cdot \operatorname{dz}(y)`. Only the endomorphisms
$`\rho a` of {lean}`G` enter; commutativity of {lean}`G` is needed only to form the endomorphism
ring {lean}`End (CommGrp.mk G)`. -/
structure IsLieChart (s : Spec B ⟶ S) (U : G.left.Opens) (z : n → Γ(G.left, U))
    (m : O → Matrix n n B) : Prop where
  /-- The $`z_i` are étale coordinates on {lean}`U`. -/
  isEtaleCoordinates : G.hom.IsEtaleCoordinates U z
  /-- The unit point over {lean}`Spec.map φ ≫ s` factors through {lean}`U`. -/
  preimage_one_eq_top ⦃C : CommRingCat.{u}⦄ (φ : B ⟶ C) :
    (1 : Over.mk (Spec.map φ ≫ s) ⟶ G).left ⁻¹ᵁ U = ⊤
  /-- The coordinates relative to the unit are additive on points infinitesimal for {lean}`ψ`, for
  {lean}`ψ` surjective with square-zero kernel. -/
  unitCoordinates_mul ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C') :
    Function.Surjective ψ → RingHom.ker ψ.hom ^ 2 = ⊥ →
      ∀ y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s),
        ∀ x ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s),
          unitCoordinates z (y * x) = unitCoordinates z y + unitCoordinates z x
  /-- The action of $`a : O` on the coordinates of points infinitesimal for {lean}`ψ` is the matrix
  $`\varphi(m(a))`, for {lean}`ψ` surjective with square-zero kernel. -/
  unitCoordinates_comp_asHom ⦃C C' : CommRingCat.{u}⦄ (φ : B ⟶ C) (ψ : C ⟶ C') :
    Function.Surjective ψ → RingHom.ker ψ.hom ^ 2 = ⊥ →
      ∀ y ∈ infinitesimalPoints G (Spec.map ψ) (Spec.map φ ≫ s), ∀ a : O,
        unitCoordinates z (y ≫ (ρ a).asHom.hom.hom.hom) = (m a).map φ *ᵥ unitCoordinates z y

variable {G ρ}

/-- *Base change of Lie charts.* A Lie chart over {lean}`s : Spec B ⟶ S` with the matrices $`m(a)`
is a Lie chart over {lean}`Spec.map φ ≫ s` with the matrices $`\varphi(m(a))`, for every
$`\varphi : B \longrightarrow C`. -/
theorem IsLieChart.specMap_comp {s : Spec B ⟶ S} {U : G.left.Opens} {z : n → Γ(G.left, U)}
    {m : O → Matrix n n B} (h : IsLieChart G ρ s U z m) (φ : B ⟶ C) :
    IsLieChart G ρ (Spec.map φ ≫ s) U z fun a ↦ (m a).map φ where
  isEtaleCoordinates := h.isEtaleCoordinates
  preimage_one_eq_top D φ' := by
    have := h.preimage_one_eq_top (φ ≫ φ')
    rwa [Spec.map_comp_assoc] at this
  unitCoordinates_mul D D' φ' ψ hψ hker := by
    have := h.unitCoordinates_mul (φ ≫ φ') ψ hψ hker
    rwa [Spec.map_comp_assoc] at this
  unitCoordinates_comp_asHom D D' φ' ψ hψ hker y hy a := by
    have := h.unitCoordinates_comp_asHom (φ ≫ φ') ψ hψ hker
    rw [Spec.map_comp_assoc] at this
    rw [this y hy a, Matrix.map_map]
    simp

/-- *Uniqueness of the matrices of a Lie chart.* Two Lie charts with the same coordinates have
the same matrices: they are read off on a universal infinitesimal point over $`B \oplus B^n`, whose
coordinates are the basis vectors. -/
theorem IsLieChart.unique {s : Spec B ⟶ S} {U : G.left.Opens} {z : n → Γ(G.left, U)}
    {m m' : O → Matrix n n B} (h : IsLieChart G ρ s U z m) (h' : IsLieChart G ρ s U z m') :
    m = m' := by
  classical
  let ε := CommRingCat.ofHom (TrivSqZeroExt.inlHom B (n → B))
  let π := CommRingCat.ofHom (TrivSqZeroExt.fstHom B B (n → B) : TrivSqZeroExt B (n → B) →+* B)
  have hπ : Function.Surjective π := TrivSqZeroExt.fst_surjective
  have hπker : RingHom.ker π.hom ^ 2 = ⊥ := by
    rw [CommRingCat.hom_ofHom]; exact TrivSqZeroExt.kerIdeal_sq B _
  obtain ⟨Y, hY, hYz⟩ := (existsUnique_mem_infinitesimalPoints_unitCoordinates_eq
    h.isEtaleCoordinates hπ hπker (h.preimage_one_eq_top ε)
    (fun i ↦ TrivSqZeroExt.inr (Pi.single i 1)) fun i ↦ by simp [π, RingHom.mem_ker]).exists
  funext a
  ext i k
  have e := congrFun ((h.unitCoordinates_comp_asHom ε π hπ hπker Y hY a).symm.trans
    (h'.unitCoordinates_comp_asHom ε π hπ hπker Y hY a)) i
  rw [hYz] at e
  simpa [ε, Matrix.mulVec, dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.inl_mul_inr,
    Finset.sum_apply, Pi.single_apply] using congrArg (fun e ↦ e.snd k) e

end LieChart

/-! ### Existence of Lie charts -/

section Existence

variable {n : Type u} [Fintype n] {B : CommRingCat.{u}}

/-- *Étale coordinates around the unit are a Lie chart.* Let {lean}`G` be a commutative group scheme
over {lean}`S` with an action {lean}`ρ : O →+* End (CommGrp.mk G)` of a semiring {lean}`O`, and let
{lean}`z` be étale coordinates on an open {lean}`U` of {lean}`G` through which the unit point over
{lean}`s : Spec B ⟶ S` factors. There are unique matrices $`m(a)` over {lean}`B` such that {lean}`z`
is a Lie chart over {lean}`s` with the matrices $`m(a)`. -/
theorem existsUnique_isLieChart_of_isEtaleCoordinates (G : Over S) [GrpObj G] [IsCommMonObj G]
    {O : Type*} [Semiring O] (ρ : O →+* End (CommGrp.mk G)) {s : Spec B ⟶ S}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} (hz : G.hom.IsEtaleCoordinates U z)
    (h₁ : (1 : Over.mk s ⟶ G).left ⁻¹ᵁ U = ⊤) :
    ∃! m : O → Matrix n n B, IsLieChart G ρ s U z m := by
  obtain ⟨b, hb⟩ := exists_unitCoordinates_mul_comp_eq hz h₁ (𝟙 G)
  choose c hc using fun a : O ↦ exists_unitCoordinates_mul_comp_eq hz h₁ (ρ a).asHom.hom.hom.hom
  have hchart : IsLieChart G ρ s U z fun a ↦ Matrix.of fun i j ↦ c a i (Sum.inl j) := by
    refine ⟨hz, fun C φ ↦ preimage_one_left_eq_top_of_hom
      (Over.homMk (U := Over.mk (Spec.map φ ≫ s)) (V := Over.mk s) (Spec.map φ) rfl) h₁, ?_, ?_⟩
    · -- The linear form for `f = 𝟙` at `(y, x)` is the sum of those at `(y, 1)` and `(1, x)`.
      intro C C' φ ψ hψ hker y hy x hx
      have h₁ := hb φ ψ hψ hker y hy x hx
      have h₂ := hb φ ψ hψ hker y hy 1 (one_mem _)
      have h₃ := hb φ ψ hψ hker 1 (one_mem _) x hx
      simp only [Category.comp_id, _root_.mul_one, _root_.one_mul, unitCoordinates_one] at h₁ h₂ h₃
      funext i
      rw [congrFun h₁ i, Pi.add_apply, congrFun h₂ i, congrFun h₃ i]
      simp [Fintype.sum_sum_type]
    · -- Take `x = 1`: only the coefficients of the coordinates of `y` remain.
      intro C C' φ ψ hψ hker y hy a
      have h := hc a φ ψ hψ hker y hy 1 (one_mem _)
      simp only [_root_.mul_one, unitCoordinates_one] at h
      rw [h]
      funext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  exact ⟨_, hchart, fun m' h' ↦ h'.unique hchart⟩

/-- *Existence of Lie charts.* Let {lean}`G` be a commutative group scheme over {lean}`S`, smooth of
relative dimension {lean}`g`, with an action {lean}`ρ : O →+* End (CommGrp.mk G)` of a semiring
{lean}`O`, and {lean}`s : Spec B ⟶ S` a point with values in a local ring {lean}`B`. There are an
affine open $`U` of {lean}`G`, regular functions $`z_1, \ldots, z_g` on $`U` and matrices $`m(a)`
over {lean}`B` forming a Lie chart over {lean}`s`; by
{name}`TauCeti.GroupScheme.IsLieChart.specMap_comp` they form a Lie chart over every
{forward_lean}`Spec.map φ ≫ s` with the matrices $`\varphi(m(a))`. -/
theorem exists_isLieChart (G : Over S) [GrpObj G] [IsCommMonObj G] {O : Type*} [Semiring O]
    (ρ : O →+* End (CommGrp.mk G)) (g : ℕ) [SmoothOfRelativeDimension g G.hom]
    [IsLocalRing B] (s : Spec B ⟶ S) :
    ∃ (U : G.left.Opens) (z : ULift.{u} (Fin g) → Γ(G.left, U))
      (m : O → Matrix (ULift.{u} (Fin g)) (ULift.{u} (Fin g)) B),
        IsAffineOpen U ∧ IsLieChart G ρ s U z m := by
  obtain ⟨U, z, hUa, hx, hz⟩ := SmoothOfRelativeDimension.exists_isEtaleCoordinates G.hom g
    ((1 : Over.mk s ⟶ G).left (IsLocalRing.closedPoint B))
  obtain ⟨m, hm, -⟩ := existsUnique_isLieChart_of_isEtaleCoordinates G ρ hz
    (Scheme.preimage_eq_top_of_closedPoint_mem _ hx)
  exact ⟨U, z, m, hUa, hm⟩

end Existence

end TauCeti.GroupScheme
