/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Quotient.Torsion
public import TauCeti.Topology.Algebra.Module.Submodule
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Immersion
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Group
import TauCeti.Algebra.Algebra.Tower
import TauCeti.LinearAlgebra.Submodule.DirectedUnion
import TauCeti.Topology.Algebra.Module.DiscreteSubgroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniformisations of a group scheme

Let $`A` be a group scheme over $`\operatorname{Spec} k`, let $`R` be a $`k`-algebra together with a
homomorphism of $`k`-algebras $`\psi : R \to \mathbb{C}` (the instances
{name}`Algebra` for $`R` and $`\mathbb{C}` and {name}`IsScalarTower` for $`k`, $`R` and
$`\mathbb{C}`), and let $`V` be a complex normed space. A homomorphism
$`e : V \to A(R)` to the group of $`R`-points of $`A` is a _uniformisation_ of $`A` by $`V`
({forward}`TauCeti.SchemePointTopology.IsUniformization`) if

* it is surjective;
* its kernel is a full lattice in $`V`: a discrete subgroup that spans $`V` over $`\mathbb{R}`;
* the family $`V \to A(\mathbb{C})` obtained by composing $`e` with the map
  $`A(R) \to A(\mathbb{C})` induced by $`\psi` is a holomorphic immersion at every point of $`V`;
* every homomorphism $`\mathbb{C}^n \to A(R)` whose composite with $`A(R) \to A(\mathbb{C})` is
  holomorphic at $`0` factors through $`e` by a $`\mathbb{C}`-linear map $`\mathbb{C}^n \to V`.

The cases of interest are $`R = k` a valuation ring with fraction field $`\mathbb{C}`, where $`e`
takes values in the points of $`A` over the base, and $`R = \mathbb{C}`, where $`e` takes values in
the complex points of $`A`, that is in the complex points of a fibre of $`A`.

The linear factor in the last condition is unique, and the condition holds for homomorphisms from
every complex normed space, not only from $`\mathbb{C}^n`. Hence two uniformisations of the same
$`A(R)`, for the same $`A`, $`R` and map $`\psi`, differ by a $`\mathbb{C}`-linear isomorphism, so
that the complex dimension of $`V` is determined by $`A`, $`R` and $`\psi`; conversely a
uniformisation composed with a continuous linear isomorphism is one. A uniformised group is
commutative, being a quotient of $`V`; for a commutative group scheme $`A` and a finite-dimensional
$`V`, the group $`A(R)` has exactly $`|m|^{2 \cdot \dim V}` points killed by a nonzero integer $`m`.

## Main definitions

* {forward}`TauCeti.SchemePointTopology.IsUniformization`: a homomorphism from a complex normed
  space to the group of points of a group scheme is a uniformisation.

## Main results

* {forward}`TauCeti.SchemePointTopology.isUniformization_iff`,
  {forward}`TauCeti.SchemePointTopology.isUniformization_complex_iff`: the definition, unfolded, and
  its form for the complex points, where the family of complex points under $`e` is $`e` itself.
* {forward}`TauCeti.SchemePointTopology.IsUniformization.exists_linearMap`,
  {forward}`TauCeti.SchemePointTopology.IsUniformization.linearMap_ext`,
  {forward}`TauCeti.SchemePointTopology.IsUniformization.existsUnique_linearMap`: a homomorphism
  $`\gamma` from a complex normed space to $`A(R)`, whose composite with $`A(R) \to A(\mathbb{C})`
  is holomorphic at $`0`, factors through a uniformisation by a $`\mathbb{C}`-linear map, which is
  unique. The uniqueness holds for every additive homomorphism with discrete kernel
  ({name}`AddMonoidHom.linearMap_ext_of_discreteTopology_ker`).
* {forward}`TauCeti.SchemePointTopology.IsUniformization.exists_linearEquiv`,
  {forward}`TauCeti.SchemePointTopology.IsUniformization.finrank_eq`,
  {forward}`TauCeti.SchemePointTopology.IsUniformization.comp_continuousLinearEquiv`: two
  uniformisations $`e : V \to A(R)` and $`e' : V' \to A(R)` of the same $`A(R)`, with the same map
  $`A(R) \to A(\mathbb{C})`, differ by a $`\mathbb{C}`-linear isomorphism $`V' \simeq V`, so $`V`
  and $`V'` have the same complex {name (full := Module.finrank)}`finrank`; a uniformisation
  composed with a continuous linear isomorphism is a uniformisation.
* {forward}`TauCeti.SchemePointTopology.IsUniformization.isZLattice_toIntSubmodule_ker`,
  {forward}`TauCeti.SchemePointTopology.IsUniformization.isZLattice`: the kernel of a uniformisation
  is a full lattice, in the form of {name}`IsZLattice`.
* {forward}`TauCeti.SchemePointTopology.IsUniformization.natCard_torsionBy`: for a commutative group
  scheme $`A` uniformised by a finite-dimensional $`V`, the {name}`Nat.card` of the points of
  $`A(R)` killed by an integer $`m` is $`|m|^{2 \cdot \dim V}`; for $`m \ne 0` this is their number,
  and for $`m = 0` it says that $`A(R)` is infinite unless $`V = 0`.

## References

* D. Mumford, _Abelian Varieties_, §§1–2, for the uniformisation of a complex abelian variety by
  the exponential map of its tangent space at $`0`.
* Compare the source's definition of uniformisation and the source's lemma counting torsion points
  (the file Lib/Shimura/Uniformisation/HolomorphicFamilies, in the folder grh of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for uniformisations of commutative group schemes.
-/

public section

open CategoryTheory AlgebraicGeometry Module

namespace TauCeti.SchemePointTopology

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Algebra k ℂ] [Algebra R ℂ]
  [IsScalarTower k R ℂ] {A : Over (Spec (.of k))} [GrpObj A]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A homomorphism {lean}`e` from a complex normed space {lean}`V` to the group of {lean}`R`-points
of a group scheme {lean}`A` over $`\operatorname{Spec} k`, for a {lean}`k`-algebra {lean}`R` with
the homomorphism of {lean}`k`-algebras $`\psi` = {lean}`IsScalarTower.toAlgHom k R ℂ`
$`: R \to \mathbb{C}`, is a *uniformisation* of {lean}`A` by {lean}`V` if it is surjective, its
kernel is a full lattice in {lean}`V`, the family $`V \to A(\mathbb{C})` obtained by applying the
map $`\operatorname{mapAlgHom}(\psi) : A(R) \to A(\mathbb{C})` after {lean}`e` is a holomorphic
immersion at every point, and every homomorphism $`\mathbb{C}^n \to A(R)` whose composite with
$`\operatorname{mapAlgHom}(\psi)` is holomorphic at $`0` factors through {lean}`e` by a
$`\mathbb{C}`-linear map. See
{forward}`TauCeti.SchemePointTopology.IsUniformization.exists_linearMap` for the last property on
every complex normed space. -/
structure IsUniformization (e : V →+ Additive (Points (R := R) A.hom)) : Prop where
  /-- A uniformisation is surjective. -/
  surjective : Function.Surjective e
  /-- The kernel of a uniformisation is discrete. -/
  discreteTopology_ker : DiscreteTopology e.ker
  /-- The kernel of a uniformisation spans the space over $`\mathbb{R}`. -/
  span_ker_eq_top : Submodule.span ℝ (e.ker : Set V) = ⊤
  /-- The family of complex points under a uniformisation is a holomorphic immersion at every
  point. -/
  isAnalyticImmersionAt (z : V) :
    IsAnalyticImmersionAt (fun z ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (e z).toMul) z
  /-- A homomorphism from $`\mathbb{C}^n` whose family of complex points is holomorphic at $`0`
  factors through a uniformisation by a $`\mathbb{C}`-linear map. -/
  exists_linearMap_pi (n : ℕ) (γ : (Fin n → ℂ) →+ Additive (Points (R := R) A.hom)) :
    IsAnalyticFamilyAt (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) 0 →
      ∃ F : (Fin n → ℂ) →ₗ[ℂ] V, ∀ w, γ w = e (F w)

/-- The definition of a uniformisation, unfolded: {lean}`e` is surjective, its kernel is discrete
and spans {lean}`V` over $`\mathbb{R}`, the family of complex points under {lean}`e` is a
holomorphic immersion at every point, and every homomorphism from $`\mathbb{C}^n` whose family of
complex points is holomorphic at $`0` factors through {lean}`e` by a $`\mathbb{C}`-linear map. -/
theorem isUniformization_iff {e : V →+ Additive (Points (R := R) A.hom)} :
    IsUniformization e ↔ Function.Surjective e ∧ DiscreteTopology e.ker ∧
      Submodule.span ℝ (e.ker : Set V) = ⊤ ∧
      (∀ z, IsAnalyticImmersionAt
        (fun z ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (e z).toMul) z) ∧
      ∀ (n : ℕ) (γ : (Fin n → ℂ) →+ Additive (Points (R := R) A.hom)),
        IsAnalyticFamilyAt (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) 0 →
          ∃ F : (Fin n → ℂ) →ₗ[ℂ] V, ∀ w, γ w = e (F w) :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩, fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- *Uniformisations of the complex points.* A homomorphism {lean}`e` from {lean}`V` to the group of
complex points of {lean}`A` is a uniformisation if and only if it is surjective, its kernel is a
full lattice, it is a holomorphic immersion at every point, and every homomorphism
$`\mathbb{C}^n \to A(\mathbb{C})` holomorphic at $`0` factors through {lean}`e` by a
$`\mathbb{C}`-linear map. -/
theorem isUniformization_complex_iff {e : V →+ Additive (Points (R := ℂ) A.hom)} :
    IsUniformization e ↔ Function.Surjective e ∧ DiscreteTopology e.ker ∧
      Submodule.span ℝ (e.ker : Set V) = ⊤ ∧
      (∀ z, IsAnalyticImmersionAt (fun z ↦ (e z).toMul) z) ∧
      ∀ (n : ℕ) (γ : (Fin n → ℂ) →+ Additive (Points (R := ℂ) A.hom)),
        IsAnalyticFamilyAt (fun w ↦ (γ w).toMul) 0 →
          ∃ F : (Fin n → ℂ) →ₗ[ℂ] V, ∀ w, γ w = e (F w) := by
  simp only [isUniformization_iff, TauCeti.IsScalarTower.toAlgHom_self, mapAlgHom_id]

namespace IsUniformization

variable {e : V →+ Additive (Points (R := R) A.hom)}

/-- The family of complex points under a uniformisation is holomorphic at every point. -/
theorem isAnalyticFamilyAt (h : IsUniformization e) (z : V) :
    IsAnalyticFamilyAt (fun z ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (e z).toMul) z :=
  (h.isAnalyticImmersionAt z).isAnalyticFamilyAt

/-- A $`\mathbb{Z}`-submodule that is the kernel of a uniformisation is discrete. -/
theorem discreteTopology (h : IsUniformization e) {L : Submodule ℤ V}
    (hL : e.ker = L.toAddSubgroup) : DiscreteTopology L := by
  have h' := h.discreteTopology_ker
  rw [hL] at h'
  exact inferInstanceAs (DiscreteTopology L.toAddSubgroup)

/-- A discrete $`\mathbb{Z}`-submodule that is the kernel of a uniformisation is a full lattice. -/
theorem isZLattice (h : IsUniformization e) {L : Submodule ℤ V} [DiscreteTopology L]
    (hL : e.ker = L.toAddSubgroup) : IsZLattice ℝ L :=
  ⟨by rw [← h.span_ker_eq_top, hL, Submodule.coe_toAddSubgroup]⟩

/-- The kernel of a uniformisation, as a $`\mathbb{Z}`-submodule, is a full lattice; its
discreteness is the instance {name}`AddSubgroup.discreteTopology_toIntSubmodule` applied to
{lean}`h.discreteTopology_ker`. -/
theorem isZLattice_toIntSubmodule_ker (h : IsUniformization e) :
    haveI := h.discreteTopology_ker
    IsZLattice ℝ e.ker.toIntSubmodule :=
  have := h.discreteTopology_ker
  h.isZLattice (AddSubgroup.toIntSubmodule_toAddSubgroup e.ker).symm

/-- *The linear factor through a uniformisation is unique.* Two $`\mathbb{C}`-linear maps to
{lean}`V` that agree after a uniformisation by {lean}`V` are equal. -/
theorem linearMap_ext (h : IsUniformization e) {W : Type*} [AddCommMonoid W] [Module ℂ W]
    {F G : W →ₗ[ℂ] V} (hFG : ∀ w, e (F w) = e (G w)) : F = G :=
  -- The kernel is discrete.
  have := h.discreteTopology_ker
  e.linearMap_ext_of_discreteTopology_ker hFG

/-- *The universal property of a uniformisation.* A homomorphism {lean}`γ` from a complex normed
space {lean}`W` to $`A(R)`, whose composite with $`A(R) \to A(\mathbb{C})` is holomorphic at $`0`,
factors through a uniformisation by a $`\mathbb{C}`-linear map. -/
theorem exists_linearMap (h : IsUniformization e) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (γ : W →+ Additive (Points (R := R) A.hom))
    (hγ : IsAnalyticFamilyAt (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) 0) :
    ∃ F : W →ₗ[ℂ] V, ∀ w, γ w = e (F w) := by
  classical
  -- A linear factor `F s` on the span of each finite set `s`, which is a copy of some `ℂⁿ`.
  have hS (s : Finset W) : ∃ F : Submodule.span ℂ (s : Set W) →ₗ[ℂ] V,
      ∀ w : Submodule.span ℂ (s : Set W), γ w = e (F w) := by
    let c := (finBasis ℂ (Submodule.span ℂ (s : Set W))).equivFunL
    let i := (Submodule.span ℂ (s : Set W)).subtypeL ∘L c.symm.toContinuousLinearMap
    have hγ' : IsAnalyticFamilyAt
        (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) (i 0) := by
      rwa [map_zero]
    obtain ⟨F, hF⟩ := h.exists_linearMap_pi _ (γ.comp i.toLinearMap.toAddMonoidHom)
      (hγ'.comp_analyticAt (i.analyticAt 0))
    exact ⟨F ∘ₗ c, fun w ↦ by simpa [i] using hF (c w)⟩
  choose F hF using hS
  -- The factors are unique, so they are compatible with the inclusions of spans; glue them.
  let K (s : Finset W) : Submodule ℂ W := Submodule.span ℂ (s : Set W)
  have hK : Monotone K := fun s t hst ↦ Submodule.span_mono (Finset.coe_subset.2 hst)
  have hFK (s t : Finset W) (hst : K s ≤ K t) : F s = F t ∘ₗ Submodule.inclusion hst :=
    h.linearMap_ext fun w ↦ (hF s w).symm.trans (hF t (Submodule.inclusion hst w))
  have hmem (w : W) : w ∈ K {w} := Submodule.subset_span (Finset.mem_singleton_self w)
  have hT : (⊤ : Submodule ℂ W) ≤ ⨆ s, K s := fun w _ ↦ Submodule.mem_iSup_of_mem {w} (hmem w)
  refine ⟨Submodule.iSupLift K hK.directed_le F hFK ⊤ hT ∘ₗ
    Submodule.topEquiv.symm.toLinearMap, fun w ↦ ?_⟩
  rw [LinearMap.comp_apply, Submodule.iSupLift_of_mem _ (hmem w)]
  exact hF {w} ⟨w, hmem w⟩

/-- A homomorphism from a complex normed space to $`A(R)`, whose composite with
$`A(R) \to A(\mathbb{C})` is holomorphic at $`0`, factors through a uniformisation by a unique
$`\mathbb{C}`-linear map. -/
theorem existsUnique_linearMap (h : IsUniformization e) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (γ : W →+ Additive (Points (R := R) A.hom))
    (hγ : IsAnalyticFamilyAt (fun w ↦ mapAlgHom (IsScalarTower.toAlgHom k R ℂ) (γ w).toMul) 0) :
    ∃! F : W →ₗ[ℂ] V, ∀ w, γ w = e (F w) :=
  let ⟨F, hF⟩ := h.exists_linearMap γ hγ
  ⟨F, hF, fun G hG ↦ h.linearMap_ext fun w ↦ by rw [← hF, ← hG]⟩

/-- A uniformisation composed with a continuous linear isomorphism of the uniformising space is
a uniformisation. -/
theorem comp_continuousLinearEquiv {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    (h : IsUniformization e) (F : V' ≃L[ℂ] V) :
    IsUniformization (e.comp F.toLinearEquiv.toAddMonoidHom) where
  surjective := h.surjective.comp F.surjective
  discreteTopology_ker := by
    have := h.discreteTopology_ker
    -- The kernel of the composite is the preimage of the kernel of `e` under `F`.
    rw [← SetLike.isDiscrete_iff_discreteTopology, ← AddMonoidHom.comap_ker,
      AddSubgroup.coe_comap, isDiscrete_iff_discreteTopology]
    exact DiscreteTopology.preimage_of_continuous_injective (e.ker : Set V) F.continuous
      F.injective
  span_ker_eq_top := by
    -- The kernel of the composite is the preimage of the kernel of `e` under `F`, which is onto,
    -- so its span is the preimage of the span of the kernel of `e`, which is everything.
    rw [← AddMonoidHom.comap_ker, AddSubgroup.coe_comap]
    have hpre := Submodule.span_preimage_eq (R := ℝ)
      (f := (F : V' →L[ℂ] V).toLinearMap.restrictScalars ℝ) ⟨0, e.ker.zero_mem⟩
      fun x _ ↦ ⟨F.symm x, F.apply_symm_apply x⟩
    rw [h.span_ker_eq_top, Submodule.comap_top] at hpre
    -- `F` restricted to `ℝ` and `F.toLinearEquiv.toAddMonoidHom` have the same coercion `⇑F`.
    exact hpre
  isAnalyticImmersionAt z :=
    (h.isAnalyticImmersionAt (F z)).comp (F.analyticAt z) (by rw [F.fderiv]; exact F.injective)
  exists_linearMap_pi n γ hγ := by
    obtain ⟨G, hG⟩ := h.exists_linearMap_pi n γ hγ
    exact ⟨F.symm.toLinearMap ∘ₗ G, fun w ↦ by simp [hG]⟩

section Comparison

variable {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {e' : V' →+ Additive (Points (R := R) A.hom)}

/-- *Two uniformisations of the same group differ by a linear isomorphism.* If $`e : V \to A(R)` and
$`e' : V' \to A(R)` are uniformisations of the same $`A(R)`, for the same map
$`A(R) \to A(\mathbb{C})` induced by $`\psi`, then $`e' = e \circ F` for a $`\mathbb{C}`-linear
isomorphism $`F : V' \simeq V`. -/
theorem exists_linearEquiv (h : IsUniformization e) (h' : IsUniformization e') :
    ∃ F : V' ≃ₗ[ℂ] V, ∀ z, e' z = e (F z) := by
  obtain ⟨F, hF⟩ := h.exists_linearMap e' (h'.isAnalyticFamilyAt 0)
  obtain ⟨G, hG⟩ := h'.exists_linearMap e (h.isAnalyticFamilyAt 0)
  refine ⟨.ofLinearMap F G (h.linearMap_ext fun z ↦ ?_) (h'.linearMap_ext fun z ↦ ?_), hF⟩
  · simp [← hF, ← hG]
  · simp [← hG, ← hF]

/-- Two spaces that uniformise the same $`A(R)`, for the same map $`A(R) \to A(\mathbb{C})` induced
by $`\psi`, have the same complex {name}`finrank` (they are even $`\mathbb{C}`-linearly isomorphic,
by {name}`exists_linearEquiv`). -/
theorem finrank_eq (h : IsUniformization e) (h' : IsUniformization e') :
    finrank ℂ V' = finrank ℂ V :=
  let ⟨F, _⟩ := h.exists_linearEquiv h'
  F.finrank_eq

end Comparison

/-- *The torsion count of a uniformised group.* If {lean}`e` uniformises a commutative group scheme
{lean}`A` by a finite-dimensional space {lean}`V`, then for every integer {lean}`m` the
{name}`Nat.card` of the points of $`A(R)` killed by {lean}`m` is $`|m|^{2 \cdot \dim V}`. For
$`m \ne 0` this is the number of such points; for $`m = 0` every point is killed, and since
{name}`Nat.card` of an infinite type is $`0`, it says that $`A(R)` is infinite unless $`V = 0`. -/
theorem natCard_torsionBy [IsCommMonObj A] [FiniteDimensional ℂ V] (h : IsUniformization e)
    (m : ℤ) :
    Nat.card (Submodule.torsionBy ℤ (Additive (Points (R := R) A.hom)) m) =
      m.natAbs ^ (2 * finrank ℂ V) := by
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  exact ZLattice.natCard_torsionBy_of_surjective_of_ker_eq_of_complex e.ker.toIntSubmodule
    h.surjective (AddSubgroup.toIntSubmodule_toAddSubgroup e.ker).symm m

end IsUniformization

end TauCeti.SchemePointTopology
