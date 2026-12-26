/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import TauCeti.Topology.Algebra.PointTopology.Scheme.SectionValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic families of points of a scheme

Let $`\mathbb{k}` be a nontrivially normed field, for instance $`\mathbb{C}`, that is an algebra
over a ring $`k`, and let $`X` be a scheme over $`\operatorname{Spec} k`, with its set
$`X(\mathbb{k})` of $`\mathbb{k}`-points over $`k` ({name}`TauCeti.SchemePointTopology.Points`). A
family $`\varphi : P \to X(\mathbb{k})` of points, parametrised by a normed space $`P` over
$`\mathbb{k}`, is _analytic at_ $`w : P` if every regular function on an open neighbourhood of
$`\varphi w` pulls back to a function on $`P` that is analytic at $`w`
({forward}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`). For $`\mathbb{k} = \mathbb{C}` these
are the families of complex points that are holomorphic at $`w`. No analytic space is attached to
$`X`: the definition only uses the values of regular functions at points
({name}`AlgebraicGeometry.Scheme.Hom.sectionValue`).

The pulled-back function is $`z \mapsto s(\varphi(z))`, with the value $`0` at the $`z` for which
$`\varphi z` is not in the domain of $`s`. Analyticity at $`w` forces $`\varphi z` to stay in every
open neighbourhood of $`\varphi w` for $`z` near $`w`
({forward}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.eventually_mem`), so the convention does
not matter. The condition can be checked on the regular functions of one affine open neighbourhood
of $`\varphi w` ({forward}`TauCeti.SchemePointTopology.isAnalyticFamilyAt_iff_of_isAffineOpen`), and
on an affine scheme $`\operatorname{Spec} A` a family of $`k`-algebra homomorphisms
$`A \to \mathbb{k}` is analytic at $`w` if and only if each of its coordinates
$`z \mapsto \varphi z a` is
({forward}`TauCeti.SchemePointTopology.isAnalyticFamilyAt_homEquivAlgHom_symm_iff`).

## Main definitions

* {forward}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt`: a family of $`\mathbb{k}`-points of a
  scheme is analytic at a parameter $`w`.

## Main results

* {forward}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.eventually_mem`: an analytic family stays
  in every open neighbourhood of its value at $`w`, near $`w`.
* {forward}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.continuousAt`: an analytic family is
  continuous at $`w` for the point topology.
* {forward}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.comp_analyticAt`: an analytic family
  composed with an analytic map of parameter spaces is analytic.
* {forward}`TauCeti.SchemePointTopology.IsAnalyticFamilyAt.map`: the image of an analytic family
  under a morphism of schemes over $`k` is analytic.
* {forward}`TauCeti.SchemePointTopology.isAnalyticFamilyAt_iff_of_isAffineOpen`: analyticity at $`w`
  is tested by the regular functions on any one affine open neighbourhood of the value at $`w`.
* {forward}`TauCeti.SchemePointTopology.isAnalyticFamilyAt_homEquivAlgHom_symm_iff`: the criterion
  on an affine scheme.

## References

* Compare the source's definition New.ComplexPoint and
  [New.HolomorphicAt.exists\_isJet][exists_isJet]
  (the file Lib/Shimura/Uniformisation/HolomorphicFamilies, in the folder grh of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for complex points of a scheme and families of them that
  are holomorphic at a parameter.

[exists_isJet]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Shimura/Uniformisation/HolomorphicFamilies.lean#L486
-/

public section

open CategoryTheory AlgebraicGeometry IsLocalRing Topology Filter

universe u

namespace TauCeti.SchemePointTopology

variable {k 𝕜 : Type u} [CommRing k] [NontriviallyNormedField 𝕜] [Algebra k 𝕜]
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {φ ψ : P → Points (R := 𝕜) f} {w : P}

/-- A family $`\varphi : P \to X(\mathbb{k})` of {lean}`𝕜`-points of a scheme {lean}`X` over
{lean}`k`, parametrised by a normed space {lean}`P` over the nontrivially normed field {lean}`𝕜`, is
*analytic at* $`w : P` if for every regular function $`s` on an open neighbourhood $`U` of the point
{lean}`φ w`, the function $`z \mapsto s(\varphi(z))` on {lean}`P` is analytic at {lean}`w`. Here
$`s(\varphi(z))` is {name}`AlgebraicGeometry.Scheme.Hom.sectionValue`, which is $`0` when
$`\varphi z` is not in $`U`. For $`\mathbb{k} = \mathbb{C}` the family is _holomorphic at_
{lean}`w`. -/
def IsAnalyticFamilyAt (φ : P → Points (R := 𝕜) f) (w : P) : Prop :=
  ∀ U : X.Opens, (φ w).val (closedPoint 𝕜) ∈ U → ∀ s : Γ(X, U),
    AnalyticAt 𝕜 (fun z ↦ (φ z).val.sectionValue s) w

/-- The defining property of a family of points analytic at {lean}`w`. -/
theorem isAnalyticFamilyAt_iff :
    IsAnalyticFamilyAt φ w ↔ ∀ U : X.Opens, (φ w).val (closedPoint 𝕜) ∈ U → ∀ s : Γ(X, U),
      AnalyticAt 𝕜 (fun z ↦ (φ z).val.sectionValue s) w :=
  Iff.rfl

/-- A constant family of points is analytic at every parameter. -/
theorem isAnalyticFamilyAt_const (x : Points (R := 𝕜) f) (w : P) :
    IsAnalyticFamilyAt (fun _ ↦ x) w :=
  fun _ _ _ ↦ analyticAt_const

namespace IsAnalyticFamilyAt

/-- A family of points analytic at {lean}`w` stays, near {lean}`w`, in every open neighbourhood of
its value at {lean}`w`. -/
theorem eventually_mem (hφ : IsAnalyticFamilyAt φ w) {U : X.Opens}
    (hU : (φ w).val (closedPoint 𝕜) ∈ U) : ∀ᶠ z in 𝓝 w, (φ z).val (closedPoint 𝕜) ∈ U := by
  have h1 : (φ w).val.sectionValue (1 : Γ(X, U)) ≠ 0 := by
    rw [Scheme.Hom.sectionValue_one _ (Scheme.preimage_eq_top_of_closedPoint_mem _ hU)]
    exact one_ne_zero
  filter_upwards [(hφ U hU 1).continuousAt.eventually_ne h1] with z hz
  exact Scheme.Hom.apply_closedPoint_mem_of_sectionValue_ne_zero _ hz

/-- A family of points of a scheme analytic at {lean}`w` is continuous at {lean}`w` for the point
topology: on an affine open neighbourhood of its value at {lean}`w`, the values of the regular
functions along the family are analytic, hence continuous, at {lean}`w`. -/
theorem continuousAt (hφ : IsAnalyticFamilyAt φ w) : ContinuousAt φ w := by
  obtain ⟨U, hU, hw, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (φ w).val (closedPoint 𝕜)) (U := ⊤) trivial
  exact (continuousAt_iff_of_isAffineOpen hU hw).2 fun s ↦ (hφ U hw s).continuousAt

/-- Analyticity at {lean}`w` only depends on the family near {lean}`w`. -/
theorem congr (hφ : IsAnalyticFamilyAt φ w) (h : φ =ᶠ[𝓝 w] ψ) : IsAnalyticFamilyAt ψ w :=
  fun U hU s ↦ (hφ U (h.self_of_nhds ▸ hU) s).congr (h.mono fun z hz ↦ by simp only [hz])

/-- A family of points analytic at {lean}`g q`, composed with a map {lean}`g` of parameter spaces
analytic at {lean}`q`, is analytic at {lean}`q`. -/
theorem comp_analyticAt {Q : Type*} [NormedAddCommGroup Q] [NormedSpace 𝕜 Q] {g : Q → P} {q : Q}
    (hφ : IsAnalyticFamilyAt φ (g q)) (hg : AnalyticAt 𝕜 g q) : IsAnalyticFamilyAt (φ ∘ g) q :=
  fun U hU s ↦ (hφ U hU s).comp hg

/-- The image of a family of points analytic at {lean}`w` under a morphism of schemes over {lean}`k`
is analytic at {lean}`w`. -/
theorem map {Y : Scheme.{u}} {fY : Y ⟶ Spec (.of k)} (hφ : IsAnalyticFamilyAt φ w) (g : X ⟶ Y)
    (hg : g ≫ fY = f) : IsAnalyticFamilyAt (fun z ↦ map g hg (φ z)) w := fun V hV s ↦ by
  have hV' : (φ w).val (closedPoint 𝕜) ∈ g ⁻¹ᵁ V := by
    simp only [map_val] at hV
    exact hV
  simpa only [map_val, Scheme.Hom.sectionValue_comp] using hφ (g ⁻¹ᵁ V) hV' (g.app V s)

end IsAnalyticFamilyAt

/-- *Analyticity of a family of points is tested on one affine open.* If {lean}`U` is an affine open
neighbourhood of the point {lean}`φ w`, the family {lean}`φ` is analytic at {lean}`w` if and only if
$`z \mapsto s(\varphi(z))` is analytic at {lean}`w` for every regular function $`s` on {lean}`U`:
near {lean}`φ w`, every regular function is a quotient $`b / a^n` of regular functions on {lean}`U`
with $`a(\varphi(w)) \ne 0`. -/
theorem isAnalyticFamilyAt_iff_of_isAffineOpen {U : X.Opens} (hU : IsAffineOpen U)
    (hw : (φ w).val (closedPoint 𝕜) ∈ U) :
    IsAnalyticFamilyAt φ w ↔
      ∀ s : Γ(X, U), AnalyticAt 𝕜 (fun z ↦ (φ z).val.sectionValue s) w := by
  refine ⟨fun h ↦ h U hw, fun h V hV s ↦ ?_⟩
  -- Near `φ w`, the values satisfy `s * a ^ n = b` with `a`, `b` regular on `U`.
  obtain ⟨a, b, n, hwa, hab⟩ := hU.exists_sectionValue_mul_pow_eq hw hV s
  have ha0 : (φ w).val.sectionValue a ≠ 0 :=
    ((Scheme.Hom.apply_closedPoint_mem_basicOpen_iff _ a).mp hwa).2.ne_zero
  refine ((h b).div ((h a).pow n) (pow_ne_zero n ha0)).congr ?_
  filter_upwards [(h a).continuousAt.eventually_ne ha0] with z hz
  exact (eq_div_of_mul_eq (pow_ne_zero n hz)
    (hab _ (Scheme.Hom.preimage_basicOpen_eq_top_of_isUnit_sectionValue _ hz.isUnit))).symm

/-- *Analytic families of points of an affine scheme.* A family {lean}`φ` of {lean}`k`-algebra
homomorphisms $`A \to \mathbb{k}`, seen as a family of {lean}`𝕜`-points of $`\operatorname{Spec} A`,
is analytic at {lean}`w` if and only if $`z \mapsto \varphi z a` is analytic at {lean}`w` for every
$`a : A`. -/
theorem isAnalyticFamilyAt_homEquivAlgHom_symm_iff {A : Type u} [CommRing A] [Algebra k A]
    {φ : P → A →ₐ[k] 𝕜} {w : P} :
    IsAnalyticFamilyAt (f := Spec.algebraMap k A) (fun z ↦ Spec.homEquivAlgHom.symm (φ z)) w ↔
      ∀ a : A, AnalyticAt 𝕜 (fun z ↦ φ z a) w := by
  rw [isAnalyticFamilyAt_iff_of_isAffineOpen (isAffineOpen_top (Spec (.of A))) trivial]
  refine ⟨fun h a ↦ ?_, fun h s ↦ ?_⟩
  · simpa only [Scheme.Hom.sectionValue_homEquivAlgHom_symm, Iso.inv_hom_id_apply] using
      h ((Scheme.ΓSpecIso (.of A)).inv a)
  · simpa only [Scheme.Hom.sectionValue_homEquivAlgHom_symm] using
      h ((Scheme.ΓSpecIso (.of A)).hom s)

end TauCeti.SchemePointTopology
