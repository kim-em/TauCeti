/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.Action
public import TauCeti.Algebra.Module.ZLattice.Family.Topology
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotients of families of tori by free affine actions

Let $`P`, a map from $`Y` to the $`\mathbb{Z}`-linear maps from $`\Lambda` to $`E`, be a $`C^n`
family of full lattices over a manifold $`Y`, with total space $`X = (Y \times E)/\Lambda`
({name}`TauCeti.isManifold_torusFamily`), and let a group $`\Gamma` act on $`X` by the affine action
$`g \cdot [y, v] = R(g, y, v) +_v b(g, y)` of a $`C^n` cocycle
({name}`TauCeti.torusFamilyAffineMulAction`), lifting a properly discontinuous action on $`Y`. If
the action on $`X` is free, which can hold over fixed points of the base
({name (scope := "TauCeti.Algebra.Module.ZLattice.Family.Stabilizer")}`TauCeti.isCancelSMul_torusFamilyAffineMulAction_iff`),
then the standard orbit space $`Q = X/\Gamma` carries Mathlib's quotient atlas
({name}`TauCeti.torusFamilyAffineQuotientChartedSpace`), for which it is a $`C^n` manifold
({name}`TauCeti.isManifold_torusFamilyAffineQuotient`) and the orbit map $`X \to Q` is a $`C^n`
local diffeomorphism ({name}`TauCeti.isLocalDiffeomorph_torusFamilyAffineQuotient_mk`). Over
$`\mathbb{C}` with holomorphic data, $`Q` is a complex manifold and the orbit map is a local
biholomorphism.

The projection of $`X` to $`Y` does not in general descend to $`Q`, but its composite with a
$`\Gamma`-invariant map $`f : Y \to Z` does: {forward}`TauCeti.torusFamilyAffineQuotientLift` sends
the class of $`[y, v]` to $`f(y)`. It is $`C^n` when $`f` is, and it is a submersion with complement
$`E` at the class of every point of $`X` whose base point is a point at which $`f` is a local
diffeomorphism ({forward}`TauCeti.isSubmersionAtOfComplement_torusFamilyAffineQuotientLift`):
through the orbit map, a local diffeomorphism, it is the projection of the family, a submersion with
complement $`E`, followed by $`f`. Every chart of the quotient atlas reads the induced map through
its first coordinate alone: a chart of $`X/\Gamma` is the inverse of a chart of $`X` followed by the
orbit map, and the first coordinate of a chart of $`X` is a chart coordinate of $`Y`
({forward}`TauCeti.exists_torusFamilyAffineQuotientLift_symm_eq_of_mem_atlas`).

## Main definitions

* {name}`TauCeti.torusFamilyAffineQuotientChartedSpace`: the quotient atlas on $`X/\Gamma`.
* {forward}`TauCeti.torusFamilyAffineQuotientLift`: the map $`X/\Gamma \to Z` induced by a
  $`\Gamma`-invariant map $`f : Y \to Z`.

## Main results

* {forward}`TauCeti.t2Space_torusFamilyAffineQuotient`: $`X/\Gamma` is Hausdorff.
* {name}`TauCeti.isManifold_torusFamilyAffineQuotient`: $`X/\Gamma` is a $`C^n` manifold.
* {name}`TauCeti.isLocalDiffeomorph_torusFamilyAffineQuotient_mk`: the orbit map $`X \to X/\Gamma`
  is a $`C^n` local diffeomorphism.
* {forward}`TauCeti.contMDiff_torusFamilyAffineQuotientLift`: the induced map is $`C^n` when $`f`
  is.
* {forward}`TauCeti.isSubmersionAtOfComplement_torusFamilyAffineQuotientLift`: the induced map is a
  submersion with complement $`E` over every point at which $`f` is a local diffeomorphism.
* {forward}`TauCeti.exists_torusFamilyAffineQuotientLift_symm_eq_of_mem_atlas`: every chart of the
  quotient atlas reads the induced map as $`(u, v) \mapsto f(c^{-1}(u))` for a chart $`c` of $`Y`.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, _Compact Complex Surfaces_, second
  edition, Springer (2004), Chapter V, section _Logarithmic transformations_, for quotients of
  families of tori by free cyclic actions.
* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
-/

public section

open Manifold
open scoped Manifold ContDiff

namespace TauCeti

section Lift

variable {Y : Type*} {Λ : Type*} [AddCommGroup Λ] {E : Type*} [AddCommGroup E]
  (P : Y → Λ →ₗ[ℤ] E) {Γ : Type*} [Group Γ] [MulAction Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ)
  (hequiv : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)
  (hone : ∀ (y : Y) (v : E), R 1 y v = v)
  (hmul : ∀ (g h : Γ) (y : Y) (v : E), R (g * h) y v = R g (h • y) (R h y v))
  (hbmul : ∀ (g h : Γ) (y : Y), b (g * h) y = torusFamilyAffineMap R P ρ hequiv b hb g (b h y))

/-- *The map induced by an invariant map of the base.* For a map $`f : Y \to Z` invariant under the
action of {lean}`Γ` on {lean}`Y`, the map $`X/\Gamma \to Z` sending the class of a point $`x` of the
family $`X = (Y \times E)/\Lambda` to {lean}`f` of its base point. It is well defined because the
projection of the family is equivariant. -/
def torusFamilyAffineQuotientLift {Z : Type*} (f : Y → Z) (hf : ∀ (g : Γ) y, f (g • y) = f y) :
    letI := periodAddAction P
    letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
    MulAction.orbitRel.Quotient Γ (AddAction.orbitRel.Quotient Λ (Y × E)) → Z :=
  letI := periodAddAction P
  letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
  Quotient.lift (f ∘ torusFamilyProjection P) fun x x' hxx' ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 hxx')
    simp [torusFamilyAffineMulAction_smul, torusFamilyProjection_affineMap, hf]

/-- The induced map sends the class of a point of the family to {lean}`f` of its base point. -/
@[simp]
theorem torusFamilyAffineQuotientLift_mk {Z : Type*} (f : Y → Z)
    (hf : ∀ (g : Γ) y, f (g • y) = f y)
    (x : letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E)) :
    letI := periodAddAction P
    letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
    torusFamilyAffineQuotientLift P R ρ hequiv b hb hone hmul hbmul f hf (Quotient.mk _ x) =
      f (torusFamilyProjection P x) :=
  (rfl)

/-- The affine quotient projection induced by a continuous invariant base map is continuous. -/
theorem continuous_torusFamilyAffineQuotientLift [TopologicalSpace Y] [TopologicalSpace E]
    {Z : Type*} [TopologicalSpace Z] {f : Y → Z}
    {hf : ∀ (g : Γ) y, f (g • y) = f y} (hfc : Continuous f) :
    letI := periodAddAction P
    letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
    Continuous (torusFamilyAffineQuotientLift P R ρ hequiv b hb hone hmul hbmul f hf) := by
  apply isQuotientMap_quot_mk.continuous_iff.2
  convert hfc.comp (continuous_torusFamilyProjection P) using 1
  funext x
  exact torusFamilyAffineQuotientLift_mk P R ρ hequiv b hb hone hmul hbmul f hf x

end Lift

section Topology

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H Y]
  {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  [∀ y, IsZLattice ℝ (LinearMap.range (P y))]
  (hcont : ∀ l, Continuous fun y ↦ P y l) (hinj : ∀ y, Function.Injective (P y))
  {Γ : Type*} [Group Γ] [MulAction Γ Y] [ProperlyDiscontinuousSMul Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ)
  (hequiv : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)
  (hone : ∀ (y : Y) (v : E), R 1 y v = v)
  (hmul : ∀ (g h : Γ) (y : Y) (v : E), R (g * h) y v = R g (h • y) (R h y v))
  (hbmul : ∀ (g h : Γ) (y : Y), b (g * h) y = torusFamilyAffineMap R P ρ hequiv b hb g (b h y))

include hcont hinj in
/-- *The quotient of a family of tori by an affine action is Hausdorff.* If the base action of
{lean}`Γ` on the Hausdorff, locally compact space {lean}`Y` is properly discontinuous, and each
$`(y, v) \mapsto R g y v` and each translation section $`b(g)` is continuous, then the orbit space
$`X/\Gamma` of the affine action on the family $`X = (Y \times E)/\Lambda` is Hausdorff. No freeness
of the action is needed. -/
theorem t2Space_torusFamilyAffineQuotient
    (hRc : ∀ g : Γ, Continuous fun p : Y × E ↦ R g p.1 p.2)
    (hbc : letI := periodAddAction P; ∀ g, Continuous (b g)) :
    letI := periodAddAction P
    letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
    T2Space (MulAction.orbitRel.Quotient Γ (AddAction.orbitRel.Quotient Λ (Y × E))) := by
  let _ := periodAddAction P
  let _ := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
  have := t2Space_torusFamily P hcont hinj
  have := locallyCompactSpace_torusFamily P hcont
  have := properlyDiscontinuousSMul_torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
  have := continuousConstSMul_torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul hcont
    hRc hbc
  infer_instance

/-- *Charts of the quotient read the induced map on the base coordinate.* For a {lean}`Γ`-invariant
map $`f : Y \to Z`, every chart {lean}`e` of the quotient atlas of $`X/\Gamma` reads the induced map
$`X/\Gamma \to Z` through the first coordinate and the inverse of a chart of {lean}`Y`: there is a
point $`y` such that the induced map sends $`e^{-1}(u, v)` to
$`f((\operatorname{chartAt}(H, y))^{-1}(u))` on the target of {lean}`e`. Its value does not depend
on the fibre coordinate $`v`. -/
theorem exists_torusFamilyAffineQuotientLift_symm_eq_of_mem_atlas {Z : Type*} (f : Y → Z)
    (hf : ∀ (g : Γ) y, f (g • y) = f y) (hRc : ∀ g : Γ, Continuous fun p : Y × E ↦ R g p.1 p.2)
    (hbc : letI := periodAddAction P; ∀ g, Continuous (b g))
    (hfree : letI := periodAddAction P
      letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
      IsCancelSMul Γ (AddAction.orbitRel.Quotient Λ (Y × E)))
    {e : letI := periodAddAction P
      letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
      OpenPartialHomeomorph (MulAction.orbitRel.Quotient Γ (AddAction.orbitRel.Quotient Λ (Y × E)))
        (ModelProd H E)}
    (he : letI := periodAddAction P
      letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
      letI := torusFamilyAffineQuotientChartedSpace (H := H) P hinj R ρ hequiv b hb hone hmul
        hbmul hcont hRc hbc hfree
      e ∈ atlas (ModelProd H E)
        (MulAction.orbitRel.Quotient Γ (AddAction.orbitRel.Quotient Λ (Y × E)))) :
    ∃ y : Y, ∀ w ∈ e.target, w.1 ∈ (chartAt H y).target ∧
      torusFamilyAffineQuotientLift P R ρ hequiv b hb hone hmul hbmul f hf (e.symm w) =
        f ((chartAt H y).symm w.1) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := H) P hcont hinj
  let _ := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
  -- A chart of `X/Γ` is the inverse of a chart of `X` followed by the orbit map, and a chart of
  -- `X` reads the projection to `Y` through a chart of `Y`.
  obtain ⟨x, hx⟩ := exists_symm_eq_mk_of_mem_atlas_torusFamilyAffineQuotient P hinj R ρ hequiv b
    hb hone hmul hbmul hcont hRc hbc hfree he
  obtain ⟨y, hy⟩ := exists_torusFamilyProjection_symm_eq_of_mem_atlas P hcont hinj
    (chart_mem_atlas (ModelProd H E) x)
  refine ⟨y, fun w hw ↦ ?_⟩
  obtain ⟨hwx, hw⟩ := hx w hw
  obtain ⟨hwy, hwp⟩ := hy w hwx
  rw [hw, torusFamilyAffineQuotientLift_mk, hwp]
  exact ⟨hwy, rfl⟩

end Topology

section Regularity

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {EY : Type*} [NormedAddCommGroup EY]
  [NormedSpace 𝕜 EY] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 EY H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [LocallyCompactSpace Y]
  {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace 𝕜 E]
  (P : Y → Λ →ₗ[ℤ] E) [∀ y, DiscreteTopology (LinearMap.range (P y))]
  [∀ y, IsZLattice ℝ (LinearMap.range (P y))]
  (hinj : ∀ y, Function.Injective (P y)) {n : ℕ∞ω} [IsManifold I n Y]
  (hP : ∀ l, ContMDiff I 𝓘(𝕜, E) n fun y ↦ P y l)
  {Γ : Type*} [Group Γ] [MulAction Γ Y] [ProperlyDiscontinuousSMul Γ Y] (R : Γ → Y → E →+ E)
  (ρ : Representation ℤ Γ Λ)
  (hequiv : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)
  (hone : ∀ (y : Y) (v : E), R 1 y v = v)
  (hmul : ∀ (g h : Γ) (y : Y) (v : E), R (g * h) y v = R g (h • y) (R h y v))
  (hbmul : ∀ (g h : Γ) (y : Y), b (g * h) y = torusFamilyAffineMap R P ρ hequiv b hb g (b h y))
  (hR : ∀ g : Γ, ContMDiff (I.prod 𝓘(𝕜, E)) 𝓘(𝕜, E) n fun p : Y × E ↦ R g p.1 p.2)
  (hbc : letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    ∀ g, ContMDiff I (I.prod 𝓘(𝕜, E)) n (b g))
  (hfree : letI := periodAddAction P
    letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
    IsCancelSMul Γ (AddAction.orbitRel.Quotient Λ (Y × E)))

variable {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace 𝕜 EZ] {HZ : Type*}
  [TopologicalSpace HZ] {J : ModelWithCorners 𝕜 EZ HZ} {Z : Type*} [TopologicalSpace Z]
  [ChartedSpace HZ Z] (f : Y → Z) (hf : ∀ (g : Γ) y, f (g • y) = f y)

/-- *The induced map of a quotient of a family of tori is $`C^n`.* For a $`C^n` map $`f : Y \to Z`
invariant under {lean}`Γ`, the map $`X/\Gamma \to Z` sending the class of a point to {lean}`f` of
its base point is $`C^n`; over $`\mathbb{C}` with holomorphic data and holomorphic {lean}`f`, it is
holomorphic. -/
theorem contMDiff_torusFamilyAffineQuotientLift (hfn : ContMDiff I J n f) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
    letI := torusFamilyAffineQuotientChartedSpace (H := H) P hinj R ρ hequiv b hb hone hmul
      hbmul (fun l ↦ (hP l).continuous) (fun g ↦ (hR g).continuous)
      (fun g ↦ (hbc g).continuous) hfree
    ContMDiff (I.prod 𝓘(𝕜, E)) J n
      (torusFamilyAffineQuotientLift P R ρ hequiv b hb hone hmul hbmul f hf) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
  let _ := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
  let _ := torusFamilyAffineQuotientChartedSpace (H := H) P hinj R ρ hequiv b hb hone hmul
      hbmul (fun l ↦ (hP l).continuous) (fun g ↦ (hR g).continuous)
    (fun g ↦ (hbc g).continuous) hfree
  have := isManifold_torusFamily P hinj hP
  have := isManifold_torusFamilyAffineQuotient P hinj hP R ρ hequiv b hb hone hmul hbmul hR
    hbc hfree
  -- The orbit map is a surjective local diffeomorphism, through which the induced map reads as
  -- `f` composed with the projection of the family.
  refine ((isLocalDiffeomorph_torusFamilyAffineQuotient_mk P hinj hP R ρ hequiv b hb hone hmul
    hbmul hR hbc hfree).contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 ?_
  exact hfn.comp (contMDiff_torusFamilyProjection P hinj hP)

/-- *The induced map of a quotient of a family of tori is a submersion.* Let $`f : Y \to Z` be
invariant under {lean}`Γ`, with {lean}`Z` modelled like {lean}`Y`. At the class of a point {lean}`x`
of the family whose base point $`y` is a point at which {lean}`f` is a $`C^n` local diffeomorphism,
the map $`X/\Gamma \to Z` sending the class of a point to {lean}`f` of its base point is a $`C^n`
submersion with complement {lean}`E`. Over $`\mathbb{C}` with holomorphic data, it is a holomorphic
submersion there. -/
theorem isSubmersionAtOfComplement_torusFamilyAffineQuotientLift
    [ChartedSpace H Z] [IsManifold I n Z] {f : Y → Z} (hf : ∀ (g : Γ) y, f (g • y) = f y)
    (x : letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
    (hfx : IsLocalDiffeomorphAt I I n f (torusFamilyProjection P x)) :
    letI := periodAddAction P
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    letI := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
    letI := torusFamilyAffineQuotientChartedSpace (H := H) P hinj R ρ hequiv b hb hone hmul
      hbmul (fun l ↦ (hP l).continuous) (fun g ↦ (hR g).continuous)
      (fun g ↦ (hbc g).continuous) hfree
    IsSubmersionAtOfComplement E (I.prod 𝓘(𝕜, E)) I n
      (torusFamilyAffineQuotientLift P R ρ hequiv b hb hone hmul hbmul f hf)
      (Quotient.mk _ x) := by
  let _ := periodAddAction P
  let _ := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
  let _ := torusFamilyAffineMulAction R hone hmul P ρ hequiv b hb hbmul
  let _ := torusFamilyAffineQuotientChartedSpace (H := H) P hinj R ρ hequiv b hb hone hmul
      hbmul (fun l ↦ (hP l).continuous) (fun g ↦ (hR g).continuous)
    (fun g ↦ (hbc g).continuous) hfree
  have := isManifold_torusFamily P hinj hP
  have := isManifold_torusFamilyAffineQuotient P hinj hP R ρ hequiv b hb hone hmul hbmul hR
    hbc hfree
  -- Through the orbit map, a local diffeomorphism, the induced map is `f` composed with the
  -- projection of the family, a submersion with complement `E`.
  refine ((isLocalDiffeomorph_torusFamilyAffineQuotient_mk P hinj hP R ρ hequiv b hb hone hmul
    hbmul hR hbc hfree x).isSubmersionAtOfComplement_comp_iff).1 ?_
  have hcomp : torusFamilyAffineQuotientLift P R ρ hequiv b hb hone hmul hbmul f hf ∘
      Quotient.mk _ = f ∘ torusFamilyProjection P :=
    funext (torusFamilyAffineQuotientLift_mk P R ρ hequiv b hb hone hmul hbmul f hf)
  rw [hcomp]
  exact hfx.comp_isSubmersionAtOfComplement
    ((isSubmersionOfComplement_torusFamilyProjection P hinj hP).isSubmersionAt x)

end Regularity

end TauCeti
