/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.LinearExtension
public import TauCeti.Analysis.Convex.SimplicialComplex.Map
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import TauCeti.Analysis.Convex.SimplicialComplex.Relative
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The geometric complex spanned by an injective linear extension

Let $`K` be an abstract simplicial complex and $`p : \iota \to E` vertex data in a real vector space
whose linear extension {name}`AbstractSimplicialComplex.linearExtension` of $`K` and $`p`, a map
$`|K| \to E`, is injective. Then the images $`p '' \sigma` of the faces $`\sigma` of $`K` are the
faces of a geometric simplicial complex {forward}`AbstractSimplicialComplex.imageComplex` (of $`K`,
$`p` and the injectivity hypothesis $`hp`) in $`E`, whose underlying space is the image of the
linear extension ({forward}`AbstractSimplicialComplex.space_imageComplex`). It is the image of the
standard geometric complex of $`K` in {forward_lean}`ι →₀ ℝ` under the linear map
$`\operatorname{linearCombination}(\mathbb{R}, p)`
({forward}`AbstractSimplicialComplex.imageComplex_def`), and its underlying abstract complex is the
relabeling of $`K` by $`p`
({forward}`AbstractSimplicialComplex.toPreAbstractSimplicialComplex_imageComplex`).

This is how an injective map of a realization which is linear in barycentric coordinates on every
closed simplex, such as an injective secant map {name}`AbstractSimplicialComplex.secantMap` of $`K`
and $`f` with $`p = f \circ \operatorname{vertex}(K)`, becomes a rectilinear complex in its target.
There it can be fitted together with other polyhedra. For instance, when $`K` has finitely many
faces and $`E` is a finite-dimensional real normed space,
{name (scope := "TauCeti.Analysis.Convex.SimplicialComplex.Union")}`Geometry.SimplicialComplex.exists_space_eq_union`
triangulates its union with the polyhedron of another finite complex by subdivisions of both.
Rewriting with {forward}`AbstractSimplicialComplex.imageComplex_def`,
{name}`Geometry.SimplicialComplex.IsSubdivision.existsUnique_isSubdivision_map_eq` shows that every
subdivision of the image complex chosen in $`E` is the image of a unique subdivision of the standard
geometric complex of $`K`, on every simplex of which
$`\operatorname{linearCombination}(\mathbb{R}, p)` is still linear. For a finite vertex type this is
read in the coordinate space $`\iota \to \mathbb{R}`, where the standard basis vectors span the
_coordinate complex_ of $`K`: when $`K` contains a subcomplex $`L` with injective linear extension
of $`p`, every finite subdivision of the image complex of $`L` is induced by a finite subdivision of
the whole coordinate complex of $`K`
({forward}`AbstractSimplicialComplex.exists_isSubdivision_map_restrict_eq`). Fitting an embedded
complex, made rectilinear in a coordinate chart, together with other polyhedra there needs exactly
this, as in Munkres' construction of smooth triangulations.

## Main definitions

* {forward}`AbstractSimplicialComplex.imageComplex` applied to $`K`, $`p` and $`hp`: the geometric
  complex in $`E` whose faces are the images of the faces of $`K` under $`p`.

## Main results

* {forward}`AbstractSimplicialComplex.mem_imageComplex_faces`,
  {forward}`AbstractSimplicialComplex.faces_imageComplex`: its faces are the images of the faces of
  $`K`.
* {forward}`AbstractSimplicialComplex.space_imageComplex`: its underlying space equals the range of
  the linear extension.
* {forward}`AbstractSimplicialComplex.vertices_imageComplex`: its vertices are the points $`p(v)`.
* {forward}`AbstractSimplicialComplex.finite_faces_imageComplex_iff`: it is finite exactly when $`K`
  is.
* {forward}`AbstractSimplicialComplex.injOn_space_imageComplex`,
  {forward}`AbstractSimplicialComplex.map_imageComplex`: a linear map carries the image complex of
  $`p` onto the image complex of its composite with $`p`.
* {forward}`AbstractSimplicialComplex.linearExtension_single_apply`,
  {forward}`AbstractSimplicialComplex.injective_linearExtension_single`: the standard basis vectors
  read off the barycentric coordinates, and span the coordinate complex.
* {forward}`AbstractSimplicialComplex.coe_mem_space_imageComplex_single_iff`: a point of $`|K|` lies
  in the coordinate polyhedron of $`L` exactly when its carrier is a face of $`L`.
* {forward}`AbstractSimplicialComplex.exists_space_eq_range_coe`: the coordinate image of the
  realization of a complex on a finite vertex type is the polyhedron of a finite geometric complex.
* {forward}`AbstractSimplicialComplex.exists_isSubdivision_map_restrict_eq`: a finite subdivision of
  the image complex of a subcomplex is induced by a finite subdivision of the coordinate complex.

## References

* C. P. Rourke, B. J. Sanderson, _Introduction to Piecewise-Linear Topology_, Springer (1972),
  Chapter 2 (simplicial maps and triangulations of polyhedra).
* J. Munkres, _Elementary Differential Topology_, Annals of Math. Studies 54 (1966), Chapter II,
  Theorems 10.5–10.6.
-/

public section

noncomputable section

open Set Function TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {K : AbstractSimplicialComplex ι}
  {p : ι → E}

variable (K p) in
/-- The geometric simplicial complex in {lean}`E` spanned by vertex data {lean}`p` whose linear
extension over $`|K|` is injective: its faces are the images under {lean}`p` of the faces of
{lean}`K`. It is the image of the standard geometric complex of {lean}`K` under the linear map
{lean}`Finsupp.linearCombination ℝ p`. -/
def imageComplex (hp : Injective (K.linearExtension p)) : Geometry.SimplicialComplex ℝ E :=
  K.standardGeometricComplex.map (Finsupp.linearCombination ℝ p)
    (injOn_linearCombination_space hp)
    fun _ _ => ⟨(Finsupp.linearCombination ℝ p).toAffineMap, fun _ _ => rfl⟩

variable {hp : Injective (K.linearExtension p)}

/-- The image complex is the image of the standard geometric complex of {lean}`K` under the linear
map {lean}`Finsupp.linearCombination ℝ p`. -/
theorem imageComplex_def :
    K.imageComplex p hp = K.standardGeometricComplex.map (Finsupp.linearCombination ℝ p)
      (injOn_linearCombination_space hp)
      (fun _ _ => ⟨(Finsupp.linearCombination ℝ p).toAffineMap, fun _ _ => rfl⟩) :=
  (rfl)

/-- The underlying abstract complex of the image complex is the relabeling of {lean}`K` by
{lean}`p`. -/
theorem toPreAbstractSimplicialComplex_imageComplex [DecidableEq E] :
    (K.imageComplex p hp).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.map p := by
  classical
  rw [imageComplex_def, Geometry.SimplicialComplex.toPreAbstractSimplicialComplex_map,
    toPreAbstractSimplicialComplex_standardGeometricComplex, PreAbstractSimplicialComplex.map_map]
  -- The standard precomplex relabels vertices by coordinate vectors; compose this with `p`.
  simp only [Function.comp_def, Finsupp.linearCombination_single, one_smul]

/-- The faces of the image complex are the images under {lean}`p` of the faces of {lean}`K`. -/
@[simp]
theorem mem_imageComplex_faces {t : Finset E} :
    t ∈ (K.imageComplex p hp).faces ↔ ∃ σ ∈ K, p '' (σ : Set ι) = t := by
  classical
  rw [PreAbstractSimplicialComplex.mem_faces, toPreAbstractSimplicialComplex_imageComplex,
    PreAbstractSimplicialComplex.mem_map_iff]
  simp only [mem_toPreAbstractSimplicialComplex, ← Finset.coe_inj, Finset.coe_image]

/-- The face set of the image complex is the direct image under {lean}`p` of the face set of
{lean}`K`. -/
theorem faces_imageComplex [DecidableEq E] :
    (K.imageComplex p hp).faces = (fun σ : Finset ι => σ.image p) '' K.faces := by
  rw [← PreAbstractSimplicialComplex.faces_map]
  exact congrArg PreAbstractSimplicialComplex.faces toPreAbstractSimplicialComplex_imageComplex

/-- The underlying space of the image complex equals the range of the linear extension of {lean}`p`.
-/
@[simp]
theorem space_imageComplex : (K.imageComplex p hp).space = range (K.linearExtension p) := by
  ext y
  simp [imageComplex_def, linearExtension_apply]

/-- The vertices of the image complex are the points $`p(v)`. -/
@[simp]
theorem vertices_imageComplex : (K.imageComplex p hp).vertices = range p := by
  classical
  ext y
  rw [Geometry.SimplicialComplex.mem_vertices, PreAbstractSimplicialComplex.mem_faces,
    toPreAbstractSimplicialComplex_imageComplex, PreAbstractSimplicialComplex.singleton_mem_map_iff]
  exact exists_congr fun x => and_iff_right (K.singleton_mem x)

/-- The image complex has finitely many faces exactly when {lean}`K` has. -/
@[simp]
theorem finite_faces_imageComplex_iff : (K.imageComplex p hp).faces.Finite ↔ K.faces.Finite := by
  classical
  rw [faces_imageComplex, ← PreAbstractSimplicialComplex.faces_map]
  exact PreAbstractSimplicialComplex.finite_faces_map_iff_of_injOn p
    (injective_of_injective_linearExtension hp).injOn

section Map

variable {F : Type*} [AddCommGroup F] [Module ℝ F] {Φ : E →ₗ[ℝ] F} {q : ι → F}

/-- A linear map {lean}`Φ` with $`\Phi \circ p = q` is injective on the polyhedron of the image
complex of {lean}`p` when the linear extension of {lean}`q` is injective. -/
theorem injOn_space_imageComplex (hq : Injective (K.linearExtension q)) (hΦ : Φ ∘ p = q) :
    InjOn Φ (K.imageComplex p hp).space := by
  have hcomp : Φ ∘ K.linearExtension p = K.linearExtension q := funext fun y => by
    rw [comp_apply, linearExtension_apply, linearExtension_apply, Finsupp.apply_linearCombination,
      hΦ]
  rw [space_imageComplex]
  exact Injective.injOn_range (hcomp ▸ hq)

/-- A linear map {lean}`Φ` with $`\Phi \circ p = q` carries the image complex of {lean}`p` onto the
image complex of {lean}`q`, when the linear extension of {lean}`q` is injective. -/
theorem map_imageComplex (hq : Injective (K.linearExtension q)) (hΦ : Φ ∘ p = q)
    {hΦA : InjOn Φ (K.imageComplex p hp).space}
    {haff : ∀ s ∈ (K.imageComplex p hp).faces,
      ∃ g : E →ᵃ[ℝ] F, EqOn Φ g (convexHull ℝ (s : Set E))} :
    (K.imageComplex p hp).map Φ hΦA haff = K.imageComplex q hq := by
  subst hΦ
  have h : EqOn (Finsupp.linearCombination ℝ (Φ ∘ p)) (Φ ∘ Finsupp.linearCombination ℝ p) univ :=
    fun x _ => (Finsupp.apply_linearCombination ℝ Φ p x).symm
  refine (Geometry.SimplicialComplex.map_map
    (hf₂₁ := (injOn_linearCombination_space hq).congr (h.mono (subset_univ _)))
    (haff₂₁ := fun _ _ => ⟨(Φ ∘ₗ Finsupp.linearCombination ℝ p).toAffineMap, fun x _ => by
      rw [LinearMap.coe_toAffineMap, LinearMap.coe_comp]⟩)).trans ?_
  exact Geometry.SimplicialComplex.map_congr fun x _ => (h (mem_univ x)).symm

end Map

/-- The linear extension of the standard basis vectors {name}`Pi.single` $`v` $`1` reads off the
barycentric coordinates. -/
@[simp]
theorem linearExtension_single_apply [DecidableEq ι] (y : Realization K) :
    K.linearExtension (fun v : ι => Pi.single v (1 : ℝ)) y = (y.val : ι → ℝ) := by
  ext w
  simp [linearExtension_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.single_apply, eq_comm]

variable (K) in
/-- The linear extension of the standard basis vectors {name}`Pi.single` $`v` $`1` is injective, so
they span the _coordinate complex_
$`\operatorname{imageComplex}(K, v \mapsto \operatorname{single}(v, 1))` in $`\iota \to \mathbb{R}`,
whose polyhedron is the set of barycentric coordinate vectors of points of $`|K|`. -/
theorem injective_linearExtension_single [DecidableEq ι] :
    Injective (K.linearExtension fun v : ι => Pi.single v (1 : ℝ)) := fun y y' h =>
  Subtype.ext (DFunLike.coe_injective (by rwa [linearExtension_single_apply,
    linearExtension_single_apply] at h))

/-- A point of the realization of {lean}`K` has its barycentric coordinate vector in the coordinate
polyhedron of a complex {lean}`L` on the same vertex type exactly when its carrier is a face of
{lean}`L`. -/
theorem coe_mem_space_imageComplex_single_iff [DecidableEq ι] {L : AbstractSimplicialComplex ι}
    (y : Realization K) :
    ⇑y.val ∈ (L.imageComplex _ (injective_linearExtension_single L)).space ↔
      y.val.support ∈ L := by
  rw [space_imageComplex]
  constructor
  · rintro ⟨z, hz⟩
    rw [linearExtension_single_apply] at hz
    rw [← DFunLike.coe_injective hz]
    exact support_mem L z
  · intro hy
    refine ⟨⟨y.val, mem_realization_iff.mpr ⟨y.val.support, hy, ?_⟩⟩,
      linearExtension_single_apply _⟩
    simpa only [carrier_val] using mem_convexHull_carrier K y

/-- For a finite vertex type {lean}`ι`, the coordinate image of the realization of {lean}`K` is the
polyhedron of a finite geometric simplicial complex in the coordinate space $`\iota \to \mathbb{R}`:
the image complex of the standard basis vectors {name}`Pi.single` $`v` $`1`. Piecewise-linear
statements about maps read in barycentric coordinates can therefore use the theory of geometric
complexes. -/
theorem exists_space_eq_range_coe [Finite ι] (K : AbstractSimplicialComplex ι) :
    ∃ L : Geometry.SimplicialComplex ℝ (ι → ℝ), L.faces.Finite ∧
      L.space = range fun y : Realization K => (y.val : ι → ℝ) := by
  classical
  refine ⟨K.imageComplex _ (injective_linearExtension_single K),
    finite_faces_imageComplex_iff.2 (toFinite _), ?_⟩
  rw [space_imageComplex]
  exact congrArg range (funext linearExtension_single_apply)

/-- *Subdividing a complex compatibly with a triangulation of the image of a subcomplex.* Let
{lean}`L` be a subcomplex of a complex {lean}`K` on a finite vertex type, and $`p : \iota \to E`
vertex data whose linear extension over $`|L|` is injective. Every finite subdivision {lean}`J` of
the image complex of {lean}`L` is the image, under the linear map
{lean}`Fintype.linearCombination ℝ p : (ι → ℝ) → E`, of the part over $`|L|` of a finite subdivision
$`M` of the coordinate complex of {lean}`K`: of the faces of $`M` with all vertices in the
coordinate polyhedron of {lean}`L`. That part is itself a subdivision of the coordinate complex of
{lean}`L`.

So a triangulation of the polyhedron $`p(|L|)` chosen in {lean}`E`, for instance to fit it together
with other polyhedra there, is induced by a finite subdivision of the coordinate complex of all of
{lean}`K`. -/
theorem exists_isSubdivision_map_restrict_eq [Fintype ι] [DecidableEq ι]
    {L : AbstractSimplicialComplex ι} (hLK : L ≤ K) (hp : Injective (L.linearExtension p))
    {J : Geometry.SimplicialComplex ℝ E}
    (hJ : J.IsSubdivision (L.imageComplex p hp)) (hJf : J.faces.Finite) :
    ∃ M : Geometry.SimplicialComplex ℝ (ι → ℝ),
      M.IsSubdivision (K.imageComplex _ (injective_linearExtension_single K)) ∧ M.faces.Finite ∧
      (M.restrict (L.imageComplex _ (injective_linearExtension_single L)).space).IsSubdivision
        (L.imageComplex _ (injective_linearExtension_single L)) ∧
      ∃ hΦ haff, (M.restrict (L.imageComplex _ (injective_linearExtension_single L)).space).map
        (Fintype.linearCombination ℝ p) hΦ haff = J := by
  set Φ := Fintype.linearCombination ℝ p
  set A := L.imageComplex _ (injective_linearExtension_single L)
  -- The linear map `Φ` carries the coordinate complex of `L` onto the image complex of `L`.
  have hΦp : (Φ ∘ fun v : ι => Pi.single v (1 : ℝ)) = p := funext fun v => by simp [Φ]
  have hΦA : InjOn Φ A.space := injOn_space_imageComplex hp hΦp
  have haff (s : Finset (ι → ℝ)) (_ : s ∈ A.faces) :
      ∃ g : (ι → ℝ) →ᵃ[ℝ] E, EqOn Φ g (convexHull ℝ (s : Set (ι → ℝ))) :=
    ⟨Φ.toAffineMap, fun x _ => by rw [LinearMap.coe_toAffineMap]⟩
  -- Pull `J` back to a subdivision of the coordinate complex of `L`, and extend it to `K`.
  rw [← map_imageComplex hp hΦp (hΦA := hΦA) (haff := haff)] at hJ
  obtain ⟨A', ⟨hA'A, hA'J⟩, -⟩ := hJ.existsUnique_isSubdivision_map_eq
  rw [← hA'J, Geometry.SimplicialComplex.finite_faces_map_iff] at hJf
  have hAK : A ≤ K.imageComplex _ (injective_linearExtension_single K) := fun t ht => by
    obtain ⟨σ, hσ, hσt⟩ := mem_imageComplex_faces.1 ht
    exact mem_imageComplex_faces.2 ⟨σ, hLK hσ, hσt⟩
  obtain ⟨M, hMK, rfl, hMf⟩ := hA'A.exists_finite_extension hAK
    (finite_faces_imageComplex_iff.2 (toFinite _)) hJf
  exact ⟨M, hMK, hMf, hA'A, _, _, hA'J⟩

end AbstractSimplicialComplex
