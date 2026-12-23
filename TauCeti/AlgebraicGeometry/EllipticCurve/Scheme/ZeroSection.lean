/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FunctionField
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero section of the projective Weierstrass model and the affine chart $`D_+(Z)`

Let $`W` be a Weierstrass curve over a commutative ring $`R`. The image of the zero section
$`[0 : 1 : 0]` of the projective Weierstrass model $`\operatorname{projModel}(W)` is the complement
of the standard affine chart $`D_+(Z)`.

It follows that, under a morphism
$`f : \operatorname{projModel}(W) \longrightarrow \operatorname{projModel}(W')` between the
projective models of two Weierstrass curves over $`R` that carries the zero section to the zero
section, the preimage of the chart $`D_+(Z)` of $`W'` is contained in the chart $`D_+(Z)` of $`W`,
and is equal to it when $`f` is injective on points, for instance an isomorphism. If $`f` is
injective on points and moreover a morphism over $`\operatorname{Spec} R`, it sends a point with
homogeneous coordinates $`[X : Y : Z]`, $`Z` a unit, with values in any commutative ring, to a point
with homogeneous coordinates $`[X' : Y' : 1]`.

The zero section has homogeneous coordinates $`(0, 1, 0)`, so it misses $`D_+(Z)`. Conversely, the
residue-field point at a point $`p` off $`D_+(Z)` has homogeneous coordinates $`P` with $`P_2 = 0`;
the projective Weierstrass equation then reads $`P_0^3 = 0`, so $`P` is a unit multiple of
$`(0, 1, 0)` and the residue-field point factors through the zero section.

## Main results

* {forward}`WeierstrassCurve.projModelZero_mem_basicOpen_iff`: the zero section lies on the chart
  $`D_+(X_j)` exactly when $`j = 1`.
* {forward}`WeierstrassCurve.mem_range_projModelZero_iff` and
  {forward}`WeierstrassCurve.range_projModelZero`: the image of the zero section is the complement
  of the chart $`D_+(Z)`, so over a nonzero ring the zero section is not surjective
  ({forward}`WeierstrassCurve.exists_notMem_range_projModelZero`).
* {forward}`WeierstrassCurve.isClosedImmersion_projModelZero`: the zero section is a closed
  immersion.
* {forward}`WeierstrassCurve.basicOpen_coord_one_sup_coord_two_eq_top`: the charts $`D_+(Y)` and
  $`D_+(Z)` cover the projective model.
* {forward}`WeierstrassCurve.ne_projModelZero_iff_mem_basicOpen`: a section of the projective model
  misses the zero section over a point of the base exactly when it lies on the chart $`D_+(Z)`
  there.
* {forward}`WeierstrassCurve.exists_eq_projModelAffinePoint`: a section missing the zero section
  over every point of the base is the point $`[x : y : 1]` of a solution $`(x, y)` of the affine
  equation.
* {forward}`WeierstrassCurve.preimage_basicOpen_coord_two_le`: under a morphism of projective
  Weierstrass models that carries the zero section to the zero section, the preimage of the chart
  $`D_+(Z)` is contained in the chart $`D_+(Z)`.
* {forward}`WeierstrassCurve.preimage_basicOpen_coord_two`: if the morphism is injective on points,
  the preimage of the chart $`D_+(Z)` is the chart $`D_+(Z)`.
* {forward}`WeierstrassCurve.exists_projModelPoint_comp_eq_projModelPoint`: if it is moreover a
  morphism over the base, it sends a point with homogeneous coordinates $`P`, $`P_2` a unit, to a
  point with homogeneous coordinates $`Q`, $`Q_2 = 1`.

## References

* {cite "silverman2009"}[J. H. Silverman, _The Arithmetic of Elliptic Curves_], III.1.

## Provenance

Adapted from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], directory
[projects/ModularCurves/ModularCurves/EllipticCurve/](https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/).
{forward (full := WeierstrassCurve.mem_range_projModelZero_iff)}`mem_range_projModelZero_iff`
combines the source's lemma that a point outside $`D_+(Z)` lies in the range of the zero section and
the source's lemma that a point in the range of the zero section lies outside $`D_+(Z)` (file
[ModelVariableChange.lean][ModelVariableChange]), which rest on the source's lemma that a field
point not in $`D_+(Z)` is the zero point and the source's lemma that the zero section misses the
preimage of $`D_+(Z)` (file [WeierstrassModel.lean][WeierstrassModel]);
{forward (full := WeierstrassCurve.range_projModelZero)}`range_projModelZero` corresponds to the
source's lemma on the complement of the zero section (file
[PoleSheafAwayModel.lean][PoleSheafAwayModel]), which states that the open complement of the zero
section is the chart $`D_+(Z)`. The source shows that a point with values in a field which does not
factor through the chart $`D_+(Z)` is the zero section by a case analysis on the chart through which
it factors, solving the dehomogenised equation there (the source's auxiliary lemma for points
outside $`D_+(Z)`), and that the zero section misses $`D_+(Z)` by computing the preimage of
$`D_+(Z)` under it. Here both directions are read off the homogeneous coordinates of a point
({name (full := WeierstrassCurve.projModelPoint_mem_basicOpen_iff)}`projModelPoint_mem_basicOpen_iff`),
with Mathlib's {name}`WeierstrassCurve.Projective.X_eq_zero_of_Z_eq_zero` for the equation;
{forward (full := WeierstrassCurve.projModelZero_mem_basicOpen_iff)}`projModelZero_mem_basicOpen_iff`
states the first for all three charts.

{forward (full := WeierstrassCurve.preimage_basicOpen_coord_two)}`preimage_basicOpen_coord_two`
corresponds to the source's lemma on the preimage of $`D_+(Z)` under a pointed isomorphism (file
[ModelVariableChange.lean][ModelVariableChange]) and, for the complement of a section of a separated
morphism, to the source's lemma on the preimage of the complement of a section under a pointed
isomorphism (file [PoleSheafAwayModel.lean][PoleSheafAwayModel]), both stated there for an
isomorphism; here the inclusion
{forward (full := WeierstrassCurve.preimage_basicOpen_coord_two_le)}`preimage_basicOpen_coord_two_le`
is stated for every morphism carrying the zero section to the zero section, and the equality for the
ones that are injective on points.

{forward (full := WeierstrassCurve.exists_projModelPoint_comp_eq_projModelPoint)}`exists_projModelPoint_comp_eq_projModelPoint`
corresponds to the source's membership lemma for pointed isomorphisms on the chart $`D_+(Z)` (file
[projects/ModularCurves/ModularCurves/ModularCurve/YOneAtlasClassify.lean][YOneAtlasClassify]):
under an isomorphism over the base that carries the zero section to the zero section, the image of a
point with values in a commutative algebra over the base ring that factors through the chart
$`D_+(Z)` factors through the chart $`D_+(Z)`. The source deduces this from the square
[ZChart.PointedIso.spec_map_awayι][YOneAtlasClassify-1419] (same file), which presents the
isomorphism on the chart as
$`\operatorname{Spec}` of its action on the sections of the structure sheaf over $`D_+(Z)` (the
source's action of a pointed isomorphism on sections, file
[ModelVariableChange.lean][ModelVariableChange]). Here the values of the image point lie on the
chart by
{forward (full := WeierstrassCurve.preimage_basicOpen_coord_two)}`preimage_basicOpen_coord_two`, for
a morphism that is injective on points and a point along any ring homomorphism $`g` from $`R` to
$`S`, and the statement is in homogeneous coordinates
({name (full := WeierstrassCurve.exists_eq_projModelPoint_of_forall_mem_basicOpen)}`exists_eq_projModelPoint_of_forall_mem_basicOpen`).

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[ModelVariableChange]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/ModelVariableChange.lean
[WeierstrassModel]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/WeierstrassModel.lean
[PoleSheafAwayModel]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/PoleSheafAwayModel.lean
[YOneAtlasClassify]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/ModularCurve/YOneAtlasClassify.lean
[YOneAtlasClassify-1419]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/ModularCurve/YOneAtlasClassify.lean#L1419
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

-- A point of the projective model with values in a field, one of whose values is off the chart
-- `D₊(Z)`, is the zero section along a ring homomorphism.
private theorem exists_eq_SpecMap_comp_projModelZero {K : Type u} [Field K]
    (x : Spec (.of K) ⟶ W.projModel) {s : Spec (.of K)}
    (hs : x s ∉ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)) :
    ∃ g : R →+* K, x = Spec.map (CommRingCat.ofHom g) ≫ W.projModelZero := by
  obtain ⟨g, P, hP, i, hi, rfl⟩ := W.exists_ringHom_eq_projModelPoint x
  -- the third homogeneous coordinate lies in a prime ideal of the field `K`, so it vanishes
  have hPz : P 2 = 0 := by
    rwa [projModelPoint_mem_basicOpen_iff, not_not,
      Ideal.eq_bot_of_prime s.asIdeal (h := s.isPrime), Ideal.mem_bot] at hs
  -- by the projective Weierstrass equation, so does the first: `P` is `P 1` times `(0, 1, 0)`
  have hPx : P 0 = 0 := Projective.X_eq_zero_of_Z_eq_zero hP hPz
  -- and `P 1` is nonzero, since one coordinate of `P` is a unit
  have hPy : P 1 ≠ 0 := fun h ↦ hi.ne_zero (by fin_cases i <;> assumption)
  refine ⟨g, ?_⟩
  rw [W.SpecMap_projModelZero g, projModelPoint_eq_projModelPoint_iff]
  exact ⟨rfl, Units.mk0 _ hPy, funext fun k ↦ by fin_cases k <;> simp [hPx, hPz]⟩

/-- The zero section $`[0 : 1 : 0]` of the projective Weierstrass model lies on the standard chart
$`D_+(X_j)` exactly when $`j = 1`: it lies on $`D_+(Y)` and misses $`D_+(X)` and $`D_+(Z)`. -/
theorem projModelZero_mem_basicOpen_iff (q : Spec (.of R)) (j : Fin 3) :
    W.projModelZero q ∈ Proj.basicOpen W.toProjective.grading (W.toProjective.coord j) ↔
      j = 1 := by
  -- the zero section has homogeneous coordinates `(0, 1, 0)`; `0` lies in every prime, `1` in none
  rw [W.projModelZero_eq_projModelPoint, projModelPoint_mem_basicOpen_iff]
  fin_cases j <;> simp [q.isPrime.one_notMem]

/-- A point of the projective Weierstrass model lies on the zero section $`[0 : 1 : 0]` exactly
when it does not lie on the standard affine chart $`D_+(Z)`. -/
theorem mem_range_projModelZero_iff (p : W.projModel) :
    p ∈ Set.range W.projModelZero ↔
      p ∉ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := by
  refine ⟨?_, fun hp ↦ ?_⟩
  · -- the zero section lies on the chart `D₊(Y)` only
    rintro ⟨q, rfl⟩
    simp only [W.projModelZero_mem_basicOpen_iff, Fin.reduceEq, not_false_eq_true]
  · -- the residue-field point at `p` is the zero section along a ring homomorphism `g`
    obtain ⟨g, hg⟩ := W.exists_eq_SpecMap_comp_projModelZero (K := W.projModel.residueField p)
      (W.projModel.fromSpecResidueField p) (s := default)
      (by rwa [Scheme.fromSpecResidueField_apply])
    refine ⟨Spec.map (CommRingCat.ofHom g) default, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← hg, Scheme.fromSpecResidueField_apply]

/-- The image of the zero section $`[0 : 1 : 0]` of the projective Weierstrass model is the
complement of the standard affine chart $`D_+(Z)`. -/
@[simp]
theorem range_projModelZero :
    Set.range W.projModelZero =
      (Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) : Set W.projModel)ᶜ :=
  Set.ext W.mem_range_projModelZero_iff

/-- Over a nonzero ring the zero section $`[0 : 1 : 0]` of the projective Weierstrass model is not
surjective: it misses the standard affine chart $`D_+(Z)`, which is nonempty
({name}`WeierstrassCurve.nonempty_basicOpen_coord_two`). -/
theorem exists_notMem_range_projModelZero [Nontrivial R] :
    ∃ x, x ∉ Set.range W.projModelZero := by
  obtain ⟨⟨x, hx⟩⟩ := W.nonempty_basicOpen_coord_two
  exact ⟨x, fun h ↦ (W.mem_range_projModelZero_iff x).mp h hx⟩

/-- The two standard affine opens $`D_+(Y)` and $`D_+(Z)` cover the projective Weierstrass model:
the complement of $`D_+(Z)` is the zero section, which lies in $`D_+(Y)`. -/
theorem basicOpen_coord_one_sup_coord_two_eq_top :
    Proj.basicOpen W.toProjective.grading (W.toProjective.coord 1) ⊔
      Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) = ⊤ := by
  apply top_unique
  intro p _
  by_cases hp : p ∈ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2)
  · exact Or.inr hp
  · obtain ⟨q, rfl⟩ := (W.mem_range_projModelZero_iff p).mpr hp
    exact Or.inl ((W.projModelZero_mem_basicOpen_iff q 1).mpr rfl)

/-- Every point of the projective Weierstrass model lies in one of the charts $`D_+(Y)` or
$`D_+(Z)`, indexed by {lean}`Fin 2` via successor. -/
theorem exists_mem_range_chartι_succ (p : W.projModel) :
    ∃ i : Fin 2, p ∈ Set.range (W.chartι i.succ) := by
  have hp : p ∈ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 1) ⊔
      Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := by
    rw [W.basicOpen_coord_one_sup_coord_two_eq_top]
    trivial
  rcases hp with hp | hp
  · exact ⟨0, by simpa only [← Scheme.Hom.coe_opensRange, W.opensRange_chartι,
      Fin.succ_zero_eq_one] using hp⟩
  · exact ⟨1, by simpa only [← Scheme.Hom.coe_opensRange, W.opensRange_chartι,
      Fin.succ_one_eq_two] using hp⟩

/-- The zero section of the projective Weierstrass model is a closed immersion, as is every
section of a separated morphism. -/
instance isClosedImmersion_projModelZero : IsClosedImmersion W.projModelZero := by
  have : IsClosedImmersion (W.projModelZero ≫ W.projModelOver) := by
    rw [W.projModelZero_projModelOver]
    infer_instance
  exact IsClosedImmersion.of_comp W.projModelZero W.projModelOver

variable {W} in
/-- A section {lean}`P` of the projective model meets the zero section over a point {lean}`s` of
$`\operatorname{Spec} R` exactly when it does not lie on the chart $`D_+(Z)` over {lean}`s`. -/
theorem ne_projModelZero_iff_mem_basicOpen {P : Spec (.of R) ⟶ W.projModel}
    (hP : P ≫ W.projModelOver = 𝟙 _) (s : Spec (.of R)) :
    P s ≠ W.projModelZero s ↔
      P s ∈ Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := by
  refine ⟨fun hs ↦ ?_, fun hs h0 ↦ ?_⟩
  · -- off `D₊(Z)`, `P s` lies on the zero section, over the same point `s` of the base
    by_contra hZ
    obtain ⟨t, ht⟩ := (W.mem_range_projModelZero_iff _).mpr hZ
    have hts : t = s := by
      have := congrArg W.projModelOver ht
      rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, projModelZero_projModelOver,
        hP] at this
    exact hs (hts ▸ ht.symm)
  · rw [h0, projModelZero_mem_basicOpen_iff] at hs
    exact absurd hs (by decide)

variable {W} in
/-- *A section missing the zero section is a point $`[x : y : 1]`.* A section of the projective
model over $`\operatorname{Spec} R` which meets the zero section over no point of
$`\operatorname{Spec} R` is the point $`[x : y : 1]` of a solution $`(x, y)` of the affine
Weierstrass equation over {lean}`R`. -/
theorem exists_eq_projModelAffinePoint {P : Spec (.of R) ⟶ W.projModel}
    (hP : P ≫ W.projModelOver = 𝟙 _) (hP0 : ∀ s, P s ≠ W.projModelZero s) :
    ∃ (x y : R) (h : W.toAffine.Equation x y), P = W.projModelAffinePoint h := by
  obtain ⟨Q, hQ, hQ2, rfl⟩ := W.exists_eq_projModelPoint_of_forall_mem_basicOpen
    (g := RingHom.id R) (i := 2) (by rw [hP, CommRingCat.ofHom_id, Spec.map_id])
    fun s ↦ (ne_projModelZero_iff_mem_basicOpen hP s).mp (hP0 s)
  have hQ' : Q = ![Q 0, Q 1, 1] := funext fun k ↦ by fin_cases k <;> simp [hQ2]
  refine ⟨Q 0, Q 1, (Projective.equation_some (W' := W.toProjective) _ _).mp (hQ' ▸ hQ), ?_⟩
  rw [projModelAffinePoint_def, projModelPoint_eq_projModelPoint_iff_of_apply_eq (by simp [hQ2])]
  exact ⟨rfl, hQ'⟩

variable {W} {W' : WeierstrassCurve R}

/-- Under a morphism {lean}`f : projModel W ⟶ projModel W'` of projective Weierstrass models that
carries the zero section to the zero section, the preimage of the standard affine chart $`D_+(Z)` of
{lean}`W'` is contained in the standard affine chart $`D_+(Z)` of {lean}`W`. -/
theorem preimage_basicOpen_coord_two_le {f : W.projModel ⟶ W'.projModel}
    (hf : W.projModelZero ≫ f = W'.projModelZero) :
    f ⁻¹ᵁ Proj.basicOpen W'.toProjective.grading (W'.toProjective.coord 2) ≤
      Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := by
  intro p
  -- contrapositive: if `p` lies on the zero section of `W`, then `f p` lies on that of `W'`
  contrapose
  rw [← mem_range_projModelZero_iff, Scheme.Hom.mem_preimage, ← mem_range_projModelZero_iff]
  rintro ⟨q, rfl⟩
  exact ⟨q, by rw [← hf, Scheme.Hom.comp_apply]⟩

/-- Under a morphism {lean}`f : projModel W ⟶ projModel W'` of projective Weierstrass models that
carries the zero section to the zero section and is injective on points, for instance an
isomorphism, the preimage of the standard affine chart $`D_+(Z)` of {lean}`W'` is the standard
affine chart $`D_+(Z)` of {lean}`W`. -/
theorem preimage_basicOpen_coord_two {f : W.projModel ⟶ W'.projModel}
    (hf : W.projModelZero ≫ f = W'.projModelZero) (hinj : Function.Injective f) :
    f ⁻¹ᵁ Proj.basicOpen W'.toProjective.grading (W'.toProjective.coord 2) =
      Proj.basicOpen W.toProjective.grading (W.toProjective.coord 2) := by
  refine le_antisymm (preimage_basicOpen_coord_two_le hf) fun p ↦ ?_
  -- contrapositive: if `f p` lies on the zero section of `W'`, then `p` lies on that of `W`
  contrapose
  rw [Scheme.Hom.mem_preimage, ← mem_range_projModelZero_iff, ← mem_range_projModelZero_iff]
  rintro ⟨q, hq⟩
  exact ⟨q, hinj <| by rwa [← hf, Scheme.Hom.comp_apply] at hq⟩

/-- Let {lean}`f : projModel W ⟶ projModel W'` be a morphism of projective Weierstrass models over
$`\operatorname{Spec} R` that carries the zero section to the zero section and is injective on
points, for instance an isomorphism. For a ring homomorphism {lean}`g : R →+* S` and a solution
{lean}`P` of the projective Weierstrass equation of {lean}`W.map g` whose third coordinate is a
unit, {lean}`f` sends the point with homogeneous coordinates {lean}`P` to the point with homogeneous
coordinates $`Q`, along {lean}`g`, for some solution $`Q` of the projective Weierstrass equation of
{lean}`W'.map g` whose third coordinate is $`1`. Such a $`Q` is unique
({name}`projModelPoint_eq_projModelPoint_iff_of_apply_eq`). -/
theorem exists_projModelPoint_comp_eq_projModelPoint {f : W.projModel ⟶ W'.projModel}
    (hf : W.projModelZero ≫ f = W'.projModelZero) (hinj : Function.Injective f)
    (hfo : f ≫ W'.projModelOver = W.projModelOver) {S : Type u} [CommRing S] {g : R →+* S}
    {P : Fin 3 → S} (hP : (W.toProjective.map g).Equation P) (h2 : IsUnit (P 2)) :
    ∃ (Q : Fin 3 → S) (hQ : (W'.toProjective.map g).Equation Q) (hQ2 : Q 2 = 1),
      W.projModelPoint g hP h2 ≫ f =
        W'.projModelPoint g hQ (i := 2) (by simpa only [hQ2] using isUnit_one) := by
  refine W'.exists_eq_projModelPoint_of_forall_mem_basicOpen
    (by rw [Category.assoc, hfo, projModelPoint_projModelOver]) fun x ↦ ?_
  -- the composite sends `x` into the chart `D₊(Z)` of `W'`, as the unit `P 2` is not in `x`
  rw [Scheme.Hom.comp_apply, ← Scheme.Hom.mem_preimage, preimage_basicOpen_coord_two hf hinj,
    projModelPoint_mem_basicOpen_iff]
  exact fun hx ↦ x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx h2)

end WeierstrassCurve
