/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.TopCatSphere
public import TauCeti.Geometry.Manifold.PontryaginThom.FundamentalClass
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign of the Pontryagin–Thom cap formula on the torus

Let $`T^2 = S^1 \times S^1`, with $`S^1 = ` {lean}`TopCat.sphere 1`, and let
$`N = S^1 \times \{y_0\}` be the circle framed by the second factor: an open embedding
$`e : \mathbb{R} \to S^1` with $`e 0 = y_0`, such as the inverse of a stereographic projection
({name}`TauCeti.TopCat.exists_isOpenEmbedding_sphere`), gives the framed tube
$`(x, v) \mapsto (x, e v)` around $`N` ({name}`Topology.IsOpenEmbedding.isFramedTube_prodMap`), with
collapse $`c : T^2 \to \mathbb{R}^+ \cong S^1`. Orient $`N` so that its orientation followed by that
of the fibre is the orientation of $`T^2`, the convention of Barraud, Damian, Humilière and Oancea
(Remark 9.2.4): a class $`y \in H_1(S^1; k)` whose local image at each point $`x`, times the
generator $`o` of the fibre, is the local image of the class $`z \in H_2(T^2; k)` at $`(x, y_0)`.
For a class $`u` of $`(\mathbb{R}^+, \mathbb{R}^+ \setminus 0)` taking the value $`1` on $`o`, the
general formula $`[M] \frown c^* u = (-1)^{n k} i_*[N]`, for a core of dimension $`n` and a fibre of
dimension $`k`, reads

$`z \frown c^* u = -i_* y`

({forward}`TauCeti.singularCap_pontryaginThomCollapse_torus`). The same sign appears in Hatcher's
direct computation $`[T^2] \frown \beta = -a` in his Example 3.31, for the class $`\beta` dual to
the circle $`pt \times S^1`, which crosses the tube once, and $`a` the class of $`S^1 \times pt`;
that computation is carried out on singular chains in
{name (scope := "TauCeti.Examples.AlgebraicTopology.Cohomology.Cap.Torus")}`TauCeti.singularCap_addCircleProdFundamentalClass_singularCohomologyMap_snd_angularClass`.
The formula without the sign is false on the torus as soon as $`2 \ne 0` in $`k`:
$`z \frown c^* u \ne i_* y` for a fundamental class $`y`
({forward}`TauCeti.singularCap_pontryaginThomCollapse_torus_ne`), since the projection
$`T^2 \to S^1` is a left inverse of $`i`, so that $`i_* y` is not $`2`-torsion.

Every fundamental class $`z` of the torus, such as the cross product $`[S^1] \times [S^1]` over a
principal ideal domain
({name (scope := "TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod")}`TauCeti.IsFundamentalClass.singularHomologyTopCatSphereGenerator_singularHomologyCross`),
determines such a class $`y`, which is again fundamental, so both statements apply to it
({forward}`TauCeti.exists_singularCap_pontryaginThomCollapse_torus`); generators $`o` and dual
classes $`u` exist by
{name (scope := "TauCeti.AlgebraicTopology.Singular.LocalHomology.Cross")}`TauCeti.exists_span_singularHomology_complSingleton_eq_top`
and {name}`TauCeti.exists_singularKronecker_onePointThomPairIncl_eq_one`.

## Main results

* {forward}`TauCeti.singularCap_pontryaginThomCollapse_torus`: $`z \frown c^* u = -i_* y` on the
  torus.
* {forward}`TauCeti.singularCap_pontryaginThomCollapse_torus_ne`: $`z \frown c^* u \ne i_* y` when
  $`2 \ne 0`.
* {forward}`TauCeti.exists_singularCap_pontryaginThomCollapse_torus`: every fundamental class of the
  torus determines a fundamental class of $`N` in the convention "core followed by fibre", for which
  both hold.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Example 3.31 (cap products on the torus).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Remark 9.2.4.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology Module AlgebraicTopology

namespace TauCeti

variable {e : EuclideanSpace ℝ (Fin 1) → TopCat.sphere.{0} 1} (he : IsOpenEmbedding e)
  {k : Type} [CommRing k]
  {o : (TopPair.ofSubset (X := TopCat.of (EuclideanSpace ℝ (Fin 1))) {0}ᶜ).singularHomology
    (C := ModuleCat.{0} k) (𝟙_ _) (0 + 1)} (ho : Submodule.span k {o} = ⊤)
  (u : (onePointThomPair (EuclideanSpace ℝ (Fin 1))).singularCohomology (𝟙_ (ModuleCat.{0} k)) k
    (𝟙_ (ModuleCat.{0} k)) (0 + 1))
  (hu : (TopPair.ofSubset (X := TopCat.of (EuclideanSpace ℝ (Fin 1))) {0}ᶜ).singularKronecker k
    (0 + 1) (TopPair.singularCohomologyMap (onePointThomPairIncl _) (0 + 1) u) o = 1)
  {z : ((singularHomologyFunctor (ModuleCat.{0} k) (0 + 1 + 1)).obj
    (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k))).obj
      (TopCat.of (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1))}
  {y : ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (𝟙_ (ModuleCat.{0} k))).obj
    (TopCat.sphere.{0} 1)}

include ho hu in
/-- *The Pontryagin–Thom cap formula on the torus.* For the circle $`S^1 \times \{e(0)\}` of the
torus, framed by an open embedding $`e : \mathbb{R} \to S^1` of the second factor, a class {lean}`u`
with $`\langle u, o\rangle = 1` and a class {lean}`y` of the circle related to $`z \in H_2(T^2; k)`
by the convention "core followed by fibre", $`z \frown c^* u = -i_* y`: the sign $`(-1)^{1 \cdot 1}`
of the general formula. -/
theorem singularCap_pontryaginThomCollapse_torus
    (hy : ∀ s : TopCat.sphere.{0} 1,
      singularHomologyToLocalHomology (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k)) (s, e 0)
          (0 + 1 + 1) z =
        ((he.isFramedTube_prodMap (S := TopCat.sphere.{0} 1)).localCross (𝟙_ (ModuleCat.{0} k)) s
          1 (0 + 1) (0 + 1 + 1) (by omega)).hom
          (singularHomologyToLocalHomology (𝟙_ (ModuleCat.{0} k)) s 1 y ⊗ₜ o)) :
    (TopCat.of (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1)).singularCap k
          (𝟙 (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k))) (λ_ (𝟙_ (ModuleCat.{0} k))).hom
          (0 + 1) 1 (0 + 1 + 1) (by omega)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (pontryaginThomCollapseMap he.isFramedTube_prodMap.isOpenEmbedding))
            (0 + 1)
            ((onePointThomPair _).singularCohomologyπ (𝟙_ (ModuleCat.{0} k)) k (𝟙_ _) (0 + 1) u))
          z =
      -((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (𝟙_ _)).map
          (TopCat.ofHom ⟨fun x : TopCat.sphere.{0} 1 ↦ (x, e 0),
            he.isFramedTube_prodMap.continuous⟩) y := by
  have hE : finrank ℝ (ULift.{0} (Fin 1) → ℝ) = 1 := by simp
  have h := he.isFramedTube_prodMap (S := TopCat.sphere.{0} 1)
  rw [h.singularCap_pontryaginThomCollapse_of_singularHomologyToLocalHomology_eq
    (𝟙_ (ModuleCat.{0} k)) (p := 0) finrank_euclideanSpace_fin hE ho u hy, hu]
  simp

include ho hu in
/-- *The Pontryagin–Thom cap formula on the torus needs its sign.* In the setting of
{name}`TauCeti.singularCap_pontryaginThomCollapse_torus`, if $`2 \ne 0` in {lean}`k` and {lean}`y`
is a fundamental class of the circle, then $`z \frown c^* u \ne i_* y`: the formula without the sign
$`(-1)^{n k}` fails. -/
theorem singularCap_pontryaginThomCollapse_torus_ne (h2 : (2 : k) ≠ 0)
    (hyμ : IsFundamentalClass y)
    (hy : ∀ s : TopCat.sphere.{0} 1,
      singularHomologyToLocalHomology (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k)) (s, e 0)
          (0 + 1 + 1) z =
        ((he.isFramedTube_prodMap (S := TopCat.sphere.{0} 1)).localCross (𝟙_ (ModuleCat.{0} k)) s
          1 (0 + 1) (0 + 1 + 1) (by omega)).hom
          (singularHomologyToLocalHomology (𝟙_ (ModuleCat.{0} k)) s 1 y ⊗ₜ o)) :
    (TopCat.of (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1)).singularCap k
          (𝟙 (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k))) (λ_ (𝟙_ (ModuleCat.{0} k))).hom
          (0 + 1) 1 (0 + 1 + 1) (by omega)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (pontryaginThomCollapseMap he.isFramedTube_prodMap.isOpenEmbedding))
            (0 + 1)
            ((onePointThomPair _).singularCohomologyπ (𝟙_ (ModuleCat.{0} k)) k (𝟙_ _) (0 + 1) u))
          z ≠
      ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (𝟙_ _)).map
          (TopCat.ofHom ⟨fun x : TopCat.sphere.{0} 1 ↦ (x, e 0),
            he.isFramedTube_prodMap.continuous⟩) y := by
  have hE : finrank ℝ (ULift.{0} (Fin 1) → ℝ) = 1 := by simp
  have : Nonempty (TopCat.sphere.{0} 1) := nonempty_topCatSphere 1
  -- The projection to the first factor is a left inverse of the core `x ↦ (x, e 0)`.
  have h := he.isFramedTube_prodMap (S := TopCat.sphere.{0} 1)
  have hne := h.singularCap_pontryaginThomCollapse_ne (𝟙_ (ModuleCat.{0} k))
    (g := ContinuousMap.fst) (fun _ ↦ rfl) (p := 0) finrank_euclideanSpace_fin hE odd_one ho u
    (by rwa [hu, mul_one]) hyμ hy
  rwa [hu, one_smul] at hne

include he ho hu in
/-- *The torus check for every fundamental class.* Every fundamental class {lean}`z` of the torus
$`T^2 = S^1 \times S^1`, such as $`[S^1] \times [S^1]`, determines a fundamental class $`y` of the
circle $`S^1 \times \{e(0)\}` in the convention "core followed by fibre", and
$`z \frown c^* u = -i_* y`; when $`2 \ne 0` in {lean}`k`, moreover $`z \frown c^* u \ne i_* y`. -/
theorem exists_singularCap_pontryaginThomCollapse_torus (hz : IsFundamentalClass z) :
    ∃ y : ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (𝟙_ (ModuleCat.{0} k))).obj
        (TopCat.sphere.{0} 1),
      IsFundamentalClass y ∧
      (∀ s : TopCat.sphere.{0} 1,
        singularHomologyToLocalHomology (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k)) (s, e 0)
            (0 + 1 + 1) z =
          ((he.isFramedTube_prodMap (S := TopCat.sphere.{0} 1)).localCross (𝟙_ (ModuleCat.{0} k))
            s 1 (0 + 1) (0 + 1 + 1) (by omega)).hom
            (singularHomologyToLocalHomology (𝟙_ (ModuleCat.{0} k)) s 1 y ⊗ₜ o)) ∧
      (TopCat.of (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1)).singularCap k
          (𝟙 (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k))) (λ_ (𝟙_ (ModuleCat.{0} k))).hom
          (0 + 1) 1 (0 + 1 + 1) (by omega)
          (TopCat.singularCohomologyMap
            (TopCat.ofHom (pontryaginThomCollapseMap he.isFramedTube_prodMap.isOpenEmbedding))
            (0 + 1)
            ((onePointThomPair _).singularCohomologyπ (𝟙_ (ModuleCat.{0} k)) k (𝟙_ _) (0 + 1) u))
          z =
        -((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (𝟙_ _)).map
          (TopCat.ofHom ⟨fun x : TopCat.sphere.{0} 1 ↦ (x, e 0),
            he.isFramedTube_prodMap.continuous⟩) y ∧
      ((2 : k) ≠ 0 →
        (TopCat.of (TopCat.sphere.{0} 1 × TopCat.sphere.{0} 1)).singularCap k
            (𝟙 (𝟙_ (ModuleCat.{0} k) ⊗ 𝟙_ (ModuleCat.{0} k))) (λ_ (𝟙_ (ModuleCat.{0} k))).hom
            (0 + 1) 1 (0 + 1 + 1) (by omega)
            (TopCat.singularCohomologyMap
              (TopCat.ofHom (pontryaginThomCollapseMap he.isFramedTube_prodMap.isOpenEmbedding))
              (0 + 1)
              ((onePointThomPair _).singularCohomologyπ (𝟙_ (ModuleCat.{0} k)) k (𝟙_ _) (0 + 1) u))
            z ≠
          ((singularHomologyFunctor (ModuleCat.{0} k) 1).obj (𝟙_ _)).map
            (TopCat.ofHom ⟨fun x : TopCat.sphere.{0} 1 ↦ (x, e 0),
              he.isFramedTube_prodMap.continuous⟩) y) := by
  have h := he.isFramedTube_prodMap (S := TopCat.sphere.{0} 1)
  obtain ⟨y, hyμ, hy, -⟩ :=
    h.exists_isFundamentalClass_singularHomologyToLocalHomology_eq_and_singularCap
      (𝟙_ (ModuleCat.{0} k)) (p := 0) (q := 1) finrank_euclideanSpace_fin ho u hz
  exact ⟨y, hyμ, hy, singularCap_pontryaginThomCollapse_torus he ho u hu hy,
    fun h2 ↦ singularCap_pontryaginThomCollapse_torus_ne he ho u hu h2 hyμ hy⟩

end TauCeti
