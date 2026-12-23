/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.LoopSpace
public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Refl
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Hurewicz
public import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
public import TauCeti.AlgebraicTopology.Singular.Cubical.Based.Retraction
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Sphere.Basic
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology of the loop space of $`\mathrm{CP}^n`

Let $`q \colon S^{2n+1} \to \mathrm{CP}^n` be the Hopf fibration, $`n \ge 1`, and
$`\Omega \mathrm{CP}^n` the Moore loop space at the image of a unit vector $`v`. The based Hopf
product $`j \star \Omega q \colon S^1 \times \Omega S^{2n+1} \to \Omega \mathrm{CP}^n` is a weak
homotopy equivalence
({name}`TauCeti.ComplexProjectiveSpace.exists_isWeakHomotopyEquivalence_hopfProduct`), and the
homology of $`\Omega S^{2n+1}` is $`R` in the degrees divisible by $`2n` and zero in the others
({name}`TauCeti.singularHomologyMooreLoopSpaceSphereIso` and
{name}`TauCeti.isZero_singularHomology_mooreLoopSpace_sphere`). This file reads off the homology of
$`\Omega \mathrm{CP}^n` from the homology of a product with a circle
({name}`TauCeti.isIso_singularHomologyMap_prodMk_const_one_succ_iff`,
{name}`TauCeti.isZero_singularHomology_circle_prod_succ_iff` and
{name}`TauCeti.singularHomologyCircleProdSuccIso`), with coefficients in any ring $`R`: it is $`R`
in the degrees $`0` and $`1` modulo $`2n` and zero in the others.

* $`H_{k+1}(\Omega \mathrm{CP}^n; R) = 0` when $`2n` divides neither $`k + 1` nor $`k`
  ({forward}`TauCeti.ComplexProjectiveSpace.isZero_singularHomology_mooreLoopSpace`);
* the looped Hopf map $`\Omega q \colon \Omega S^{2n+1} \to \Omega \mathrm{CP}^n` induces an
  isomorphism $`H_{k+1}(\Omega S^{2n+1}; R) \cong H_{k+1}(\Omega \mathrm{CP}^n; R)` when $`2n` does
  not divide $`k`
  ({forward}`TauCeti.ComplexProjectiveSpace.isIso_singularHomologyMap_mooreLoopSpaceMap`), and so
  $`H_{2nj}(\Omega \mathrm{CP}^n; R) \cong R` for every $`j`
  ({forward}`TauCeti.ComplexProjectiveSpace.singularHomologyMooreLoopSpaceIso`);
* $`H_{2nj+1}(\Omega \mathrm{CP}^n; R) \cong R` for every $`j`
  ({forward}`TauCeti.ComplexProjectiveSpace.singularHomologyMooreLoopSpaceSuccIso`), through
  $`H_{2nj+1}(S^1 \times \Omega S^{2n+1}) \cong H_{2nj}(\Omega S^{2n+1})`.

The restriction of $`j \star \Omega q` to $`\{1\} \times \Omega S^{2n+1}` is $`\Omega q`, since
$`j(1)` is the unit ({name}`TauCeti.ComplexProjectiveSpace.hopfProduct_comp_prodMk_const_one`), and
$`H_k(\Omega S^{2n+1})` vanishes when $`2n` does not divide $`k`, so the inclusion at $`1` is an
isomorphism on $`H_{k+1}`.

With integer coefficients, composing with the Hurewicz isomorphism of the loop space gives the
explicit generator of $`H_{2n}(\Omega \mathrm{CP}^n; \mathbb{Z}) \cong \mathbb{Z}`: it is the image
under $`\Omega q` of the Hurewicz class of the loop of spheres adjoint to a generator of
$`\pi_{2n+1}(S^{2n+1}) \cong \mathbb{Z}`
({forward}`TauCeti.ComplexProjectiveSpace.mooreLoopSpaceHomologyAddEquiv` and
{forward}`TauCeti.ComplexProjectiveSpace.mooreLoopSpaceHomologyIntAddEquiv`). These are stated for
$`\mathrm{CP}^{n+1}`, so that the degree $`2n + 2` is a positive numeral offset.

## Main results

* {forward}`TauCeti.ComplexProjectiveSpace.isZero_singularHomology_mooreLoopSpace`:
  $`H_{k+1}(\Omega \mathrm{CP}^n; R) = 0` when $`2n` divides neither $`k + 1` nor $`k`.
* {forward}`TauCeti.ComplexProjectiveSpace.isIso_singularHomologyMap_mooreLoopSpaceMap`:
  $`\Omega q \colon H_{k+1}(\Omega S^{2n+1}; R) \cong H_{k+1}(\Omega \mathrm{CP}^n; R)` when $`2n`
  does not divide $`k`.
* {forward}`TauCeti.ComplexProjectiveSpace.singularHomologyMooreLoopSpaceIso`:
  $`H_{2nj}(\Omega \mathrm{CP}^n; R) \cong R`.
* {forward}`TauCeti.ComplexProjectiveSpace.singularHomologyMooreLoopSpaceSuccIso`:
  $`H_{2nj+1}(\Omega \mathrm{CP}^n; R) \cong R`.
* {forward}`TauCeti.ComplexProjectiveSpace.mooreLoopSpaceHomologyAddEquiv`:
  $`\pi_{2n+3}(S^{2n+3}) \simeq_{+} H_{2n+2}(\Omega \mathrm{CP}^{n+1}; \mathbb{Z})`, through
  $`\Omega q` and the Hurewicz isomorphism.
* {forward}`TauCeti.ComplexProjectiveSpace.mooreLoopSpaceHomologyIntAddEquiv`:
  $`H_{2n+2}(\Omega \mathrm{CP}^{n+1}; \mathbb{Z}) \simeq_{+} \mathbb{Z}`, given an orthonormal
  basis of $`\mathbb{C}^{n+2}` over $`\mathbb{R}`.

## References

* A. Hatcher, _Algebraic Topology_, Example 4.45 and Section 2.2, Example 2.48.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §6.4 (Proposition 6.38).
-/

public section

noncomputable section

open CategoryTheory Limits Metric AlgebraicTopology
open scoped Topology Topology.Homotopy

namespace TauCeti.ComplexProjectiveSpace

variable {n : ℕ} (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)

/-- The homology of $`\Omega S^{2n+1}` vanishes in the degrees not divisible by $`2n`. -/
private lemma isZero_singularHomology_mooreLoopSpace_oddSphere (hn : n ≠ 0) (R : Type)
    [Ring R] {k : ℕ} (hk : ¬ 2 * n ∣ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).obj
      (TopCat.of (MooreLoopSpace (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) v))) :=
  isZero_singularHomology_mooreLoopSpace_sphere
    (finrank_real_euclideanSpace_complex n) (by omega) v R (by simpa using hk)

/-- *The homology of $`\Omega \mathrm{CP}^n` vanishes in the positive degrees that are not $`0` or
$`1` modulo $`2n`*: $`H_{k+1}(\Omega \mathrm{CP}^n; R) = 0` when $`2n` divides neither $`k + 1` nor
{lean}`k`, with coefficients in any ring, for $`n \ge 1`. -/
theorem isZero_singularHomology_mooreLoopSpace (hn : n ≠ 0) (R : Type) [Ring R] {k : ℕ}
    (hk₁ : ¬ 2 * n ∣ k + 1) (hk : ¬ 2 * n ∣ k) :
    IsZero (((singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj (ModuleCat.of R R)).obj
      (TopCat.of (MooreLoopSpace (ComplexProjectiveSpace n) (mk n v)))) := by
  obtain ⟨j, -, hw⟩ := exists_isWeakHomotopyEquivalence_hopfProduct v hn
  have := hw.isIso_singularHomologyMap (ModuleCat.of R R) (k + 1)
  refine IsZero.of_iso ?_ (asIso (((singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj
    (ModuleCat.of R R)).map (TopCat.ofHom (hopfProduct v j)))).symm
  -- `ΩCPⁿ` is weakly equivalent to `S¹ × ΩS²ⁿ⁺¹`, whose `Hₖ₊₁` vanishes with `Hₖ₊₁` and `Hₖ` of
  -- `ΩS²ⁿ⁺¹`.
  exact (isZero_singularHomology_circle_prod_succ_iff _ k).2
    ⟨isZero_singularHomology_mooreLoopSpace_oddSphere v hn R hk₁,
      isZero_singularHomology_mooreLoopSpace_oddSphere v hn R hk⟩

/-- The looped Hopf map $`\Omega q \colon \Omega S^{2n+1} \to \Omega \mathrm{CP}^n` is an
isomorphism on $`H_k` whenever the inclusion $`\Omega S^{2n+1} \to S^1 \times \Omega S^{2n+1}` at
$`1` is, since it is that inclusion followed by the weak homotopy equivalence $`j \star \Omega q`.
-/
private lemma isIso_singularHomologyMap_mooreLoopSpaceMap_of_isIso (hn : n ≠ 0) (R : Type)
    [Ring R] (k : ℕ)
    (h : IsIso (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom ((ContinuousMap.const _ (1 : Circle)).prodMk (ContinuousMap.id
        (MooreLoopSpace (sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) v)))))) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)).map
      (TopCat.ofHom
        (MooreLoopSpace.map (x := v) ⟨mk n, continuous_mk n⟩ rfl).toContinuousMap)) := by
  obtain ⟨j, hj, hw⟩ := exists_isWeakHomotopyEquivalence_hopfProduct v hn
  rw [← hopfProduct_comp_prodMk_const_one v hj, TopCat.ofHom_comp, Functor.map_comp]
  have := hw.isIso_singularHomologyMap (ModuleCat.of R R) k
  infer_instance

/-- *The looped Hopf map $`\Omega q \colon \Omega S^{2n+1} \to \Omega \mathrm{CP}^n` is an
isomorphism on $`H_{k+1}` when $`2n` does not divide {lean}`k`*, with coefficients in any ring, for
$`n \ge 1`. In particular it is one on $`H_{2nj}` for every $`j \ge 1`. -/
theorem isIso_singularHomologyMap_mooreLoopSpaceMap (hn : n ≠ 0) (R : Type) [Ring R] {k : ℕ}
    (hk : ¬ 2 * n ∣ k) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} R) (k + 1)).obj (ModuleCat.of R R)).map
      (TopCat.ofHom
        (MooreLoopSpace.map (x := v) ⟨mk n, continuous_mk n⟩ rfl).toContinuousMap)) :=
  -- The inclusion at `1` is an isomorphism on `Hₖ₊₁`, since `Hₖ(ΩS²ⁿ⁺¹)` vanishes.
  isIso_singularHomologyMap_mooreLoopSpaceMap_of_isIso v hn R (k + 1)
    ((isIso_singularHomologyMap_prodMk_const_one_succ_iff _ k).2
      (isZero_singularHomology_mooreLoopSpace_oddSphere v hn R hk))

/-- The looped Hopf map $`\Omega q \colon \Omega S^{2n+1} \to \Omega \mathrm{CP}^n` is an
isomorphism on $`H_{2nj}` for every {lean}`j`. -/
private lemma isIso_singularHomologyMap_mooreLoopSpaceMap_mul (hn : n ≠ 0) (R : Type) [Ring R]
    (j : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} R) (2 * n * j)).obj (ModuleCat.of R R)).map
      (TopCat.ofHom
        (MooreLoopSpace.map (x := v) ⟨mk n, continuous_mk n⟩ rfl).toContinuousMap)) := by
  rcases j with _ | j
  · -- In degree `0` the inclusion at `1` is an isomorphism.
    exact isIso_singularHomologyMap_mooreLoopSpaceMap_of_isIso v hn R 0 inferInstance
  · -- `2n(j + 1) = k + 1` with `k = 2nj + 2n - 1`, which `2n` does not divide.
    obtain ⟨k, hk⟩ : ∃ k, 2 * n * (j + 1) = k + 1 := ⟨2 * n * j + (2 * n - 1), by
      rw [Nat.mul_succ]; omega⟩
    rw [hk]
    refine isIso_singularHomologyMap_mooreLoopSpaceMap v hn R fun h ↦ ?_
    have := Nat.dvd_one.1 ((Nat.dvd_add_right h).1 (hk ▸ dvd_mul_right (2 * n) (j + 1)))
    omega

/-- *The homology of $`\Omega \mathrm{CP}^n` in the degrees divisible by $`2n`*:
$`H_{2nj}(\Omega \mathrm{CP}^n; R) \cong R` for every {lean}`j`, with coefficients in any ring, for
$`n \ge 1`. It is the inverse of the isomorphism induced by the looped Hopf map
$`\Omega q \colon \Omega S^{2n+1} \to \Omega \mathrm{CP}^n`, followed by
{name}`TauCeti.singularHomologyMooreLoopSpaceSphereIso`. -/
def singularHomologyMooreLoopSpaceIso (hn : n ≠ 0) (R : Type) [Ring R] (j : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) (2 * n * j)).obj (ModuleCat.of R R)).obj
        (TopCat.of (MooreLoopSpace (ComplexProjectiveSpace n) (mk n v))) ≅ ModuleCat.of R R :=
  have := isIso_singularHomologyMap_mooreLoopSpaceMap_mul v hn R j
  (asIso (((singularHomologyFunctor (ModuleCat.{0} R) (2 * n * j)).obj (ModuleCat.of R R)).map
      (TopCat.ofHom
        (MooreLoopSpace.map (x := v) ⟨mk n, continuous_mk n⟩ rfl).toContinuousMap))).symm ≪≫
    eqToIso (by rw [Nat.add_sub_cancel, mul_comm]) ≪≫
    singularHomologyMooreLoopSpaceSphereIso (finrank_real_euclideanSpace_complex n) (by omega) v
      R j

/-- *The homology of $`\Omega \mathrm{CP}^n` in the degrees $`1` modulo $`2n`*:
$`H_{2nj+1}(\Omega \mathrm{CP}^n; R) \cong R` for every {lean}`j`, with coefficients in any ring,
for $`n \ge 1`. Through the weak homotopy equivalence
$`j \star \Omega q \colon S^1 \times \Omega S^{2n+1} \to \Omega \mathrm{CP}^n` it is
$`H_{2nj+1}(S^1 \times \Omega S^{2n+1}) \cong H_{2nj}(\Omega S^{2n+1})`
({name}`TauCeti.singularHomologyCircleProdSuccIso`), followed by
{name}`TauCeti.singularHomologyMooreLoopSpaceSphereIso`. -/
def singularHomologyMooreLoopSpaceSuccIso (hn : n ≠ 0) (R : Type) [Ring R] (j : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{0} R) (2 * n * j + 1)).obj (ModuleCat.of R R)).obj
        (TopCat.of (MooreLoopSpace (ComplexProjectiveSpace n) (mk n v))) ≅ ModuleCat.of R R :=
  have hw := (exists_isWeakHomotopyEquivalence_hopfProduct v hn).choose_spec.2
  have := hw.isIso_singularHomologyMap (ModuleCat.of R R) (2 * n * j + 1)
  (asIso (((singularHomologyFunctor (ModuleCat.{0} R) (2 * n * j + 1)).obj
      (ModuleCat.of R R)).map (TopCat.ofHom (hopfProduct v
        (exists_isWeakHomotopyEquivalence_hopfProduct v hn).choose)))).symm ≪≫
    singularHomologyCircleProdSuccIso _
      (isZero_singularHomology_mooreLoopSpace_oddSphere v hn R fun h ↦ by
        -- `2n ≥ 2` does not divide `2nj + 1`.
        have := Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right _ _)).1 h)
        omega) ≪≫
    eqToIso (by rw [Nat.add_sub_cancel, mul_comm]) ≪≫
    singularHomologyMooreLoopSpaceSphereIso (finrank_real_euclideanSpace_complex n) (by omega) v
      R j

/-! ### The integral generator -/

section Integral

variable (v : sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1)

private instance isIso_homologyMap_mooreLoopSpaceMap :
    IsIso (HomologicalComplex.homologyMap ((singularChains ℤ).map
      (TopCat.ofHom (MooreLoopSpace.map (x := v) ⟨mk (n + 1), continuous_mk (n + 1)⟩
        rfl).toContinuousMap)) (2 * n + 2)) := by
  have h := isIso_singularHomologyMap_mooreLoopSpaceMap v n.succ_ne_zero ℤ (k := 2 * n + 1)
    (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  -- `singularHomologyFunctor` is by definition the homology of the singular chain complex, and
  -- the degree `2 * n + 1 + 1` of `h` reduces to `2 * n + 2` by `Nat` arithmetic.
  exact h

/-- *$`H_{2n+2}(\Omega \mathrm{CP}^{n+1}; \mathbb{Z}) \cong \pi_{2n+3}(S^{2n+3})`*: the Hurewicz
isomorphism $`\pi_{2n+3}(S^{2n+3}) \cong H_{2n+2}(\Omega S^{2n+3}; \mathbb{Z})` of the loop space,
followed by the isomorphism induced by the looped Hopf map $`\Omega q`. -/
def mooreLoopSpaceHomologyAddEquiv :
    Additive (π_ (2 * n + 3) (sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) v) ≃+
      ((singularChains ℤ).obj
        (TopCat.of (MooreLoopSpace (ComplexProjectiveSpace (n + 1)) (mk (n + 1) v)))).homology
          (2 * n + 2) :=
  (MooreLoopSpace.homologyAddEquiv v (2 * n)
      (fun k _ ↦ subsingleton_homotopyGroup_sphere (N := Fin (k + 1)) (by simp; omega) v)).trans
    (asIso (HomologicalComplex.homologyMap ((singularChains ℤ).map
      (TopCat.ofHom (MooreLoopSpace.map (x := v) ⟨mk (n + 1), continuous_mk (n + 1)⟩
        rfl).toContinuousMap)) (2 * n + 2))).toLinearEquiv.toAddEquiv

/-- {name}`TauCeti.ComplexProjectiveSpace.mooreLoopSpaceHomologyAddEquiv` sends a class of
$`\pi_{2n+3}(S^{2n+3})` to the image under $`\Omega q` of its Hurewicz class in the loop space. -/
theorem mooreLoopSpaceHomologyAddEquiv_apply
    (a : Additive (π_ (2 * n + 3) (sphere (0 : EuclideanSpace ℂ (Fin (n + 2))) 1) v)) :
    mooreLoopSpaceHomologyAddEquiv v a =
      (HomologicalComplex.homologyMap ((singularChains ℤ).map
        (TopCat.ofHom (MooreLoopSpace.map (x := v) ⟨mk (n + 1), continuous_mk (n + 1)⟩
          rfl).toContinuousMap)) (2 * n + 2)).hom
        (MooreLoopSpace.homologyAddEquiv v (2 * n)
          (fun k _ ↦ subsingleton_homotopyGroup_sphere (N := Fin (k + 1)) (by simp; omega) v) a) :=
  (rfl)

/-- *$`H_{2n+2}(\Omega \mathrm{CP}^{n+1}; \mathbb{Z}) \cong \mathbb{Z}`.* The inverse of
{name}`mooreLoopSpaceHomologyAddEquiv`, followed by the isomorphism
$`\pi_{2n+3}(S^{2n+3}) \cong \mathbb{Z}` determined by an orthonormal basis {lean}`b` of
$`\mathbb{C}^{n+2}` over $`\mathbb{R}`. The class corresponding to $`1` is the image under
$`\Omega q` of the Hurewicz class of the generator of $`\pi_{2n+3}(S^{2n+3})` fixed by {lean}`b`. -/
def mooreLoopSpaceHomologyIntAddEquiv
    (b : OrthonormalBasis (Fin (2 * n + 4)) ℝ (EuclideanSpace ℂ (Fin (n + 2)))) :
    ((singularChains ℤ).obj
        (TopCat.of (MooreLoopSpace (ComplexProjectiveSpace (n + 1)) (mk (n + 1) v)))).homology
          (2 * n + 2) ≃+ ℤ :=
  (mooreLoopSpaceHomologyAddEquiv v).symm.trans (homotopyGroupSphereAddEquiv (n := 2 * n + 1) b v)

/-- The generator $`1` of $`\mathbb{Z}` corresponds under {name}`mooreLoopSpaceHomologyIntAddEquiv`
to the image under $`\Omega q` of the Hurewicz class of the generator of $`\pi_{2n+3}(S^{2n+3})`
fixed by {lean}`b`. -/
theorem mooreLoopSpaceHomologyIntAddEquiv_symm_apply
    (b : OrthonormalBasis (Fin (2 * n + 4)) ℝ (EuclideanSpace ℂ (Fin (n + 2)))) (m : ℤ) :
    (mooreLoopSpaceHomologyIntAddEquiv v b).symm m =
      mooreLoopSpaceHomologyAddEquiv v
        ((homotopyGroupSphereAddEquiv (n := 2 * n + 1) b v).symm m) :=
  (rfl)

end Integral

end TauCeti.ComplexProjectiveSpace
