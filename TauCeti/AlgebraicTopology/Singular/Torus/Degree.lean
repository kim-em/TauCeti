/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.AlgebraicTopology.Cohomology.AddCircle.Pi
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Transpose
public import TauCeti.AlgebraicTopology.Singular.Torus.AddCircle
public import TauCeti.AlgebraicTopology.Singular.Torus.FirstHomology
import scripts.DocRoles

set_option doc.verso true

/-!
# The degree of a self-map of a torus is the determinant on first homology

Let $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}` be the torus of $`n` additive
circles, $`p > 0`. Its top homology $`H_n(T^n; \mathbb{Z})` is free of rank one, so a continuous map
$`g : T^n \to T^n` acts on it by an integer, the _degree_ of $`g`. This file proves that the degree
is the determinant of the action $`g_*` of $`g` on $`H_1(T^n; \mathbb{Z}) \cong \mathbb{Z}^n`:

$`g_*(z) = \det(g_* : H_1(T^n; \mathbb{Z}) \to H_1(T^n; \mathbb{Z})) \cdot z` for every
$`z \in H_n(T^n; \mathbb{Z})`

({forward}`AddCircle.singularHomologyMap_pi_eq_det_smul`), and the same for every space homeomorphic
to $`T^n` ({forward}`ContinuousMap.singularHomologyMap_eq_det_smul_of_homeomorph`). The map $`g` is
arbitrary: it need not be a homomorphism, nor a homeomorphism. For a homeomorphism, $`g_*` is
invertible on $`H_1`, so its determinant, the degree, is a unit of $`\mathbb{Z}`, that is $`\pm1`.
For an integer matrix $`A`, the map $`x \mapsto A \cdot x` acts on
$`H_1(T^n; \mathbb{Z}) = \mathbb{Z}^n` by $`A` ({name}`Matrix.det_singularHomologyMap_smulVecHom`),
so it has degree $`\det A` ({forward}`Matrix.singularHomologyMap_smulVecHom_eq_det_smul`). In
particular a permutation of the circles of $`T^n` has degree its sign
({forward}`Equiv.Perm.singularHomologyMap_comp_eq_sign_smul`), and the swap of the two circles of
$`T^2` has degree $`-1` ({forward}`AddCircle.singularHomologyMap_comp_swap_eq_neg`).

For continuous homomorphisms of tori the naturality of the Pontryagin isomorphism
$`\bigwedge^n H_1(T^n) \cong H_n(T^n)`
({name (scope := "TauCeti.AlgebraicTopology.Singular.Pontryagin.Exterior")}`TopCat.pontryaginExteriorPower_naturality`)
already computes the action on $`H_n`. An arbitrary map is not a homomorphism, and the proof goes
through cohomology, where the cup product is natural for all continuous maps:

* the cup product identifies $`H^n(T^n; \mathbb{Z})` with $`\bigwedge^n H^1(T^n; \mathbb{Z})`
  ({name}`AddCircle.bijective_singularCupExteriorPower_pi`), so $`g^*` acts on
  $`H^n(T^n; \mathbb{Z})` as $`\bigwedge^n g^* = \det(g^*)`
  ({name}`TopCat.singularCohomologyMap_eq_det_smul_of_surjective`,
  {name}`AddCircle.singularCohomologyMap_pi_eq_det_smul`);
* by the universal coefficient theorem $`g^*` on $`H^1(T^n; \mathbb{Z})` is the transpose of $`g_*`
  on $`H_1(T^n; \mathbb{Z})`, so the two have the same determinant
  ({name}`TopCat.det_singularCohomologyMap_one`);
* the Kronecker pairing $`\langle g^*(x), z \rangle = \langle x, g_*(z) \rangle` transports the
  scalar action on $`H^n(T^n; \mathbb{Z})` to the free module $`H_n(T^n; \mathbb{Z})`
  ({name}`TopCat.singularHomologyMap_eq_smul_of_singularCohomologyMap_eq_smul`).

On the two-torus this is the input for intersection numbers of curves: a self-map of a torus
multiplies the class of $`H_2` by the determinant of its action on $`H_1`.

## Main results

* {forward}`AddCircle.singularHomologyMap_pi_eq_det_smul`: a self-map of $`T^n` acts on
  $`H_n(T^n; \mathbb{Z})` by the determinant of its action on $`H_1(T^n; \mathbb{Z})`.
* {forward}`ContinuousMap.singularHomologyMap_eq_det_smul_of_homeomorph`: the same for a self-map of
  any space homeomorphic to $`T^n`.
* {forward}`Matrix.singularHomologyMap_smulVecHom_eq_det_smul`: the map $`x \mapsto A \cdot x` of an
  integer matrix acts on $`H_n(T^n; \mathbb{Z})` by $`\det A`.
* {forward}`Equiv.Perm.singularHomologyMap_comp_eq_sign_smul`: permuting the circles of $`T^n` by
  $`\sigma` acts on $`H_n(T^n; \mathbb{Z})` by $`\operatorname{sign}(\sigma)`.
* {forward}`AddCircle.singularHomologyMap_comp_swap_eq_neg`: the swap of the two circles of $`T^2`
  acts on $`H_2(T^2; \mathbb{Z})` by $`-1`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Example 3.16 (the cohomology ring of a torus is an exterior algebra) and Section 3.1,
  Theorem 3.2 (the universal coefficient theorem).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

namespace AddCircle

variable (p : ℝ) [Fact (0 < p)]

/-- *The degree of a self-map of a torus is its determinant on first homology.* For every continuous
map {lean}`g` of the torus $`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}` to itself,
$`g_*` is multiplication on $`H_n(T^n; \mathbb{Z})` by the determinant of $`g_*` on
$`H_1(T^n; \mathbb{Z})`. -/
theorem singularHomologyMap_pi_eq_det_smul {n : ℕ}
    (g : TopCat.of (Fin n → AddCircle p) ⟶ TopCat.of (Fin n → AddCircle p))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ _)).obj
      (TopCat.of (Fin n → AddCircle p))) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ _)).map g z =
      LinearMap.det (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map g).hom •
        z := by
  have : NeZero p := ⟨(Fact.out : 0 < p).ne'⟩
  rw [← TopCat.det_singularCohomologyMap_one]
  -- As in `singularCohomologyMap_pi_eq_det_smul`, the general statements are for the `Module ℤ`
  -- actions, which agree with `zsmul` by `int_smul_eq_zsmul`.
  exact (TopCat.singularHomologyMap_eq_smul_of_singularCohomologyMap_eq_smul _
    (fun _ _ ↦ ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _))
    (fun x ↦ (singularCohomologyMap_pi_eq_det_smul p g x).trans (int_smul_eq_zsmul _ _ _).symm)
    z).trans (int_smul_eq_zsmul _ _ _)

end AddCircle

namespace ContinuousMap

/-- *The degree of a self-map of a space homeomorphic to a torus is its determinant on first
homology.* If {lean}`X` is homeomorphic to the torus
$`\operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}`, then every continuous map $`g : X \to X` acts
on $`H_n(X; \mathbb{Z})` as multiplication by the determinant of its action on
$`H_1(X; \mathbb{Z})`. -/
theorem singularHomologyMap_eq_det_smul_of_homeomorph {X : Type} [TopologicalSpace X] {n : ℕ}
    {p : ℝ} [Fact (0 < p)] (g : C(X, X)) (hX : Nonempty (X ≃ₜ (Fin n → AddCircle p)))
    (z : ((singularChains ℤ).obj (TopCat.of X)).homology n) :
    singularHomologyMap ℤ n g z = LinearMap.det (singularHomologyMap ℤ 1 g) • z := by
  -- `singularHomologyMap` is the map of the singular homology functor with coefficients
  -- `ModuleCat.of ℤ ℤ` (`singularHomologyMap_eq_singularHomologyFunctor_map`), which is the
  -- monoidal unit `𝟙_ (ModuleCat ℤ)` of the torus statements. Rewriting with that lemma would leave
  -- `z` and the module arguments of `LinearMap.det` at the old type, so `z` is restated too.
  revert z
  change ∀ z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ _)).obj (TopCat.of X),
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (𝟙_ _)).map (TopCat.ofHom g) z =
      LinearMap.det (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map
        (TopCat.ofHom g)).hom • z
  intro z
  obtain ⟨e⟩ := hX
  -- Conjugate `g` by `e` to the self-map `g'` of the torus.
  let E : TopCat.of (Fin n → AddCircle p) ≅ TopCat.of X := (TopCat.isoOfHomeo e).symm
  let g' := E.hom ≫ TopCat.ofHom g ≫ E.inv
  have hg : TopCat.ofHom g = E.inv ≫ g' ≫ E.hom := by simp [g']
  let H := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).mapIso E).toLinearEquiv
  have hH : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map (TopCat.ofHom g)).hom =
      H.toLinearMap ∘ₗ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (𝟙_ _)).map g').hom ∘ₗ
        H.symm.toLinearMap := by
    ext x
    simp [H, hg]
  rw [hH, LinearMap.det_conj, hg]
  simp only [Functor.map_comp, ModuleCat.comp_apply, AddCircle.singularHomologyMap_pi_eq_det_smul,
    map_zsmul]
  -- `E.inv` followed by `E.hom` is the identity.
  rw [← ModuleCat.comp_apply, ← Functor.map_comp]
  simp

end ContinuousMap

namespace Matrix

open ContinuousMap (singularHomologyMap)

variable {p : ℝ}

/-- *An integer matrix acts on the top homology of a torus by its determinant.* For $`p > 0` and an
integer matrix {lean}`A` of size {lean}`n`, the map $`x \mapsto A \cdot x` of the torus
$`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}` is multiplication by {lean}`det A` on
$`H_n(T^n; \mathbb{Z})`. For instance the swap of the two circles of $`T^2` acts by $`-1`, the sign
of the transposition, where the permanent of its matrix would be $`1`. -/
theorem singularHomologyMap_smulVecHom_eq_det_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    [Fact (0 < p)] (z : ((singularChains ℤ).obj (TopCat.of (Fin n → AddCircle p))).homology n) :
    singularHomologyMap ℤ n (A.smulVecHom (AddCircle p)).toContinuousMap z = A.det • z := by
  rw [ContinuousMap.singularHomologyMap_eq_det_smul_of_homeomorph _ ⟨Homeomorph.refl _⟩,
    det_singularHomologyMap_smulVecHom A (Fact.out : 0 < p).ne']

end Matrix

namespace Equiv.Perm

open ContinuousMap (singularHomologyMap)

variable {p : ℝ}

/-- *Permuting the circles of a torus multiplies its top homology by the sign.* For $`p > 0` and a
permutation {lean}`σ` of {lean}`Fin n`, the map $`x \mapsto x \circ \sigma` of the torus
$`T^n = \operatorname{Fin}(n) \to \mathbb{R} / p\mathbb{Z}` is multiplication by {lean}`sign σ` on
$`H_n(T^n; \mathbb{Z})`. -/
theorem singularHomologyMap_comp_eq_sign_smul {n : ℕ} (σ : Perm (Fin n)) [Fact (0 < p)]
    (z : ((singularChains ℤ).obj (TopCat.of (Fin n → AddCircle p))).homology n) :
    singularHomologyMap ℤ n ⟨fun x ↦ x ∘ σ, by fun_prop⟩ z = (sign σ : ℤ) • z := by
  -- The map `x ↦ x ∘ σ` is `x ↦ A • x` for the permutation matrix `A` of `σ`.
  have h : (⟨fun x ↦ x ∘ σ, by fun_prop⟩ : C(Fin n → AddCircle p, Fin n → AddCircle p)) =
      ((σ.permMatrix ℤ).smulVecHom (AddCircle p)).toContinuousMap := by
    ext x k
    simp [Matrix.smulVecHom_apply]
  rw [h, Matrix.singularHomologyMap_smulVecHom_eq_det_smul, Matrix.det_permutation, Int.cast_id]

end Equiv.Perm

namespace AddCircle

open ContinuousMap (singularHomologyMap)

variable {p : ℝ}

/-- *The swap of the two circles of a two-torus has degree $`-1`.* For $`p > 0`, the map
$`(x_0, x_1) \mapsto (x_1, x_0)` of $`T^2 = \operatorname{Fin}(2) \to \mathbb{R} / p\mathbb{Z}` is
multiplication by $`-1` on $`H_2(T^2; \mathbb{Z})`.
-/
theorem singularHomologyMap_comp_swap_eq_neg [Fact (0 < p)]
    (z : ((singularChains ℤ).obj (TopCat.of (Fin 2 → AddCircle p))).homology 2) :
    singularHomologyMap ℤ 2 ⟨fun x ↦ x ∘ Equiv.swap 0 1, by fun_prop⟩ z = -z := by
  rw [Equiv.Perm.singularHomologyMap_comp_eq_sign_smul, Equiv.Perm.sign_swap (by decide)]
  simp

end AddCircle
