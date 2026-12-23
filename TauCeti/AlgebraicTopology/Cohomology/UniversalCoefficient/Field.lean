/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.LinearAlgebra.Charpoly.Dual
public import TauCeti.LinearAlgebra.Determinant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Universal coefficients over a field

Over a field $`k` every module is free, so the singular homology $`H_n(X; k)` of a space $`X` is
projective in every degree and the universal coefficient theorem with projective homology
({name}`TopCat.singularKroneckerEquivOfProjectiveHomology`) applies with no hypothesis on $`X`: the
$`\operatorname{Ext}^1` term vanishes and the Kronecker map identifies singular cohomology with the
dual of singular homology,

the $`k`-linear isomorphism $`H^n(X; k) \simeq_{k} \operatorname{Dual}_k(H_n(X; k))`.

The identification is the Kronecker pairing, so it is natural in $`X`: the pull-back along a
continuous map corresponds to the transpose of the push-forward on homology. Consequently
$`H^n(X; k)` is finite-dimensional exactly when $`H_n(X; k)` is, and the two have the same
{name (full := Module.finrank)}`finrank` (both are zero in the infinite-dimensional case). The same
holds for the relative cohomology and homology of a topological pair. For a continuous self-map $`g`
of $`X`, the endomorphisms $`\mathbb{1} - g^*` of $`H^n(X; k)` and $`\mathbb{1} - g_*` of
$`H_n(X; k)` have the same determinant, and $`g^*` and $`g_*` have the same characteristic
polynomial when $`H_n(X; k)` is finite-dimensional. For an arbitrary coefficient module $`M` the
isomorphism $`H^n(X; k, M) \simeq_{k} (H_n(X; k) \longrightarrow M)` is
{name}`TopCat.singularKroneckerEquivOfProjectiveHomology` itself, whose projectivity hypotheses are
found by instance search over a field.

## Main declarations

* {forward}`TopCat.singularCohomologyDualEquiv`: the natural isomorphism
  $`H^n(X; k) \simeq_{k} \operatorname{Dual}_k(H_n(X; k))`, characterized by
  {forward}`TopCat.singularCohomologyDualEquiv_apply` and
  {forward}`TopCat.singularKronecker_singularCohomologyDualEquiv_symm`, with naturality
  {forward}`TopCat.singularCohomologyDualEquiv_singularCohomologyMap`.
* {forward}`TopCat.finrank_singularCohomology` and {forward}`TopCat.finite_singularCohomology_iff`:
  cohomology and homology over a field have the same {name (full := Module.finrank)}`finrank` (zero
  when infinite-dimensional) and are finite-dimensional together.
* {forward}`TopPair.singularCohomologyDualEquiv`, its naturality
  {forward}`TopPair.singularCohomologyDualEquiv_singularCohomologyMap`,
  {forward}`TopPair.finrank_singularCohomology` and
  {forward}`TopPair.finite_singularCohomology_iff`: the same for relative cohomology of a pair.
* {forward}`TopCat.det_id_sub_singularCohomologyMap`: for a continuous self-map $`g`, the
  endomorphisms $`\mathbb{1} - g^*` of $`H^n(X; k)` and $`\mathbb{1} - g_*` of $`H_n(X; k)` have the
  same determinant.
* {forward}`TopCat.charpoly_singularCohomologyMap`: for a continuous self-map $`g`, $`g^*` on
  $`H^n(X; k)` and $`g_*` on $`H_n(X; k)` have the same characteristic polynomial.
* {forward}`TopCat.singularCohomologyMap_eq_singularCohomologyMap_iff`: two continuous maps induce
  the same map on $`H^n(\cdot; k)` exactly when they induce the same map on $`H_n(\cdot; k)`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2 and the discussion of field coefficients following it.
-/

public section

noncomputable section

open CategoryTheory Module AlgebraicTopology

universe w

variable {k : Type w} [Field k]

namespace TopCat

variable (X : TopCat.{w})

/-- *The universal coefficient theorem over a field*: singular cohomology with coefficients in a
field {lean}`k` is the dual of singular homology, the $`k`-linear isomorphism
$`H^n(X; k) \simeq_{k} \operatorname{Dual}_k(H_n(X; k))`. It sends a class to the linear form
underlying its Kronecker pairing ({forward}`TopCat.singularCohomologyDualEquiv_apply`). -/
def singularCohomologyDualEquiv (n : ℕ) :
    X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  X.singularKroneckerLinearEquivOfProjectiveHomology _ _ n

/-- The equivalence {name}`TopCat.singularCohomologyDualEquiv` is the Kronecker map. -/
@[simp]
lemma singularCohomologyDualEquiv_apply (n : ℕ)
    (α : X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    X.singularCohomologyDualEquiv n α = (X.singularKronecker k n α).hom :=
  X.singularKroneckerLinearEquivOfProjectiveHomology_apply _ _ n α

/-- The inverse of {name}`TopCat.singularCohomologyDualEquiv` sends a linear form {lean}`φ` to the
class whose Kronecker pairing is {lean}`φ`. -/
@[simp]
lemma singularKronecker_singularCohomologyDualEquiv_symm (n : ℕ)
    (φ : Dual k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X)) :
    X.singularKronecker k n ((X.singularCohomologyDualEquiv n).symm φ) = ModuleCat.ofHom φ := by
  rw [singularCohomologyDualEquiv]
  exact X.singularKronecker_singularKroneckerLinearEquivOfProjectiveHomology_symm
    (ModuleCat.of k k) (ModuleCat.of k k) n φ

variable {X} in
/-- *Naturality of the universal coefficient isomorphism over a field*: for a continuous map
$`f : X \longrightarrow Y`, the linear form of the pull-back $`f^*\alpha` is the transpose of
$`f_* : H_n(X; k) \longrightarrow H_n(Y; k)` applied to the linear form of {lean}`α`. -/
lemma singularCohomologyDualEquiv_singularCohomologyMap {Y : TopCat.{w}} (f : X ⟶ Y) (n : ℕ)
    (α : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    X.singularCohomologyDualEquiv n (TopCat.singularCohomologyMap f n α) =
      Dual.transpose (((singularHomologyFunctor (ModuleCat.{w} k) n).obj
        (ModuleCat.of k k)).map f).hom (Y.singularCohomologyDualEquiv n α) := by
  simp [singularKronecker_naturality, Dual.transpose_apply]

/-- Over a field, singular cohomology and singular homology have the same {name}`finrank` in every
degree. When $`H_n(X; k)` is infinite-dimensional both sides have {name}`finrank` zero; their
cardinal dimensions then need not agree. -/
@[simp]
theorem finrank_singularCohomology (n : ℕ) :
    finrank k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      finrank k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  (X.singularCohomologyDualEquiv n).finrank_eq.trans Subspace.dual_finrank_eq

/-- Over a field, singular cohomology is finite-dimensional in a given degree exactly when singular
homology is. -/
theorem finite_singularCohomology_iff (n : ℕ) :
    Module.Finite k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↔
      Module.Finite k
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :=
  (Module.Finite.equiv_iff (X.singularCohomologyDualEquiv n)).trans (finite_dual_iff k)

variable {X} in
/-- *The determinant of $`\mathbb{1} - g^*` is that of $`\mathbb{1} - g_*`*: over a field, for a
continuous self-map $`g : X \longrightarrow X`, the determinant of $`\mathbb{1} - g^*` on
$`H^n(X; k)` equals the determinant of $`\mathbb{1} - g_*` on $`H_n(X; k)`, since the universal
coefficient theorem identifies $`g^*` with the transpose of $`g_*`. In particular one is invertible
exactly when the other is. (When $`H_n(X; k)` is infinite-dimensional, so is $`H^n(X; k)`, and both
determinants are $`1` by convention.) -/
theorem det_id_sub_singularCohomologyMap (g : X ⟶ X) (n : ℕ) :
    (LinearMap.id - (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
        (M := ModuleCat.of k k) g n).hom).det =
      (LinearMap.id -
        (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map
          g).hom).det := by
  by_cases hfin :
      Module.Finite k (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X)
  · -- Under `Hⁿ(X; k) ≃ Dual k Hₙ(X; k)` the endomorphism `𝟙 - g^*` becomes the transpose of
    -- `𝟙 - g_*`.
    refine (LinearMap.det_eq_of_comp_eq (X.singularCohomologyDualEquiv n)
      (LinearMap.ext fun α ↦ ?_)).trans (LinearMap.det_dualMap _)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
      singularCohomologyDualEquiv_singularCohomologyMap, Dual.transpose_apply,
      LinearMap.dualMap_apply', LinearMap.comp_sub, LinearMap.comp_id]
  · rw [LinearMap.det_eq_one_of_not_module_finite hfin, LinearMap.det_eq_one_of_not_module_finite]
    exact fun hc ↦ hfin ((X.finite_singularCohomology_iff n).1 hc)

variable {X} in
/-- *$`g^*` and $`g_*` have the same characteristic polynomial*: over a field, for a continuous
self-map $`g : X \longrightarrow X` with $`H_n(X; k)` finite-dimensional, the endomorphisms $`g^*`
of $`H^n(X; k)` and $`g_*` of $`H_n(X; k)` have the same characteristic polynomial, since the
universal coefficient theorem identifies $`g^*` with the transpose of $`g_*`. -/
theorem charpoly_singularCohomologyMap (g : X ⟶ X) (n : ℕ)
    [Module.Finite k (X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)]
    [Module.Finite k
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X)] :
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) g
        n).hom.charpoly =
      (((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map
        g).hom.charpoly := by
  refine ((X.singularCohomologyDualEquiv n).charpoly_conj _).symm.trans
    (Eq.trans ?_ (LinearMap.charpoly_dualMap _))
  congr 1
  refine LinearMap.ext fun φ ↦ ?_
  rw [LinearEquiv.conj_apply_apply, singularCohomologyDualEquiv_singularCohomologyMap,
    LinearEquiv.apply_symm_apply, LinearMap.dualMap_def]

variable {X} in
/-- *Over a field, maps on cohomology and on homology determine each other*: two continuous maps
$`f g : X \longrightarrow Y` induce the same pull-back $`H^n(Y; k) \longrightarrow H^n(X; k)`
exactly when they induce the same push-forward $`H_n(X; k) \longrightarrow H_n(Y; k)`, since the
universal coefficient theorem identifies each pull-back with the transpose of the corresponding
push-forward, and linear forms separate the vectors of a vector space. -/
theorem singularCohomologyMap_eq_singularCohomologyMap_iff {Y : TopCat.{w}} (f g : X ⟶ Y)
    (n : ℕ) :
    TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k) f n =
        TopCat.singularCohomologyMap g n ↔
      ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map f =
        ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map g := by
  -- The linear form of `u^* α` evaluated at `x` is that of `α` evaluated at `u_* x`.
  have key (u : X ⟶ Y) (α : Y.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n)
      (x : ((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).obj X) :
      X.singularCohomologyDualEquiv n (TopCat.singularCohomologyMap u n α) x =
        Y.singularCohomologyDualEquiv n α
          ((((singularHomologyFunctor (ModuleCat.{w} k) n).obj (ModuleCat.of k k)).map u).hom
            x) := by
    rw [singularCohomologyDualEquiv_singularCohomologyMap, Dual.transpose_apply,
      LinearMap.comp_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext x
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro φ
    obtain ⟨α, rfl⟩ := (Y.singularCohomologyDualEquiv n).surjective φ
    rw [map_sub, ← key, ← key, h, sub_self]
  · ext α : 2
    refine (X.singularCohomologyDualEquiv n).injective (LinearMap.ext fun x ↦ ?_)
    rw [key, key, h]

end TopCat

namespace TopPair

variable (P : TopPair.{w})

/-- *The relative universal coefficient theorem over a field*: the relative singular cohomology of a
pair with coefficients in a field {lean}`k` is the dual of its relative singular homology, the
$`k`-linear isomorphism $`H^n(X, A; k) \simeq_{k} \operatorname{Dual}_k(H_n(X, A; k))`. It sends a
class to the linear form underlying its relative Kronecker pairing
({forward}`TopPair.singularCohomologyDualEquiv_apply`). -/
def singularCohomologyDualEquiv (n : ℕ) :
    P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n ≃ₗ[k]
      Dual k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n) :=
  P.singularKroneckerLinearEquivOfProjectiveHomology _ _ n

/-- The equivalence {name}`TopPair.singularCohomologyDualEquiv` is the relative Kronecker map. -/
@[simp]
lemma singularCohomologyDualEquiv_apply (n : ℕ)
    (α : P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    P.singularCohomologyDualEquiv n α = (P.singularKronecker k n α).hom :=
  P.singularKroneckerLinearEquivOfProjectiveHomology_apply _ _ n α

/-- The inverse of {name}`TopPair.singularCohomologyDualEquiv` sends a linear form {lean}`φ` to the
class whose Kronecker pairing is {lean}`φ`. -/
@[simp]
lemma singularKronecker_singularCohomologyDualEquiv_symm (n : ℕ)
    (φ : Dual k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n)) :
    P.singularKronecker k n ((P.singularCohomologyDualEquiv n).symm φ) = ModuleCat.ofHom φ := by
  rw [singularCohomologyDualEquiv]
  exact P.singularKronecker_singularKroneckerLinearEquivOfProjectiveHomology_symm
    (ModuleCat.of k k) (ModuleCat.of k k) n φ

variable {P} in
/-- *Naturality of the relative universal coefficient isomorphism over a field*: for a map of
pairs $`f : P \longrightarrow P'`, the linear form of the pull-back $`f^*\alpha` is the transpose of
$`f_* : H_n(X, A; k) \longrightarrow H_n(X', A'; k)` applied to the linear form of {lean}`α`. -/
lemma singularCohomologyDualEquiv_singularCohomologyMap {P' : TopPair.{w}} (f : P ⟶ P') (n : ℕ)
    (α : P'.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    P.singularCohomologyDualEquiv n (TopPair.singularCohomologyMap f n α) =
      Dual.transpose (TopPair.singularHomologyMap f (ModuleCat.of k k) n).hom
        (P'.singularCohomologyDualEquiv n α) := by
  simp [singularKronecker_naturality, Dual.transpose_apply]

/-- Over a field, relative singular cohomology and relative singular homology of a pair have the
same {name}`finrank` in every degree.  When $`H_n(X, A; k)` is infinite-dimensional both sides have
{name}`finrank` zero; their cardinal dimensions then need not agree. -/
@[simp]
theorem finrank_singularCohomology (n : ℕ) :
    finrank k (P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) =
      finrank k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n) :=
  (P.singularCohomologyDualEquiv n).finrank_eq.trans Subspace.dual_finrank_eq

/-- Over a field, relative singular cohomology is finite-dimensional in a given degree exactly when
relative singular homology is. -/
theorem finite_singularCohomology_iff (n : ℕ) :
    Module.Finite k (P.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) ↔
      Module.Finite k (P.singularHomology (C := ModuleCat.{w} k) (ModuleCat.of k k) n) :=
  (Module.Finite.equiv_iff (P.singularCohomologyDualEquiv n)).trans (finite_dual_iff k)

end TopPair
