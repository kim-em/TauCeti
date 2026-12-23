/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.RationalPoint
public import Mathlib.FieldTheory.Galois.Basic
import TauCeti.AlgebraicGeometry.Curves.Genus.SeparablePoint
import TauCeti.AlgebraicGeometry.Curves.SeparablePoint
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Splitting
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import scripts.DocRoles

set_option doc.verso true

/-!
# Full $`\mathcal{l}`-torsion of the Picard group after a finite separable extension

Let $`X` be a smooth proper geometrically connected curve over a field $`K` whose degree-zero Picard
component $`\operatorname{Pic}^0_{X/K}` is represented by the commutative group scheme
{name}`TauCeti.AlgebraicGeometry.picardComponent` of the structure morphism
$`X \to \operatorname{Spec} K` in degree $`0`, and let $`\mathcal{l}` be a prime such that the
$`\mathcal{l}`-torsion $`\operatorname{Pic}^0_{X/K}[\mathcal{l}]` is finite étale of rank
$`\mathcal{l}^r` over $`K`. Then there is a finite separable extension $`L / K` such that $`X_L` has
an $`L`-rational point and the $`\mathcal{l}`-torsion of the Picard group of $`X_L` is
$`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`. When $`X` has genus $`g \ge 2`, the extension can be chosen
of degree at most $`(2g - 2) \cdot (\mathcal{l}^r)!` over $`K`.

For the Jacobian of a curve of genus $`g \ge 2` and a prime $`\mathcal{l}` different from the
characteristic of $`K`, the $`\mathcal{l}`-torsion is finite étale of rank $`\mathcal{l}^{2g}`
(Mumford, _Abelian Varieties_, §4, and Milne, _Abelian Varieties_, Theorem 8.2), which gives
$`\operatorname{Pic}(X_L)[\mathcal{l}] \cong (\mathbb{Z}/\mathcal{l}\mathbb{Z})^{2g}` over an
extension of degree at most $`(2g - 2) \cdot (\mathcal{l}^{2g})!`: the extension and the bound of
the proof of the semistable reduction theorem in the Stacks Project. This file takes the finiteness,
the étaleness and the rank of $`\operatorname{Pic}^0_{X/K}[\mathcal{l}]` as hypotheses on the
representing group scheme.

The extension is built in two steps. First $`X` acquires a rational point over a finite separable
extension $`K_1 / K`, of degree at most $`2g - 2` when $`g \ge 2`
({name}`AlgebraicGeometry.Scheme.exists_finrank_le_and_section_of_two_le_genus`). Then the finite
étale group scheme $`\operatorname{Pic}^0_{X/K}[\mathcal{l}]` splits over a finite Galois extension
$`L / K_1` of degree dividing $`(\mathcal{l}^r)!`
({name}`TauCeti.GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom`), so that
the $`\mathcal{l}`-torsion of the group of $`L`-points of $`\operatorname{Pic}^0_{X/K}` is
$`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`. The rational point of $`X_{K_1}` gives one of $`X_L`, and
with it the $`\mathcal{l}`-torsion $`L`-points of $`\operatorname{Pic}^0_{X/K}` are the
$`\mathcal{l}`-torsion line bundles on $`X_L`
({name}`TauCeti.AlgebraicGeometry.picardComponentZeroTorsionMulEquivOfSection`). Without a rational
point, an $`L`-point of $`\operatorname{Pic}^0_{X/K}` need not be the class of a line bundle on
$`X_L`, which is why the rational point is part of the construction.

## Main results

In the namespace {name}`AlgebraicGeometry.Scheme`:

* {forward (full := AlgebraicGeometry.Scheme.exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom)}`exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`:
  if $`X` has a rational point over an extension $`K_1 / K`, then over a finite Galois extension
  $`L / K_1` of degree dividing $`(\mathcal{l}^r)!` the curve $`X_L` has a rational point and
  $`\operatorname{Pic}(X_L)[\mathcal{l}] \cong (\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`.
* {forward (full := AlgebraicGeometry.Scheme.exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom)}`exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom`:
  there is a finite separable extension $`L / K` such that $`X_L` has a rational point and
  $`\operatorname{Pic}(X_L)[\mathcal{l}] \cong (\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`.
* {forward (full := AlgebraicGeometry.Scheme.exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus)}`exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus`:
  in genus $`g \ge 2`, such an extension exists of degree at most
  $`(2g - 2) \cdot (\mathcal{l}^r)!`.

## References

* The Stacks Project, Algebraic Curves, Lemma 53.17.2, and
  [Section 55.18](https://stacks.math.columbia.edu/tag/0CDL), Theorem
  [0CDM](https://stacks.math.columbia.edu/tag/0CDM), with the degree bound
  [55.18.0.1 (0CEJ)](https://stacks.math.columbia.edu/tag/0CEJ).
* D. Mumford, _Abelian Varieties_, §4, Application 2.
* J. S. Milne, _Abelian Varieties_ (2022), §8, Theorem 8.2.
-/

public section

open CategoryTheory Limits MonObj TauCeti TauCeti.AlgebraicGeometry
open Module (finrank)

namespace AlgebraicGeometry.Scheme

universe u

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [IsProper (X ↘ Spec (.of K))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of K))]
  [GeometricallyConnected (X ↘ Spec (.of K))] [HasPicardComponent (X ↘ Spec (.of K)) 0]
  {ℓ : ℕ} (hℓ : ℓ.Prime)
  [IsFinite (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) ℓ).X.hom]
  [Etale (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) ℓ).X.hom]
  {r : ℕ} (s : Spec (.of K))
  (hr : (GroupScheme.torsion (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) ℓ).X.hom.finrank
    s = ℓ ^ r)
include hℓ hr

/-- *Full {lean}`ℓ`-torsion of the Picard group over a Galois extension of a given extension.* Let
{lean}`X` be a smooth proper geometrically connected curve over {lean}`K` whose
$`\operatorname{Pic}^0_{X/K}` is represented by {name}`TauCeti.AlgebraicGeometry.picardComponent` of
the structure morphism $`X \to \operatorname{Spec} K` in degree $`0`, with {lean}`ℓ`-torsion finite
étale of rank $`\mathcal{l}^r` for a prime {lean}`ℓ`, and let $`K_1 / K` be an extension over which
{lean}`X` has a rational point {lean}`σ₁`. Then there is a finite Galois extension $`L / K_1` of
degree dividing $`(\mathcal{l}^r)!` such that $`X_L` has an $`L`-rational point and the
{lean}`ℓ`-torsion of the Picard group of $`X_L` is isomorphic to
$`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`. -/
theorem exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom
    (K₁ : Type u) [Field K₁] [Algebra K K₁]
    (σ₁ : Spec (.of K₁) ⟶ pullback (Spec.algebraMap K K₁) (X ↘ Spec (.of K)))
    (hσ₁ : σ₁ ≫ pullback.fst _ _ = 𝟙 _) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K₁ L) (_ : Algebra K L) (_ : IsScalarTower K K₁ L)
      (_ : Module.Finite K₁ L) (_ : IsGalois K₁ L),
      finrank K₁ L ∣ (ℓ ^ r).factorial ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  obtain ⟨L, _, _, _, _, _, _, hdeg, ⟨e⟩⟩ :=
    GroupScheme.exists_isScalarTower_and_nonempty_mulEquiv_ker_zpowGroupHom
      (CommGrp.mk (picardComponent (X ↘ Spec (.of K)) 0)) hℓ s hr K₁
  -- The rational point of `X_{K₁}` gives a rational point of `X_L`.
  let σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)) :=
    pullback.lift (𝟙 _) (Spec.algebraMap K₁ L ≫ σ₁ ≫ pullback.snd _ _) (by
      rw [Category.id_comp, Category.assoc, Category.assoc, ← pullback.condition,
        reassoc_of% hσ₁, Spec.algebraMap_comp_algebraMap])
  have hσ : σ ≫ pullback.fst _ _ = 𝟙 _ := pullback.lift_fst _ _ _
  -- With this point, the `ℓ`-torsion `L`-points of `Pic⁰_{X/K}` are the `ℓ`-torsion line bundles
  -- on `X_L`.
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdeg, ⟨σ, hσ⟩,
    ⟨(picardComponentZeroTorsionMulEquivOfSection _ _ σ hσ
      (Int.natCast_ne_zero.2 hℓ.ne_zero)).symm.trans e⟩⟩

/-- *Full {lean}`ℓ`-torsion of the Picard group after a finite separable extension.* Let {lean}`X`
be a smooth proper geometrically connected curve over {lean}`K` whose $`\operatorname{Pic}^0_{X/K}`
is represented by {name}`TauCeti.AlgebraicGeometry.picardComponent` of the structure morphism
$`X \to \operatorname{Spec} K` in degree $`0`, with {lean}`ℓ`-torsion finite étale of rank
$`\mathcal{l}^r` for a prime {lean}`ℓ`. Then there is a finite separable extension $`L / K` such
that $`X_L` has an $`L`-rational point and the {lean}`ℓ`-torsion of the Picard group of $`X_L` is
isomorphic to $`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`. -/
theorem exists_isSeparable_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  have := GeometricallyIntegral.isIntegral_of_subsingleton (X ↘ Spec (.of K))
  obtain ⟨K₁, _, _, _, _, σ₁, hσ₁⟩ :=
    X.exists_finiteDimensional_and_isSeparable_and_section (k := K)
  obtain ⟨L, _, _, _, _, _, _, -, hσ, he⟩ :=
    exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom X hℓ s hr K₁
      (σ₁ ≫ (pullbackSymmetry _ _).hom) (by rw [Category.assoc, pullbackSymmetry_hom_comp_fst, hσ₁])
  exact ⟨L, inferInstance, inferInstance, .trans K₁ L, .trans K K₁ L, hσ, he⟩

/-- *Full {lean}`ℓ`-torsion of the Picard group over an extension of bounded degree.* Let {lean}`X`
be a smooth proper geometrically connected curve over {lean}`K` of genus
$`g = \dim_K H^1(X, \mathcal{O}_X) \ge 2` whose $`\operatorname{Pic}^0_{X/K}` is represented by
{name}`TauCeti.AlgebraicGeometry.picardComponent` of the structure morphism
$`X \to \operatorname{Spec} K` in degree $`0`, with {lean}`ℓ`-torsion finite étale of rank
$`\mathcal{l}^r` for a prime {lean}`ℓ`. Then there is a finite separable extension $`L / K` of
degree at most $`(2g - 2) \cdot (\mathcal{l}^r)!` such that $`X_L` has an $`L`-rational point and
the {lean}`ℓ`-torsion of the Picard group of $`X_L` is isomorphic to
$`(\mathbb{Z}/\mathcal{l}\mathbb{Z})^r`. -/
theorem exists_finrank_le_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom_of_two_le_genus
    (hg : 2 ≤ finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L), Module.Finite K L ∧
      finrank K L ≤ (2 * finrank K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) -
        2) * (ℓ ^ r).factorial ∧
      Algebra.IsSeparable K L ∧
      (∃ σ : Spec (.of L) ⟶ pullback (Spec.algebraMap K L) (X ↘ Spec (.of K)),
        σ ≫ pullback.fst _ _ = 𝟙 _) ∧
      Nonempty ((zpowGroupHom (ℓ : ℤ) :
        LineBundleClass (pullback (Spec.algebraMap K L) (X ↘ Spec (.of K))) →* _).ker ≃*
          Multiplicative (Fin r → ZMod ℓ)) := by
  obtain ⟨K₁, _, _, _, hK₁, _, σ₁, hσ₁⟩ := X.exists_finrank_le_and_section_of_two_le_genus hg
  obtain ⟨L, _, _, _, _, _, _, hdeg, hσ, he⟩ :=
    exists_isScalarTower_and_section_and_nonempty_mulEquiv_ker_zpowGroupHom X hℓ s hr K₁
      (σ₁ ≫ (pullbackSymmetry _ _).hom) (by rw [Category.assoc, pullbackSymmetry_hom_comp_fst, hσ₁])
  -- The degrees multiply in the tower `K ⊆ K₁ ⊆ L`.
  refine ⟨L, inferInstance, inferInstance, .trans K₁ L, ?_, .trans K K₁ L, hσ, he⟩
  rw [← Module.finrank_mul_finrank K K₁ L]
  exact Nat.mul_le_mul hK₁ (Nat.le_of_dvd (Nat.factorial_pos _) hdeg)

end AlgebraicGeometry.Scheme
