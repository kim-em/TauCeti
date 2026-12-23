/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Degrees and splitting types of direct sums of twisting sheaves on the projective line

On the projective line $`\mathbb{P}^1_k` over a field $`k`, the direct sum
$`\mathcal{O}(a) \oplus \mathcal{O}(b)` of two twisting sheaves is a vector bundle of rank two of
degree $`a + b`
({forward}`TauCeti.AlgebraicGeometry.projectiveLine.vectorBundleDegree_biprod_twistingSheaf`). In
particular $`\mathcal{O}(1) \oplus \mathcal{O}(-1)` has degree $`0`, the degree of the trivial
bundle of rank two.

The cohomology of every finite locally free sheaf on $`\mathbb{P}^1_k` is finite-dimensional in
degrees $`0` and $`1`, so this is an instance of the additivity of the degree under direct sums,
{name (full := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_biprod)}`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_biprod`,
combined with $`\deg \mathcal{O}(n) = n`. The total degree and the largest twist with a nonzero
morphism into the sum determine the two summand degrees up to order.

## References

* [The Stacks Project, Section 33.44, Degrees on curves](https://stacks.math.columbia.edu/tag/0AYR)
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (k : Type u) [Field k]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "ℒ" => fun n : ℤ ↦
  (ObjectProperty.FullSubcategory.mk (𝒪(n)) inferInstance :
    InvertibleSheaf (projectiveLine k))

local instance {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank (projectiveLine k) r) :
    FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 0) :=
  finite_cohomology_zero k _

local instance {r : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank (projectiveLine k) r) :
    FiniteDimensional k (Scheme.Modules.Cohomology E.obj.obj 1) :=
  finite_cohomology_one k _

/-- *The degree of $`\mathcal{O}(a) \oplus \mathcal{O}(b)` on the projective line.* For all
$`a b : \mathbb{Z}`, the direct sum of the twisting sheaves $`\mathcal{O}(a)` and $`\mathcal{O}(b)`
on $`\mathbb{P}^1_k`, a vector bundle of rank two, has degree $`a + b`. -/
theorem vectorBundleDegree_biprod_twistingSheaf (a b : ℤ) :
    vectorBundleDegree k (((InvertibleSheaf.toFixedRankOne _).obj (ℒ a)).biprod
      ((InvertibleSheaf.toFixedRankOne _).obj (ℒ b))) = a + b := by
  rw [vectorBundleDegree_biprod, vectorBundleDegree_toFixedRankOne_obj,
    vectorBundleDegree_toFixedRankOne_obj, eulerDegree_twistingSheaf, eulerDegree_twistingSheaf]

/-- *Uniqueness of the splitting type on $`\mathbb{P}^1_k`.* For $`b \le a` and $`b' \le a'`, the
sums $`\mathcal{O}(a) \oplus \mathcal{O}(b)` and $`\mathcal{O}(a') \oplus \mathcal{O}(b')` of
twisting sheaves on the projective line are isomorphic exactly when $`a = a'` and $`b = b'`. -/
@[simp]
theorem nonempty_iso_biprod_twistingSheaf_iff {a b a' b' : ℤ} (hba : b ≤ a) (hba' : b' ≤ a') :
    Nonempty (𝒪(a) ⊞ 𝒪(b) ≅ 𝒪(a') ⊞ 𝒪(b')) ↔ a = a' ∧ b = b' := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ ⟨Iso.refl _⟩⟩
  have hmax (n : ℤ) : n ≤ a ↔ n ≤ a' := by
    simpa only [nontrivial_hom_biprod_twistingSheaf_iff, max_eq_left hba, max_eq_left hba'] using
      ((Iso.refl (𝒪(n))).homCongr e).nontrivial_congr
  have ha : a = a' := le_antisymm ((hmax a).mp le_rfl) ((hmax a').mpr le_rfl)
  let E (c d : ℤ) := ((InvertibleSheaf.toFixedRankOne _).obj (ℒ c)).biprod
    ((InvertibleSheaf.toFixedRankOne _).obj (ℒ d))
  have hobj (c : ℤ) : ((InvertibleSheaf.toFixedRankOne _).obj (ℒ c)).obj.obj = 𝒪(c) := by simp
  let iso (c d : ℤ) : (E c d).obj.obj ≅ 𝒪(c) ⊞ 𝒪(d) :=
    FiniteLocallyFreeSheaf.FixedRank.biprodObjIso _ _ ≪≫
      biprod.mapIso (eqToIso (hobj c)) (eqToIso (hobj d))
  have hdeg : FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k (E a b) =
      FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree k (E a' b') :=
    FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_congr k (iso a b ≪≫ e ≪≫ (iso a' b').symm)
  rw [vectorBundleDegree_biprod_twistingSheaf, vectorBundleDegree_biprod_twistingSheaf] at hdeg
  exact ⟨ha, by omega⟩

end TauCeti.AlgebraicGeometry.projectiveLine
