/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.BaseChange
public import TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Sobolev.Comparison
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev seminorms along a basis of the complexified Lie algebra

Let $`\pi` be a continuous representation of a real Lie group $`G` on a normed space $`V` over a
normed field $`\mathbb{k}` containing $`\mathbb{R}` (for instance $`\mathbb{k} = \mathbb{C}`), and
let $`\mathfrak{g} = \mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)`. The derived action
extends $`\mathbb{k}`-linearly to $`\mathfrak{g}`
({name}`ContRepresentation.lieSmoothVectorsBaseChangeDerivedAction`). For a family
$`Z_1, \ldots, Z_m` of $`\mathfrak{g}`, this file defines the Sobolev seminorms
$`Q^Z_k(v) = \left(\sum_{|\alpha| \le k} \|d\pi(Z^{\alpha}) v\|^2\right)^{1/2}` over the ordered
monomials $`Z^{\alpha} = Z_1^{\alpha_1} \cdots Z_m^{\alpha_m}`
({forward}`ContRepresentation.baseChangeSobolevSeminorm`), as the Sobolev seminorms
{name}`LinearMap.endSobolevSeminorm` along the operators $`d\pi(Z_j)`. For $`Z = 1 \otimes X` they
are the real Sobolev seminorms of $`X`
({forward}`ContRepresentation.baseChangeSobolevSeminorm_one_tmul`).

They are comparable with the word seminorms $`P^Z_k` of
{name}`ContRepresentation.baseChangeWordSeminorm`: $`Q^Z_k \le P^Z_k`
({name}`LinearMap.endSobolevSeminorm_le_endWordSeminorm`); and, for a family spanning
$`\mathfrak{g}` over $`\mathbb{k}`, $`P^Z_k \le C_k Q^Z_k`
({name}`LinearMap.exists_endWordSeminorm_le_mul_endSobolevSeminorm`), because the operators
$`d\pi(Z_j)` come from the action
{name}`ContRepresentation.lieSmoothVectorsBaseChangeEnvelopingAction` of $`U(\mathfrak{g})`, in
which every word of length at most $`k` is a $`\mathbb{k}`-combination of ordered monomials of
degree at most $`k` ({name}`TauCeti.UniversalEnvelopingAlgebra.prod_map_mem_span_monomialWord`). So
for a $`\mathbb{k}`-spanning family of $`\mathfrak{g}` the Sobolev seminorms $`Q^Z_k` define the
topology of the smooth vectors
({name (scope := "TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Sobolev.Topology")}`ContRepresentation.LieSmoothSpace.withSeminorms_baseChangeSobolevSeminormFamily`,
in {module -checked}`TauCeti.RepresentationTheory.Continuous.LieSmoothVector.Sobolev.Topology`).

## Main definitions

* {forward}`ContRepresentation.baseChangeSobolevSeminorm`: the Sobolev seminorm $`Q^Z_k`.

## Main results

* {forward}`ContRepresentation.baseChangeSobolevSeminorm_le_baseChangeWordSeminorm`:
  $`Q^Z_k \le P^Z_k`.
* {forward}`ContRepresentation.exists_baseChangeWordSeminorm_le_mul_baseChangeSobolevSeminorm`:
  $`P^Z_k \le C_k Q^Z_k` for a family spanning
  $`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)`.

## References

* J. Bernstein, B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_,
  Israel J. Math. 199 (2014), §2.4.2–§2.4.3.
-/

public section

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace ContRepresentation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] [T2Space G] [BoundarylessManifold I G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 V] [SMulCommClass ℝ 𝕜 V]
  [NormedAlgebra ℝ 𝕜] [IsScalarTower ℝ 𝕜 V]
  {π : ContRepresentation 𝕜 G V} {m : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The Sobolev seminorms -/

variable (I π) in
/-- The Sobolev seminorm
$`Q^Z_k(v) = \left(\sum_{|\alpha| \le k} \|d\pi(Z^{\alpha}) v\|^2\right)^{1/2}` on smooth vectors,
along a family {lean}`Z` of $`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)`, summed over
the ordered monomials $`Z^{\alpha} = Z_1^{\alpha_1} \cdots Z_m^{\alpha_m}`: the Sobolev seminorm
along the operators $`d\pi(Z_j)`. -/
def baseChangeSobolevSeminorm (Z : Fin m → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G) (k : ℕ) :
    Seminorm 𝕜 (lieSmoothVectors I π) :=
  LinearMap.endSobolevSeminorm (lieSmoothVectors I π).subtype
    (fun j ↦ lieSmoothVectorsBaseChangeDerivedAction I π (Z j)) k

/-- The Sobolev seminorm along {lean}`Z` is the Sobolev seminorm along the operators $`d\pi(Z_j)`.
-/
theorem baseChangeSobolevSeminorm_eq_endSobolevSeminorm
    (Z : Fin m → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G) (k : ℕ) :
    baseChangeSobolevSeminorm I π Z k =
      LinearMap.endSobolevSeminorm (lieSmoothVectors I π).subtype
        (fun j ↦ lieSmoothVectorsBaseChangeDerivedAction I π (Z j)) k :=
  (rfl)

/-- The Sobolev seminorm along {lean}`Z` as an explicit square root of a sum of squares. -/
theorem baseChangeSobolevSeminorm_apply (Z : Fin m → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G)
    (k : ℕ) (v : lieSmoothVectors I π) :
    baseChangeSobolevSeminorm I π Z k v =
      √(∑ α : SobolevIndex m k, ‖(((monomialWord α.exponent).map fun j ↦
        lieSmoothVectorsBaseChangeDerivedAction I π (Z j)).prod v : V)‖ ^ 2) :=
  LinearMap.endSobolevSeminorm_apply _ _ k v

/-- *The Sobolev seminorms of $`1 \otimes X` are the real Sobolev seminorms of {lean}`X`.* -/
@[simp]
theorem baseChangeSobolevSeminorm_one_tmul (X : Fin m → LeftInvariantDerivation I G) (k : ℕ) :
    baseChangeSobolevSeminorm I π (fun i ↦ (1 : 𝕜) ⊗ₜ X i) k = sobolevSeminorm I π X k := by
  simp [baseChangeSobolevSeminorm_eq_endSobolevSeminorm, sobolevSeminorm_eq_endSobolevSeminorm]

/-- *The Sobolev seminorm is bounded by the word seminorm*, $`Q^Z_k \le P^Z_k`: every ordered
monomial is a word, and the $`\mathcal{l}^2` norm of a finite family is at most its $`\mathcal{l}^1`
norm. -/
theorem baseChangeSobolevSeminorm_le_baseChangeWordSeminorm
    (Z : Fin m → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G) (k : ℕ) (v : lieSmoothVectors I π) :
    baseChangeSobolevSeminorm I π Z k v ≤ baseChangeWordSeminorm I π Z k v := by
  rw [baseChangeSobolevSeminorm_eq_endSobolevSeminorm, baseChangeWordSeminorm_eq_endWordSeminorm]
  exact LinearMap.endSobolevSeminorm_le_endWordSeminorm _ _ k v

/-- *The word seminorm is bounded by a multiple of the Sobolev seminorm* along a family {lean}`Z`
spanning $`\mathbb{k} \otimes_{\mathbb{R}} \operatorname{Lie}(G)` over {lean}`𝕜`: for every order
{lean}`k` there is $`C_k` with $`P^Z_k \le C_k Q^Z_k`. -/
theorem exists_baseChangeWordSeminorm_le_mul_baseChangeSobolevSeminorm
    (Z : Fin m → 𝕜 ⊗[ℝ] LeftInvariantDerivation I G) (hZ : Submodule.span 𝕜 (Set.range Z) = ⊤)
    (k : ℕ) :
    ∃ C : ℝ, ∀ v : lieSmoothVectors I π,
      baseChangeWordSeminorm I π Z k v ≤ C * baseChangeSobolevSeminorm I π Z k v := by
  simp only [baseChangeWordSeminorm_eq_endWordSeminorm,
    baseChangeSobolevSeminorm_eq_endSobolevSeminorm]
  refine LinearMap.exists_endWordSeminorm_le_mul_endSobolevSeminorm _ _ fun _ hw ↦ ?_
  simpa only [lieSmoothVectorsBaseChangeEnvelopingAction_ι] using
    UniversalEnvelopingAlgebra.prod_map_mem_span_monomialWord 𝕜
      (lieSmoothVectorsBaseChangeEnvelopingAction I π) Z hZ hw

end ContRepresentation
