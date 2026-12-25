/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commensurable
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
import Mathlib.Tactic.Group
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.PointTopology.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# The arithmetic subgroups attached to a level

Let $`R` be a Dedekind domain with fraction field $`K` and let $`G = \operatorname{Spec} H` be an
affine group over $`K`. A level is a subgroup $`U` of the finite adelic points
$`G(\mathbb{A}_{K,f})`, typically compact and open. For $`x \in G(\mathbb{A}_{K,f})` the rational
points whose diagonal image lies in the conjugate $`x U x^{-1}` form the subgroup

$`\Gamma_{x,U} = G(K) \cap x U x^{-1}` $`=`
{forward_lean (ns := TauCeti.AdelicPoints)}`levelArithmetic x U`

of $`G(K)`. These are the arithmetic groups of the level: the part of the level quotient
$`G(K)\backslash G(\mathbb{A}_K)/K_\infty U` lying over the double coset $`G(K) x U` is
$`\Gamma_{x,U}\backslash G(K_\infty)/K_\infty`. For $`\operatorname{GL}_2` over $`\mathbb{Q}`, the
integral level $`\operatorname{GL}_2(\hat{\mathbb{Z}})` and $`x = 1` the group is
$`\operatorname{GL}_2(\mathbb{Z})`.

The group $`\Gamma_{x,U}` only depends on the double coset $`G(K) x U`, up to conjugation in
$`G(K)`: right multiplication of $`x` by $`u \in U` does not change it
({forward}`TauCeti.AdelicPoints.levelArithmetic_mul_of_mem`), and left multiplication by the
diagonal image of $`\gamma \in G(K)` conjugates it by $`\gamma`
({forward}`TauCeti.AdelicPoints.levelArithmetic_finiteDiagonal_mul`). So
$`\operatorname{levelArithmetic}(\gamma x u, U) = \gamma \operatorname{levelArithmetic}(x, U) \gamma^{-1}`.
Conjugating the level instead moves $`x` ({forward}`TauCeti.AdelicPoints.levelArithmetic_map_conj`).

For compact open levels the groups are all commensurable: if $`U'` is open and $`U` is compact then
$`\Gamma_{x,U'} \cap \Gamma_{x,U}` has finite index in $`\Gamma_{x,U}`, because $`x U' x^{-1}` has
finite index in the compact group $`x U x^{-1}`; and for two compact open levels $`U, U'` and any
$`x, x'` the groups $`\Gamma_{x,U}` and $`\Gamma_{x',U'}` are commensurable. Both are preimages
under the rational diagonal of facts about compact open subgroups of $`G(\mathbb{A}_{K,f})`.

## Main declarations

* {forward}`TauCeti.AdelicPoints.levelArithmetic`: the group $`\Gamma_{x,U} = G(K) \cap x U x^{-1}`.
* {forward}`TauCeti.AdelicPoints.mem_levelArithmetic_iff`: $`\gamma \in \Gamma_{x,U}` exactly when
  $`x^{-1} \gamma x \in U`.
* {forward}`TauCeti.AdelicPoints.levelArithmetic_mul_of_mem`,
  {forward}`TauCeti.AdelicPoints.levelArithmetic_finiteDiagonal_mul`: dependence on the double
  coset.
* {forward}`TauCeti.AdelicPoints.levelArithmetic_map_conj`: conjugating the level.
* {forward}`TauCeti.AdelicPoints.levelArithmetic_top`,
  {forward}`TauCeti.AdelicPoints.levelArithmetic_bot`: the whole level gives all rational points;
  the trivial level gives only the identity.
* {forward}`TauCeti.AdelicPoints.relIndex_levelArithmetic_ne_zero`: an open level cuts out a
  subgroup of finite index in the group of a compact level.
* {forward}`TauCeti.AdelicPoints.commensurable_levelArithmetic`: the groups of two compact open
  levels are commensurable.

## References

* J. S. Milne, _Introduction to Shimura varieties_, revision of 16 September 2017, §4, p. 42 and
  Lemma 5.13, p. 57.
-/

public section

open IsDedekindDomain

open scoped Pointwise

namespace TauCeti.AdelicPoints

variable {R K H : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Semiring H] [HopfAlgebra K H]

/-- The arithmetic subgroup $`\Gamma_{x,U} = G(K) \cap x U x^{-1}` attached to a level
$`U \le G(\mathbb{A}_{K,f})` and a finite adelic point {lean}`x`: the rational points whose diagonal
image in $`G(\mathbb{A}_{K,f})` lies in the conjugate $`x U x^{-1}`. -/
noncomputable def levelArithmetic (x : FiniteAdelicPoints R K H)
    (U : Subgroup (FiniteAdelicPoints R K H)) : Subgroup (WithConv (H →ₐ[K] K)) :=
  (U.map (MulAut.conj x : FiniteAdelicPoints R K H →* FiniteAdelicPoints R K H)).comap
    (finiteDiagonal R K H)

/-- A rational point {lean}`γ` lies in $`\Gamma_{x,U}` exactly when $`x^{-1} \gamma x \in U`. -/
@[simp]
theorem mem_levelArithmetic_iff {x : FiniteAdelicPoints R K H}
    {U : Subgroup (FiniteAdelicPoints R K H)} {γ : WithConv (H →ₐ[K] K)} :
    γ ∈ levelArithmetic x U ↔ x⁻¹ * finiteDiagonal R K H γ * x ∈ U := by
  simp [levelArithmetic, Subgroup.map_equiv_eq_comap_symm]

/-- At $`x = 1`, $`\Gamma_{1,U}` is the preimage of {lean}`U` under the rational diagonal. -/
theorem levelArithmetic_one (U : Subgroup (FiniteAdelicPoints R K H)) :
    levelArithmetic 1 U = U.comap (finiteDiagonal R K H) := by
  ext γ
  simp

/-- The whole group as level gives all rational points. -/
@[simp]
theorem levelArithmetic_top (x : FiniteAdelicPoints R K H) : levelArithmetic x ⊤ = ⊤ := by
  ext γ
  simp

/-- When {lean}`R` is not a field, the trivial level gives only the identity: $`G(K)` embeds in
$`G(\mathbb{A}_{K,f})`. -/
theorem levelArithmetic_bot (hR : ¬IsField R) (x : FiniteAdelicPoints R K H) :
    levelArithmetic x ⊥ = ⊥ := by
  ext γ
  simp [mul_assoc, inv_mul_eq_one, map_eq_one_iff _ (finiteDiagonal_injective hR)]

/-- $`\Gamma_{x,U}` is monotone in the level {lean}`U`. -/
@[gcongr]
theorem levelArithmetic_mono (x : FiniteAdelicPoints R K H)
    {U U' : Subgroup (FiniteAdelicPoints R K H)} (h : U' ≤ U) :
    levelArithmetic x U' ≤ levelArithmetic x U :=
  Subgroup.comap_mono (Subgroup.map_mono h)

/-- *Right translation by the level.* $`\Gamma_{xu,U} = \Gamma_{x,U}` for $`u \in U`. -/
theorem levelArithmetic_mul_of_mem (x : FiniteAdelicPoints R K H)
    {U : Subgroup (FiniteAdelicPoints R K H)} {u : FiniteAdelicPoints R K H} (hu : u ∈ U) :
    levelArithmetic (x * u) U = levelArithmetic x U := by
  ext γ
  rw [mem_levelArithmetic_iff, mem_levelArithmetic_iff, mul_inv_rev,
    show u⁻¹ * x⁻¹ * finiteDiagonal R K H γ * (x * u) =
      u⁻¹ * (x⁻¹ * finiteDiagonal R K H γ * x) * u by group,
    Subgroup.mul_mem_cancel_right U hu, Subgroup.mul_mem_cancel_left U (inv_mem hu)]

/-- *Left translation by a rational point.* $`\Gamma_{\gamma x,U} = \gamma \Gamma_{x,U} \gamma^{-1}`
for $`\gamma \in G(K)`, acting through its diagonal image. Together with
{name}`TauCeti.AdelicPoints.levelArithmetic_mul_of_mem`,
$`\Gamma_{\gamma x u,U} = \gamma \Gamma_{x,U} \gamma^{-1}` for $`u \in U`.
-/
theorem levelArithmetic_finiteDiagonal_mul (γ : WithConv (H →ₐ[K] K))
    (x : FiniteAdelicPoints R K H) (U : Subgroup (FiniteAdelicPoints R K H)) :
    levelArithmetic (finiteDiagonal R K H γ * x) U =
      (levelArithmetic x U).map
        (MulAut.conj γ : WithConv (H →ₐ[K] K) →* WithConv (H →ₐ[K] K)) := by
  ext δ
  simp [Subgroup.map_equiv_eq_comap_symm, mul_assoc]

/-- *Conjugating the level.* $`\Gamma_{x, yUy^{-1}} = \Gamma_{xy,U}`. -/
@[simp]
theorem levelArithmetic_map_conj (x y : FiniteAdelicPoints R K H)
    (U : Subgroup (FiniteAdelicPoints R K H)) :
    levelArithmetic x
        (U.map (MulAut.conj y : FiniteAdelicPoints R K H →* FiniteAdelicPoints R K H)) =
      levelArithmetic (x * y) U := by
  ext γ
  simp [Subgroup.map_equiv_eq_comap_symm, mul_assoc]

/-- *Finite index between levels.* If {lean}`U'` is open and {lean}`U` is compact, then
$`\Gamma_{x,U'}` meets $`\Gamma_{x,U}` in a subgroup of finite index in $`\Gamma_{x,U}`. No
containment $`U' \le U` is assumed. -/
theorem relIndex_levelArithmetic_ne_zero (x : FiniteAdelicPoints R K H)
    {U U' : Subgroup (FiniteAdelicPoints R K H)}
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints R K H)))
    (hU : IsCompact (U : Set (FiniteAdelicPoints R K H))) :
    (levelArithmetic x U').relIndex (levelArithmetic x U) ≠ 0 := by
  -- The conjugate `x U x⁻¹` is compact, as the pointwise conjugate `MulAut.conj x • U`.
  exact Subgroup.relIndex_comap_ne_zero _ <| Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact
    ((Subgroup.isOpen_map_conj_iff x).mpr hU')
    (TauCeti.map_conj_eq_conj_smul x U ▸ Subgroup.isCompact_conj_smul x hU)

/-- *Commensurability of arithmetic groups of levels.* For compact open levels $`U, U'` and any
finite adelic points $`x, x'`, the groups $`\Gamma_{x,U}` and $`\Gamma_{x',U'}` are commensurable.
-/
theorem commensurable_levelArithmetic (x x' : FiniteAdelicPoints R K H)
    {U U' : Subgroup (FiniteAdelicPoints R K H)}
    (hUc : IsCompact (U : Set (FiniteAdelicPoints R K H)))
    (hUo : IsOpen (U : Set (FiniteAdelicPoints R K H)))
    (hU'c : IsCompact (U' : Set (FiniteAdelicPoints R K H)))
    (hU'o : IsOpen (U' : Set (FiniteAdelicPoints R K H))) :
    (levelArithmetic x U).Commensurable (levelArithmetic x' U') := by
  -- The conjugates `x U x⁻¹` and `x' U' x'⁻¹` are compact open, hence commensurable. They are
  -- compact as the pointwise conjugates `MulAut.conj y • V`.
  exact (Subgroup.Commensurable.of_isCompact_of_isOpen
    (TauCeti.map_conj_eq_conj_smul x U ▸ Subgroup.isCompact_conj_smul x hUc)
    ((Subgroup.isOpen_map_conj_iff x).mpr hUo)
    (TauCeti.map_conj_eq_conj_smul x' U' ▸ Subgroup.isCompact_conj_smul x' hU'c)
    ((Subgroup.isOpen_map_conj_iff x').mpr hU'o)).comap _

end TauCeti.AdelicPoints
