/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Action
public import TauCeti.Geometry.Diffeomorphism.LieGroup
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
public import TauCeti.Geometry.Manifold.Instances.OnePoint.DistinctTriples
public import TauCeti.Geometry.Manifold.Instances.OnePoint.PSLAction
import Mathlib.Analysis.Complex.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The biholomorphism group of the Riemann sphere is $`\operatorname{PSL}(2, \mathbb{C})`

The Möbius action of $`\operatorname{PSL}(2, \mathbb{C})` on the Riemann sphere {lean}`OnePoint ℂ`
is jointly holomorphic ({name}`OnePoint.instContMDiffSMulPSL`), so it is a continuous homomorphism
from $`\operatorname{PSL}(2, \mathbb{C})` to the group of biholomorphisms
{forward_lean}`Diffeomorph (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) (OnePoint ℂ) (OnePoint ℂ) n`,
for the weak Whitney ($`C^n`) topology on the latter
({name}`Diffeomorph.smulContinuousMonoidHom`). This file shows that, for every order $`n \ne 0`,
this homomorphism is an isomorphism of topological groups
({forward}`OnePoint.pslContinuousMulEquivDiffeomorph`):

* it is injective because the action is faithful;
* it is surjective because every biholomorphism of the Riemann sphere is a Möbius transformation
  ({name}`Diffeomorph.exists_coe_eq_smul`) given by an element of
  $`\operatorname{GL}(2, \mathbb{C})`, and every such element acts as an element of
  $`\operatorname{PSL}(2, \mathbb{C})`
  ({name}`Matrix.GeneralLinearGroup.exists_psl_forall_smul_eq_smul`);
* its inverse is continuous because a biholomorphism $`f` corresponds to the unique element of
  $`\operatorname{PSL}(2, \mathbb{C})` carrying $`(0, 1, \infty)` to $`(f 0, f 1, f \infty)`, which
  depends continuously on that triple ({name}`OnePoint.continuous_of_psl_smul_eq`), while evaluation
  at a point is continuous on diffeomorphisms ({name}`Diffeomorph.continuous_eval_const`).

The isomorphism is equivariant for the actions on the sphere, so it carries the subgroup of
$`\operatorname{PSL}(2, \mathbb{C})` fixing a set of points onto the biholomorphisms fixing that set
({forward}`OnePoint.map_fixingSubgroup_pslContinuousMulEquivDiffeomorph`), and the stabilizer of a
point onto the stabilizer of that point
({forward}`OnePoint.map_stabilizer_pslContinuousMulEquivDiffeomorph`). These identify the
reparametrization groups of marked genus-zero domains with the explicit stabilizers of
$`\operatorname{PSL}(2, \mathbb{C})` computed in
{module -checked}`TauCeti.Geometry.Manifold.Instances.OnePoint.Stabilizer`.

## Main definitions

* {forward}`OnePoint.pslContinuousMulEquivDiffeomorph`: for $`n \ne 0`, the isomorphism of
  topological groups from $`\operatorname{PSL}(2, \mathbb{C})` to the $`C^n` biholomorphisms of the
  Riemann sphere, sending $`g` to $`x \mapsto g \cdot x`.

## Main results

* {forward}`OnePoint.pslContinuousMulEquivDiffeomorph_apply_apply` and
  {forward}`OnePoint.pslContinuousMulEquivDiffeomorph_symm_smul`: the isomorphism and its inverse
  are characterized by the action on the sphere.
* {forward}`OnePoint.pslContinuousMulEquivDiffeomorph_symm_eq_iff`: a biholomorphism corresponds to
  the unique element of $`\operatorname{PSL}(2, \mathbb{C})` agreeing with it at $`0`, $`1` and
  $`\infty`.
* {forward}`OnePoint.map_fixingSubgroup_pslContinuousMulEquivDiffeomorph` and
  {forward}`OnePoint.map_stabilizer_pslContinuousMulEquivDiffeomorph`: fixing subgroups and point
  stabilizers correspond.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §2 (the Möbius transformations are the automorphisms of the Riemann sphere).
-/

public section

open Function MulAction
open scoped Manifold MatrixGroups TauCeti.DiffeomorphWeakWhitney

namespace OnePoint

variable {n : WithTop ℕ∞}

/-- *The biholomorphism group of the Riemann sphere is $`\operatorname{PSL}(2, \mathbb{C})`*, as a
topological group. For every order $`n \ne 0`, the Möbius action sends
$`g \in \operatorname{PSL}(2, \mathbb{C})` to the biholomorphism $`x \mapsto g \cdot x` of
{lean}`OnePoint ℂ`, and this is an isomorphism of topological groups from
$`\operatorname{PSL}(2, \mathbb{C})` to the $`C^n` self-diffeomorphisms of the Riemann sphere over
$`\mathbb{C}`, with the weak Whitney ($`C^n`) topology. -/
noncomputable def pslContinuousMulEquivDiffeomorph (hn : n ≠ 0) :
    PSL(2, ℂ) ≃ₜ* (OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) :=
  let φ := Diffeomorph.smulContinuousMonoidHom 𝓘(ℂ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
    𝓘(ℂ) n PSL(2, ℂ) (OnePoint ℂ)
  have hφ (g : PSL(2, ℂ)) (x : OnePoint ℂ) : φ g x = g • x :=
    Diffeomorph.smulContinuousMonoidHom_apply_apply g x
  -- Injective by faithfulness, surjective since every biholomorphism is a Möbius map.
  have hbij : Bijective φ := by
    refine ⟨fun g h hgh ↦ FaithfulSMul.eq_of_smul_eq_smul (α := OnePoint ℂ) fun x ↦ ?_,
      fun f ↦ ?_⟩
    · rw [← hφ, ← hφ, hgh]
    obtain ⟨g, hg⟩ := f.exists_coe_eq_smul hn
    obtain ⟨h, hh⟩ := g.exists_psl_forall_smul_eq_smul
    exact ⟨h, Diffeomorph.ext fun x ↦ by rw [hφ, hh, hg]⟩
  let e := MulEquiv.ofBijective φ hbij
  { e with
    continuous_toFun := φ.continuous
    -- The inverse is the element of `PSL(2, ℂ)` moving `(0, 1, ∞)` to its images.
    continuous_invFun := continuous_of_psl_smul_eq (zeroOneInftyDistinctTriples ℂ)
      (continuous_pi fun i ↦ Diffeomorph.continuous_eval_const _) fun f _ ↦ by
        rw [← hφ]
        exact DFunLike.congr_fun
          (MulEquiv.ofBijective_apply_symm_apply (n := f) φ.toMonoidHom hbij) _ }

/-- The isomorphism {name}`OnePoint.pslContinuousMulEquivDiffeomorph` sends {lean}`g` to the Möbius
transformation $`x \mapsto g \cdot x`. -/
@[simp]
theorem pslContinuousMulEquivDiffeomorph_apply_apply (hn : n ≠ 0) (g : PSL(2, ℂ))
    (x : OnePoint ℂ) : pslContinuousMulEquivDiffeomorph hn g x = g • x :=
  Diffeomorph.smulContinuousMonoidHom_apply_apply g x

/-- The inverse of {name}`OnePoint.pslContinuousMulEquivDiffeomorph` sends a biholomorphism
{lean}`f` to the element of $`\operatorname{PSL}(2, \mathbb{C})` acting on the Riemann sphere as
{lean}`f`. -/
@[simp]
theorem pslContinuousMulEquivDiffeomorph_symm_smul (hn : n ≠ 0)
    (f : OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (x : OnePoint ℂ) :
    (pslContinuousMulEquivDiffeomorph hn).symm f • x = f x := by
  rw [← pslContinuousMulEquivDiffeomorph_apply_apply hn, ContinuousMulEquiv.apply_symm_apply]

/-- *Normalization at three points.* A biholomorphism {lean}`f` of the Riemann sphere corresponds to
$`g \in \operatorname{PSL}(2, \mathbb{C})` exactly when {lean}`g` agrees with {lean}`f` at $`0`,
$`1` and $`\infty`. -/
theorem pslContinuousMulEquivDiffeomorph_symm_eq_iff (hn : n ≠ 0)
    (f : OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) (g : PSL(2, ℂ)) :
    (pslContinuousMulEquivDiffeomorph hn).symm f = g ↔
      g • ((0 : ℂ) : OnePoint ℂ) = f (0 : ℂ) ∧ g • ((1 : ℂ) : OnePoint ℂ) = f (1 : ℂ) ∧
        g • ∞ = f ∞ := by
  refine ⟨?_, fun ⟨h0, h1, hinf⟩ ↦ ?_⟩
  · rintro rfl
    simp
  · -- Both elements carry `(0, 1, ∞)` to the same triple, so they agree by sharp transitivity.
    have hinj : Injective ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] :=
      coe_zeroOneInftyDistinctTriples (𝕜 := ℂ) ▸
        mem_distinctTriples.1 (zeroOneInftyDistinctTriples ℂ).property
    refine (existsUnique_psl_smul_eq_of_injective hinj
      ((MulAction.injective g).comp hinj)).unique (funext fun i ↦ ?_) rfl
    fin_cases i <;> simp [h0, h1, hinf]

/-- *Fixing subgroups correspond.* The isomorphism {name}`OnePoint.pslContinuousMulEquivDiffeomorph`
carries the elements of $`\operatorname{PSL}(2, \mathbb{C})` fixing every point of a set {lean}`s`
onto the biholomorphisms of the Riemann sphere fixing every point of {lean}`s`. -/
theorem map_fixingSubgroup_pslContinuousMulEquivDiffeomorph (hn : n ≠ 0) (s : Set (OnePoint ℂ)) :
    (fixingSubgroup PSL(2, ℂ) s).map (pslContinuousMulEquivDiffeomorph hn).toMulEquiv =
      Diffeomorph.fixingSubgroup (I := 𝓘(ℂ)) (n := n) s := by
  ext f
  simp only [Subgroup.mem_map, mem_fixingSubgroup_iff, Diffeomorph.smul_def]
  refine ⟨?_, fun hf ↦ ⟨(pslContinuousMulEquivDiffeomorph hn).symm f,
    fun x hx ↦ by simpa using hf x hx, by simp⟩⟩
  rintro ⟨g, hg, rfl⟩ x hx
  simpa using hg x hx

/-- *Point stabilizers correspond.* The isomorphism
{name}`OnePoint.pslContinuousMulEquivDiffeomorph` carries the stabilizer of a point {lean}`x` in
$`\operatorname{PSL}(2, \mathbb{C})` onto the biholomorphisms of the Riemann sphere fixing
{lean}`x`. -/
theorem map_stabilizer_pslContinuousMulEquivDiffeomorph (hn : n ≠ 0) (x : OnePoint ℂ) :
    (stabilizer PSL(2, ℂ) x).map (pslContinuousMulEquivDiffeomorph hn).toMulEquiv =
      stabilizer (OnePoint ℂ ≃ₘ^n⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ) x := by
  ext f
  simp only [Subgroup.mem_map, mem_stabilizer_iff]
  refine ⟨?_, fun hf ↦ ⟨(pslContinuousMulEquivDiffeomorph hn).symm f, by simpa using hf, by simp⟩⟩
  rintro ⟨g, hg, rfl⟩
  simpa using hg

end OnePoint
