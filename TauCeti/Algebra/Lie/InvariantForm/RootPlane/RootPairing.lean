/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Pointwise.Set.Finite
public import TauCeti.Algebra.Lie.InvariantForm.CartanInteger
public import TauCeti.LinearAlgebra.BilinearForm.Coroot
public import TauCeti.Algebra.Lie.InvariantForm.Reflection
public import TauCeti.Algebra.Lie.InvariantForm.RootPlane.Center
public import Mathlib.LinearAlgebra.RootSystem.Basic
import TauCeti.LinearAlgebra.Dual.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The root pairing of a compact Lie algebra

Let $`B` be a symmetric positive definite invariant form on a finite-dimensional real Lie algebra
$`L`, the Lie algebra of a compact Lie group for instance, and let $`L = t + E_1 + \cdots + E_r` be
a root-plane decomposition
({name}`TauCeti.IsRootPlaneDecomposition` of $`B`, $`t`, $`\alpha`, $`E`, $`J`) with nonzero planes
and nonzero roots $`\alpha_i \in t^*`: every $`H \in t` acts on $`E_i` by $`ad H = \alpha_i(H) J_i`.
This is the real root decomposition of the Lie algebra of a compact Lie group with respect to a
maximal torus
({name (scope := "TauCeti.Geometry.Lie.Subgroup.Torus.Root.Plane")}`TauCeti.Lie.IsMaximalTorus.exists_isRootPlaneDecomposition`).
The *real roots* are the forms $`\pm\alpha_i`, the set
$`\operatorname{range}(\alpha) \cup -\operatorname{range}(\alpha)`. This file shows that they form a
finite crystallographic root pairing for the evaluation pairing of $`t^*` with $`t`
({forward}`TauCeti.IsRootPlaneDecomposition.rootPairing`), with the coroots of the invariant metric.

* *Coroots.* For the vector $`a \in t` representing a real root $`\gamma` through $`B`, the coroot
  is $`\gamma^\vee = 2 a / B(a, a)` ({name}`LinearMap.BilinForm.coroot`), with
  $`\gamma(\gamma^\vee) = 2`. Coroots determine their roots, and the coroot of a reflected root is
  the reflected coroot ({name}`LinearMap.BilinForm.coroot_sub_smul`), because the reflections are
  isometries of $`B`.
* *Roots of nonzero root planes are real roots.* Let $`E'` be a nonzero root plane of $`t` with a
  nonzero root $`\gamma`. If $`\gamma` were neither $`\alpha_i` nor $`-\alpha_i`, then
  $`\gamma(H)^2 \ne \alpha_i(H)^2` for some $`H`, so $`E'` would be orthogonal to $`E_i`
  ({name}`TauCeti.IsRootPlane.le_orthogonal`); it is also orthogonal to $`t`. As $`t` and the planes
  span $`L`, a nonzero $`w \in E'` would have $`B(w, w) = 0`. Hence $`\gamma = \pm\alpha_i` for some
  $`i` ({forward}`TauCeti.IsRootPlaneDecomposition.exists_eq_or_eq_neg_of_isRootPlane`).
* *The roots are closed under the reflections.* The reflection of a real root in another is the root
  of a nonzero root plane ({name}`TauCeti.IsRootPlane.exists_isRootPlane_sub_smul`), so it is again
  a real root ({forward}`TauCeti.IsRootPlaneDecomposition.sub_smul_mem`).
* *Integrality.* The pairings $`\delta(\gamma^\vee)` are the Cartan integers, integers by
  {name}`TauCeti.IsRootPlane.exists_int_two_mul_apply_eq_mul`, so the root pairing is
  crystallographic ({forward}`TauCeti.IsRootPlaneDecomposition.isCrystallographic_rootPairing`).

The roots span the annihilator of the centre in $`t^*`
({forward}`TauCeti.IsRootPlaneDecomposition.rootSpan_rootPairing`), not all of $`t^*` when $`L` has
a centre, so this is a root pairing on $`(t^*, t)` and not a root system there. Reducedness, that
$`2\gamma` is never a root, needs an $`\mathfrak{sl}_2` argument in the complexification and is
proved in {module -checked}`TauCeti.Algebra.Lie.InvariantForm.RootPlane.Reduced`
({name (scope := "TauCeti.Algebra.Lie.InvariantForm.RootPlane.Reduced")}`TauCeti.IsRootPlaneDecomposition.isReduced_rootPairing`).

## Main definitions

* {forward}`TauCeti.IsRootPlaneDecomposition.rootPairing`: the root pairing of the real roots
  $`\pm\alpha_i` on $`(t^*, t)`.

## Main results

* {forward}`TauCeti.IsRootPlaneDecomposition.exists_eq_or_eq_neg_of_isRootPlane`: the root of a
  nonzero root plane with nonzero root is $`\pm\alpha_i` for some $`i`.
* {forward}`TauCeti.IsRootPlaneDecomposition.sub_smul_mem`: the real roots are closed under the root
  reflections.
* {forward}`TauCeti.IsRootPlaneDecomposition.isCrystallographic_rootPairing`: the root pairing is
  crystallographic.
* {forward}`TauCeti.IsRootPlaneDecomposition.rootSpan_rootPairing`: the roots span the forms on $`t`
  vanishing on its central elements.
* {forward}`TauCeti.IsRootPlaneDecomposition.coreflection_rootPairing_eq_reflection`: the
  coreflection of $`\pm\alpha_i` is the reflection along any $`c` with $`\alpha_i(c) = 2` that is
  orthogonal to $`\ker \alpha_i`.

## References

* T. Bröcker and T. tom Dieck, _Representations of Compact Lie Groups_, Graduate Texts in
  Mathematics 98, Springer, 1985, Chapter V, §2 (the roots of a compact Lie group form a root
  system).
-/

public section

open Module Set
open scoped Pointwise

/-! ### The real roots of a root-plane decomposition -/

namespace TauCeti.IsRootPlaneDecomposition

section Field

variable {K L ι : Type*} [Field K] [PartialOrder K] [LieRing L] [LieAlgebra K L]
  {B : LinearMap.BilinForm K L} {t : Submodule K L} {α : ι → Dual K t} {E : ι → Submodule K L}
  {J : ∀ i, Module.End K (E i)}

/-- *The root of every nonzero root plane is a real root $`\pm\alpha_i`.* Let {lean}`B` be an
invariant form with $`B(w, w) \ne 0` for $`w \ne 0`, and $`L = t + E_1 + \cdots + E_r` a root-plane
decomposition. If {lean}`E'` is a nonzero root plane of {lean}`t` with a nonzero root {lean}`γ`,
then {lean}`γ` is one of the roots $`\pm\alpha_i`. -/
theorem exists_eq_or_eq_neg_of_isRootPlane (hD : IsRootPlaneDecomposition B t α E J)
    (hB : B.lieInvariant L) (hBa : B.toQuadraticMap.Anisotropic) {γ : Dual K t}
    {E' : Submodule K L} {J' : Module.End K E'} (hE' : IsRootPlane B t γ E' J') (hE'0 : E' ≠ ⊥)
    (hγ : γ ≠ 0) : ∃ i, γ = α i ∨ γ = -α i := by
  by_contra! h
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE'0
  -- `B(·, w)` vanishes on `t` and on every plane, hence everywhere.
  have hle : t ⊔ ⨆ i, E i ≤ LinearMap.ker (B.flip w) := by
    refine sup_le (fun H hH ↦ ?_) (iSup_le fun i v hv ↦ ?_)
    · rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
      exact hE'.apply_eq_zero_of_forall_lie_eq_zero hB hγ
        (fun H' ↦ hD.lie_eq_zero H'.property hH) ⟨w, hw⟩
    · obtain ⟨H, hH⟩ : ∃ H, α i H ^ 2 ≠ γ H ^ 2 := by
        by_contra! hsq
        rcases Module.Dual.eq_or_eq_neg_of_forall_sq_eq fun H ↦ (hsq H).symm with h' | h'
        · exact (h i).1 h'
        · exact (h i).2 h'
      rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp
        ((hD.isRootPlane i).le_orthogonal hE' hB hH hw) v hv
  have hww : w ∈ LinearMap.ker (B.flip w) := hle (hD.sup_eq_top ▸ Submodule.mem_top)
  rw [LinearMap.mem_ker, LinearMap.BilinForm.flip_apply] at hww
  exact hw0 (hBa w hww)

/-- Each real root $`\pm\alpha_i` is the root of a nonzero root plane: $`E_i` with the rotation
$`\pm J_i`. -/
theorem exists_isRootPlane_of_mem (hD : IsRootPlaneDecomposition B t α E J)
    (hE : ∀ i, E i ≠ ⊥) {γ : Dual K t} (hγ : γ ∈ range α ∪ -range α) :
    ∃ (E' : Submodule K L) (J' : Module.End K E'), IsRootPlane B t γ E' J' ∧ E' ≠ ⊥ := by
  rcases hγ with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact ⟨E i, J i, hD.isRootPlane i, hE i⟩
  · rw [← neg_neg γ, ← hi]
    exact ⟨E i, -J i, (hD.isRootPlane i).neg, hE i⟩

/-- The root $`\alpha_i`, as an index of the real roots {lean}`range α ∪ -range α`. -/
def rootIndex (i : ι) : ↥(range α ∪ -range α) :=
  ⟨α i, Or.inl (mem_range_self i)⟩

omit [PartialOrder K] in
/-- The real root {lean}`(rootIndex i : ↥(range α ∪ -range α))` is $`\alpha_i`. -/
@[simp]
theorem coe_rootIndex (i : ι) : ((rootIndex i : ↥(range α ∪ -range α)) : Dual K t) = α i :=
  (rfl)

omit [PartialOrder K] in
/-- Every real root is $`\alpha_i` or $`-\alpha_i`. -/
theorem exists_coe_eq_or_eq_neg (γ : ↥(range α ∪ -range α)) :
    ∃ i, (γ : Dual K t) = α i ∨ (γ : Dual K t) = -α i := by
  rcases γ.property with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact ⟨i, Or.inl hi.symm⟩
  · exact ⟨i, Or.inr (by rw [hi, neg_neg])⟩

omit [PartialOrder K] in
/-- The real roots are nonzero when the roots $`\alpha_i` are. -/
private theorem ne_zero_of_mem (hα : ∀ i, α i ≠ 0) {γ : Dual K t} (hγ : γ ∈ range α ∪ -range α) :
    γ ≠ 0 := by
  rcases hγ with ⟨i, rfl⟩ | ⟨i, hi⟩
  · exact hα i
  · rintro rfl
    exact hα i (by simpa using hi)

end Field

variable {L ι : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  {B : LinearMap.BilinForm ℝ L} {t : Submodule ℝ L} {α : ι → Dual ℝ t} {E : ι → Submodule ℝ L}
  {J : ∀ i, Module.End ℝ (E i)}

/-- *The real roots are closed under the root reflections.* For a symmetric positive definite
invariant form and a root-plane decomposition with nonzero planes and nonzero roots, the reflection
$`s_\gamma(\delta) = \delta - \delta(\gamma^\vee) \gamma` of a real root {lean}`δ` in a real root
{lean}`γ` is again a real root. -/
theorem sub_smul_mem (hD : IsRootPlaneDecomposition B t α E J) (hBs : B.IsSymm)
    (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
    (hα : ∀ i, α i ≠ 0) [Finite ι] {γ δ : Dual ℝ t} (hγ : γ ∈ range α ∪ -range α)
    (hδ : δ ∈ range α ∪ -range α) :
    δ - δ (B.coroot (B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t) γ) • γ ∈
      range α ∪ -range α := by
  have hBt := B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t
  obtain ⟨Eγ, Jγ, hEγ, hEγ0⟩ := hD.exists_isRootPlane_of_mem hE hγ
  obtain ⟨Eδ, Jδ, hEδ, hEδ0⟩ := hD.exists_isRootPlane_of_mem hE hδ
  obtain ⟨a, ha⟩ := LinearMap.BilinForm.exists_forall_apply_eq hBt γ
  obtain ⟨E', J', hE', hE'0⟩ := hEγ.exists_isRootPlane_sub_smul hEδ hBs hBp hB
    (fun z hz ↦ hD.mem_of_forall_lie_eq_zero hα hz) hEγ0 hEδ0 ha
  have hne := LinearMap.BilinForm.sub_apply_coroot_smul_ne_zero (hB := hBt) (ne_zero_of_mem hα hγ)
    (ne_zero_of_mem hα hδ)
  rw [LinearMap.BilinForm.apply_coroot_eq_of_forall_apply_eq hBt ha, ha] at hne ⊢
  obtain ⟨i, hi | hi⟩ := hD.exists_eq_or_eq_neg_of_isRootPlane hB hBp.anisotropic hE' hE'0 hne
  · exact Or.inl ⟨i, hi.symm⟩
  · exact Or.inr ⟨i, by simp [hi]⟩

/-! ### The root pairing -/

/-- The coroot map on the real roots, as an embedding. -/
noncomputable def corootEmbedding (hBp : B.toQuadraticMap.PosDef) (hα : ∀ i, α i ≠ 0) :
    ↥(range α ∪ -range α) ↪ t where
  toFun γ := B.coroot (B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t) γ
  inj' γ δ h := Subtype.ext <|
    LinearMap.BilinForm.coroot_injOn (ne_zero_of_mem hα γ.property)
      (ne_zero_of_mem hα δ.property) h

@[simp]
theorem corootEmbedding_apply (hBp : B.toQuadraticMap.PosDef) (hα : ∀ i, α i ≠ 0)
    (γ : ↥(range α ∪ -range α)) :
    corootEmbedding hBp hα γ =
      B.coroot (B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t) γ :=
  (rfl)

/-- *The root pairing of a compact Lie algebra.* For a symmetric positive definite invariant form
{lean}`B` on a finite-dimensional real Lie algebra and a root-plane decomposition
$`L = t + E_1 + \cdots + E_r` with nonzero planes and nonzero roots, the root pairing indexed by the
real roots $`\pm\alpha_i`, on $`(t^*, t)` with the evaluation pairing, with roots $`\gamma` and
coroots $`\gamma^\vee = 2 a / B(a, a)` for the vector $`a \in t` representing $`\gamma`. -/
noncomputable def rootPairing [Finite ι] (hD : IsRootPlaneDecomposition B t α E J)
    (hBs : B.IsSymm) (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
    (hα : ∀ i, α i ≠ 0) : RootPairing ↥(range α ∪ -range α) ℝ (Dual ℝ t) t :=
  RootPairing.mk' LinearMap.id (Function.Embedding.subtype _) (corootEmbedding hBp hα)
    (fun γ ↦ LinearMap.BilinForm.apply_coroot
      (hB := (B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t))
      (ne_zero_of_mem hα γ.property))
    (by
      rintro γ - ⟨δ, rfl⟩
      exact ⟨⟨_, hD.sub_smul_mem hBs hBp hB hE hα γ.property δ.property⟩, by
        simp [preReflection_apply]⟩)
    (by
      rintro γ - ⟨δ, rfl⟩
      exact ⟨⟨_, hD.sub_smul_mem hBs hBp hB hE hα γ.property δ.property⟩, by
        simp [preReflection_apply, LinearMap.BilinForm.coroot_sub_smul hBs]⟩)

variable [Finite ι] (hD : IsRootPlaneDecomposition B t α E J) (hBs : B.IsSymm)
  (hBp : B.toQuadraticMap.PosDef) (hB : B.lieInvariant L) (hE : ∀ i, E i ≠ ⊥)
  (hα : ∀ i, α i ≠ 0)

@[simp]
theorem rootPairing_toLinearMap_apply (f : Dual ℝ t) (H : t) :
    (hD.rootPairing hBs hBp hB hE hα).toLinearMap f H = f H :=
  (rfl)

@[simp]
theorem rootPairing_root (γ : ↥(range α ∪ -range α)) :
    (hD.rootPairing hBs hBp hB hE hα).root γ = γ :=
  (rfl)

/-- On {lean}`t`, the weight space of the coroot pairing, the coroot functional of a real root
{lean}`γ` is evaluation of {lean}`γ`. -/
theorem rootPairing_flip_coroot'_apply (γ : ↥(range α ∪ -range α)) (X : t) :
    (hD.rootPairing hBs hBp hB hE hα).flip.coroot' γ X = (γ : Dual ℝ t) X :=
  (rfl)

@[simp]
theorem rootPairing_coroot (γ : ↥(range α ∪ -range α)) :
    (hD.rootPairing hBs hBp hB hE hα).coroot γ =
      B.coroot (B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t) γ :=
  (rfl)

/-- The pairing of the root {lean}`δ` with the coroot of {lean}`γ` is $`\delta(\gamma^\vee)`. -/
@[simp]
theorem rootPairing_pairing (δ γ : ↥(range α ∪ -range α)) :
    (hD.rootPairing hBs hBp hB hE hα).pairing δ γ =
      (δ : Dual ℝ t) (B.coroot (B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t) γ) :=
  (rfl)

/-- *The root pairing of a compact Lie algebra is crystallographic*: the pairings
$`\delta(\gamma^\vee)` are the Cartan integers $`2 B(a, b) / B(a, a)`, which are integers. -/
instance isCrystallographic_rootPairing :
    (hD.rootPairing hBs hBp hB hE hα).IsCrystallographic := by
  refine ⟨fun δ γ ↦ ?_⟩
  obtain ⟨Eγ, Jγ, hEγ, hEγ0⟩ := hD.exists_isRootPlane_of_mem hE γ.property
  obtain ⟨Eδ, Jδ, hEδ, hEδ0⟩ := hD.exists_isRootPlane_of_mem hE δ.property
  have hBt := B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t
  obtain ⟨a, ha⟩ := LinearMap.BilinForm.exists_forall_apply_eq hBt (γ : Dual ℝ t)
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_forall_apply_eq hBt (δ : Dual ℝ t)
  obtain ⟨n, hn⟩ := hEγ.exists_int_two_mul_apply_eq_mul hEδ hBs hBp hB
    (fun z hz ↦ hD.mem_of_forall_lie_eq_zero hα hz) hEγ0 hEδ0 ha hb
  have haa := LinearMap.BilinForm.apply_self_ne_zero_of_forall_apply_eq hBt
    (ne_zero_of_mem hα γ.property) ha
  refine ⟨n, ?_⟩
  rw [rootPairing_pairing,
    LinearMap.BilinForm.apply_coroot_eq_of_forall_apply_eq hBt ha, ← hb, hBs.eq b a,
    algebraMap_int_eq, eq_intCast]
  field_simp
  linarith

/-- *The roots span the annihilator of the centre.* The real roots span the forms on {lean}`t`
vanishing on the central elements of {lean}`t`. -/
theorem rootSpan_rootPairing :
    (hD.rootPairing hBs hBp hB hE hα).rootSpan ℝ =
      ((LieAlgebra.center ℝ L).toSubmodule.comap t.subtype).dualAnnihilator := by
  rw [← hD.span_range_eq_dualAnnihilator hE, RootPairing.rootSpan]
  have : range (hD.rootPairing hBs hBp hB hE hα).root = range α ∪ -range α := by
    ext γ
    simp only [rootPairing_root, mem_range, Subtype.exists, exists_prop, exists_eq_right]
  rw [this, Submodule.span_union, Submodule.span_neg, sup_idem]

/-- *The coreflections are the orthogonal reflections in the root hyperplanes.* If $`c \in t` has
$`\alpha_i(c) = 2` and is {lean}`B`-orthogonal to $`\ker \alpha_i`, then the coreflection
$`X \mapsto X - \gamma(X) \gamma^\vee` of the real root $`\gamma = \pm\alpha_i` is the reflection
$`X \mapsto X - \alpha_i(X) c`: such a {lean}`c` is the coroot of $`\alpha_i`. -/
theorem coreflection_rootPairing_eq_reflection {i : ι} {γ : ↥(range α ∪ -range α)}
    (hi : (γ : Dual ℝ t) = α i ∨ (γ : Dual ℝ t) = -α i) {c : t} (hc : α i c = 2)
    (hcB : ∀ X : t, α i X = 0 → B (X : L) c = 0) :
    ((hD.rootPairing hBs hBp hB hE hα).coreflection γ).toLinearMap =
      (Module.reflection hc).toLinearMap := by
  have hBt := B.anisotropic_toQuadraticMap_restrict hBp.anisotropic t
  have hcr : B.coroot hBt (α i) = c :=
    LinearMap.BilinForm.eq_of_apply_eq_of_forall_ker_orthogonal hBp.anisotropic
      ((LinearMap.BilinForm.apply_coroot (hα i)).trans hc.symm)
      (fun _ hX ↦ LinearMap.BilinForm.apply_coroot_eq_zero_of_apply_eq_zero hBs hX) hcB
  refine LinearMap.ext fun X ↦ ?_
  rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, Module.reflection_apply,
    RootPairing.coreflection_apply]
  rcases hi with hi | hi <;> simp [RootPairing.root', rootPairing_coroot, hi, hcr]

end TauCeti.IsRootPlaneDecomposition
