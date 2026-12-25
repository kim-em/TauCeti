/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.SiegelParabolic
-- `PadicInt.toZModPow` occurs in the statements of the `p`-adic specialization.
public import Mathlib.NumberTheory.Padics.RingHoms
-- `QuotientGroup.quotientKerEquivOfSurjective` gives the quotients `Γ₀ / Γ₁` and `Γ₀ / Γ`.
public import Mathlib.GroupTheory.QuotientGroup.Basic
-- Non-public, used only in the proofs: blocks of the identity and of entrywise images, the Levi
-- embedding used to lift the upper-left block, lifting invertible matrices along a local ring
-- hom, the kernel of entrywise reduction, and the locality of truncation modulo `p ^ m`.
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# The congruence level subgroups $`\Gamma_0`, $`\Gamma_1`, $`\Gamma` of the symplectic similitude
group

Write a similitude $`\gamma \in \operatorname{GSp}(l \oplus l, R)` in $`l \times l` blocks as
$`\gamma = \begin{pmatrix} A & B \\ C & D \end{pmatrix}`, with multiplier $`c(\gamma)`. For a ring
morphism $`f` from $`R` to $`S`, write $`f(\gamma)` for the reduction of $`\gamma` along $`f`
({name}`TauCeti.GSp.map` applied to $`l`, $`f` and $`\gamma`), applying $`f` entrywise. The
*congruence level subgroups* of $`\operatorname{GSp}(l \oplus l, R)` at $`f` are

* $`\Gamma(f) = \{\gamma : f(\gamma) = 1\}`, the kernel of reduction ({forward}`TauCeti.GSp.Gamma`);
* $`\Gamma_1(f) = \{\gamma : f(\gamma) = \begin{pmatrix} 1 & \ast \\ 0 & 1 \end{pmatrix}\}`
  ({forward}`TauCeti.GSp.Gamma1`);
* $`\Gamma_0(f) = \{\gamma : f(C) = 0 \text{ and } f(c(\gamma)) = 1\}`
  ({forward}`TauCeti.GSp.Gamma0`).

For $`R = \mathbb{Z}_p` and $`f` = {name}`PadicInt.toZModPow` $`m`, the reduction modulo $`p^m`,
these are Scholze's level groups $`\Gamma(p^m) \subseteq \Gamma_1(p^m) \subseteq \Gamma_0(p^m)` of
$`\operatorname{GSp}_{2g}(\mathbb{Z}_p)` (Scholze, Definition 3.1.1), with the similitude condition
$`c(\gamma) \equiv 1 \bmod p^m` in $`\Gamma_0(p^m)`. That condition is stronger than the printed
$`\det \gamma \equiv 1 \bmod p^m` in genus $`g > 1`, since $`\det \gamma = c(\gamma)^g`
({name}`TauCeti.GSp.det_eq_multiplier_pow`).

The block upper-triangular similitudes form the Siegel parabolic subgroup
({name}`TauCeti.GSp.siegelParabolic`), on which the upper-left block $`A` is a group morphism to
$`\operatorname{GL}` ({name}`TauCeti.GSp.upperLeftHom`). Its composite with reduction,
{forward}`TauCeti.GSp.Gamma0.upperLeftHom`, has kernel $`\Gamma_1(f)`, because a block
upper-triangular similitude satisfies $`A D^T = c \cdot 1`, so $`A = 1` and $`c = 1` force $`D = 1`.
Hence $`\Gamma_1(f)` is normal in $`\Gamma_0(f)`; when $`f` is surjective and reflects units, as
reduction modulo $`p^m` does for $`m \ge 1`, every invertible $`A` lifts to the Levi element
$`\operatorname{diag}(\tilde{A}, (\tilde{A}^{-1})^T)`, and

```
Γ₀(f) / Γ₁(f) ≃* GL l S        (TauCeti.GSp.Gamma0.quotientGamma1EquivGL).
```

The kernel $`\Gamma(f)` is normal in $`\operatorname{GSp}(l \oplus l, R)`. Reduction along $`f`
carries $`\Gamma_0(f)` into the *block upper-triangular similitudes of multiplier one* over $`S`
({name}`TauCeti.GSp.siegelParabolicSimilitudeOne`), and $`\Gamma_0(f)` is the full preimage of that
group ({forward}`TauCeti.GSp.Gamma0_eq_comap`); the kernel of this reduction is $`\Gamma(f)`. Such a
similitude has the form $`\begin{pmatrix} A & AT \\ 0 & (A^{-1})^T \end{pmatrix}` with $`T`
symmetric ({name}`TauCeti.GSp.exists_eq_blockUpperTriangularOf`), so when $`f` is surjective and
reflects units it lifts to the symplectic matrix
$`\begin{pmatrix} \tilde{A} & \tilde{A}T' \\ 0 & (\tilde{A}^{-1})^T \end{pmatrix}`, for a lift
{forward_lean}`Ã` of $`A` and a symmetric lift $`T'` of $`T`. Hence

```
Γ₀(f) / Γ(f) ≃* siegelParabolicSimilitudeOne l S    (TauCeti.GSp.Gamma0.quotientGammaEquiv).
```

The multiplier carries each of the three groups onto the kernel of $`R^x \to S^x`
({forward}`TauCeti.GSp.map_multiplier_Gamma0` and its companions), which for $`\mathbb{Z}_p` and
$`m \ge 1` is $`U_m = 1 + p^m \mathbb{Z}_p`; the Siegel cocharacter $`\operatorname{diag}(1, u)` of
a unit $`u \equiv 1` already lies in $`\Gamma(f)`. A factorization $`f' = g \circ f` gives
inclusions of level groups, which for $`\mathbb{Z}_p` is monotonicity in the depth $`m`; at depth
$`m = 0` all three groups are the whole group.

## Main definitions

* {forward}`TauCeti.GSp.Gamma`, {forward}`TauCeti.GSp.Gamma1`, {forward}`TauCeti.GSp.Gamma0`: the
  level subgroups.
* {forward}`TauCeti.GSp.Gamma0.upperLeftHom`: the upper-left block of the reduction, on
  $`\Gamma_0(f)`.
* {forward}`TauCeti.GSp.Gamma0.quotientGamma1EquivGL`: the isomorphism
  $`\Gamma_0(f) / \Gamma_1(f) \simeq_{*} \operatorname{GL}(l, S)`.
* {forward}`TauCeti.GSp.Gamma0.reduction`: the reduction of $`\Gamma_0(f)` to the block
  upper-triangular similitudes of multiplier one over $`S`
  ({name}`TauCeti.GSp.siegelParabolicSimilitudeOne`).
* {forward}`TauCeti.GSp.Gamma0.quotientGammaEquiv`: the isomorphism of $`\Gamma_0(f) / \Gamma(f)`
  with the block upper-triangular similitudes of multiplier one over $`S`;
  {forward}`TauCeti.GSp.Gamma0.quotientGammaEquivZModPow` is its specialization to reduction modulo
  $`p^m`.

## Main results

* {forward}`TauCeti.GSp.mem_Gamma_iff`, {forward}`TauCeti.GSp.mem_Gamma1_iff`,
  {forward}`TauCeti.GSp.mem_Gamma0_iff`: the congruence conditions;
  {forward}`TauCeti.GSp.mem_Gamma_iff_forall_sub_one_mem_ker` restates the first through the kernel
  of $`f`.
* {forward}`TauCeti.GSp.Gamma_le_Gamma1`, {forward}`TauCeti.GSp.Gamma1_le_Gamma0`:
  $`\Gamma(f) \subseteq \Gamma_1(f) \subseteq \Gamma_0(f)`.
* {forward}`TauCeti.GSp.Gamma.normal`, {forward}`TauCeti.GSp.Gamma0.normal_Gamma1`: the two
  normalities.
* {forward}`TauCeti.GSp.Gamma0.mem_ker_upperLeftHom_iff`: the kernel of the upper-left block on
  $`\Gamma_0(f)` consists of the elements whose reduction has upper-left block $`1`.
* {forward}`TauCeti.GSp.Gamma0.ker_upperLeftHom`: the kernel of the upper-left block on
  $`\Gamma_0(f)` is $`\Gamma_1(f)`.
* {forward}`TauCeti.GSp.Gamma0_eq_comap`: $`\Gamma_0(f)` is the preimage of the block
  upper-triangular similitudes of multiplier one.
* {forward}`TauCeti.GSp.Gamma0.ker_reduction`, {forward}`TauCeti.GSp.Gamma0.reduction_surjective`:
  the reduction of $`\Gamma_0(f)` has kernel $`\Gamma(f)`, and is surjective when $`f` is surjective
  and reflects units.
* {forward}`TauCeti.GSp.map_multiplier_Gamma`, {forward}`TauCeti.GSp.map_multiplier_Gamma1`,
  {forward}`TauCeti.GSp.map_multiplier_Gamma0`: the multiplier images.
* {forward}`TauCeti.GSp.Gamma_toZModPow_le`, {forward}`TauCeti.GSp.Gamma1_toZModPow_le`,
  {forward}`TauCeti.GSp.Gamma0_toZModPow_le`: the $`p`-adic level groups shrink as the depth grows.

## References

* P. Scholze, _On torsion in the cohomology of locally symmetric varieties_, Ann. of Math. 182
  (2015), §3.1, Definition 3.1.1 and the sentences after it.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

universe u v

variable {l : Type*} [DecidableEq l] [Fintype l]

/-! ### The level subgroups -/

variable (l) {R : Type u} [CommRing R] {S : Type v} [CommRing S]

/-- The *principal congruence subgroup* $`\Gamma(f)`: the kernel of reduction along {lean}`f`. For
$`f` = {name}`PadicInt.toZModPow` $`m` this is
$`\Gamma(p^m) = \{\gamma : \gamma \equiv 1 \bmod p^m\}`. -/
def Gamma (f : R →+* S) : Subgroup (GSp l R) :=
  (map l f).ker

variable {l}

/-- Membership in $`\Gamma(f)`: the reduction is the identity matrix. -/
@[simp]
theorem mem_Gamma_iff {f : R →+* S} {M : GSp l R} :
    M ∈ Gamma l f ↔ ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).map f = 1 := by
  simp [Gamma, ← Subtype.coe_inj, Units.ext_iff]

/-- Membership in $`\Gamma(f)` depends only on the kernel of {lean}`f`: every entry of $`\gamma - 1`
lies in it. -/
theorem mem_Gamma_iff_forall_sub_one_mem_ker {f : R →+* S} {M : GSp l R} :
    M ∈ Gamma l f ↔
      ∀ i j, (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) - 1) i j ∈ RingHom.ker f := by
  rw [mem_Gamma_iff, ← Matrix.GeneralLinearGroup.mem_ker_map_iff, MonoidHom.mem_ker,
    Units.ext_iff]
  simp

/-- $`\Gamma(f)` is normal, as a kernel. -/
instance Gamma.normal (f : R →+* S) : (Gamma l f).Normal :=
  MonoidHom.normal_ker _

/-- Over a zero target ring, such as {forward_lean}`ZMod (p ^ 0)`, $`\Gamma(f)` is the whole group.
-/
theorem Gamma_eq_top_of_subsingleton [Subsingleton S] (f : R →+* S) : Gamma l f = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ Subsingleton.elim _ _

/-- A factorization $`f' = g \circ f` gives $`\Gamma(f) \subseteq \Gamma(f')`. -/
theorem Gamma_le_of_comp {T : Type*} [CommRing T] {f : R →+* S} {f' : R →+* T} (g : S →+* T)
    (h : g.comp f = f') : Gamma l f ≤ Gamma l f' := by
  intro M hM
  rw [Gamma, MonoidHom.mem_ker] at hM ⊢
  rw [← h, map_comp, MonoidHom.comp_apply, hM, map_one]

section Level

variable [Nonempty l]

variable (l) in
/-- The *congruence subgroup* $`\Gamma_0(f)`: the similitudes whose reduction along {lean}`f` is
block upper-triangular with multiplier $`1`. For $`f` = {name}`PadicInt.toZModPow` $`m` this is
$`\Gamma_0(p^m) = \{\gamma : \gamma \equiv \begin{pmatrix} \ast & \ast \\ 0 & \ast \end{pmatrix} \bmod p^m \text{ and } c(\gamma) \equiv 1 \bmod p^m\}`,
Scholze's $`\Gamma_0(p^m)` (Definition 3.1.1) with the similitude condition
$`c(\gamma) \equiv 1 \bmod p^m` in place of the printed $`\det \gamma \equiv 1 \bmod p^m`.
-/
noncomputable def Gamma0 (f : R →+* S) : Subgroup (GSp l R) :=
  (siegelParabolic l S).comap (map l f) ⊓ ((Units.map (f : R →* S)).comp (multiplier l R)).ker

/-- Membership in $`\Gamma_0(f)`: the reduction has vanishing lower-left block and the multiplier
reduces to $`1`. -/
@[simp]
theorem mem_Gamma0_iff {f : R →+* S} {M : GSp l R} :
    M ∈ Gamma0 l f ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁.map f = 0 ∧
        f (multiplier l R M : R) = 1 := by
  simp [Gamma0, Units.ext_iff]

/-- The reduction of an element of $`\Gamma_0(f)` lies in the Siegel parabolic over {lean}`S`. -/
private theorem map_mem_siegelParabolic {f : R →+* S} {M : GSp l R} (hM : M ∈ Gamma0 l f) :
    map l f M ∈ siegelParabolic l S :=
  (Subgroup.mem_inf.1 hM).left

namespace Gamma0

variable (l) in
/-- The *upper-left block of the reduction* on $`\Gamma_0(f)`: $`\gamma \mapsto f(A)`, a group
morphism to {lean}`GL l S`. Its kernel is $`\Gamma_1(f)`
({forward}`TauCeti.GSp.Gamma0.ker_upperLeftHom`). -/
noncomputable def upperLeftHom (f : R →+* S) : Gamma0 l f →* GL l S :=
  (GSp.upperLeftHom l S).comp
    (((map l f).comp (Gamma0 l f).subtype).codRestrict (siegelParabolic l S)
      fun M ↦ map_mem_siegelParabolic M.property)

/-- The upper-left block of the reduction of $`\gamma \in \Gamma_0(f)`. -/
@[simp]
theorem coe_upperLeftHom (f : R →+* S) (M : Gamma0 l f) :
    (upperLeftHom l f M : Matrix l l S) =
      ((M : GSp l R) : GL (l ⊕ l) R).val.toBlocks₁₁.map f := by
  simp [upperLeftHom]

/-- $`\gamma \in \Gamma_0(f)` lies in the kernel of the upper-left block of the reduction exactly
when that block is the identity. -/
theorem mem_ker_upperLeftHom_iff {f : R →+* S} {M : Gamma0 l f} :
    M ∈ (upperLeftHom l f).ker ↔
      ((M : GSp l R) : GL (l ⊕ l) R).val.toBlocks₁₁.map f = 1 := by
  rw [MonoidHom.mem_ker, Units.ext_iff, coe_upperLeftHom, Units.val_one]

end Gamma0

variable (l) in
/-- The *congruence subgroup* $`\Gamma_1(f)`: the similitudes whose reduction along {lean}`f` has
the form $`\begin{pmatrix} 1 & \ast \\ 0 & 1 \end{pmatrix}` ({forward}`TauCeti.GSp.mem_Gamma1_iff`),
defined as the kernel of the upper-left block of the reduction on $`\Gamma_0(f)`. For $`f` =
{name}`PadicInt.toZModPow` $`m` this is
$`\Gamma_1(p^m) = \{\gamma : \gamma \equiv \begin{pmatrix} 1 & \ast \\ 0 & 1 \end{pmatrix} \bmod p^m\}`.
-/
noncomputable def Gamma1 (f : R →+* S) : Subgroup (GSp l R) :=
  (Gamma0.upperLeftHom l f).ker.map (Gamma0 l f).subtype

/-- $`\Gamma_1(f) \subseteq \Gamma_0(f)`. -/
theorem Gamma1_le_Gamma0 (f : R →+* S) : Gamma1 l f ≤ Gamma0 l f := by
  rintro _ ⟨M, -, rfl⟩
  exact M.property

/-- *Membership in $`\Gamma_1(f)`*: the reduction is
$`\begin{pmatrix} 1 & \ast \\ 0 & 1 \end{pmatrix}`. -/
@[simp]
theorem mem_Gamma1_iff {f : R →+* S} {M : GSp l R} :
    M ∈ Gamma1 l f ↔
      ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁.map f = 1 ∧
        ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁.map f = 0 ∧
          ((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂.map f = 1 := by
  have hAD (N : GSp l R)
      (h : ((N : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₁.map f = 0) :
      ((N : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₁₁.map f *
          (((N : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R).toBlocks₂₂.map f)ᵀ =
        f (multiplier l R N : R) • 1 := by
    simpa using toBlocks₁₁_mul_transpose_toBlocks₂₂_of_toBlocks₂₁_eq_zero (M := map l f N)
      (by simpa using h)
  constructor
  · rintro ⟨M, hM, rfl⟩
    have h₁₁ := Gamma0.mem_ker_upperLeftHom_iff.1 hM
    obtain ⟨h₂₁, hc⟩ := mem_Gamma0_iff.1 M.property
    refine ⟨h₁₁, h₂₁, ?_⟩
    have := hAD M h₂₁
    rw [h₁₁, Matrix.one_mul, hc, one_smul] at this
    simpa using congrArg Matrix.transpose this
  · rintro ⟨h₁₁, h₂₁, h₂₂⟩
    have hc : f (multiplier l R M : R) = 1 := by
      have := hAD M h₂₁
      rw [h₁₁, h₂₂, transpose_one, Matrix.one_mul] at this
      exact scalar_inj.1 (by simpa [smul_one_eq_diagonal] using this.symm)
    exact ⟨⟨M, mem_Gamma0_iff.2 ⟨h₂₁, hc⟩⟩, Gamma0.mem_ker_upperLeftHom_iff.2 h₁₁, rfl⟩

/-- $`\Gamma(f) \subseteq \Gamma_1(f)`. -/
theorem Gamma_le_Gamma1 (f : R →+* S) : Gamma l f ≤ Gamma1 l f := by
  intro M hM
  rw [mem_Gamma_iff] at hM
  simp only [mem_Gamma1_iff, ← toBlocks₁₁_map, ← toBlocks₂₁_map, ← toBlocks₂₂_map, hM]
  exact ⟨toBlocks₁₁_one, toBlocks₂₁_one, toBlocks₂₂_one⟩

namespace Gamma0

/-- *The kernel of the upper-left block of the reduction on $`\Gamma_0(f)` is $`\Gamma_1(f)`.* -/
theorem ker_upperLeftHom (f : R →+* S) :
    (upperLeftHom l f).ker = (Gamma1 l f).subgroupOf (Gamma0 l f) := by
  exact (Subgroup.comap_map_eq_self_of_injective (Gamma0 l f).subtype_injective _).symm

/-- *$`\Gamma_1(f)` is normal in $`\Gamma_0(f)`.* -/
instance normal_Gamma1 (f : R →+* S) : ((Gamma1 l f).subgroupOf (Gamma0 l f)).Normal := by
  rw [← ker_upperLeftHom]
  exact MonoidHom.normal_ker _

/-- When {lean}`f` is surjective and reflects units, the upper-left block of the reduction is
surjective on $`\Gamma_0(f)`: every element of {lean}`GL l S` is the upper-left block of the
reduction of some $`\gamma \in \Gamma_0(f)`. -/
theorem upperLeftHom_surjective {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (upperLeftHom l f) := by
  intro A
  obtain ⟨B, rfl⟩ := Matrix.GeneralLinearGroup.map_surjective _ hf A
  set L : GSp l R :=
    ⟨GLSymplectic.leviHom B, GLSymplectic_le_GSp l R (GLSymplectic.leviHom B).property⟩
  have hL : ((L : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (B : Matrix l l R) 0 0 ((B⁻¹ : GL l R) : Matrix l l R)ᵀ :=
    GLSymplectic.coe_leviHom B
  have hc : multiplier l R L = 1 := (mem_GLSymplectic_iff L).1 (GLSymplectic.leviHom B).property
  have hL0 : L ∈ Gamma0 l f := by
    rw [mem_Gamma0_iff, hL, hc, Units.val_one, map_one, toBlocks_fromBlocks₂₁]
    simp
  refine ⟨⟨L, hL0⟩, Units.ext ?_⟩
  rw [coe_upperLeftHom, Matrix.GeneralLinearGroup.val_map_apply, hL, toBlocks_fromBlocks₁₁]

variable (l) in
/-- *$`\Gamma_0(f) / \Gamma_1(f) \simeq_{*} \operatorname{GL}(l, S)`* through the upper-left block
of the reduction, when {lean}`f` is surjective and reflects units. For reduction modulo $`p^m` with
$`m \ge 1` this is $`\Gamma_0(p^m) / \Gamma_1(p^m) \simeq_{*} \operatorname{GL}_g(\mathbb{Z}/p^m)`.
-/
noncomputable def quotientGamma1EquivGL {f : R →+* S} [IsLocalHom f]
    (hf : Function.Surjective f) : Gamma0 l f ⧸ (Gamma1 l f).subgroupOf (Gamma0 l f) ≃* GL l S :=
  (QuotientGroup.quotientMulEquivOfEq (ker_upperLeftHom f).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (upperLeftHom_surjective hf))

/-- The isomorphism $`\Gamma_0(f) / \Gamma_1(f) \simeq_{*} \operatorname{GL}(l, S)` sends the class
of $`\gamma` to the upper-left block of its reduction. -/
@[simp]
theorem quotientGamma1EquivGL_mk {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f)
    (M : Gamma0 l f) :
    quotientGamma1EquivGL l hf (QuotientGroup.mk M) = upperLeftHom l f M := by
  rw [quotientGamma1EquivGL, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]

end Gamma0

/-- $`\Gamma(f) \subseteq \Gamma_0(f)`. -/
theorem Gamma_le_Gamma0 (f : R →+* S) : Gamma l f ≤ Gamma0 l f :=
  (Gamma_le_Gamma1 f).trans (Gamma1_le_Gamma0 f)

/-- Over a zero target ring, $`\Gamma_1(f)` is the whole group. -/
theorem Gamma1_eq_top_of_subsingleton [Subsingleton S] (f : R →+* S) : Gamma1 l f = ⊤ :=
  eq_top_iff.2 <| (Gamma_eq_top_of_subsingleton f).ge.trans (Gamma_le_Gamma1 f)

/-- Over a zero target ring, $`\Gamma_0(f)` is the whole group. -/
theorem Gamma0_eq_top_of_subsingleton [Subsingleton S] (f : R →+* S) : Gamma0 l f = ⊤ :=
  eq_top_iff.2 <| (Gamma_eq_top_of_subsingleton f).ge.trans (Gamma_le_Gamma0 f)

/-- A factorization $`f' = g \circ f` gives $`\Gamma_0(f) \subseteq \Gamma_0(f')`. -/
theorem Gamma0_le_of_comp {T : Type*} [CommRing T] {f : R →+* S} {f' : R →+* T} (g : S →+* T)
    (h : g.comp f = f') : Gamma0 l f ≤ Gamma0 l f' := by
  intro M hM
  rw [mem_Gamma0_iff] at hM ⊢
  obtain ⟨h₂₁, hc⟩ := hM
  subst h
  simp [← Matrix.map_map, h₂₁, hc]

/-- A factorization $`f' = g \circ f` gives $`\Gamma_1(f) \subseteq \Gamma_1(f')`. -/
theorem Gamma1_le_of_comp {T : Type*} [CommRing T] {f : R →+* S} {f' : R →+* T} (g : S →+* T)
    (h : g.comp f = f') : Gamma1 l f ≤ Gamma1 l f' := by
  intro M hM
  rw [mem_Gamma1_iff] at hM ⊢
  obtain ⟨h₁₁, h₂₁, h₂₂⟩ := hM
  subst h
  simp [← Matrix.map_map, h₁₁, h₂₁, h₂₂]

/-! ### The quotient $`\Gamma_0(f) / \Gamma(f)` -/

/-- *$`\Gamma_0(f)` is the preimage of the block upper-triangular similitudes of multiplier one*:
$`\gamma \in \Gamma_0(f)` exactly when its reduction along {lean}`f` is block upper-triangular with
multiplier $`1`. -/
theorem Gamma0_eq_comap (f : R →+* S) :
    Gamma0 l f = (siegelParabolicSimilitudeOne l S).comap (map l f) := by
  ext M
  simp [Units.ext_iff, ← toBlocks₂₁_map]

namespace Gamma0

variable (l) in
/-- The *reduction of $`\Gamma_0(f)`* along {lean}`f`, as a group morphism to the block
upper-triangular similitudes of multiplier one over {lean}`S`
({name}`TauCeti.GSp.siegelParabolicSimilitudeOne`). Its kernel is $`\Gamma(f)`
({forward}`TauCeti.GSp.Gamma0.ker_reduction`), and it is surjective when {lean}`f` is surjective and
reflects units ({forward}`TauCeti.GSp.Gamma0.reduction_surjective`). -/
noncomputable def reduction (f : R →+* S) :
    Gamma0 l f →* siegelParabolicSimilitudeOne l S :=
  ((map l f).domRestrict (Gamma0 l f)).codRestrict _ fun M ↦ (Gamma0_eq_comap f).le M.property

/-- The reduction of $`\gamma \in \Gamma_0(f)` is the image of $`\gamma` along {lean}`f`. -/
@[simp]
theorem coe_reduction (f : R →+* S) (M : Gamma0 l f) :
    (reduction l f M : GSp l S) = map l f M :=
  (rfl)

/-- *The kernel of the reduction of $`\Gamma_0(f)` is $`\Gamma(f)`.* -/
theorem ker_reduction (f : R →+* S) :
    (reduction l f).ker = (Gamma l f).subgroupOf (Gamma0 l f) :=
  (MonoidHom.ker_codRestrict _ _ _).trans (MonoidHom.ker_domRestrict _ _)

/-- *Block upper-triangular similitudes with multiplier $`1` lift to $`\Gamma_0(f)`*: when {lean}`f`
is surjective and reflects units, the reduction of $`\Gamma_0(f)` along {lean}`f` is surjective. -/
theorem reduction_surjective {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f) :
    Function.Surjective (reduction l f) := by
  rintro ⟨N, hN⟩
  -- Write `N` as `(A, A T; 0 (A⁻¹)ᵀ)` with `T` symmetric, and lift `A` to `A'` and `T` entrywise
  -- to the symmetric matrix `T'`.
  obtain ⟨A, T, hT, hNT⟩ := exists_eq_blockUpperTriangularOf hN
  obtain ⟨A', hA'⟩ := Matrix.GeneralLinearGroup.map_surjective _ hf A
  set T' := T.map (Function.surjInv hf) with hT'
  have hT'f : T'.map f = T := by
    ext i j
    simp [hT', Function.surjInv_eq hf]
  have hsymm : T'.IsSymm := by rw [hT']; exact hT.map _
  have hlift : map l f (blockUpperTriangularOf l R A' T' hsymm) = (N : GSp l S) := by
    rw [map_blockUpperTriangularOf]
    simp only [hT'f, hA']
    exact hNT.symm
  exact ⟨⟨blockUpperTriangularOf l R A' T' hsymm,
    (Gamma0_eq_comap f).ge (by rw [Subgroup.mem_comap, hlift]; exact hN)⟩, Subtype.ext hlift⟩

variable (l) in
/-- *$`\Gamma_0(f) / \Gamma(f)` is the group of block upper-triangular similitudes of multiplier
one*: when {lean}`f` is surjective and reflects units, reduction along {lean}`f` identifies
$`\Gamma_0(f) / \Gamma(f)` with the block upper-triangular similitudes of multiplier one over
{lean}`S` ({name}`TauCeti.GSp.siegelParabolicSimilitudeOne`). -/
noncomputable def quotientGammaEquiv {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f) :
    Gamma0 l f ⧸ (Gamma l f).subgroupOf (Gamma0 l f) ≃* siegelParabolicSimilitudeOne l S :=
  (QuotientGroup.quotientMulEquivOfEq (ker_reduction f).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (reduction_surjective hf))

/-- The isomorphism $`\Gamma_0(f) / \Gamma(f) \simeq_{*}` (the block upper-triangular similitudes of
multiplier one over {lean}`S`) sends the class of $`\gamma` to its reduction. -/
@[simp]
theorem quotientGammaEquiv_mk {f : R →+* S} [IsLocalHom f] (hf : Function.Surjective f)
    (M : Gamma0 l f) :
    quotientGammaEquiv l hf (QuotientGroup.mk M) = reduction l f M := by
  rw [quotientGammaEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk,
    QuotientGroup.quotientKerEquivOfSurjective,
    QuotientGroup.quotientKerEquivOfRightInverse_apply, QuotientGroup.kerLift_mk]

end Gamma0

/-! ### Multiplier images -/

omit [Nonempty l] in
/-- The Siegel cocharacter of a unit reducing to $`1` lies in $`\Gamma(f)`. -/
theorem siegelCocharacter_mem_Gamma {f : R →+* S} {u : Rˣ}
    (hu : u ∈ (Units.map (f : R →* S)).ker) : siegelCocharacter l R u ∈ Gamma l f := by
  rw [Gamma, MonoidHom.mem_ker, map_siegelCocharacter, MonoidHom.mem_ker.1 hu, map_one]

/-- The multiplier carries $`\Gamma_0(f)` into the kernel of $`R^x \to S^x`. -/
private theorem map_multiplier_Gamma0_le (f : R →+* S) :
    (Gamma0 l f).map (multiplier l R) ≤ (Units.map (f : R →* S)).ker := by
  rintro _ ⟨M, hM, rfl⟩
  rw [MonoidHom.mem_ker, Units.ext_iff]
  exact (mem_Gamma0_iff.1 hM).right

/-- The kernel of $`R^x \to S^x` is contained in the multiplier image of $`\Gamma(f)`. -/
private theorem ker_le_map_multiplier_Gamma (f : R →+* S) :
    (Units.map (f : R →* S)).ker ≤ (Gamma l f).map (multiplier l R) :=
  fun u hu ↦ ⟨_, siegelCocharacter_mem_Gamma hu, multiplier_siegelCocharacter u⟩

/-- *The multiplier image of $`\Gamma_0(f)`* is the kernel of $`R^x \to S^x`; for reduction modulo
$`p^m` with $`m \ge 1` this is $`U_m = 1 + p^m \mathbb{Z}_p`. -/
theorem map_multiplier_Gamma0 (f : R →+* S) :
    (Gamma0 l f).map (multiplier l R) = (Units.map (f : R →* S)).ker :=
  le_antisymm (map_multiplier_Gamma0_le f)
    ((ker_le_map_multiplier_Gamma f).trans (Subgroup.map_mono (Gamma_le_Gamma0 f)))

/-- The multiplier image of $`\Gamma_1(f)` is the kernel of $`R^x \to S^x`. -/
theorem map_multiplier_Gamma1 (f : R →+* S) :
    (Gamma1 l f).map (multiplier l R) = (Units.map (f : R →* S)).ker :=
  le_antisymm ((Subgroup.map_mono (Gamma1_le_Gamma0 f)).trans (map_multiplier_Gamma0_le f))
    ((ker_le_map_multiplier_Gamma f).trans (Subgroup.map_mono (Gamma_le_Gamma1 f)))

/-- The multiplier image of $`\Gamma(f)` is the kernel of $`R^x \to S^x`. -/
theorem map_multiplier_Gamma (f : R →+* S) :
    (Gamma l f).map (multiplier l R) = (Units.map (f : R →* S)).ker :=
  le_antisymm ((Subgroup.map_mono (Gamma_le_Gamma0 f)).trans (map_multiplier_Gamma0_le f))
    (ker_le_map_multiplier_Gamma f)

end Level

/-! ### The $`p`-adic level groups -/

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- $`\Gamma(p^n) \subseteq \Gamma(p^m)` for $`m \le n`. -/
theorem Gamma_toZModPow_le {m n : ℕ} (h : m ≤ n) :
    Gamma l (PadicInt.toZModPow (p := p) n) ≤ Gamma l (PadicInt.toZModPow (p := p) m) :=
  Gamma_le_of_comp _ (PadicInt.zmod_cast_comp_toZModPow m n h)

/-- At depth zero, $`\Gamma(p^0)` is the whole group. -/
theorem Gamma_toZModPow_zero : Gamma l (PadicInt.toZModPow (p := p) 0) = ⊤ :=
  haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  Gamma_eq_top_of_subsingleton _

variable [Nonempty l]

/-- $`\Gamma_1(p^n) \subseteq \Gamma_1(p^m)` for $`m \le n`. -/
theorem Gamma1_toZModPow_le {m n : ℕ} (h : m ≤ n) :
    Gamma1 l (PadicInt.toZModPow (p := p) n) ≤ Gamma1 l (PadicInt.toZModPow (p := p) m) :=
  Gamma1_le_of_comp _ (PadicInt.zmod_cast_comp_toZModPow m n h)

/-- $`\Gamma_0(p^n) \subseteq \Gamma_0(p^m)` for $`m \le n`. -/
theorem Gamma0_toZModPow_le {m n : ℕ} (h : m ≤ n) :
    Gamma0 l (PadicInt.toZModPow (p := p) n) ≤ Gamma0 l (PadicInt.toZModPow (p := p) m) :=
  Gamma0_le_of_comp _ (PadicInt.zmod_cast_comp_toZModPow m n h)

/-- At depth zero, $`\Gamma_1(p^0)` is the whole group. -/
theorem Gamma1_toZModPow_zero : Gamma1 l (PadicInt.toZModPow (p := p) 0) = ⊤ :=
  haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  Gamma1_eq_top_of_subsingleton _

/-- At depth zero, $`\Gamma_0(p^0)` is the whole group. -/
theorem Gamma0_toZModPow_zero : Gamma0 l (PadicInt.toZModPow (p := p) 0) = ⊤ :=
  haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  Gamma0_eq_top_of_subsingleton _

variable (l p) in
/-- *$`\Gamma_0(p^m) / \Gamma_1(p^m) \simeq_{*} \operatorname{GL}_g(\mathbb{Z}/p^m)`* for
$`m \ge 1`, through the upper-left block modulo $`p^m`. -/
noncomputable def Gamma0.quotientGamma1EquivGLZModPow (m : ℕ) [NeZero m] :
    Gamma0 l (PadicInt.toZModPow (p := p) m) ⧸
        (Gamma1 l (PadicInt.toZModPow (p := p) m)).subgroupOf
          (Gamma0 l (PadicInt.toZModPow (p := p) m)) ≃*
      GL l (ZMod (p ^ m)) :=
  Gamma0.quotientGamma1EquivGL l (ZMod.ringHom_surjective _)

/-- The isomorphism $`\Gamma_0(p^m) / \Gamma_1(p^m) \simeq_{*} \operatorname{GL}_g(\mathbb{Z}/p^m)`
sends the class of $`\gamma` to the upper-left block of $`\gamma` modulo $`p^m`. -/
@[simp]
theorem Gamma0.quotientGamma1EquivGLZModPow_mk (m : ℕ) [NeZero m]
    (M : Gamma0 l (PadicInt.toZModPow (p := p) m)) :
    Gamma0.quotientGamma1EquivGLZModPow l p m (QuotientGroup.mk M) =
      Gamma0.upperLeftHom l (PadicInt.toZModPow m) M :=
  Gamma0.quotientGamma1EquivGL_mk _ M

variable (l p) in
/-- *$`\Gamma_0(p^m) / \Gamma(p^m)` is the group of block upper-triangular similitudes of multiplier
one of $`\operatorname{GSp}_{2g}(\mathbb{Z}/p^m)`* for $`m \ge 1`: reduction modulo $`p^m`
identifies it with the block upper-triangular similitudes over $`\mathbb{Z}/p^m` with multiplier
$`1`. -/
noncomputable def Gamma0.quotientGammaEquivZModPow (m : ℕ) [NeZero m] :
    Gamma0 l (PadicInt.toZModPow (p := p) m) ⧸
        (Gamma l (PadicInt.toZModPow (p := p) m)).subgroupOf
          (Gamma0 l (PadicInt.toZModPow (p := p) m)) ≃*
      siegelParabolicSimilitudeOne l (ZMod (p ^ m)) :=
  Gamma0.quotientGammaEquiv l (ZMod.ringHom_surjective _)

/-- The isomorphism $`\Gamma_0(p^m) / \Gamma(p^m) \simeq_{*}` (the block upper-triangular
similitudes of multiplier one over $`\mathbb{Z}/p^m`) sends the class of $`\gamma` to $`\gamma`
modulo $`p^m`. -/
@[simp]
theorem Gamma0.quotientGammaEquivZModPow_mk (m : ℕ) [NeZero m]
    (M : Gamma0 l (PadicInt.toZModPow (p := p) m)) :
    Gamma0.quotientGammaEquivZModPow l p m (QuotientGroup.mk M) =
      Gamma0.reduction l (PadicInt.toZModPow m) M :=
  Gamma0.quotientGammaEquiv_mk _ M

end Padic

end GSp

end TauCeti
