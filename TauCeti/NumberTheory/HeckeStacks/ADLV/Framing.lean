/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.NumberTheory.HeckeStacks.ADLV.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of framing for affine Deligne–Lusztig point loci

The point locus $`\operatorname{affineDeligneLusztigPoints}(\sigma, I, b, w)` depends on $`b` only
through its $`\sigma`-conjugacy class, up to left translation in $`H / I`. Since
$`(hg)^{-1} (h b \sigma(h)^{-1}) \sigma(hg) = g^{-1} b \sigma(g)`, left multiplication by $`h`
carries the locus for $`b` onto the locus for $`h b \sigma(h)^{-1}`.

## Main results

* {forward}`TauCeti.ADLV.affineDeligneLusztigPoints_twistedConj_eq_smul`: the locus for
  $`h b \sigma(h)^{-1}` is the left translate by $`h` of the locus for $`b`.
* {forward}`TauCeti.ADLV.twistedConjEquiv`: the resulting bijection $`gI \mapsto hgI` between the
  two loci.
* {forward}`TauCeti.ADLV.affineDeligneLusztigSubMulAction`: the $`\sigma`-centralizer of $`b`, the
  stabilizer of $`b` under twisted conjugation, preserves the locus for $`b`. For the loop group of
  a reductive group with Frobenius this is the action of $`J_b(F)` on $`X_w(b)`.
* {forward}`TauCeti.ADLV.exists_twistedConjugate_eq_of_nonempty`: if a homomorphism $`\kappa`
  intertwines $`\sigma` with $`\tau` and kills $`I`, then a nonempty locus forces $`\kappa b` and
  $`\kappa w` to be $`\tau`-twisted conjugate. For commutative targets this says that $`\kappa b`
  and $`\kappa w` have the same image in the $`\tau`-coinvariants; applied to the Kottwitz
  homomorphism it is the Kottwitz obstruction to nonemptiness.

## References

* \[He14\] X. He, _Geometric and homological properties of affine Deligne–Lusztig varieties_,
  Ann. of Math. 179 (2014), 367–404, §1.3 and the proof of Theorem 4.8.
* \[He21\] X. He, _Cordial elements and dimensions of affine Deligne–Lusztig varieties_,
  Forum Math. Pi 9 (2021), e9, §6.2.
-/

public section

open scoped Pointwise

namespace TauCeti.ADLV

variable {H : Type*} [Group H]

/-- Left multiplication by {lean}`h` sends the point locus for {lean}`b` into the locus for the
{lean}`σ`-conjugate {lean}`h * b * (σ h)⁻¹`, and only points of the locus for {lean}`b` land there.
-/
@[simp] theorem smul_mem_affineDeligneLusztigPoints_twistedConj_iff (σ : H →* H)
    (I : Subgroup H) (b w h : H) (q : H ⧸ I) :
    h • q ∈ affineDeligneLusztigPoints σ I (h * b * (σ h)⁻¹) w ↔
      q ∈ affineDeligneLusztigPoints σ I b w := by
  simp only [mem_affineDeligneLusztigPoints_iff]
  constructor
  · rintro ⟨g, hg, hq⟩
    refine ⟨h⁻¹ * g, ?_, ?_⟩
    · rwa [← σ.twistedConjugate_mul_left b h, mul_inv_cancel_left]
    · rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, hq, inv_smul_smul]
  · rintro ⟨g, hg, rfl⟩
    exact ⟨h * g, by rwa [σ.twistedConjugate_mul_left], rfl⟩

/-- The point locus for the {lean}`σ`-conjugate {lean}`h * b * (σ h)⁻¹` is the left translate by
{lean}`h` of the locus for {lean}`b`. -/
theorem affineDeligneLusztigPoints_twistedConj_eq_smul (σ : H →* H) (I : Subgroup H)
    (b w h : H) :
    affineDeligneLusztigPoints σ I (h * b * (σ h)⁻¹) w =
      h • affineDeligneLusztigPoints σ I b w := by
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem,
    ← smul_mem_affineDeligneLusztigPoints_twistedConj_iff σ I b w h, smul_inv_smul]

/-- Change of framing: left multiplication $`gI \mapsto hgI` identifies the point locus for
{lean}`b` with the locus for the {lean}`σ`-conjugate {lean}`h * b * (σ h)⁻¹`. -/
def twistedConjEquiv (σ : H →* H) (I : Subgroup H) (b w h : H) :
    affineDeligneLusztigPoints σ I b w ≃ affineDeligneLusztigPoints σ I (h * b * (σ h)⁻¹) w :=
  (MulAction.toPerm h).subtypeEquiv fun q =>
    (smul_mem_affineDeligneLusztigPoints_twistedConj_iff σ I b w h q).symm

@[simp] theorem coe_twistedConjEquiv_apply (σ : H →* H) (I : Subgroup H) (b w h : H)
    (q : affineDeligneLusztigPoints σ I b w) :
    (twistedConjEquiv σ I b w h q : H ⧸ I) = h • (q : H ⧸ I) :=
  (rfl)

@[simp] theorem coe_twistedConjEquiv_symm_apply (σ : H →* H) (I : Subgroup H) (b w h : H)
    (q : affineDeligneLusztigPoints σ I (h * b * (σ h)⁻¹) w) :
    ((twistedConjEquiv σ I b w h).symm q : H ⧸ I) = h⁻¹ • (q : H ⧸ I) :=
  (rfl)

/-- An element of the {lean}`σ`-centralizer of {lean}`b`, the stabilizer of {lean}`b` under twisted
conjugation, preserves the point locus for {lean}`b` under left multiplication. -/
theorem smul_mem_affineDeligneLusztigPoints_iff_of_mem_stabilizer {σ : H →* H}
    {I : Subgroup H} {b j : H} (hj : j ∈ @MulAction.stabilizer H H _ σ.twistedConjAction b)
    (w : H) (q : H ⧸ I) :
    j • q ∈ affineDeligneLusztigPoints σ I b w ↔ q ∈ affineDeligneLusztigPoints σ I b w := by
  rw [← smul_mem_affineDeligneLusztigPoints_twistedConj_iff σ I b w j q,
    (σ.mem_stabilizer_twistedConjAction_iff b j).1 hj]

/-- The point locus for {lean}`b`, as a set stable under the {lean}`σ`-centralizer of {lean}`b`
acting by left multiplication on $`H / I`. For the loop group of a reductive group with Frobenius
this is the action of $`J_b(F)` on the points of $`X_w(b)`. -/
def affineDeligneLusztigSubMulAction (σ : H →* H) (I : Subgroup H) (b w : H) :
    SubMulAction (@MulAction.stabilizer H H _ σ.twistedConjAction b) (H ⧸ I) where
  carrier := affineDeligneLusztigPoints σ I b w
  smul_mem' j _ hq :=
    (smul_mem_affineDeligneLusztigPoints_iff_of_mem_stabilizer j.property w _).2 hq

@[simp] theorem mem_affineDeligneLusztigSubMulAction_iff (σ : H →* H) (I : Subgroup H)
    (b w : H) (q : H ⧸ I) :
    q ∈ affineDeligneLusztigSubMulAction σ I b w ↔ q ∈ affineDeligneLusztigPoints σ I b w :=
  Iff.rfl

@[simp] theorem coe_affineDeligneLusztigSubMulAction (σ : H →* H) (I : Subgroup H) (b w : H) :
    (affineDeligneLusztigSubMulAction σ I b w : Set (H ⧸ I)) =
      affineDeligneLusztigPoints σ I b w :=
  (rfl)

/-- If a homomorphism {lean}`κ` intertwines {lean}`σ` with {lean}`τ` and kills {lean}`I`, then a
nonempty point locus forces {lean}`κ w` to be a {lean}`τ`-twisted conjugate of {lean}`κ b`. For a
commutative target this says that {lean}`κ b` and {lean}`κ w` agree in the {lean}`τ`-coinvariants;
for the Kottwitz homomorphism it is the Kottwitz obstruction to nonemptiness (\[He14, proof of
Theorem 4.8\]). -/
theorem exists_twistedConjugate_eq_of_nonempty {A : Type*} [Group A] {σ : H →* H}
    {τ : A →* A} {κ : H →* A} (hκ : κ.comp σ = τ.comp κ) {I : Subgroup H} (hI : I ≤ κ.ker)
    {b w : H} (hX : (affineDeligneLusztigPoints σ I b w).Nonempty) :
    ∃ a, τ.twistedConjugate (κ b) a = κ w := by
  obtain ⟨_, hq⟩ := hX
  obtain ⟨g, hg, -⟩ := mem_affineDeligneLusztigPoints_iff.mp hq
  obtain ⟨x, hx, y, hy, hxy⟩ := DoubleCoset.mem_doubleCoset.mp hg
  refine ⟨κ g, ?_⟩
  rw [← MonoidHom.map_twistedConjugate κ hκ, hxy]
  simp [(MonoidHom.mem_ker).mp (hI hx), (MonoidHom.mem_ker).mp (hI hy)]

end TauCeti.ADLV
