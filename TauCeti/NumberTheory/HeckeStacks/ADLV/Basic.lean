/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.TwistedConj
import scripts.DocRoles

set_option doc.verso true

/-!
# Affine Deligne–Lusztig point loci

For a group endomorphism $`\sigma`, the twisted conjugate of $`b` by $`g` is
$`g^{-1} \cdot b \cdot \sigma(g)`. The locus
{forward (full := TauCeti.ADLV.affineDeligneLusztigPoints)}`affineDeligneLusztigPoints` is the set
of left cosets $`gI` in $`H / I` admitting a representative with
$`g^{-1} \cdot b \cdot \sigma(g) \in IwI`; the subgroup $`I` need not be normal. For a loop group
with Frobenius and an Iwahori subgroup, this describes the points of the affine Deligne–Lusztig
variety $`X_w(b)` (\[He14\], \[He21\]).

If $`\sigma` maps $`I` into itself,
{forward (full := TauCeti.ADLV.mk_mem_affineDeligneLusztigPoints_iff)}`mk_mem_affineDeligneLusztigPoints_iff`
shows that any representative can be used. The locus depends only on the double coset $`IwI`, as
expressed by
{forward (full := TauCeti.ADLV.affineDeligneLusztigPoints_congr)}`affineDeligneLusztigPoints_congr`.

## References

* \[He14\] X. He, _Geometric and homological properties of affine Deligne–Lusztig varieties_,
  Ann. of Math. 179 (2014), 367–404, Definition 1.1.
* \[He21\] X. He, _Cordial elements and dimensions of affine Deligne–Lusztig varieties_,
  Forum Math. Pi 9 (2021), e9, §2.2, p. 5.
-/

public section

namespace TauCeti.ADLV

variable {H : Type*} [Group H]

/-- Left cosets with a representative whose twisted conjugate of {lean}`b` lies in $`I w I`.
For a loop group with Frobenius and an Iwahori subgroup this is the usual affine
Deligne–Lusztig point condition (\[He14, Definition 1.1\]; \[He21, §2.2\]). -/
def affineDeligneLusztigPoints (σ : H →* H) (I : Subgroup H) (b w : H) : Set (H ⧸ I) :=
  QuotientGroup.mk '' {g | σ.twistedConjugate b g ∈ DoubleCoset.doubleCoset w I I}

/-- A coset is in the point locus exactly when it has a representative whose twisted
conjugate of {lean}`b` lies in $`IwI`. This does not require {lean}`σ` to preserve {lean}`I`.
This is not a simp lemma: expanding into an existential could preempt the representative
criterion when {lean}`σ` preserves {lean}`I`. -/
theorem mem_affineDeligneLusztigPoints_iff {σ : H →* H} {I : Subgroup H} {b w : H}
    {q : H ⧸ I} :
    q ∈ affineDeligneLusztigPoints σ I b w ↔
      ∃ g, σ.twistedConjugate b g ∈ DoubleCoset.doubleCoset w I I ∧ (g : H ⧸ I) = q :=
  Set.mem_image _ _ _

/-- Equal {lean}`I`-double cosets define the same affine Deligne–Lusztig point locus. -/
theorem affineDeligneLusztigPoints_congr (σ : H →* H) {I : Subgroup H} (b : H) {w w' : H}
    (h : DoubleCoset.doubleCoset w I I = DoubleCoset.doubleCoset w' I I) :
    affineDeligneLusztigPoints σ I b w = affineDeligneLusztigPoints σ I b w' := by
  rw [affineDeligneLusztigPoints, affineDeligneLusztigPoints, h]

/-- For a subgroup {lean}`I` preserved by {lean}`σ`, membership in the point locus can be checked
on any representative {lean}`g` of the left coset. -/
@[simp] theorem mk_mem_affineDeligneLusztigPoints_iff (σ : H →* H) {I : Subgroup H}
    (hσ : Set.MapsTo σ (I : Set H) I) (b w g : H) :
    (g : H ⧸ I) ∈ affineDeligneLusztigPoints σ I b w ↔
      σ.twistedConjugate b g ∈ DoubleCoset.doubleCoset w I I := by
  rw [mem_affineDeligneLusztigPoints_iff]
  constructor
  · rintro ⟨g', hg', hq⟩
    have hi : g⁻¹ * g' ∈ I := QuotientGroup.eq.mp hq.symm
    have heq : g * (g⁻¹ * g') = g' := mul_inv_cancel_left g g'
    have hmem : σ.twistedConjugate b (g * (g⁻¹ * g')) ∈ DoubleCoset.doubleCoset w I I :=
      heq.symm ▸ hg'
    exact (MonoidHom.twistedConjugate_mul_mem_doubleCoset_iff hi (hσ hi) b w g).mp hmem
  · intro hg
    exact ⟨g, hg, rfl⟩

end TauCeti.ADLV
