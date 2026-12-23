/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.EilenbergMacLane
public import TauCeti.AlgebraicTopology.EilenbergMacLane.UniquelyDivisible
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.TwoDivisible
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ModTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Mod-two acyclic Eilenberg--Mac Lane spaces

Let $`A` be an abelian group and $`n \ge 1`. Every Eilenberg--Mac Lane space of type $`K(A, n)` has
the mod-two homology of a point exactly when $`A` is uniquely two-divisible, that is when
multiplication by two is a bijection of $`A`
({forward}`TauCeti.IsEilenbergMacLaneSpace.forall_subsingleton_singularHomology_iff_isUniquelyTwoDivisible`).
Homology is taken with coefficients in the field $`\mathbb{F}_2`, given as any ring $`k` isomorphic
to {lean}`ZMod 2`. One direction is
{name}`TauCeti.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_isUniquelyTwoDivisible`, the
input on Eilenberg--Mac Lane spaces of Serre's mod-two vanishing theorem. This file proves the
converse
({forward}`TauCeti.IsEilenbergMacLaneSpace.isUniquelyTwoDivisible_of_subsingleton_singularHomology`),
which shows that the hypothesis of that theorem excludes the groups that are not uniquely
two-divisible. In particular no $`K(\mathbb{Z}/2, n)` space, such as the infinite real projective
space $`\mathbb{R}P^\infty = K(\mathbb{Z}/2, 1)` or Milnor's classifying space of $`\mathbb{Z}/2`,
has the mod-two homology of a point
({forward}`TauCeti.IsEilenbergMacLaneSpace.not_forall_subsingleton_singularHomology_zmod_two`).

The converse needs only the two homology groups in the degrees $`n` and $`n + 1`. Write
$`H_i(X; \mathbb{Z})` and $`H_i(X; \mathbb{Z}/2)` for integral and mod-two singular homology. By the
coefficient sequence
$`0 \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z}/2 \longrightarrow 0`,
vanishing of $`H_n(X; \mathbb{Z}/2)` and $`H_{n+1}(X; \mathbb{Z}/2)` makes multiplication by two
bijective on $`H_n(X; \mathbb{Z})`
({name}`TopCat.isUniquelyTwoDivisible_singularHomology_of_isZero_mod_two`), and for a $`K(A, n)`
space $`H_n(X; \mathbb{Z}) \cong A` by the Hurewicz theorem: in degree one because the first
integral homology of a $`K(G, 1)` space is the abelianization of $`G`
({name}`TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_addEquiv_singularHomology_one`), which for an
abelian group is the group itself
({name}`TauCeti.IsEilenbergMacLaneSpaceOne.nonempty_addEquiv_singularHomology_one_of_comm`), and for
$`n \ge 2` for an $`(n - 1)`-connected space
({name}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_mod_two`).

In degree one the first mod-two homology alone detects two-divisibility: since $`H_0(X; \mathbb{Z})`
is free, $`H_1(X; \mathbb{Z}/2)` is $`H_1(X; \mathbb{Z}) / 2 H_1(X; \mathbb{Z})`
({name}`TopCat.singularHomologyOneModTwoAddEquiv`), so it vanishes exactly when multiplication by
two is onto $`H_1(X; \mathbb{Z})`
({name}`TopCat.subsingleton_singularHomology_one_iff_surjective_zsmul`). For a $`K(A, 1)` space it
thus vanishes exactly when $`A = 2 A`
({forward}`TauCeti.IsEilenbergMacLaneSpaceOne.subsingleton_singularHomology_one_iff_surjective_zsmul`).
For $`A = \mathbb{Z}/2` this is the nonvanishing of $`H_1(\mathbb{R}P^\infty; \mathbb{F}_2)`.

## Main results

* {forward}`TauCeti.IsEilenbergMacLaneSpaceOne.subsingleton_singularHomology_one_iff_surjective_zsmul`:
  the first mod-two homology of a $`K(A, 1)` space vanishes exactly when $`A` is two-divisible.
* {forward}`TauCeti.IsEilenbergMacLaneSpace.isUniquelyTwoDivisible_of_subsingleton_singularHomology`:
  if a $`K(A, n)` space has vanishing mod-two homology in the degrees $`n` and $`n + 1`, then $`A`
  is uniquely two-divisible.
* {forward}`TauCeti.IsEilenbergMacLaneSpace.forall_subsingleton_singularHomology_iff_isUniquelyTwoDivisible`:
  a $`K(A, n)` space has the mod-two homology of a point exactly when $`A` is uniquely
  two-divisible.
* {forward}`TauCeti.IsEilenbergMacLaneSpace.not_forall_subsingleton_singularHomology_zmod_two` and
  {forward}`TauCeti.not_subsingleton_classifyingSpace_singularHomology_one_zmod_two`:
  $`K(\mathbb{Z}/2, n)` spaces are not mod-two acyclic, and Milnor's classifying space of
  $`\mathbb{Z}/2` has nonzero first mod-two homology.

## References

* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294.
* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 2.A (Hurewicz in
  degree one), Section 3.A (change of coefficients) and Section 4.2.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

universe u v

namespace TauCeti

variable {k : Type u} [CommRing k] {X : Type u} [TopologicalSpace X] {x : X}

namespace IsEilenbergMacLaneSpaceOne

variable {A : Type v} [AddCommGroup A]

/-- *The first mod-two homology of a $`K(A, 1)` space vanishes exactly when {lean}`A` is
two-divisible.* For an abelian group {lean}`A`, a $`K(A, 1)` space {lean}`X` and a ring {lean}`k`
isomorphic to {lean}`ZMod 2`, $`H_1(X; k) = 0` exactly when multiplication by two is onto {lean}`A`.
-/
theorem subsingleton_singularHomology_one_iff_surjective_zsmul (e : k ≃+* ZMod 2)
    (hX : IsEilenbergMacLaneSpaceOne (Multiplicative A) X x) :
    Subsingleton (((singularChains k).obj (TopCat.of X)).homology 1) ↔
      Function.Surjective fun a : A ↦ (2 : ℤ) • a := by
  obtain ⟨ψ⟩ := hX.nonempty_addEquiv_singularHomology_one_of_comm
  -- multiplication by two on `A` is conjugate through `ψ` to that on `H₁(X; ℤ)`
  have hψ : (fun a : A ↦ (2 : ℤ) • a) = ψ.symm ∘ (fun y ↦ (2 : ℤ) • y) ∘ ψ := by
    ext a
    simp
  rw [hψ, EquivLike.comp_surjective, EquivLike.surjective_comp,
    ← singularHomologyFunctor_obj_obj]
  exact (TopCat.of X).subsingleton_singularHomology_one_iff_surjective_zsmul e

/-- *A mod-two acyclic $`K(A, 1)` space has a uniquely two-divisible group.* If a $`K(A, 1)` space
{lean}`X` has vanishing first and second homology with coefficients in a ring {lean}`k` isomorphic
to {lean}`ZMod 2`, then multiplication by two is a bijection of {lean}`A`. -/
theorem isUniquelyTwoDivisible_of_subsingleton_singularHomology (e : k ≃+* ZMod 2)
    (hX : IsEilenbergMacLaneSpaceOne (Multiplicative A) X x)
    (h₁ : Subsingleton (((singularChains k).obj (TopCat.of X)).homology 1))
    (h₂ : Subsingleton (((singularChains k).obj (TopCat.of X)).homology 2)) :
    IsUniquelyTwoDivisible A := by
  obtain ⟨φ⟩ := hX.nonempty_addEquiv_singularHomology_one_of_comm
  rw [← singularHomologyFunctor_obj_obj] at h₁ h₂
  exact ((TopCat.of X).isUniquelyTwoDivisible_singularHomology_of_isZero_mod_two 1
    (((TopCat.of X).isZero_singularHomology_zmod_iff_of_ringEquiv 2 e 1).2
      (ModuleCat.isZero_iff_subsingleton.2 h₁))
    (((TopCat.of X).isZero_singularHomology_zmod_iff_of_ringEquiv 2 e 2).2
      (ModuleCat.isZero_iff_subsingleton.2 h₂))).of_addEquiv φ.symm

/-- *$`K(\mathbb{Z}/2, 1)` spaces have nonzero first mod-two homology.* For every
$`K(\mathbb{Z}/2, 1)` space {lean}`X`, such as $`\mathbb{R}P^\infty`, and every ring {lean}`k`
isomorphic to {lean}`ZMod 2`, the group $`H_1(X; k)` is nonzero: multiplication by two is not onto
$`\mathbb{Z}/2`.
-/
theorem not_subsingleton_singularHomology_one_zmod_two (e : k ≃+* ZMod 2)
    (hX : IsEilenbergMacLaneSpaceOne (Multiplicative (ZMod 2)) X x) :
    ¬Subsingleton (((singularChains k).obj (TopCat.of X)).homology 1) := by
  rw [subsingleton_singularHomology_one_iff_surjective_zsmul e hX]
  rintro h
  obtain ⟨a, ha⟩ := h 1
  -- in `ZMod 2`, twice every element is zero
  dsimp only at ha
  rw [two_zsmul, CharTwo.add_self_eq_zero] at ha
  exact zero_ne_one ha

end IsEilenbergMacLaneSpaceOne

namespace IsEilenbergMacLaneSpace

/-- *A mod-two acyclic $`K(A, n)` space has a uniquely two-divisible group.* For an abelian group
{lean}`A`, $`n \ge 1` and a $`K(A, n)` space {lean}`X` whose homology in the degrees {lean}`n` and
$`n + 1` vanishes with coefficients in a ring {lean}`k` isomorphic to {lean}`ZMod 2`, multiplication
by two is a bijection of {lean}`A`. With vanishing in all positive degrees this is the converse of
{name}`TauCeti.IsEilenbergMacLaneSpace.subsingleton_singularHomology_of_isUniquelyTwoDivisible`. -/
theorem isUniquelyTwoDivisible_of_subsingleton_singularHomology (e : k ≃+* ZMod 2)
    {A : Type v} [AddCommGroup A] {n : ℕ} [NeZero n]
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) n X x)
    (hn : Subsingleton (((singularChains k).obj (TopCat.of X)).homology n))
    (hn' : Subsingleton (((singularChains k).obj (TopCat.of X)).homology (n + 1))) :
    IsUniquelyTwoDivisible A := by
  obtain _ | _ | n := n
  · exact (NeZero.ne 0 rfl).elim
  · exact IsEilenbergMacLaneSpaceOne.isUniquelyTwoDivisible_of_subsingleton_singularHomology e
      (isEilenbergMacLaneSpace_one_iff.1 hX) hn hn'
  · -- for `n ≥ 2` the space is `(n - 1)`-connected and `πₙ ≅ A` is its first nonzero group
    obtain ⟨φ⟩ := hX.nonempty_homotopyGroupMulEquiv
    exact (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_mod_two e
      (fun j hj ↦ hX.subsingleton_homotopyGroup hj.ne) hn hn').of_addEquiv
      (MulEquiv.toAdditiveLeft φ)

/-- *Mod-two acyclic Eilenberg--Mac Lane spaces.* For an abelian group {lean}`A` and $`n \ge 1`, a
$`K(A, n)` space has the mod-two homology of a point, with coefficients in a ring {lean}`k`
isomorphic to {lean}`ZMod 2`, exactly when {lean}`A` is uniquely two-divisible. -/
theorem forall_subsingleton_singularHomology_iff_isUniquelyTwoDivisible (e : k ≃+* ZMod 2)
    {A : Type u} [AddCommGroup A] {n : ℕ} [NeZero n]
    (hX : IsEilenbergMacLaneSpace (Multiplicative A) n X x) :
    (∀ i, Subsingleton (((singularChains k).obj (TopCat.of X)).homology (i + 1))) ↔
      IsUniquelyTwoDivisible A := by
  have : IsSemisimpleRing k := e.symm.isSemisimpleRing
  have hk : (2 : k) = 0 := e.injective (by rw [map_ofNat, map_zero]; decide)
  refine ⟨fun h ↦ ?_, fun hA ↦ subsingleton_singularHomology_of_isUniquelyTwoDivisible k hk hA hX⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  exact hX.isUniquelyTwoDivisible_of_subsingleton_singularHomology e (h m) (h (m + 1))

/-- *$`K(\mathbb{Z}/2, n)` spaces are not mod-two acyclic.* For $`n \ge 1`, no $`K(\mathbb{Z}/2, n)`
space has the mod-two homology of a point, with coefficients in a ring {lean}`k` isomorphic to
{lean}`ZMod 2`: the group $`\mathbb{Z}/2` is not uniquely two-divisible. -/
theorem not_forall_subsingleton_singularHomology_zmod_two (e : k ≃+* ZMod 2) {n : ℕ} [NeZero n]
    (hX : IsEilenbergMacLaneSpace (Multiplicative (ZMod 2)) n X x) :
    ¬∀ i, Subsingleton (((singularChains k).obj (TopCat.of X)).homology (i + 1)) := by
  intro h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  exact Nat.not_odd_iff_even.2 even_two ((isUniquelyTwoDivisible_zmod_iff 2).1
    (hX.isUniquelyTwoDivisible_of_subsingleton_singularHomology e (h m) (h (m + 1))))

end IsEilenbergMacLaneSpace

/-- *Milnor's classifying space of $`\mathbb{Z}/2` has nonzero first mod-two homology.* It is a
$`K(\mathbb{Z}/2, 1)` space, so $`H_1(B(\mathbb{Z}/2); \mathbb{F}_2)` is nonzero. -/
theorem not_subsingleton_classifyingSpace_singularHomology_one_zmod_two :
    ¬Subsingleton (((singularChains (ZMod 2)).obj
      (TopCat.of (classifyingSpace (Multiplicative (ZMod 2))))).homology 1) :=
  (isEilenbergMacLaneSpaceOne_classifyingSpace _).not_subsingleton_singularHomology_one_zmod_two
    (RingEquiv.refl _)

end TauCeti
