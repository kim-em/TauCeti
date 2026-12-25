/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilizer of the fundamental alcove in the extended affine Weyl group

Let $`b` be a base of a finite, reduced, irreducible, crystallographic root pairing $`P`, with
fundamental alcove $`A`, affine Weyl group $`W_{\mathrm{aff}} = Q\lor \rtimes W` and extended affine
Weyl group $`W_{\mathrm{ext}} = P\lor \rtimes W`. This file studies the stabilizer

$`\Omega = \{f \in W_{\mathrm{ext}} \mid f(A) = A\}`

({forward}`RootPairing.fundamentalAlcoveStabilizer`), the group of length-zero elements of
$`W_{\mathrm{ext}}`.

Like $`W_{\mathrm{aff}}`, the group $`W_{\mathrm{ext}}` permutes the affine root hyperplanes
$`\alpha = k`, so it permutes the alcoves. Since $`A` is a cell of the arrangement, an element of
$`W_{\mathrm{ext}}` carrying one point of $`A` into $`A` carries all of $`A` onto $`A`
({forward}`RootPairing.mem_fundamentalAlcoveStabilizer_iff_apply_mem`).

Over an archimedean linearly ordered field $`W_{\mathrm{aff}}` is transitive on the alcoves
({name}`RootPairing.exists_mem_affineWeylGroup_apply_mem_fundamentalAlcove`), so every coset of
$`W_{\mathrm{aff}}` in $`W_{\mathrm{ext}}` meets $`\Omega`:
$`W_{\mathrm{ext}} = W_{\mathrm{aff}} \sqcup \Omega`. Hence the homomorphism
$`W_{\mathrm{ext}} \to P\lor / Q\lor` taking an element to the class of its translation part is
still onto when restricted to $`\Omega`: every class of coweights modulo coroots has a
representative in $`\Omega`, with translation part in that class. Its kernel is
$`\Omega \cap W_{\mathrm{aff}}`.

The affine Weyl group acts freely on the alcoves
({name}`RootPairing.eq_one_of_mem_affineWeylGroup_of_mapsTo`), so $`\Omega \cap W_{\mathrm{aff}}` is
trivial and the restricted homomorphism is injective. Over an archimedean linearly ordered field it
is therefore an isomorphism $`\Omega \simeq P\lor / Q\lor`
({forward}`RootPairing.fundamentalAlcoveStabilizerEquivQuotient`).

## Main definitions

* {forward}`RootPairing.fundamentalAlcoveStabilizer`: the stabilizer $`\Omega` of the fundamental
  alcove in the extended affine Weyl group.
* {forward}`RootPairing.fundamentalAlcoveStabilizerToQuotient`: the homomorphism
  $`\Omega \to P\lor / Q\lor` taking an element to the class of its translation part.
* {forward}`RootPairing.fundamentalAlcoveStabilizerEquivQuotient`: *the isomorphism
  $`\Omega \simeq P\lor / Q\lor`.*

## Main results

* {forward}`RootPairing.mem_fundamentalAlcoveStabilizer_iff_apply_mem`: an element of
  $`W_{\mathrm{ext}}` stabilizes the fundamental alcove as soon as it carries one point of it into
  it.
* {forward}`RootPairing.exists_mem_affineWeylGroup_mul_mem_fundamentalAlcoveStabilizer`: every
  element of $`W_{\mathrm{ext}}` is an element of $`W_{\mathrm{aff}}` times an element of $`\Omega`.
* {forward}`RootPairing.affineWeylGroup_sup_fundamentalAlcoveStabilizer`:
  $`W_{\mathrm{aff}} \sqcup \Omega = W_{\mathrm{ext}}`.
* {forward}`RootPairing.fundamentalAlcoveStabilizerToQuotient_surjective`:
  *$`\Omega \to P\lor / Q\lor` is onto.*
* {forward}`RootPairing.exists_mem_fundamentalAlcoveStabilizer_sub_mem_corootSpan`: every coweight
  $`\lambda` is congruent modulo the coroot lattice to the translation part $`\omega 0` of some
  $`\omega \in \Omega`.
* {forward}`RootPairing.ker_fundamentalAlcoveStabilizerToQuotient`: the kernel of
  $`\Omega \to P\lor / Q\lor` is $`\Omega \cap W_{\mathrm{aff}}`.
* {forward}`RootPairing.affineWeylGroup_subgroupOf_fundamentalAlcoveStabilizer_eq_bot`:
  $`\Omega \cap W_{\mathrm{aff}}` is trivial, and
  {forward}`RootPairing.fundamentalAlcoveStabilizerToQuotient_injective`:
  $`\Omega \to P\lor / Q\lor` is injective.
* {forward}`RootPairing.fundamentalAlcoveStabilizer_apply_zero_injective`: an element of $`\Omega`
  is determined by its translation part $`\omega 0`.

## References

* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4–6_, Ch. VI, §2.3 (the group $`\Omega` of
  elements of the extended affine Weyl group stabilizing the fundamental alcove, and its
  isomorphism with $`P(R\lor) / Q(R\lor)`).
* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), §1.
-/

public section

open Set Function

namespace RootPairing

section SeparatingRoots

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [PartialOrder R] [IsOrderedAddMonoid R]

/-- The extended affine Weyl group preserves the number of affine roots separating two points.
This counts indexed affine roots and does not require the root pairing to be reduced. -/
theorem ncard_separatingAffineRoots_apply_of_mem_extendedAffineWeylGroup
    {f : N ≃ᵃ[R] N} (hf : f ∈ P.extendedAffineWeylGroup) (x y : N) :
    (P.separatingAffineRoots (f x) (f y)).ncard = (P.separatingAffineRoots x y).ncard := by
  classical
  obtain ⟨π, hπ, hπc⟩ :=
    P.exists_root'_apply_eq_and_apply_coroot_eq_of_mem_closure_range_coreflection
      (P.mem_extendedAffineWeylGroup_iff.mp hf).1
  have hπinj : Injective π := fun i j hij ↦ P.coroot.injective <| by
    rw [← hπc i, ← hπc j, hij]
  have hπsurj : Surjective π := by
    obtain ⟨ρ, _, hρc⟩ :=
      P.exists_root'_apply_eq_and_apply_coroot_eq_of_mem_closure_range_coreflection
        (inv_mem (P.mem_extendedAffineWeylGroup_iff.mp hf).1)
    intro j
    refine ⟨ρ j, P.coroot.injective (f.linear.injective ?_)⟩
    rw [hπc]
    simpa using congrArg f.linear (hρc j)
  have hm := P.mem_coweightLattice.mp (P.mem_extendedAffineWeylGroup_iff.mp hf).2
  choose m hm using hm
  have hroot (j : ι) (z : N) : P.root' j (f z) = P.root' (π j) z + (m j : R) := by
    rw [AffineEquiv.apply_eq_linear_add f z, map_add, hπ, hm]
  have hmem (j : ι) (k : ℤ) :
      (j, k) ∈ P.separatingAffineRoots (f x) (f y) ↔
        (π j, k - m j) ∈ P.separatingAffineRoots x y := by
    simp only [mem_separatingAffineRoots, hroot, Int.cast_sub, sub_lt_iff_lt_add,
      lt_sub_iff_add_lt]
  refine Set.ncard_congr (fun p _ ↦ (π p.1, p.2 - m p.1))
    (fun p hp ↦ (hmem p.1 p.2).mp hp) ?_ ?_
  · rintro ⟨i, k⟩ ⟨j, l⟩ _ _ h
    have hij : i = j := hπinj (congrArg Prod.fst h)
    subst j
    exact Prod.ext rfl (by simpa using congrArg Prod.snd h)
  · rintro ⟨j, k⟩ hk
    obtain ⟨i, rfl⟩ := hπsurj j
    exact ⟨(i, k + m i), (hmem i _).mpr (by simpa using hk), by simp⟩

end SeparatingRoots

section CommRing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) (b : P.Base)

/-! ### The stabilizer of the fundamental alcove -/

section Definition

variable [CharZero R] [Finite ι] [Nonempty ι] [Preorder R]

/-- The *stabilizer $`\Omega` of the fundamental alcove* in the extended affine Weyl group: the
elements $`f` of $`W_{\mathrm{ext}} = P\lor \rtimes W` with $`f(A) = A`, where $`A` is the
fundamental alcove of the base {lean}`b`. -/
def fundamentalAlcoveStabilizer : Subgroup (N ≃ᵃ[R] N) where
  carrier :=
    {f | f ∈ P.extendedAffineWeylGroup ∧ f '' fundamentalAlcove P b = fundamentalAlcove P b}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' {f g} hf hg := ⟨mul_mem hf.1 hg.1, by
    rw [AffineEquiv.coe_mul, image_comp, hg.2, hf.2]⟩
  inv_mem' {f} hf := ⟨inv_mem hf.1, by
    conv_lhs => rw [← hf.2]
    simp [AffineEquiv.inv_def, image_image]⟩

/-- Membership in the stabilizer of the fundamental alcove. -/
@[simp]
theorem mem_fundamentalAlcoveStabilizer {f : N ≃ᵃ[R] N} :
    f ∈ P.fundamentalAlcoveStabilizer b ↔
      f ∈ P.extendedAffineWeylGroup ∧ f '' fundamentalAlcove P b = fundamentalAlcove P b :=
  Iff.rfl

/-- The stabilizer of the fundamental alcove is a subgroup of the extended affine Weyl group. -/
theorem fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup :
    P.fundamentalAlcoveStabilizer b ≤ P.extendedAffineWeylGroup := fun _ hf ↦ hf.1

variable {P} in
/-- The translation part $`\omega 0` of an element of $`\Omega` lies in the coweight lattice. -/
theorem apply_zero_mem_coweightLattice (ω : P.fundamentalAlcoveStabilizer b) :
    ω.val 0 ∈ P.coweightLattice :=
  (P.mem_extendedAffineWeylGroup_iff.1
    (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b ω.property)).2

end Definition

/-! ### Elements of $`W_{\mathrm{ext}}` meeting the fundamental alcove -/

section Alcove

variable [LinearOrder R] [IsStrictOrderedRing R] [Finite ι] [Nonempty ι] [P.IsCrystallographic]
  [P.IsReduced] [P.IsIrreducible] {P b}

/-- An element of the extended affine Weyl group carrying one point of the fundamental alcove into
the alcove carries every point of the alcove into it: it permutes the affine root hyperplanes, and
the alcove is a cell of their arrangement. -/
theorem apply_mem_fundamentalAlcove_of_mem_extendedAffineWeylGroup {f : N ≃ᵃ[R] N}
    (hf : f ∈ P.extendedAffineWeylGroup) {x y : N} (hx : x ∈ fundamentalAlcove P b)
    (hfx : f x ∈ fundamentalAlcove P b) (hy : y ∈ fundamentalAlcove P b) :
    f y ∈ fundamentalAlcove P b := by
  have hy' := (mem_fundamentalAlcove_iff_of_mem hx).mp hy
  exact (mem_fundamentalAlcove_iff_of_mem hfx).mpr fun j k ↦
    ⟨P.intCast_lt_root'_apply_iff_of_mem_extendedAffineWeylGroup hf (fun j k ↦ (hy' j k).1) j k,
      P.root'_apply_ne_intCast_of_mem_extendedAffineWeylGroup hf (fun j k ↦ (hy' j k).2) j k⟩

/-- *An element of the extended affine Weyl group stabilizes the fundamental alcove as soon as it
carries one point of the alcove into the alcove.* -/
theorem mem_fundamentalAlcoveStabilizer_iff_apply_mem {f : N ≃ᵃ[R] N} {x : N}
    (hx : x ∈ fundamentalAlcove P b) :
    f ∈ P.fundamentalAlcoveStabilizer b ↔
      f ∈ P.extendedAffineWeylGroup ∧ f x ∈ fundamentalAlcove P b := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2 ▸ mem_image_of_mem f hx⟩, fun ⟨hf, hfx⟩ ↦ ⟨hf, ?_⟩⟩
  refine (image_subset_iff.mpr fun y hy ↦
    apply_mem_fundamentalAlcove_of_mem_extendedAffineWeylGroup hf hx hfx hy).antisymm
    fun y hy ↦ ⟨f.symm y, ?_, f.apply_symm_apply y⟩
  -- `f⁻¹` carries the point `f x` of the alcove back to `x`.
  have hf' : f⁻¹ ∈ P.extendedAffineWeylGroup := inv_mem hf
  have hx' : f⁻¹ (f x) ∈ fundamentalAlcove P b := by
    rwa [AffineEquiv.inv_def, AffineEquiv.symm_apply_apply]
  simpa [AffineEquiv.inv_def] using
    apply_mem_fundamentalAlcove_of_mem_extendedAffineWeylGroup hf' hfx hx' hy

end Alcove

/-! ### The homomorphism $`\Omega \to P\lor / Q\lor` -/

section Quotient

variable [CharZero R] [Finite ι] [Nonempty ι] [Preorder R]

/-- The homomorphism from the stabilizer $`\Omega` of the fundamental alcove to
$`P\lor / (P\lor \cap Q\lor)` taking an element to the class of its translation part $`\omega 0`
modulo the coroot lattice; for a crystallographic pairing the target is $`P\lor / Q\lor`. It is the
restriction of {name}`RootPairing.extendedAffineWeylGroupToQuotient` to $`\Omega`. -/
def fundamentalAlcoveStabilizerToQuotient :
    P.fundamentalAlcoveStabilizer b →*
      Multiplicative (P.coweightLattice ⧸ (P.corootSpan ℤ).comap P.coweightLattice.subtype) :=
  P.extendedAffineWeylGroupToQuotient.comp
    (Subgroup.inclusion (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b))

@[simp]
lemma fundamentalAlcoveStabilizerToQuotient_apply (ω : P.fundamentalAlcoveStabilizer b) :
    P.fundamentalAlcoveStabilizerToQuotient b ω =
      .ofAdd (Submodule.Quotient.mk ⟨ω.val 0, (P.mem_extendedAffineWeylGroup_iff.1
        (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b ω.property)).2⟩) :=
  P.extendedAffineWeylGroupToQuotient_apply _

/-- The kernel of $`\Omega \to P\lor / (P\lor \cap Q\lor)` is the part
$`\Omega \cap W_{\mathrm{aff}}` of $`\Omega` lying in the affine Weyl group. -/
theorem ker_fundamentalAlcoveStabilizerToQuotient :
    (P.fundamentalAlcoveStabilizerToQuotient b).ker =
      P.affineWeylGroup.subgroupOf (P.fundamentalAlcoveStabilizer b) := by
  ext ω
  rw [fundamentalAlcoveStabilizerToQuotient, ← MonoidHom.comap_ker,
    ker_extendedAffineWeylGroupToQuotient, Subgroup.mem_comap, Subgroup.mem_subgroupOf,
    Subgroup.mem_subgroupOf, Subgroup.coe_inclusion]

end Quotient

end CommRing

section Field

variable {ι R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N} (b : P.Base) [LinearOrder R] [IsStrictOrderedRing R]
  [Finite ι] [Nonempty ι] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]

/-! ### $`\Omega \cap W_{\mathrm{aff}}` is trivial, and $`\Omega \to P\lor / Q\lor` is injective -/

/-- *The only element of the stabilizer of the fundamental alcove lying in the affine Weyl group
is the identity*: the affine Weyl group acts freely on the alcoves. -/
theorem affineWeylGroup_subgroupOf_fundamentalAlcoveStabilizer_eq_bot :
    P.affineWeylGroup.subgroupOf (P.fundamentalAlcoveStabilizer b) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun ω hω ↦ Subtype.ext ?_
  exact eq_one_of_mem_affineWeylGroup_of_mapsTo b (fundamentalAlcove_nonempty b)
    (Subgroup.mem_subgroupOf.mp hω) fun x hx ↦
      ((P.mem_fundamentalAlcoveStabilizer b).mp ω.property).2 ▸ mem_image_of_mem _ hx

/-- *The homomorphism $`\Omega \to P\lor / Q\lor` is injective*: its kernel
$`\Omega \cap W_{\mathrm{aff}}` is trivial.
-/
theorem fundamentalAlcoveStabilizerToQuotient_injective :
    Function.Injective (P.fundamentalAlcoveStabilizerToQuotient b) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_fundamentalAlcoveStabilizerToQuotient,
    affineWeylGroup_subgroupOf_fundamentalAlcoveStabilizer_eq_bot]

/-- *An element of $`\Omega` is determined by its translation part* $`\omega 0`. -/
theorem fundamentalAlcoveStabilizer_apply_zero_injective :
    Function.Injective fun ω : P.fundamentalAlcoveStabilizer b ↦ ω.val 0 := by
  -- Even the class of `ω 0` modulo the coroot lattice determines `ω`.
  intro ω₁ ω₂ h
  refine fundamentalAlcoveStabilizerToQuotient_injective b ?_
  simp only [fundamentalAlcoveStabilizerToQuotient_apply]
  congr 2
  exact Subtype.ext h

/-! ### $`W_{\mathrm{ext}} = W_{\mathrm{aff}} \sqcup \Omega`, and $`\Omega \to P\lor / Q\lor` is
onto -/

variable [Archimedean R]

/-- *Every element of the extended affine Weyl group is an element of the affine Weyl group times
an element of the stabilizer of the fundamental alcove*: the affine Weyl group is transitive on
the alcoves, so it carries the alcove $`f(A)` back to $`A`. -/
theorem exists_mem_affineWeylGroup_mul_mem_fundamentalAlcoveStabilizer {f : N ≃ᵃ[R] N}
    (hf : f ∈ P.extendedAffineWeylGroup) :
    ∃ g ∈ P.affineWeylGroup, g * f ∈ P.fundamentalAlcoveStabilizer b := by
  obtain ⟨x, hx⟩ := fundamentalAlcove_nonempty b
  -- `f x` lies on no affine root hyperplane, since `f` permutes them.
  obtain ⟨g, hg, hgfx⟩ := exists_mem_affineWeylGroup_apply_mem_fundamentalAlcove b
    (P.root'_apply_ne_intCast_of_mem_extendedAffineWeylGroup hf
      (root'_ne_intCast_of_mem_fundamentalAlcove hx))
  exact ⟨g, hg, (mem_fundamentalAlcoveStabilizer_iff_apply_mem hx).mpr
    ⟨mul_mem (P.affineWeylGroup_le_extendedAffineWeylGroup hg) hf, hgfx⟩⟩

/-- *$`W_{\mathrm{ext}} = W_{\mathrm{aff}} \sqcup \Omega`*: the extended affine Weyl group is
generated by the affine Weyl group and the stabilizer of the fundamental alcove. -/
theorem affineWeylGroup_sup_fundamentalAlcoveStabilizer :
    P.affineWeylGroup ⊔ P.fundamentalAlcoveStabilizer b = P.extendedAffineWeylGroup := by
  refine le_antisymm (sup_le P.affineWeylGroup_le_extendedAffineWeylGroup
    (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b)) fun f hf ↦ ?_
  obtain ⟨g, hg, hgf⟩ := exists_mem_affineWeylGroup_mul_mem_fundamentalAlcoveStabilizer b hf
  rw [show f = g⁻¹ * (g * f) by group]
  exact mul_mem (Subgroup.mem_sup_left (inv_mem hg)) (Subgroup.mem_sup_right hgf)

/-- *The homomorphism $`\Omega \to P\lor / Q\lor` is onto*: every class of coweights modulo coroots
is the class of the translation part of an element of the stabilizer of the fundamental alcove. -/
theorem fundamentalAlcoveStabilizerToQuotient_surjective :
    Function.Surjective (P.fundamentalAlcoveStabilizerToQuotient b) := by
  intro q
  obtain ⟨f, rfl⟩ := P.extendedAffineWeylGroupToQuotient_surjective q
  obtain ⟨g, hg, hgf⟩ := exists_mem_affineWeylGroup_mul_mem_fundamentalAlcoveStabilizer b f.property
  refine ⟨⟨g * f, hgf⟩, ?_⟩
  -- `g` lies in the kernel `W_aff` of `W_ext → P∨ / Q∨`.
  have hg' : (⟨g, P.affineWeylGroup_le_extendedAffineWeylGroup hg⟩ : P.extendedAffineWeylGroup) ∈
      P.extendedAffineWeylGroupToQuotient.ker := by
    rw [ker_extendedAffineWeylGroupToQuotient, Subgroup.mem_subgroupOf]
    exact hg
  have h := map_mul P.extendedAffineWeylGroupToQuotient
    ⟨g, P.affineWeylGroup_le_extendedAffineWeylGroup hg⟩ f
  rw [MonoidHom.mem_ker.mp hg', one_mul] at h
  exact h

/-- *Every coweight is congruent modulo the coroot lattice to the translation part of an element of
$`\Omega`*: for each $`\lambda` in the coweight lattice there is an $`\omega` stabilizing the
fundamental alcove with $`\omega(0) - \lambda` in the coroot lattice. -/
theorem exists_mem_fundamentalAlcoveStabilizer_sub_mem_corootSpan {v : N}
    (hv : v ∈ P.coweightLattice) :
    ∃ ω ∈ P.fundamentalAlcoveStabilizer b, ω 0 - v ∈ P.corootSpan ℤ := by
  obtain ⟨ω, hω⟩ := fundamentalAlcoveStabilizerToQuotient_surjective b
    (.ofAdd (Submodule.Quotient.mk ⟨v, hv⟩))
  rw [fundamentalAlcoveStabilizerToQuotient_apply, Multiplicative.ofAdd.injective.eq_iff,
    Submodule.Quotient.eq, Submodule.mem_comap] at hω
  exact ⟨ω, ω.property, by simpa using hω⟩

/-! ### $`\Omega \simeq P\lor / Q\lor` -/

variable (P) in
/-- *The stabilizer of the fundamental alcove is isomorphic to $`P\lor / Q\lor`*, by the class of
the translation part $`\omega 0` modulo the coroot lattice: the coweight lattice modulo the coroot
lattice, written multiplicatively. -/
noncomputable def fundamentalAlcoveStabilizerEquivQuotient :
    P.fundamentalAlcoveStabilizer b ≃*
      Multiplicative (P.coweightLattice ⧸ (P.corootSpan ℤ).comap P.coweightLattice.subtype) :=
  MulEquiv.ofBijective (P.fundamentalAlcoveStabilizerToQuotient b)
    ⟨fundamentalAlcoveStabilizerToQuotient_injective b,
      fundamentalAlcoveStabilizerToQuotient_surjective b⟩

@[simp]
lemma fundamentalAlcoveStabilizerEquivQuotient_apply (ω : P.fundamentalAlcoveStabilizer b) :
    P.fundamentalAlcoveStabilizerEquivQuotient b ω = P.fundamentalAlcoveStabilizerToQuotient b ω :=
  (rfl)

/-- The representative chosen by the inverse quotient isomorphism has the prescribed coweight
class modulo the coroot lattice. -/
@[simp]
lemma ofAdd_mk_fundamentalAlcoveStabilizerEquivQuotient_symm_apply
    (q : Multiplicative
      (P.coweightLattice ⧸ (P.corootSpan ℤ).comap P.coweightLattice.subtype)) :
    Multiplicative.ofAdd (Submodule.Quotient.mk
      ⟨((P.fundamentalAlcoveStabilizerEquivQuotient b).symm q).val 0,
        (P.mem_extendedAffineWeylGroup_iff.1
          (P.fundamentalAlcoveStabilizer_le_extendedAffineWeylGroup b
            ((P.fundamentalAlcoveStabilizerEquivQuotient b).symm q).property)).2⟩) = q := by
  simpa only [fundamentalAlcoveStabilizerEquivQuotient_apply,
    fundamentalAlcoveStabilizerToQuotient_apply] using
    (P.fundamentalAlcoveStabilizerEquivQuotient b).apply_symm_apply q

end Field

end RootPairing
