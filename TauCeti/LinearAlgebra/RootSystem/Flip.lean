/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Flipping root pairings, their Cartan matrices and their morphisms

Mathlib's {name}`RootPairing.flip` interchanges the roots and the coroots of a root pairing, and
{name}`RootPairing.Base.flip` records that a base of $`P` is a base of $`\operatorname{flip}(P)`
supported on the same simple indices. Interchanging the two sides transposes every pairing
$`\langle \alpha_i, \alpha_j^\vee \rangle` ({name}`RootPairing.pairing_flip`); the first part of
this file carries that transposition across the integral structure and the Cartan matrix of a base.

The second part makes flipping act on morphisms. A morphism $`f : P \to Q` ({name}`RootPairing.Hom`)
consists of a map of weight spaces and a contravariant, transposed map of coweight spaces, so
exchanging the two maps gives a morphism
$`\operatorname{flip}(f) : \operatorname{flip}(Q) \to \operatorname{flip}(P)` in the opposite
direction; flipping is therefore a
contravariant involution, and on automorphisms it reverses products. Composing it with inversion
gives the group isomorphism
$`\operatorname{autFlip}(P) : \operatorname{Aut}(P) \simeq_{*} \operatorname{Aut}(\operatorname{flip}(P))`
between the automorphism groups of a root datum and of its dual: it permutes the root indices as
$`f` does, and acts on the coweight space by the inverse transpose
$`\operatorname{coweightEquiv}(f)^{-1}` of the action of $`f` on weights. This is how an action of a
Galois group on a based root datum by base-preserving automorphisms is transported to the dual based
root datum, the input to the construction of the Langlands dual group with its Galois action.

## Main definitions

* {forward}`RootPairing.Base.flipSupportEquiv`: the identification of the support of a base with the
  support of its flip, which the two Cartan matrices are indexed by.
* {forward}`RootPairing.Hom.flip` and {forward}`RootPairing.Equiv.flip`: the flip
  $`\operatorname{flip}(Q) \to \operatorname{flip}(P)` of a morphism, respectively an equivalence,
  $`P \to Q` of root pairings.
* {forward}`RootPairing.Equiv.autFlip`: the group isomorphism
  $`\operatorname{Aut}(P) \simeq_{*} \operatorname{Aut}(\operatorname{flip}(P))`,
  $`f \mapsto \operatorname{flip}(f^{-1})`.
* {forward}`RootPairing.weylGroupFlipEquiv`: its restriction
  $`\operatorname{weylGroup}(P) \simeq_{*} \operatorname{weylGroup}(\operatorname{flip}(P))` to the
  Weyl groups.

## Main results

* {forward}`RootPairing.flip_root'`: the root functionals of the coroot flip are the coroot
  functionals.
* {forward}`RootPairing.pairingIn_flip`: flipping transposes the _chosen_ preimage of a pairing in
  the coefficient ring $`S`, not only the pairing itself.
* {forward}`RootPairing.Base.cartanMatrixIn_flip`: the Cartan matrix of the flipped base is the
  transpose of the Cartan matrix of the base, with entries in any $`S` injecting into $`R`;
  {forward}`RootPairing.Base.cartanMatrix_flip` is the case of integer entries.
* {forward}`RootPairing.Equiv.flip_mul`: flipping reverses products of automorphisms, and
  {forward}`RootPairing.Equiv.flip_mul_eq_flip_mul_flip_iff` shows that it preserves the product of
  two automorphisms only when they commute; so the inversion in
  {forward (full := RootPairing.Equiv.autFlip)}`autFlip` cannot be omitted.
* {forward}`RootPairing.Equiv.indexEquiv_autFlip`, {forward}`RootPairing.Equiv.weightEquiv_autFlip`
  and {forward}`RootPairing.Equiv.coweightEquiv_autFlip`: $`\operatorname{autFlip}(P, f)` has the
  index permutation of $`f`, and its maps of weights and coweights are the inverses of the maps of
  coweights and weights of $`f`.
* {forward}`RootPairing.Equiv.toLinearMap_weightEquiv_autFlip`: $`f` and
  $`\operatorname{autFlip}(P, f)` preserve the pairing of weights with coweights.
* {forward}`RootPairing.Equiv.autFlip_reflection` and
  {forward}`RootPairing.Equiv.autFlip_mem_weylGroup_iff`:
  {forward (full := RootPairing.Equiv.autFlip)}`autFlip` sends reflections to reflections of the
  flipped pairing and identifies the Weyl groups of $`P` and {name}`RootPairing.flip` of $`P`.
* {forward}`RootPairing.Equiv.autFlip_mem_stabilizer_iff`: $`\operatorname{autFlip}(P, f)`
  stabilizes a set of root indices, such as the support of a base and hence of its flip, exactly
  when $`f` does.

## References

The classification side of this duality is
{module -checked}`TauCeti.LinearAlgebra.RootSystem.Duality`. The dual root datum and the
inverse-transpose action of its automorphisms are as in
* N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_, Ch. VI, §1.1;
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and
  Galois representations*, §2.1.
-/
public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- *Flipping a root pairing transposes its integral pairing.* The pairing of the flipped pairing is
transposed by definition ({name}`RootPairing.pairing_flip`); the content here is that the _chosen_
preimage in {lean}`S` is transposed too, which needs {lean}`algebraMap S R` to be injective. -/
@[simp] lemma pairingIn_flip
    (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R]
    (P : RootPairing ι R M N) [P.IsValuedIn S] (i j : ι) :
    P.flip.pairingIn S i j = P.pairingIn S j i :=
  FaithfulSMul.algebraMap_injective S R <| by simp

variable (P : RootPairing ι R M N) in
/-- The root functionals of the coroot flip are the coroot functionals. -/
@[simp]
theorem flip_root' (i : ι) : P.flip.root' i = P.coroot' i := by
  ext x
  simp only [root', coroot', flip_toLinearMap, flip_root, LinearMap.flip_apply]

namespace Base

variable {P : RootPairing ι R M N} (b : P.Base)

/-- A base of {lean}`P` is a base of {lean}`P.flip` supported on the same simple indices
({name}`RootPairing.Base.flip`); this is the resulting identification of the two index types, which
the Cartan matrices of the base and of its flip are indexed by. -/
def flipSupportEquiv : b.flip.support ≃ b.support :=
  Equiv.subtypeEquivRight fun _ ↦ by rw [flip_support]

/-- {name}`RootPairing.Base.flipSupportEquiv` does not change the underlying root index. -/
@[simp] lemma coe_flipSupportEquiv_apply (i : b.flip.support) :
    (b.flipSupportEquiv i : ι) = i := (rfl)

/-- The inverse of {name}`RootPairing.Base.flipSupportEquiv` does not change the underlying root
index. -/
@[simp] lemma coe_flipSupportEquiv_symm_apply (i : b.support) :
    (b.flipSupportEquiv.symm i : ι) = i := (rfl)

/-- *The Cartan matrix of the flipped base is the transpose of the Cartan matrix of the base*,
for Cartan matrices with entries in any coefficient ring {lean}`S` injecting into {lean}`R`. -/
@[simp] lemma cartanMatrixIn_flip
    (S : Type*) [CommRing S] [Algebra S R] [FaithfulSMul S R] [P.IsValuedIn S]
    (i j : b.flip.support) :
    b.flip.cartanMatrixIn S i j =
      b.cartanMatrixIn S (b.flipSupportEquiv j) (b.flipSupportEquiv i) := by
  simp [cartanMatrixIn_def]

/-- *The Cartan matrix of the flipped base is the transpose of the Cartan matrix of the base.*
This is {name}`RootPairing.Base.cartanMatrixIn_flip` for integer entries. -/
lemma cartanMatrix_flip [CharZero R] [P.IsCrystallographic] (i j : b.flip.support) :
    b.flip.cartanMatrix i j = b.cartanMatrix (b.flipSupportEquiv j) (b.flipSupportEquiv i) :=
  b.cartanMatrixIn_flip ℤ i j

/-- Flipping a base twice returns the original base. -/
@[simp] lemma flip_flip : b.flip.flip = b := rfl

end Base

variable {ι₂ ι₃ M₂ N₂ M₃ N₃ : Type*}
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommGroup N₃] [Module R N₃]
  {P : RootPairing ι R M N} {Q : RootPairing ι₂ R M₂ N₂} {S : RootPairing ι₃ R M₃ N₃}

namespace Hom

/-- *The flip of a morphism of root pairings.* A morphism {lean}`f : P.Hom Q` consists of a map of
weight spaces $`M \to M_2` and its transpose $`N_2 \to N` on coweight spaces; exchanging the two
gives a morphism {lean}`Q.flip.Hom P.flip` in the opposite direction, whose map of weight spaces is
the map $`N_2 \to N` of {lean}`f` and whose index bijection is the inverse of that of {lean}`f`. -/
protected def flip (f : P.Hom Q) : Q.flip.Hom P.flip where
  weightMap := f.coweightMap
  coweightMap := f.weightMap
  indexEquiv := f.indexEquiv.symm
  weight_coweight_transpose := by
    ext m n
    exact congr($f.weight_coweight_transpose n m).symm
  root_weightMap := f.coroot_coweightMap
  coroot_coweightMap := f.root_weightMap

/-- The weight-space map of the flip of {lean}`f` is the coweight-space map of {lean}`f`. -/
@[simp]
theorem flip_weightMap (f : P.Hom Q) : f.flip.weightMap = f.coweightMap :=
  (rfl)

/-- The coweight-space map of the flip of {lean}`f` is the weight-space map of {lean}`f`. -/
@[simp]
theorem flip_coweightMap (f : P.Hom Q) : f.flip.coweightMap = f.weightMap :=
  (rfl)

/-- The index bijection of the flip of {lean}`f` is the inverse of the index bijection of {lean}`f`.
-/
@[simp]
theorem flip_indexEquiv (f : P.Hom Q) : f.flip.indexEquiv = f.indexEquiv.symm :=
  (rfl)

/-- Flipping a morphism of root pairings twice returns the original morphism. -/
@[simp]
theorem flip_flip (f : P.Hom Q) : f.flip.flip = f :=
  (rfl)

/-- Flipping morphisms of root pairings is injective. -/
theorem flip_injective : Function.Injective (Hom.flip : P.Hom Q → Q.flip.Hom P.flip) :=
  Function.LeftInverse.injective flip_flip

/-- The flip of the identity morphism is the identity morphism of the flipped root pairing. -/
@[simp]
theorem flip_id : (Hom.id P).flip = Hom.id P.flip :=
  (rfl)

/-- Flipping reverses the order of composition of morphisms of root pairings. -/
@[simp]
theorem flip_comp (g : Q.Hom S) (f : P.Hom Q) : (g.comp f).flip = f.flip.comp g.flip :=
  (rfl)

end Hom

namespace Equiv

/-- *The flip of an equivalence of root pairings*, the equivalence {lean}`Q.flip.Equiv P.flip`
underlying {name}`RootPairing.Hom.flip`. -/
protected def flip (e : P.Equiv Q) : Q.flip.Equiv P.flip where
  toHom := e.toHom.flip
  bijective_weightMap := e.bijective_coweightMap
  bijective_coweightMap := e.bijective_weightMap

/-- The morphism underlying the flip of an equivalence is the flip of the underlying morphism. -/
@[simp]
theorem toHom_flip (e : P.Equiv Q) : e.flip.toHom = e.toHom.flip :=
  (rfl)

/-- Flipping an equivalence of root pairings twice returns the original equivalence. -/
@[simp]
theorem flip_flip (e : P.Equiv Q) : e.flip.flip = e :=
  (rfl)

/-- Flipping equivalences of root pairings is injective. -/
theorem flip_injective : Function.Injective (Equiv.flip : P.Equiv Q → Q.flip.Equiv P.flip) :=
  Function.LeftInverse.injective flip_flip

/-- The weight-space equivalence of the flip of {lean}`e` is the coweight-space equivalence of
{lean}`e`. -/
@[simp]
theorem weightEquiv_flip (e : P.Equiv Q) : e.flip.weightEquiv = e.coweightEquiv :=
  (rfl)

/-- The coweight-space equivalence of the flip of {lean}`e` is the weight-space equivalence of
{lean}`e`. -/
@[simp]
theorem coweightEquiv_flip (e : P.Equiv Q) : e.flip.coweightEquiv = e.weightEquiv :=
  (rfl)

/-- The flip of the identity equivalence is the identity equivalence of the flipped pairing. -/
@[simp]
theorem flip_id : (Equiv.id P).flip = Equiv.id P.flip :=
  (rfl)

/-- Flipping reverses the order of composition of equivalences of root pairings. -/
@[simp]
theorem flip_comp (g : Q.Equiv S) (f : P.Equiv Q) : (g.comp f).flip = f.flip.comp g.flip :=
  (rfl)

/-- Flipping commutes with inverting an equivalence of root pairings. -/
@[simp]
theorem flip_symm (e : P.Equiv Q) : (symm P Q e).flip = symm Q.flip P.flip e.flip :=
  (rfl)

/-- Flipping reverses products of automorphisms of a root pairing.

Not a {tactic}`simp` lemma: {tactic}`simp` rewrites the product to {name}`RootPairing.Equiv.comp`
({name}`RootPairing.Equiv.mul_eq_comp`), and {name}`RootPairing.Equiv.flip_comp` then applies. -/
theorem flip_mul (f g : P.Aut) : (f * g).flip = g.flip * f.flip :=
  (rfl)

/-- The flip of the identity automorphism is the identity automorphism. -/
@[simp]
theorem flip_one : (1 : P.Aut).flip = 1 :=
  (rfl)

/-- Flipping commutes with inverting an automorphism of a root pairing. -/
@[simp]
theorem flip_inv (f : P.Aut) : f⁻¹.flip = f.flip⁻¹ :=
  (rfl)

/-- Flipping preserves the product of two automorphisms of a root pairing exactly when they commute.
Since flipping reverses products ({name}`RootPairing.Equiv.flip_mul`), it is not itself a group
homomorphism {lean}`P.Aut → P.flip.Aut` once {lean}`P.Aut` is nonabelian;
{forward}`RootPairing.Equiv.autFlip` composes it with inversion to obtain one. -/
theorem flip_mul_eq_flip_mul_flip_iff (f g : P.Aut) :
    (f * g).flip = f.flip * g.flip ↔ Commute f g := by
  rw [flip_mul, ← flip_mul, ← flip_mul, flip_injective.eq_iff, commute_iff_eq, eq_comm]

/-- *The automorphism groups of a root pairing and of its flip are isomorphic.* The automorphism
$`f` corresponds to $`\operatorname{flip}(f^{-1})`, which permutes the root indices as $`f` does
({forward}`RootPairing.Equiv.indexEquiv_autFlip`) and acts on the coweight space, the weight space
of the flipped pairing, by the inverse $`\operatorname{coweightEquiv}(f)^{-1}` of the transpose of
the action of $`f` on weights ({forward}`RootPairing.Equiv.weightEquiv_autFlip`). -/
noncomputable def autFlip (P : RootPairing ι R M N) : P.Aut ≃* P.flip.Aut where
  toFun f := f⁻¹.flip
  -- `P.flip.flip` is `P` by definition, so `g⁻¹.flip` is an automorphism of `P`.
  invFun g := (g⁻¹.flip : P.Aut)
  left_inv f := (flip_inv (f⁻¹.flip)).trans (inv_inv f)
  right_inv g := (flip_inv (g⁻¹.flip : P.Aut)).trans (inv_inv g)
  map_mul' f g := by rw [mul_inv_rev, flip_mul]

/-- {lean}`autFlip P f` is the flip of the inverse of {lean}`f`. -/
theorem autFlip_apply (f : P.Aut) : autFlip P f = f⁻¹.flip :=
  (rfl)

/-- The inverse of {lean}`autFlip P` sends an automorphism of {lean}`P.flip` to the flip of its
inverse. -/
theorem autFlip_symm_apply (g : P.flip.Aut) : (autFlip P).symm g = (g⁻¹.flip : P.Aut) :=
  (rfl)

/-- {lean}`autFlip P f` permutes the root indices as {lean}`f` does. -/
@[simp]
theorem indexEquiv_autFlip (f : P.Aut) : (autFlip P f).indexEquiv = f.indexEquiv :=
  (rfl)

/-- {lean}`autFlip P f` acts on the coweight space by the inverse of the coweight-space map of
{lean}`f`, the transpose of its action on weights. Since an automorphism is determined by its
weight-space map ({name}`RootPairing.Equiv.weightHom_injective`), this characterizes
{name}`autFlip`. -/
@[simp]
theorem weightEquiv_autFlip (f : P.Aut) : (autFlip P f).weightEquiv = f.coweightEquiv.symm :=
  -- Both sides apply the coweight-space map of `f⁻¹`, which is `f.coweightEquiv.symm` by the
  -- definition of `RootPairing.Equiv.symm`.
  LinearEquiv.ext fun _ ↦ rfl

/-- The coweight-space map of {lean}`autFlip P f`, a map of the weight space of {lean}`P`, is the
inverse of the weight-space map of {lean}`f`. -/
@[simp]
theorem coweightEquiv_autFlip (f : P.Aut) : (autFlip P f).coweightEquiv = f.weightEquiv.symm :=
  -- As for `RootPairing.Equiv.weightEquiv_autFlip`, with the weight-space map of `f⁻¹`.
  LinearEquiv.ext fun _ ↦ rfl

/-- {lean}`autFlip P f` acts on root indices as {lean}`f` does. -/
@[simp]
theorem autFlip_smul_index (f : P.Aut) (i : ι) : autFlip P f • i = f • i :=
  (rfl)

/-- {lean}`autFlip P f` acts on the coweight space {lean}`N` (the weight space of {lean}`P.flip`) by
{lean}`f.coweightEquiv.symm`. -/
@[simp]
theorem autFlip_smul_coweight (f : P.Aut) (y : N) :
    autFlip P f • y = f.coweightEquiv.symm y :=
  -- `P.flip.Aut` acts on the weight space `N` of `P.flip` via `weightHom P.flip`, so
  -- `autFlip P f • y` unfolds definitionally to `(autFlip P f).weightEquiv y`.
  congrArg (fun e : N ≃ₗ[R] N ↦ e y) (weightEquiv_autFlip f)

open Pointwise in
/-- {lean}`autFlip P f` acts on sets of root indices as {lean}`f` does. -/
@[simp]
theorem autFlip_smul_set (f : P.Aut) (s : Set ι) : autFlip P f • s = f • s := by
  simp only [← Set.image_smul, autFlip_smul_index]

open Pointwise in
/-- {lean}`autFlip P f` stabilizes a set of root indices exactly when {lean}`f` does. Applied to the
support of a base $`b`, which is also the support of $`\operatorname{flip}(b)`
({name}`RootPairing.Base.flip_support`), this says that {name}`autFlip` carries the automorphisms
preserving $`b` onto those preserving the flipped base. -/
theorem autFlip_mem_stabilizer_iff {f : P.Aut} {s : Set ι} :
    autFlip P f ∈ MulAction.stabilizer P.flip.Aut s ↔ f ∈ MulAction.stabilizer P.Aut s := by
  simp only [MulAction.mem_stabilizer_iff, autFlip_smul_set]

/-- An automorphism {lean}`f` acting on weights and {lean}`autFlip P f` acting on coweights preserve
the pairing: $`\langle f(x), (\operatorname{autFlip}(P, f))(y)\rangle = \langle x, y\rangle`, so
{lean}`autFlip P f` is the contragredient of {lean}`f`. -/
theorem toLinearMap_weightEquiv_autFlip (f : P.Aut) (x : M) (y : N) :
    P.toLinearMap (f.weightEquiv x) ((autFlip P f).weightEquiv y) = P.toLinearMap x y := by
  rw [toLinearMap_weightEquiv, weightEquiv_autFlip, LinearEquiv.apply_symm_apply]

/-- {name}`autFlip` sends the reflection in the root $`\alpha_i` to the reflection of the flipped
pairing in its root $`\alpha_i^\vee`. -/
@[simp]
theorem autFlip_reflection (i : ι) :
    autFlip P (Equiv.reflection P i) = Equiv.reflection P.flip i := by
  apply weightHom_injective
  ext x
  simp [LinearEquiv.symm_apply_eq, ← coreflection_eq_flip_reflection]

/-- {name}`autFlip` carries the Weyl group of {lean}`P` into the Weyl group of {lean}`P.flip`. -/
theorem autFlip_mem_weylGroup {f : P.Aut} (hf : f ∈ P.weylGroup) :
    autFlip P f ∈ P.flip.weylGroup := by
  rw [weylGroup, ← range_domRestrict_weylGroup (P := P) (f := (autFlip P).toMonoidHom)
    (autFlip_reflection (P := P))]
  exact ⟨⟨f, hf⟩, rfl⟩

/-- {lean}`autFlip P f` lies in the Weyl group of {lean}`P.flip` if and only if {lean}`f` lies in
the Weyl group of {lean}`P`. -/
@[simp]
theorem autFlip_mem_weylGroup_iff {f : P.Aut} :
    autFlip P f ∈ P.flip.weylGroup ↔ f ∈ P.weylGroup := by
  refine ⟨fun hf ↦ ?_, autFlip_mem_weylGroup⟩
  have h : (autFlip P).symm (autFlip P f) ∈ P.weylGroup :=
    autFlip_mem_weylGroup (P := P.flip) hf
  simpa only [MulEquiv.symm_apply_apply] using h

end Equiv

/-- *The Weyl groups of a root pairing and of its flip are isomorphic*, by the restriction of
{name}`RootPairing.Equiv.autFlip`. An element $`w` of the Weyl group of {lean}`P` corresponds to the
element of the Weyl group of {lean}`P.flip` acting on the coweight space {lean}`N`, the weight space
of {lean}`P.flip`, by the inverse $`\operatorname{coweightEquiv}(w)^{-1}` of the coweight action of
$`w` ({forward}`RootPairing.weylGroupFlipEquiv_smul`). -/
noncomputable def weylGroupFlipEquiv (P : RootPairing ι R M N) :
    P.weylGroup ≃* P.flip.weylGroup :=
  ((Equiv.autFlip P).subgroupMap P.weylGroup).trans <| MulEquiv.subgroupCongr <| by
    ext g
    refine ⟨?_, fun hg ↦ ⟨(Equiv.autFlip P).symm g, ?_, MulEquiv.apply_symm_apply _ g⟩⟩
    · rintro ⟨f, hf, rfl⟩
      exact Equiv.autFlip_mem_weylGroup hf
    · rwa [SetLike.mem_coe, ← Equiv.autFlip_mem_weylGroup_iff, MulEquiv.apply_symm_apply]

/-- The isomorphism of Weyl groups is {name}`RootPairing.Equiv.autFlip` on the underlying
automorphisms. -/
@[simp]
theorem coe_weylGroupFlipEquiv_apply (P : RootPairing ι R M N) (w : P.weylGroup) :
    (weylGroupFlipEquiv P w : P.flip.Aut) = Equiv.autFlip P w :=
  (rfl)

/-- The inverse isomorphism of Weyl groups is the inverse of {name}`RootPairing.Equiv.autFlip` on
the underlying automorphisms. -/
@[simp]
theorem coe_weylGroupFlipEquiv_symm_apply (P : RootPairing ι R M N) (g : P.flip.weylGroup) :
    ((weylGroupFlipEquiv P).symm g : P.Aut) = (Equiv.autFlip P).symm g :=
  (rfl)

/-- The element of the Weyl group of {lean}`P.flip` corresponding to {lean}`w` acts on the coweight
space {lean}`N` by the inverse of the coweight action of {lean}`w`. -/
@[simp]
theorem weylGroupFlipEquiv_smul (P : RootPairing ι R M N) (w : P.weylGroup) (y : N) :
    weylGroupFlipEquiv P w • y = (w : P.Aut).coweightEquiv.symm y :=
  Equiv.autFlip_smul_coweight (w : P.Aut) y

end RootPairing
