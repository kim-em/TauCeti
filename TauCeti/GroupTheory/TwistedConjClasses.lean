/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted conjugacy classes of a group endomorphism

Let $`\sigma` be an endomorphism of a group $`G`. Two elements $`a` and $`b` are $`\sigma`-conjugate
when $`a = x \cdot b \cdot \sigma(x)^{-1}` for some $`x : G`, that is, when they lie in one orbit of
the twisted conjugation action {name}`MonoidHom.twistedConjAction`. The set of $`\sigma`-conjugacy
classes is {forward}`MonoidHom.TwistedConjClasses` σ. When $`\sigma` is the Frobenius endomorphism
of the group of points of an algebraic group over the algebraic closure of a finite field, this is
the first cohomology set $`H^1(\sigma, G)` of Dudas and Michel, and the class of $`1` is the image
of the Lang map $`x \mapsto x \cdot \sigma(x)^{-1}`, Mathlib's {name}`MonoidHom.commutatorMap`.

This file develops the functoriality of these classes and the two tools used to compare them
along a surjective homomorphism.

* _Twisting._ For $`b : G`, right multiplication by $`b` carries the classes of the twisted
  endomorphism $`x \mapsto b \cdot \sigma(x) \cdot b^{-1}` bijectively onto the classes of
  $`\sigma`, sending the class of $`1` to the class of $`b`
  ({forward}`MonoidHom.TwistedConjClasses.mulRightEquiv`). Hence $`a \cdot b` is $`\sigma`-conjugate
  to $`b` exactly when $`a` is a Lang value of the twisted endomorphism
  ({forward}`MonoidHom.TwistedConjClasses.mk_mul_eq_mk_iff`).
* _The component-group lemma._ Let $`\kappa : G \to G'` be a surjective homomorphism intertwining
  $`\sigma` with an endomorphism $`\tau` of $`G'`. The induced map on classes is surjective
  ({forward}`MonoidHom.TwistedConjClasses.map_surjective`), and two classes have the same image
  exactly when they have representatives differing by an element of the kernel
  ({forward}`MonoidHom.TwistedConjClasses.map_mk_eq_map_mk_iff`). It is injective exactly when, for
  every $`b : G`, each element of the kernel is a Lang value of
  $`x \mapsto b \cdot \sigma(x) \cdot b^{-1}`
  ({forward}`MonoidHom.TwistedConjClasses.map_injective_iff`). For a $`\sigma`-stable normal
  subgroup $`N` on which every twisted Lang map is surjective, the quotient map therefore induces a
  bijection $`H^1(\sigma, G) \simeq H^1(\sigma, G / N)`
  ({forward}`MonoidHom.TwistedConjClasses.map_mk'_bijective`). For the stabilizer of a point under
  an algebraic group and its identity component, the hypothesis is Lang's theorem for the twisted
  endomorphisms, and the lemma identifies the classes of the stabilizer with those of its component
  group.

## Main definitions

* {forward}`MonoidHom.TwistedConjClasses` σ: the set of $`\sigma`-conjugacy classes of $`G`.
* {forward}`MonoidHom.TwistedConjClasses.mk` σ g: the class of $`g`.
* {forward}`MonoidHom.TwistedConjClasses.lift`: a function constant on $`\sigma`-conjugacy classes
  descends.
* {forward}`MonoidHom.TwistedConjClasses.map` κ hκ: the map on classes induced by a homomorphism
  $`\kappa` with $`\kappa \circ \sigma = \tau \circ \kappa`.
* {forward}`MonoidHom.TwistedConjClasses.mulRightEquiv` σ b: the twisting bijection.

## Main results

* {forward}`MonoidHom.TwistedConjClasses.mk_eq_mk_one_iff`: the class of $`1` is the image of the
  Lang map.
* {forward}`MonoidHom.TwistedConjClasses.subsingleton_iff`: there is one class exactly when the Lang
  map is surjective.
* {forward}`MonoidHom.TwistedConjClasses.map_injective_iff` and
  {forward}`MonoidHom.TwistedConjClasses.map_mk'_bijective`: the component-group lemma, as an
  injectivity criterion for a surjective homomorphism and as a bijection for a quotient.

## References

* O. Dudas and J. Michel, _Lectures on finite reductive groups and their representations_ (2015),
  §7.2 for the definition of $`H^1(\sigma, G)` and the twisting argument, Proposition 7.4 for the
  triviality of $`H^1(\sigma, G)`, and Lemma 7.6(ii) for the component-group lemma.
-/

public section

namespace MonoidHom

variable {G G' G'' : Type*} [Group G] [Group G'] [Group G'']

/-- The set $`H^1(\sigma, G)` of twisted conjugacy classes of a group endomorphism {lean}`σ`: the
quotient of {lean}`G` by the relation identifying $`g` with $`x \cdot g \cdot \sigma(x)^{-1}` for
every $`x`. It is the orbit space of the action {lean}`MonoidHom.twistedConjAction σ`. -/
abbrev TwistedConjClasses (σ : G →* G) : Type _ :=
  @MulAction.orbitRel.Quotient G G _ σ.twistedConjAction

namespace TwistedConjClasses

variable (σ : G →* G) {τ : G' →* G'} {υ : G'' →* G''}

/-- The {lean}`σ`-twisted conjugacy class of an element. -/
def mk (g : G) : σ.TwistedConjClasses :=
  Quotient.mk _ g

/-- The class of {lean}`g` in the orbit space of the twisted conjugation action is {lean}`mk σ g`,
the normal form for a twisted conjugacy class. -/
@[simp]
theorem quotientMk_eq_mk (g : G) : (⟦g⟧ : σ.TwistedConjClasses) = mk σ g :=
  (rfl)

/-- Every twisted conjugacy class is the class of an element. -/
theorem mk_surjective : Function.Surjective (mk σ) :=
  Quotient.mk_surjective

variable {σ}

/-- The elements {lean}`a` and {lean}`b` have the same {lean}`σ`-twisted conjugacy class exactly
when $`a = x \cdot b \cdot \sigma(x)^{-1}` for some $`x`. -/
theorem mk_eq_mk_iff {a b : G} : mk σ a = mk σ b ↔ ∃ x, x * b * (σ x)⁻¹ = a := by
  simp only [mk, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
    twistedConjAction_smul]

/-- The element {lean}`x * g * (σ x)⁻¹` is {lean}`σ`-conjugate to {lean}`g`. -/
@[simp]
theorem mk_mul_mul_inv (x g : G) : mk σ (x * g * (σ x)⁻¹) = mk σ g :=
  mk_eq_mk_iff.mpr ⟨x, rfl⟩

/-- The element {lean}`x⁻¹ * g * σ x` is {lean}`σ`-conjugate to {lean}`g`. -/
@[simp]
theorem mk_inv_mul_mul (x g : G) : mk σ (x⁻¹ * g * σ x) = mk σ g :=
  mk_eq_mk_iff.mpr ⟨x⁻¹, by rw [map_inv, inv_inv]⟩

/-- An element is {lean}`σ`-conjugate to $`1` exactly when it is a value $`x \cdot \sigma(x)^{-1}`
of the Lang map. -/
theorem mk_eq_mk_one_iff {g : G} : mk σ g = mk σ 1 ↔ g ∈ Set.range (commutatorMap σ) := by
  simp [mk_eq_mk_iff, div_eq_mul_inv]

variable (σ) in
/-- There is exactly one {lean}`σ`-twisted conjugacy class, that is $`H^1(\sigma, G)` is trivial,
exactly when the Lang map $`x \mapsto x \cdot \sigma(x)^{-1}` is surjective. -/
theorem subsingleton_iff :
    Subsingleton σ.TwistedConjClasses ↔ Function.Surjective (commutatorMap σ) := by
  refine ⟨fun h g ↦ mk_eq_mk_one_iff.mp (Subsingleton.elim _ _), fun h ↦ ⟨fun c c' ↦ ?_⟩⟩
  obtain ⟨a, rfl⟩ := mk_surjective σ c
  obtain ⟨b, rfl⟩ := mk_surjective σ c'
  rw [mk_eq_mk_one_iff.mpr (h a), mk_eq_mk_one_iff.mpr (h b)]

section Lift

variable {α : Type*}

/-- A function on {lean}`G` that is constant on {lean}`σ`-twisted conjugacy classes descends to the
set of classes. -/
def lift (f : G → α) (hf : ∀ x g, f (x * g * (σ x)⁻¹) = f g) : σ.TwistedConjClasses → α :=
  @TauCeti.MulAction.orbitRelQuotientLift G G _ σ.twistedConjAction α f fun x g ↦
    (congrArg f (twistedConjAction_smul σ x g)).trans (hf x g)

/-- The descent of {lean}`f` sends the class of {lean}`g` to {lean}`f g`. -/
@[simp]
theorem lift_mk (f : G → α) (hf : ∀ x g, f (x * g * (σ x)⁻¹) = f g) (g : G) :
    lift f hf (mk σ g) = f g := by
  simp only [← quotientMk_eq_mk, lift, TauCeti.MulAction.orbitRelQuotientLift_mk]

end Lift

section Map

/-- A homomorphism {lean}`κ` intertwining {lean}`σ` with {lean}`τ` induces a map from the
{lean}`σ`-twisted conjugacy classes to the {lean}`τ`-twisted conjugacy classes. -/
def map (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) : σ.TwistedConjClasses → τ.TwistedConjClasses :=
  @MulActionHom.orbitRelQuotientMap G G _ σ.twistedConjAction G' G' _ τ.twistedConjAction κ
    (@MulActionHom.mk G G' κ G σ.twistedConjAction.toSMul G' τ.twistedConjAction.toSMul κ
      fun x g ↦ by
        have h : κ (σ x) = τ (κ x) := DFunLike.congr_fun hκ x
        simp only [twistedConjAction_smul, map_mul, map_inv, h])

/-- The induced map sends the class of {lean}`g` to the class of {lean}`κ g`. -/
@[simp]
theorem map_mk (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) (g : G) :
    map κ hκ (mk σ g) = mk τ (κ g) := by
  simp only [← quotientMk_eq_mk, map, MulActionHom.orbitRelQuotientMap_mk]
  -- The equivariant map in `map` is the structure constructor applied to `κ`, and Mathlib has no
  -- lemma evaluating the coercion of `MulActionHom.mk`: its value at `g` is `κ g` by `rfl`.
  rfl

/-- The identity homomorphism induces the identity on twisted conjugacy classes. -/
@[simp]
theorem map_id (h : (MonoidHom.id G).comp σ = σ.comp (MonoidHom.id G))
    (c : σ.TwistedConjClasses) : map (MonoidHom.id G) h c = c := by
  obtain ⟨g, rfl⟩ := mk_surjective σ c
  rw [map_mk, MonoidHom.id_apply]

/-- The map on twisted conjugacy classes induced by a composite is the composite of the induced
maps. -/
theorem map_map (κ : G →* G') (hκ : κ.comp σ = τ.comp κ) (κ' : G' →* G'')
    (hκ' : κ'.comp τ = υ.comp κ') (h : (κ'.comp κ).comp σ = υ.comp (κ'.comp κ))
    (c : σ.TwistedConjClasses) : map κ' hκ' (map κ hκ c) = map (κ'.comp κ) h c := by
  obtain ⟨g, rfl⟩ := mk_surjective σ c
  simp only [map_mk, MonoidHom.comp_apply]

/-- A surjective homomorphism induces a surjection on twisted conjugacy classes. -/
theorem map_surjective {κ : G →* G'} (hκ : κ.comp σ = τ.comp κ) (hs : Function.Surjective κ) :
    Function.Surjective (map κ hκ) := fun c ↦ by
  obtain ⟨g', rfl⟩ := mk_surjective τ c
  obtain ⟨g, rfl⟩ := hs g'
  exact ⟨mk σ g, map_mk κ hκ g⟩

end Map

section Twist

variable (σ) in
/-- Twisting: right multiplication by {lean}`b` is a bijection from the twisted conjugacy classes of
the endomorphism $`x \mapsto b \cdot \sigma(x) \cdot b^{-1}` onto those of {lean}`σ`. It sends the
class of $`1` to the class of {lean}`b`. -/
def mulRightEquiv (b : G) :
    ((MulAut.conj b : G →* G).comp σ).TwistedConjClasses ≃ σ.TwistedConjClasses :=
  @TauCeti.MulAction.orbitRelQuotientCongr G G _ ((MulAut.conj b : G →* G).comp σ).twistedConjAction
    G G _ σ.twistedConjAction (MulEquiv.refl G) (Equiv.mulRight b) fun x g ↦ by
      rw [twistedConjAction_smul, twistedConjAction_smul]
      simp only [Equiv.coe_mulRight, MulEquiv.refl_apply, MonoidHom.comp_apply,
        MonoidHom.coe_ofClass, MulAut.conj_apply]
      group

/-- The twisting bijection sends the class of {lean}`g` to the class of $`g \cdot b`. -/
@[simp]
theorem mulRightEquiv_mk (b g : G) : mulRightEquiv σ b (mk _ g) = mk σ (g * b) := by
  simp only [← quotientMk_eq_mk, mulRightEquiv, TauCeti.MulAction.orbitRelQuotientCongr_mk,
    Equiv.coe_mulRight]

/-- The inverse of the twisting bijection sends the class of {lean}`g` to the class of
$`g \cdot b^{-1}`. -/
@[simp]
theorem mulRightEquiv_symm_mk (b g : G) :
    (mulRightEquiv σ b).symm (mk σ g) = mk _ (g * b⁻¹) := by
  simp only [← quotientMk_eq_mk, mulRightEquiv, TauCeti.MulAction.orbitRelQuotientCongr_symm_mk,
    Equiv.mulRight_symm_apply]

/-- The element $`a \cdot b` is {lean}`σ`-conjugate to {lean}`b` exactly when {lean}`a` is a value
of the Lang map of the twisted endomorphism $`x \mapsto b \cdot \sigma(x) \cdot b^{-1}`. -/
theorem mk_mul_eq_mk_iff {a b : G} :
    mk σ (a * b) = mk σ b ↔ a ∈ Set.range (commutatorMap ((MulAut.conj b : G →* G).comp σ)) := by
  rw [← mk_eq_mk_one_iff, ← (mulRightEquiv σ b).apply_eq_iff_eq, mulRightEquiv_mk,
    mulRightEquiv_mk, one_mul]

end Twist

section Surjective

variable {κ : G →* G'}

/-- Two twisted conjugacy classes have the same image under a surjective homomorphism {lean}`κ`
exactly when they have representatives that differ by an element of the kernel of {lean}`κ`. -/
theorem map_mk_eq_map_mk_iff (hκ : κ.comp σ = τ.comp κ) (hs : Function.Surjective κ) {a b : G} :
    map κ hκ (mk σ a) = map κ hκ (mk σ b) ↔ ∃ n ∈ κ.ker, mk σ a = mk σ (n * b) := by
  have h (x : G) : κ (σ x) = τ (κ x) := DFunLike.congr_fun hκ x
  refine ⟨fun hab ↦ ?_, fun ⟨n, hn, hab⟩ ↦ ?_⟩
  · rw [map_mk, map_mk] at hab
    obtain ⟨y, hy⟩ := mk_eq_mk_iff.mp hab
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨x⁻¹ * a * σ x * b⁻¹, ?_, mk_eq_mk_iff.mpr ⟨x, by group⟩⟩
    simp only [mem_ker, map_mul, map_inv, h, ← hy]
    group
  · rw [hab, map_mk, map_mk, map_mul, mem_ker.mp hn, one_mul]

/-- The injectivity criterion behind the component-group lemma. The map on twisted conjugacy classes
induced by a surjective homomorphism {lean}`κ` is injective exactly when, for every $`b`, each
element of the kernel of {lean}`κ` is a value of the Lang map of the twisted endomorphism
$`x \mapsto b \cdot \sigma(x) \cdot b^{-1}`. -/
theorem map_injective_iff (hκ : κ.comp σ = τ.comp κ) (hs : Function.Surjective κ) :
    Function.Injective (map κ hκ) ↔ ∀ b : G,
      (κ.ker : Set G) ⊆ Set.range (commutatorMap ((MulAut.conj b : G →* G).comp σ)) := by
  refine ⟨fun hinj b n hn ↦ mk_mul_eq_mk_iff.mp (hinj ?_), fun h c c' hcc' ↦ ?_⟩
  · rw [map_mk, map_mk, map_mul, mem_ker.mp hn, one_mul]
  · obtain ⟨a, rfl⟩ := mk_surjective σ c
    obtain ⟨b, rfl⟩ := mk_surjective σ c'
    obtain ⟨n, hn, hab⟩ := (map_mk_eq_map_mk_iff hκ hs).mp hcc'
    rw [hab, mk_mul_eq_mk_iff.mpr (h b hn)]

/-- *The component-group lemma*. Let {lean}`N` be a normal subgroup stable under {lean}`σ` such that
for every $`b` each element of {lean}`N` is a value of the Lang map of the twisted endomorphism
$`x \mapsto b \cdot \sigma(x) \cdot b^{-1}`, for instance because each of these Lang maps is
surjective on {lean}`N`. Then the quotient map induces a bijection
$`H^1(\sigma, G) \simeq H^1(\sigma, G / N)` on twisted conjugacy classes, for the endomorphism of
$`G / N` induced by {lean}`σ`. -/
theorem map_mk'_bijective (N : Subgroup G) [N.Normal] (hN : N ≤ N.comap σ)
    (h : ∀ b : G,
      (N : Set G) ⊆ Set.range (commutatorMap ((MulAut.conj b : G →* G).comp σ))) :
    Function.Bijective (map (τ := QuotientGroup.map N N σ hN) (QuotientGroup.mk' N)
      (MonoidHom.ext fun x ↦ (QuotientGroup.map_mk' N N σ hN x).symm)) :=
  ⟨(map_injective_iff _ (QuotientGroup.mk'_surjective N)).mpr (by rwa [QuotientGroup.ker_mk']),
    map_surjective _ (QuotientGroup.mk'_surjective N)⟩

end Surjective

end TwistedConjClasses

end MonoidHom
