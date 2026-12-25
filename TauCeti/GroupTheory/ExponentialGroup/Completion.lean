/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.Data.Int.Cast.Lemmas
public import TauCeti.GroupTheory.ExponentialGroup.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Completions of a group with respect to a ring of exponents

Let $`A` be a ring and $`G` a group. An _$`A`-completion_ (_tensor $`A`-completion_) of $`G` is an
$`A`-group $`K` with a homomorphism $`\mu` from $`G` to $`K` such that every group
homomorphism $`\varphi : G \to H` to an $`A`-group $`H` factors as $`\varphi = \psi \circ \mu`
for a unique $`A`-homomorphism $`\psi : K \to H`. The $`\mathbb{Z}[t]`-completion of a free
group $`F` is Lyndon's free $`\mathbb{Z}[t]`-group $`F^{\mathbb{Z}[t]}`.

This file states the universal property as a predicate
{forward}`TauCeti.IsExponentialGroup.IsCompletion` (for $`A` and μ) on the homomorphism $`\mu`,
proves that it determines $`K` up to a unique isomorphism commuting with $`\mu` and with
exponentiation, and shows that the $`A`-completion of the infinite cyclic group is the additive
group of $`A`, with $`n \mapsto (n : A)`: the free $`A`-group on one generator.

## Main definitions

* {forward}`TauCeti.IsExponentialGroup.IsCompletion` (for $`A` and μ): the universal property of an
  $`A`-completion.
* {forward}`TauCeti.IsExponentialGroup.IsCompletion.lift`: the $`A`-homomorphism extending a
  homomorphism to an $`A`-group.
* {forward}`TauCeti.IsExponentialGroup.IsCompletion.mulEquiv`: the isomorphism between two
  $`A`-completions of one group.
* {forward}`TauCeti.IsExponentialGroup.IsCompletion.retraction`: for a ring homomorphism $`f` from
  $`A` to $`\mathbb{Z}`, the retraction $`r` of an $`A`-completion onto $`G`, with
  $`r (x^a) = r x^f a`, when $`G` lies in the universe $`w` of the universal property.

## Main results

* {forward}`TauCeti.IsExponentialGroup.IsCompletion.hom_ext`: $`A`-homomorphisms out of an
  $`A`-completion that agree on the image of $`\mu` are equal.
* {forward}`TauCeti.IsExponentialGroup.IsCompletion.eq_mulEquiv`: the isomorphism between two
  $`A`-completions is the only one commuting with the completion maps and with exponentiation.
* {forward}`TauCeti.IsExponentialGroup.IsCompletion.injective_of_injective`: the map of an
  $`A`-completion of $`G` is injective as soon as $`G` embeds in some $`A`-group in the universe
  $`w` of the universal property.
* {forward}`TauCeti.IsExponentialGroup.IsCompletion.eq_retraction`: the retraction is the only
  homomorphism $`r` with $`r \circ \mu = id` and $`r (x^a) = r x^f a`.
* {forward}`TauCeti.IsExponentialGroup.IsCompletion.pow_ne_one_of_pow_ne_one`: a power $`\mu g^a` in
  an $`A`-completion is nontrivial as soon as $`\varphi g^a` is nontrivial for some homomorphism
  $`\varphi` from $`G` to an $`A`-group in the universe $`w` of the universal property. For $`G`
  itself in the universe $`w`,
  {forward (full := TauCeti.IsExponentialGroup.IsCompletion.pow_ne_one_of_zpow_ne_one)}`pow_ne_one_of_zpow_ne_one`
  is the case of the exponentiation $`g^a = g^f a` of $`G` given by a ring homomorphism $`f` from
  $`A` to $`\mathbb{Z}`.
* {forward}`TauCeti.IsExponentialGroup.isCompletion_intCast`: for a commutative ring $`A`, the map
  (a monoid homomorphism from $`\operatorname{Multiplicative}(\mathbb{Z})` to
  $`\operatorname{Multiplicative}(A)`), $`n \mapsto (n : A)`, is an $`A`-completion.

## Implementation notes

The universal property quantifies over the $`A`-groups $`H` of one universe, which is a universe
parameter of {forward (full := TauCeti.IsExponentialGroup.IsCompletion)}`IsCompletion` (the first
one). The comparison isomorphism
{forward (full := TauCeti.IsExponentialGroup.IsCompletion.mulEquiv)}`IsCompletion.mulEquiv` is
therefore stated for two completions living in that universe, and the retraction onto $`G`, which
extends the identity of $`G`, for groups $`G` in that universe.

{forward (full := TauCeti.IsExponentialGroup.IsCompletion)}`IsCompletion` is a structure, whose
target $`K` carries its $`A`-group structure as an instance argument: the universal property itself
mentions only the exponentiation of $`K`.

{forward (full := TauCeti.IsExponentialGroup.isCompletion_intCast)}`isCompletion_intCast` uses the
exponentiation of {forward_lean}`Multiplicative A` by $`A`, a scoped instance activated
by {syntax command}`open scoped TauCeti.IsExponentialGroup.MultiplicativePow`, and the
$`A`-homomorphisms {forward}`TauCeti.IsExponentialGroup.powHom` $`g` from
{forward_lean}`Multiplicative A` to $`H`, $`\operatorname{ofAdd}(a) \mapsto g^a`.

## References

* A. G. Myasnikov, V. N. Remeslennikov, D. E. Serbin, *Regular free length functions on Lyndon's
  free $`\mathbb{Z}[t]`-group $`F^{\mathbb{Z}[t]}`*, §2.1.
* O. Kharlampovich, A. Myasnikov, _Irreducible affine varieties over a free group. I_, §1,
  Definition 7.
* A. G. Myasnikov, V. N. Remeslennikov, *Exponential groups. II. Extensions of centralizers and
  tensor completion of CSA-groups*, Internat. J. Algebra Comput. 6 (1996).
-/

public section

universe w uA uG uK

namespace TauCeti

namespace IsExponentialGroup

section Completion

variable (A : Type uA) [Semiring A] {G : Type uG} [Group G]

/-- The universal property of an {lean}`A`-completion of the group {lean}`G`, for a homomorphism
{lean}`μ : G →* K` to an {lean}`A`-group {lean}`K`: every homomorphism from {lean}`G` to an
{lean}`A`-group $`H` factors through {lean}`μ` by a unique homomorphism $`K \to H` commuting with
exponentiation. The {lean}`A`-groups $`H` range over the universe $`w`. -/
structure IsCompletion {K : Type uK} [Group K] [Pow K A] [IsExponentialGroup A K]
    (μ : G →* K) : Prop where
  /-- Every homomorphism from {lean}`G` to an {lean}`A`-group {lean}`H` is $`\psi \circ \mu` for a
  unique homomorphism $`\psi : K \to H` commuting with exponentiation. -/
  existsUnique (H : Type w) [Group H] [Pow H A] [IsExponentialGroup A H] (φ : G →* H) :
    ∃! ψ : ExponentialHom A K H, ψ.toMonoidHom.comp μ = φ

variable {A}

theorem isCompletion_iff {K : Type uK} [Group K] [Pow K A] [IsExponentialGroup A K]
    {μ : G →* K} :
    IsCompletion.{w} A μ ↔ ∀ (H : Type w) [Group H] [Pow H A] [IsExponentialGroup A H]
      (φ : G →* H), ∃! ψ : ExponentialHom A K H, ψ.toMonoidHom.comp μ = φ :=
  ⟨fun h => h.existsUnique, fun h => ⟨h⟩⟩

namespace IsCompletion

section Lift

variable {K : Type uK} [Group K] [Pow K A] [IsExponentialGroup A K] {μ : G →* K}
  {H : Type w} [Group H] [Pow H A] [IsExponentialGroup A H]

/-- The homomorphism commuting with exponentiation that extends {lean}`φ : G →* H` along an
{lean}`A`-completion {lean}`μ : G →* K`. -/
noncomputable def lift (h : IsCompletion.{w} A μ) (φ : G →* H) : ExponentialHom A K H :=
  (h.existsUnique H φ).exists.choose

@[simp]
theorem lift_comp (h : IsCompletion.{w} A μ) (φ : G →* H) : (h.lift φ).toMonoidHom.comp μ = φ :=
  (h.existsUnique H φ).exists.choose_spec

@[simp]
theorem lift_eq (h : IsCompletion.{w} A μ) (φ : G →* H) (g : G) : h.lift φ (μ g) = φ g :=
  DFunLike.congr_fun (h.lift_comp φ) g

/-- Homomorphisms commuting with exponentiation, out of an {lean}`A`-completion {lean}`μ : G →* K`,
are equal if they agree on the image of {lean}`μ`. -/
theorem hom_ext (h : IsCompletion.{w} A μ) {ψ ψ' : ExponentialHom A K H}
    (hψ : ψ.toMonoidHom.comp μ = ψ'.toMonoidHom.comp μ) : ψ = ψ' :=
  (h.existsUnique H (ψ'.toMonoidHom.comp μ)).unique hψ rfl

/-- The extension of {lean}`φ` along an {lean}`A`-completion is the only homomorphism commuting with
exponentiation that restricts to {lean}`φ`. -/
theorem eq_lift (h : IsCompletion.{w} A μ) {φ : G →* H} {ψ : ExponentialHom A K H}
    (hψ : ψ.toMonoidHom.comp μ = φ) : ψ = h.lift φ :=
  h.hom_ext (hψ.trans (h.lift_comp φ).symm)

/-- Composing the extension of {lean}`φ` with a homomorphism {lean}`f` commuting with exponentiation
gives the extension of $`f \circ \varphi`. -/
@[simp]
theorem comp_lift (h : IsCompletion.{w} A μ) {H' : Type w} [Group H'] [Pow H' A]
    [IsExponentialGroup A H'] (f : ExponentialHom A H H') (φ : G →* H) :
    f.comp (h.lift φ) = h.lift (f.toMonoidHom.comp φ) :=
  h.eq_lift <| by rw [ExponentialHom.toMonoidHom_comp, MonoidHom.comp_assoc, lift_comp]

/-- The map {lean}`μ : G →* K` of an {lean}`A`-completion is injective as soon as {lean}`G` embeds
in some {lean}`A`-group {lean}`H` in the universe $`w` of the universal property. -/
theorem injective_of_injective (h : IsCompletion.{w} A μ) {φ : G →* H} (hφ : Function.Injective φ) :
    Function.Injective μ :=
  .of_comp (f := h.lift φ) fun _ _ hg => hφ (by simpa using hg)

/-- In an {lean}`A`-completion {lean}`μ : G →* K`, the power {lean}`μ g ^ a` is not the identity as
soon as the power {lean}`φ g ^ a` is not the identity for a homomorphism {lean}`φ` from {lean}`G` to
an {lean}`A`-group {lean}`H` in the universe $`w` of the universal property. -/
theorem pow_ne_one_of_pow_ne_one (h : IsCompletion.{w} A μ) (φ : G →* H) {g : G} {a : A}
    (hg : φ g ^ a ≠ 1) : μ g ^ a ≠ 1 :=
  ne_one_of_map (f := h.lift φ) (by simpa only [ExponentialHom.map_pow, lift_eq] using hg)

end Lift

section Unique

variable {K₁ K₂ : Type w} [Group K₁] [Group K₂] [Pow K₁ A] [Pow K₂ A]
  [IsExponentialGroup A K₁] [IsExponentialGroup A K₂] {μ₁ : G →* K₁} {μ₂ : G →* K₂}

@[simp]
theorem lift_self (h₁ : IsCompletion.{w} A μ₁) : h₁.lift μ₁ = ExponentialHom.id A K₁ :=
  (h₁.eq_lift (by simp)).symm

/-- The extensions of two {lean}`A`-completions of one group along each other are mutually inverse.
-/
theorem lift_comp_lift (h₁ : IsCompletion.{w} A μ₁) (h₂ : IsCompletion.{w} A μ₂) :
    (h₂.lift μ₁).comp (h₁.lift μ₂) = ExponentialHom.id A K₁ := by
  simp

/-- Two {lean}`A`-completions of one group are isomorphic, by the isomorphism extending one along
the other. -/
noncomputable def mulEquiv (h₁ : IsCompletion.{w} A μ₁) (h₂ : IsCompletion.{w} A μ₂) : K₁ ≃* K₂ :=
  (h₁.lift μ₂).toMonoidHom.toMulEquiv (h₂.lift μ₁).toMonoidHom
    (by rw [← ExponentialHom.toMonoidHom_comp, lift_comp_lift, ExponentialHom.toMonoidHom_id])
    (by rw [← ExponentialHom.toMonoidHom_comp, lift_comp_lift, ExponentialHom.toMonoidHom_id])

theorem coe_mulEquiv (h₁ : IsCompletion.{w} A μ₁) (h₂ : IsCompletion.{w} A μ₂) :
    ⇑(h₁.mulEquiv h₂) = h₁.lift μ₂ := by
  rfl

@[simp]
theorem mulEquiv_symm (h₁ : IsCompletion.{w} A μ₁) (h₂ : IsCompletion.{w} A μ₂) :
    (h₁.mulEquiv h₂).symm = h₂.mulEquiv h₁ := by
  rfl

@[simp]
theorem mulEquiv_self (h₁ : IsCompletion.{w} A μ₁) : h₁.mulEquiv h₁ = MulEquiv.refl K₁ :=
  MulEquiv.ext fun k => by simp [coe_mulEquiv]

@[simp]
theorem mulEquiv_trans {K₃ : Type w} [Group K₃] [Pow K₃ A] [IsExponentialGroup A K₃]
    {μ₃ : G →* K₃} (h₁ : IsCompletion.{w} A μ₁) (h₂ : IsCompletion.{w} A μ₂)
    (h₃ : IsCompletion.{w} A μ₃) : (h₁.mulEquiv h₂).trans (h₂.mulEquiv h₃) = h₁.mulEquiv h₃ :=
  MulEquiv.ext fun k => by
    rw [MulEquiv.trans_apply, coe_mulEquiv, coe_mulEquiv, coe_mulEquiv,
      ← ExponentialHom.comp_apply, comp_lift, lift_comp]

/-- The comparison isomorphism of two {lean}`A`-completions is the only isomorphism commuting with
the completion maps and with exponentiation. -/
theorem eq_mulEquiv (h₁ : IsCompletion.{w} A μ₁) (h₂ : IsCompletion.{w} A μ₂) {e : K₁ ≃* K₂}
    (he : e.toMonoidHom.comp μ₁ = μ₂) (hpow : ∀ (k : K₁) (a : A), e (k ^ a) = e k ^ a) :
    e = h₁.mulEquiv h₂ :=
  MulEquiv.ext fun k => DFunLike.congr_fun (h₁.eq_lift (ψ := ⟨e.toMonoidHom, hpow⟩) he) k

/-- The comparison isomorphism of two {lean}`A`-completions commutes with the completion maps. -/
@[simp]
theorem mulEquiv_eq (h₁ : IsCompletion.{w} A μ₁) (h₂ : IsCompletion.{w} A μ₂) (g : G) :
    h₁.mulEquiv h₂ (μ₁ g) = μ₂ g :=
  h₁.lift_eq μ₂ g

/-- The comparison isomorphism of two {lean}`A`-completions commutes with exponentiation. -/
@[simp]
theorem mulEquiv_pow (h₁ : IsCompletion.{w} A μ₁) (h₂ : IsCompletion.{w} A μ₂) (k : K₁)
    (a : A) : h₁.mulEquiv h₂ (k ^ a) = h₁.mulEquiv h₂ k ^ a :=
  (h₁.lift μ₂).map_pow k a

end Unique

end IsCompletion

end Completion

section Retraction

variable {A : Type uA} [Semiring A] {G : Type w} [Group G] {K : Type uK} [Group K] [Pow K A]
  [IsExponentialGroup A K] {μ : G →* K}

namespace IsCompletion

/-- For a ring homomorphism {lean}`f : A →+* ℤ`, an {lean}`A`-completion {lean}`μ : G →* K` of a
group {lean}`G` in the universe $`w` of its universal property retracts onto {lean}`G`: the
retraction is the homomorphism extending the identity of {lean}`G`, where {lean}`G` is the
{lean}`A`-group with $`g^a = g^f a` ({name}`TauCeti.IsExponentialGroup.compPow`). -/
noncomputable def retraction (h : IsCompletion.{w} A μ) (f : A →+* ℤ) : K →* G :=
  letI := compPow G f
  haveI := isExponentialGroup_compPow G f
  (h.lift (.id G)).toMonoidHom

@[simp]
theorem retraction_comp (h : IsCompletion.{w} A μ) (f : A →+* ℤ) :
    (h.retraction f).comp μ = .id G :=
  letI := compPow G f
  haveI := isExponentialGroup_compPow G f
  h.lift_comp (.id G)

@[simp]
theorem retraction_apply (h : IsCompletion.{w} A μ) (f : A →+* ℤ) (g : G) :
    h.retraction f (μ g) = g :=
  DFunLike.congr_fun (h.retraction_comp f) g

/-- The retraction of an {lean}`A`-completion along {lean}`f : A →+* ℤ` takes $`x^a` to $`r x^f a`.
-/
@[simp]
theorem retraction_pow (h : IsCompletion.{w} A μ) (f : A →+* ℤ) (x : K) (a : A) :
    h.retraction f (x ^ a) = h.retraction f x ^ f a :=
  letI := compPow G f
  haveI := isExponentialGroup_compPow G f
  ((h.lift (.id G)).map_pow x a).trans (compPow_def f _ a)

/-- The retraction of an {lean}`A`-completion {lean}`μ : G →* K` along {lean}`f : A →+* ℤ` is the
only homomorphism {lean}`r : K →* G` with $`r \circ \mu = id` and $`r (x^a) = r x^f a`. -/
theorem eq_retraction (h : IsCompletion.{w} A μ) (f : A →+* ℤ) {r : K →* G}
    (hr : r.comp μ = .id G) (hpow : ∀ (x : K) (a : A), r (x ^ a) = r x ^ f a) :
    r = h.retraction f :=
  letI := compPow G f
  haveI := isExponentialGroup_compPow G f
  congrArg ExponentialHom.toMonoidHom
    (h.eq_lift (ψ := ⟨r, fun x a => (hpow x a).trans (compPow_def f _ a).symm⟩) hr)

/-- In an {lean}`A`-completion {lean}`μ : G →* K` of a group {lean}`G` in the universe $`w` of its
universal property, the power {lean}`μ g ^ a` is not the identity as soon as {lean}`g ^ f a ≠ 1` in
{lean}`G` for a ring homomorphism {lean}`f : A →+* ℤ`. -/
theorem pow_ne_one_of_zpow_ne_one (h : IsCompletion.{w} A μ) (f : A →+* ℤ) {g : G} {a : A}
    (hg : g ^ f a ≠ 1) : μ g ^ a ≠ 1 :=
  letI := compPow G f
  haveI := isExponentialGroup_compPow G f
  h.pow_ne_one_of_pow_ne_one (.id G) (by rwa [compPow_def])

end IsCompletion

end Retraction

section RankOne

open scoped MultiplicativePow

variable (A : Type uA)

/-- The additive group of a commutative ring {lean}`A`, written multiplicatively and receiving the
infinite cyclic group by $`n \mapsto (n : A)`, is the {lean}`A`-completion of the infinite cyclic
group: it is the free {lean}`A`-group on the generator $`\operatorname{ofAdd}(1)`. -/
theorem isCompletion_intCast [CommRing A] :
    IsCompletion.{w} A (Int.castAddHom A).toMultiplicative := by
  refine ⟨fun H _ _ _ φ => ⟨powHom A (φ (.ofAdd 1)), ?_, fun ψ hψ => ?_⟩⟩
  · ext
    simp
  · ext x
    have h1 : ψ (.ofAdd 1) = φ (.ofAdd 1) := by
      simpa using DFunLike.congr_fun hψ (.ofAdd 1)
    have hx : x = Multiplicative.ofAdd (1 : A) ^ x.toAdd := by
      simp [MultiplicativePow.ofAdd_multiplicativePow]
    rw [hx, ψ.map_pow, h1]
    simp

end RankOne

end IsExponentialGroup

end TauCeti
