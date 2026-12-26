/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Category
public import TauCeti.RepresentationTheory.Smooth.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisting smooth representations by a smooth character

Let $`G` be a topological group, $`A` a commutative semiring and $`\chi`, a monoid homomorphism from
$`G` to $`A^\times`, a smooth character. The twist $`V \mapsto V \otimes \chi`, the same module with
$`g` acting by $`\chi(g) \rho(g)` ({name}`Representation.charTwist`), preserves smoothness and keeps
every intertwining map intertwining. So it is a functor
{forward (full := TauCeti.SmoothRep.twist)}`SmoothRep.twist` of $`\chi`, from
$`\operatorname{SmoothRep}(A, G)` to itself, acting as the identity on underlying modules
and linear maps. Twisting by the trivial character is the identity, twisting by $`\psi` and then by
$`\chi` is twisting by $`\chi\psi`, and twisting by $`\chi^{-1}` undoes twisting by $`\chi`. Hence
the twist is an autoequivalence of $`\operatorname{SmoothRep}(A, G)`
({forward (full := TauCeti.SmoothRep.twistEquiv)}`SmoothRep.twistEquiv`).

## Main definitions

* {forward}`TauCeti.SmoothRep.twist` (applied to χ and hχ): the twist functor
  $`V \mapsto V \otimes \chi`.
* {forward}`TauCeti.SmoothRep.twistOneIso`: $`\operatorname{twist}(1) \cong \mathbf{1}`.
* {forward}`TauCeti.SmoothRep.twistCongr`:
  $`\operatorname{twist}(\chi) \cong \operatorname{twist}(\psi)` when $`\chi = \psi`.
* {forward}`TauCeti.SmoothRep.twistCompTwistIso`:
  $`\operatorname{twist}(\psi) \ggg \operatorname{twist}(\chi) \cong \operatorname{twist}(\chi\psi)`.
* {forward}`TauCeti.SmoothRep.twistCompTwistInvIso`,
  {forward}`TauCeti.SmoothRep.twistInvCompTwistIso`:
  $`\operatorname{twist}(\chi) \ggg \operatorname{twist}(\chi^{-1}) \cong \mathbf{1}` and
  $`\operatorname{twist}(\chi^{-1}) \ggg \operatorname{twist}(\chi) \cong \mathbf{1}`.
* {forward}`TauCeti.SmoothRep.twistEquiv` (applied to χ and hχ): the twist as an autoequivalence of
  $`\operatorname{SmoothRep}(A, G)`.

## References

* I. Bernstein and A. Zelevinsky, _Representations of the group GL(n, F)_, Russian Math. Surveys
  31:3 (1976), 1–68, Ch. I §2, 2.25(c), p. 23.
-/

public section

noncomputable section

open CategoryTheory Representation

universe w u v

namespace TauCeti.SmoothRep

variable {A : Type u} {G : Type v} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- *The twist by a smooth character* {lean}`χ`, as an endofunctor of {lean}`SmoothRep A G`: it
sends $`V` to the same module with $`g` acting by $`\chi(g) \rho(g)`, and an intertwining map to the
same linear map ({name}`Representation.IntertwiningMap.charTwistLinearEquiv`). -/
-- An abbreviation, so that the twisted objects are seen to have the same underlying modules.
abbrev twist (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ) : SmoothRep.{w} A G ⥤ SmoothRep.{w} A G where
  obj V := ⟨Rep.of (charTwist χ V.obj.ρ), hχ.isSmooth_charTwist _⟩
  map f := ObjectProperty.homMk <| Rep.ofHom <| IntertwiningMap.charTwistLinearEquiv χ f.hom.hom
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

/-- *Twisting by the trivial character is the identity*:
$`\operatorname{twist}(1) \cong \mathbf{1}`, with components the identity of the underlying module.
-/
@[expose, simps! hom_app inv_app]
def twistOneIso : twist.{w} (1 : G →* Aˣ) isSmoothCharacter_one ≅ 𝟭 (SmoothRep.{w} A G) :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _
      { hom := Rep.ofHom ⟨.id, fun g ↦ by ext; simp⟩
        inv := Rep.ofHom ⟨.id, fun g ↦ by ext; simp⟩ })
    fun _ ↦ by ext; simp

/-- *Twists by equal characters are isomorphic*:
$`\operatorname{twist}(\chi) \cong \operatorname{twist}(\psi)` when $`\chi = \psi`, with components
the identity of the underlying module. -/
@[expose, simps! hom_app inv_app]
def twistCongr {χ ψ : G →* Aˣ} {hχ : IsSmoothCharacter χ} {hψ : IsSmoothCharacter ψ}
    (h : χ = ψ) : twist.{w} χ hχ ≅ twist ψ hψ :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _
      { hom := Rep.ofHom ⟨.id, fun g ↦ by subst h; rfl⟩
        inv := Rep.ofHom ⟨.id, fun g ↦ by subst h; rfl⟩ })
    fun _ ↦ by ext; simp

/-- *Successive twists multiply the characters*:
$`\operatorname{twist}(\psi) \ggg \operatorname{twist}(\chi) \cong \operatorname{twist}(\chi\psi)`,
with components the identity of the underlying module. -/
@[expose, simps! hom_app inv_app]
def twistCompTwistIso {χ ψ : G →* Aˣ} (hχ : IsSmoothCharacter χ) (hψ : IsSmoothCharacter ψ) :
    twist.{w} ψ hψ ⋙ twist χ hχ ≅ twist (χ * ψ) (hχ.mul hψ) :=
  NatIso.ofComponents (fun V ↦ ObjectProperty.isoMk _
      { hom := Rep.ofHom ⟨.id, fun g ↦ by ext; simp [mul_smul]⟩
        inv := Rep.ofHom ⟨.id, fun g ↦ by ext; simp [mul_smul]⟩ })
    fun _ ↦ by ext; simp

/-- *Twisting by $`\chi^{-1}` undoes twisting by {lean}`χ`*:
$`\operatorname{twist}(\chi) \ggg \operatorname{twist}(\chi^{-1}) \cong \mathbf{1}`. -/
-- The unsimplified right-hand sides keep the components as compositions `simp` can evaluate.
@[expose, simps! -simpRhs hom_app inv_app]
def twistCompTwistInvIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    twist.{w} χ hχ ⋙ twist χ⁻¹ hχ.inv ≅ 𝟭 (SmoothRep.{w} A G) :=
  twistCompTwistIso hχ.inv hχ ≪≫ twistCongr (inv_mul_cancel χ) ≪≫ twistOneIso

/-- *Twisting by {lean}`χ` undoes twisting by $`\chi^{-1}`*:
$`\operatorname{twist}(\chi^{-1}) \ggg \operatorname{twist}(\chi) \cong \mathbf{1}`. -/
-- The unsimplified right-hand sides keep the components as compositions `simp` can evaluate.
@[expose, simps! -simpRhs hom_app inv_app]
def twistInvCompTwistIso {χ : G →* Aˣ} (hχ : IsSmoothCharacter χ) :
    twist.{w} χ⁻¹ hχ.inv ⋙ twist χ hχ ≅ 𝟭 (SmoothRep.{w} A G) :=
  twistCompTwistIso hχ hχ.inv ≪≫ twistCongr (mul_inv_cancel χ) ≪≫ twistOneIso

/-- *The twist by a smooth character is an autoequivalence* of {lean}`SmoothRep A G`, with inverse
the twist by $`\chi^{-1}`. -/
@[expose, simps functor inverse unitIso counitIso]
def twistEquiv (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ) :
    SmoothRep.{w} A G ≌ SmoothRep.{w} A G where
  functor := twist χ hχ
  inverse := twist χ⁻¹ hχ.inv
  unitIso := (twistCompTwistInvIso hχ).symm
  counitIso := twistInvCompTwistIso hχ
  functor_unitIso_comp _ := by ext; simp

instance isEquivalence_twist (χ : G →* Aˣ) (hχ : IsSmoothCharacter χ) :
    (twist.{w} χ hχ).IsEquivalence :=
  (twistEquiv χ hχ).isEquivalence_functor

end TauCeti.SmoothRep
