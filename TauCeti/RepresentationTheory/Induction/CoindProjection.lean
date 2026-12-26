/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Rep.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual projection formula for coinduced representations

For a group homomorphism $`\varphi : G \to H`, a $`G`-representation $`A` and an $`H`-representation
$`B`, the _dual projection formula_ is the isomorphism of $`H`-representations

$`\operatorname{Coind}_{\varphi}(\operatorname{Hom}(\operatorname{Res}_{\varphi} B, A)) \cong \operatorname{Hom}(B, \operatorname{Coind}_{\varphi} A)`.

It is the exact dual of the projection formula
$`\operatorname{Ind}_{\varphi}(A \otimes \operatorname{Res}_{\varphi} B) \cong (\operatorname{Ind}_{\varphi} A) \otimes B`
of {module -checked}`TauCeti.RepresentationTheory.Induction.Projection`: the tensor product of the
induction statement is replaced by the internal hom of $`\operatorname{Rep}(k, H)`, and induction by
coinduction. Where the projection formula says that induction is a map of modules over the
representation ring, this one says that coinduction commutes with the internal hom of
$`\operatorname{Rep}(k, H)` in its covariant variable.

Mathlib has the adjunction {name}`Rep.resCoindAdjunction` and its hom-set equivalence
{name}`Rep.resCoindHomEquiv`, which are this formula after taking $`H`-invariants of both sides: an
invariant vector of $`\operatorname{Hom}(B, \operatorname{Coind}_{\varphi} A)` is a morphism
$`B \longrightarrow \operatorname{Coind}_{\varphi} A`, and an invariant vector of
$`\operatorname{Coind}_{\varphi}(\operatorname{Hom}(\operatorname{Res}_{\varphi} B, A))` is a
morphism $`\operatorname{Res}_{\varphi} B \longrightarrow A`, sitting there as a constant function.
The isomorphism of representations itself is not a formal consequence of the adjunction:
{name}`Representation.coind` is carved out of the functions $`H \to A`, so the map is written down
explicitly and shown to land in the equivariant ones. This is done over an arbitrary commutative
semiring, for a homomorphism of groups rather than only a subgroup inclusion.

The two directions are

$`F \mapsto (b \mapsto (h \mapsto F(h)(\tau(h)(b))))`,
$`\Phi \mapsto (h \mapsto (b \mapsto \Phi(\tau(h^{-1})(b))(h)))`,

writing $`\tau` for the representation on $`B`. The twist by $`\tau h` is forced, exactly as the
twist by $`\tau h^{-1}` is forced in the projection formula. A vector of
$`\operatorname{Coind}_{\varphi}(\operatorname{Hom}(\operatorname{Res}_{\varphi} B, A))` is a
function $`F` from $`H` to the $`k`-linear maps from $`B` to $`A` with
$`F(\varphi(g) \cdot h) = \rho(g) \circ F(h) \circ \tau(\varphi(g))^{-1}`, while a vector of
$`\operatorname{Hom}(B, \operatorname{Coind}_{\varphi} A)` is a linear map in $`b` whose values obey
the _untwisted_ equivariance $`\Phi(b, \varphi(g) \cdot h) = \rho(g, \Phi(b, h))`. Feeding
$`\tau h b` into $`F h` is what cancels the $`\tau (\varphi g)^{-1}` against the group coordinate,
and it is also what makes the map $`H`-equivariant, since $`H` acts on
$`\operatorname{Coind}_{\varphi} A` by $`(h_0 \cdot f)(h) = f(h \cdot h_0)` and on
$`\operatorname{Hom}(B, C)` by conjugation.

## Main definitions

* {forward}`TauCeti.coindProjection`: *the dual projection formula*,
  $`\operatorname{Coind}_{\varphi}(\operatorname{Hom}(\operatorname{Res}_{\varphi} Y, X)) \cong \operatorname{Hom}(Y, \operatorname{Coind}_{\varphi} X)`
  in $`\operatorname{Rep}(k, H)`.
* {forward}`TauCeti.coindProjectionEquiv`, {forward}`TauCeti.coindProjectionLEquiv`: the same
  isomorphism as an equivalence of {name}`Representation`s and as a $`k`-linear equivalence of the
  underlying modules, built from the two explicit maps {forward}`TauCeti.coindProjectionHom` and
  {forward}`TauCeti.coindProjectionInv`.
* {forward}`TauCeti.coindProjectionNatIso`: the dual projection formula as a natural isomorphism of
  functors from $`\operatorname{Rep}(k, G)` to $`\operatorname{Rep}(k, H)` in the coinduced
  variable.
* {forward}`TauCeti.coindConst`: an intertwiner $`\operatorname{Res}_{\varphi} B \longrightarrow A`,
  viewed as the constant function in
  $`\operatorname{Coind}_{\varphi}(\operatorname{Hom}(\operatorname{Res}_{\varphi} B, A))`.

## Main statements

* {forward}`TauCeti.coindProjectionHom_apply_coe`, {forward}`TauCeti.coindProjectionInv_apply_coe`:
  the two $`k`-linear maps, evaluated at a group element.
* {forward}`TauCeti.coindProjection_hom_hom_toLinearMap`,
  {forward}`TauCeti.coindProjection_inv_hom_toLinearMap`: the two directions of the
  $`\operatorname{Rep}(k, H)` isomorphism are the two $`k`-linear maps above.
* {forward}`TauCeti.coindProjection_hom_naturality` and {forward}`TauCeti.coindProjectionNatIso`:
  naturality in the coinduced variable.
* {forward}`TauCeti.resCoindToHom_eq_coindProjectionHom`: *the comparison with Mathlib's
  adjunction.* The dual projection formula carries the constant function at an intertwiner
  $`f : \operatorname{Res}_{\varphi} B \longrightarrow A` to its adjunct
  {name}`Rep.resCoindToHom` (at $`\varphi`, $`B`, $`A` and $`f`) of Mathlib's
  $`\operatorname{Res} \dashv \operatorname{Coind}` adjunction, so the hom-set bijection of
  {name}`Rep.resCoindAdjunction` is the restriction of the formula to the constant vectors.
  The adjunction is therefore consumed by the formula, not reproved by it.

## Implementation notes

Both directions are assembled from {name}`LinearMap.pi`, {name}`LinearMap.proj` and
{name}`LinearMap.codRestrict`, so that linearity in the module variable holds by construction and
only the equivariance conditions have to be checked. The evaluation lemmas are stated on the
underlying function of a submodule element ({name}`LinearMap`), matching Mathlib's own
{name}`Representation.coe_coindMap_apply_apply`.

Mathlib's {attr}`@[simps]` output for {name}`Representation.coind` stops at the
{name}`LinearMap.restrict` carrying the action, so {tactic}`simp` cannot evaluate the $`H`-action on
a coinduced vector. The equivariance of {forward}`TauCeti.coindProjectionEquiv` is therefore checked
by supplying the one genuine equation $`\tau(h \cdot h_0, \tau(h_0^{-1}, b)) = \tau(h, b)` to an
otherwise definitional comparison. Likewise Mathlib exposes no evaluation rule for the action of
{name}`Rep.ihom` on morphisms ({name}`Rep.ihom_map` states it as a {name}`Rep.ofHom` that
{name}`Rep.hom_ofHom` cannot strip), so {forward}`TauCeti.coindProjection_hom_naturality` holds by
definitional unfolding.

The formula is contravariantly functorial in $`B` as well; Mathlib packages that variance of the
internal hom as {name}`CategoryTheory.MonoidalClosed.internalHom`, built from the mates construction
{name (full := CategoryTheory.MonoidalClosed.pre)}`MonoidalClosed.pre`. The naturality recorded here
is the covariant one, in the $`\operatorname{Rep}(k, G)` argument, which is the variable the
functorial statement {forward (full := TauCeti.coindProjectionNatIso)}`coindProjectionNatIso` is
about.

The {name}`Representation`-level constructions are universe-polymorphic in $`k`, $`G`, $`H` and the
two carrier modules, and ask only for a commutative semiring and additive commutative monoids. The
{name}`Rep` layer needs a commutative ring because {name}`Rep` does, and keeps $`k` and $`G` in
arbitrary universes. Its carrier modules live in a universe $`\max(v', w)` absorbing that of $`H`:
{name}`Rep.coind` (along $`\varphi`) raises the module universe by that of $`H`, and
{name}`Rep.ihom` compares its result with a representation of $`H` in a single universe.

## References

* C. W. Curtis, I. Reiner, _Methods of Representation Theory, Vol. I_, Wiley (1981), §10.
-/

public section

open CategoryTheory Representation

namespace TauCeti

universe u v v' w w'

section Linear

variable {k : Type u} {G : Type v} {H : Type v'} [CommSemiring k] [Group G] [Group H] (φ : G →* H)
  {A : Type w} {B : Type w'} [AddCommMonoid A] [Module k A] [AddCommMonoid B] [Module k B]
  (ρ : Representation k G A) (τ : Representation k H B)

/-- The forward map of the dual projection formula,
$`F \mapsto (b \mapsto (h \mapsto F(h)(\tau(h)(b))))`. Feeding $`\tau h b` into the $`h`-th
component is what turns the twisted equivariance of a coinduced vector of
$`\operatorname{Hom}(\operatorname{Res}_{\varphi} B, A)` into the untwisted equivariance of a
coinduced vector of {lean}`A`. -/
noncomputable def coindProjectionHom :
    coindV φ (linHom (τ.comp φ) ρ) →ₗ[k] B →ₗ[k] coindV φ ρ where
  toFun F := LinearMap.codRestrict (coindV φ ρ)
      (LinearMap.pi fun h => (F.val h).comp (τ h : B →ₗ[k] B)) fun b => by
    simp only [mem_coindV, LinearMap.pi_apply, LinearMap.comp_apply]
    intro g h
    simp [F.property g h, ← mul_apply_eq_comp, ← map_mul]
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- {name}`TauCeti.coindProjectionHom`, evaluated at a group element. -/
@[simp]
theorem coindProjectionHom_apply_coe (F : coindV φ (linHom (τ.comp φ) ρ)) (b : B) (h : H) :
    (coindProjectionHom φ ρ τ F b).val h = F.val h (τ h b) :=
  (rfl)

/-- The backward map of the dual projection formula,
$`\Phi \mapsto (h \mapsto (b \mapsto \Phi(\tau(h^{-1})(b))(h)))`. -/
noncomputable def coindProjectionInv :
    (B →ₗ[k] coindV φ ρ) →ₗ[k] coindV φ (linHom (τ.comp φ) ρ) where
  toFun Φ := ⟨fun h => (LinearMap.proj h ∘ₗ (coindV φ ρ).subtype ∘ₗ Φ).comp
      (τ h⁻¹ : B →ₗ[k] B), fun g h => by
    ext b
    simp [(Φ _).property g h, mul_inv_rev]⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- {name}`TauCeti.coindProjectionInv`, evaluated at a group element. -/
@[simp]
theorem coindProjectionInv_apply_coe (Φ : B →ₗ[k] coindV φ ρ) (h : H) (b : B) :
    (coindProjectionInv φ ρ τ Φ).val h b = (Φ (τ h⁻¹ b)).val h :=
  (rfl)

/-- The dual projection formula as a {lean}`k`-linear equivalence of the underlying modules: the two
maps above are mutually inverse because $`\tau h` and $`\tau h^{-1}` cancel. -/
noncomputable def coindProjectionLEquiv :
    coindV φ (linHom (τ.comp φ) ρ) ≃ₗ[k] B →ₗ[k] coindV φ ρ :=
  LinearEquiv.ofLinearMap (coindProjectionHom φ ρ τ) (coindProjectionInv φ ρ τ)
    (by ext Φ b h; simp)
    (by ext F h b; simp)

/-- {name}`TauCeti.coindProjectionLEquiv` is {name}`TauCeti.coindProjectionHom` in the forward
direction. -/
@[simp]
theorem coindProjectionLEquiv_apply (F : coindV φ (linHom (τ.comp φ) ρ)) :
    coindProjectionLEquiv φ ρ τ F = coindProjectionHom φ ρ τ F :=
  (rfl)

/-- {name}`TauCeti.coindProjectionLEquiv` is {name}`TauCeti.coindProjectionInv` in the backward
direction. -/
@[simp]
theorem coindProjectionLEquiv_symm_apply (Φ : B →ₗ[k] coindV φ ρ) :
    (coindProjectionLEquiv φ ρ τ).symm Φ = coindProjectionInv φ ρ τ Φ :=
  (rfl)

/-- The dual projection formula as an equivalence of representations: translating the group
coordinate of a coinduced vector on the right by $`h_0` corresponds to conjugating a linear map
by $`\tau h_0`. -/
noncomputable def coindProjectionEquiv :
    (Representation.coind φ (linHom (τ.comp φ) ρ)).Equiv (linHom τ (Representation.coind φ ρ)) :=
  Representation.Equiv.mk (coindProjectionLEquiv φ ρ τ) fun h₀ => by
    ext F b h
    -- Both sides are definitionally `F (h * h₀)` applied to `τ h b`, resp. `τ (h * h₀) (τ h₀⁻¹ b)`;
    -- `simp` cannot evaluate the restricted action of `Representation.coind`.
    exact congrArg (F.val (h * h₀)) (by rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_right])

/-- {name}`TauCeti.coindProjectionEquiv` is {name}`TauCeti.coindProjectionHom` in the forward
direction; the element-level rule is {name}`TauCeti.coindProjectionHom_apply_coe`. -/
@[simp]
theorem coindProjectionEquiv_toLinearMap :
    (coindProjectionEquiv φ ρ τ).toLinearMap = coindProjectionHom φ ρ τ :=
  (rfl)

/-- {name}`TauCeti.coindProjectionEquiv` is {name}`TauCeti.coindProjectionInv` in the backward
direction; the element-level rule is {name}`TauCeti.coindProjectionInv_apply_coe`. -/
@[simp]
theorem coindProjectionEquiv_symm_toLinearMap :
    (coindProjectionEquiv φ ρ τ).symm.toLinearMap = coindProjectionInv φ ρ τ :=
  (rfl)

/-- An intertwiner $`f : \operatorname{Res}_{\varphi} B \longrightarrow A`, viewed as a vector of
$`\operatorname{Coind}_{\varphi}(\operatorname{Hom}(\operatorname{Res}_{\varphi} B, A))`: it is
{lean}`G`-equivariant, so the constant function {lean}`H → (B →ₗ[k] A)` at {lean}`f` satisfies the
twisted equivariance defining the coinduced module. -/
def coindConst (f : Representation.IntertwiningMap (τ.comp φ) ρ) :
    coindV φ (linHom (τ.comp φ) ρ) :=
  ⟨fun _ => f.toLinearMap, fun g _ => LinearMap.ext fun b => by
    simpa using LinearMap.congr_fun (f.isIntertwining' g) ((τ.comp φ) g⁻¹ b)⟩

/-- {name}`TauCeti.coindConst` is the constant function at the given intertwiner. -/
@[simp]
theorem coindConst_coe_apply (f : Representation.IntertwiningMap (τ.comp φ) ρ) (h : H) (b : B) :
    (coindConst φ ρ τ f).val h b = f b :=
  (rfl)

end Linear

section Rep

variable {k : Type u} {G : Type v} {H : Type v'} [CommRing k] [Group G] [Group H] (φ : G →* H)
  (X : Rep.{max v' w} k G) (Y : Rep.{max v' w} k H)

/-- *The dual projection formula* in {lean}`Rep k H`: coinducing the internal hom out of a
restricted representation is the internal hom out of that representation into the coinduced one,
$`\operatorname{Coind}_{\varphi}(\operatorname{Hom}(\operatorname{Res}_{\varphi} Y, X)) \cong \operatorname{Hom}(Y, \operatorname{Coind}_{\varphi} X)`.
-/
noncomputable def coindProjection :
    Rep.coind φ ((Rep.ihom (Rep.res φ Y)).obj X) ≅ (Rep.ihom Y).obj (Rep.coind φ X) :=
  Rep.mkIso (coindProjectionEquiv φ X.ρ Y.ρ)

/-- The forward direction of {name}`TauCeti.coindProjection` is {name}`TauCeti.coindProjectionHom`;
the element-level rule is {name}`TauCeti.coindProjectionHom_apply_coe`. -/
@[simp]
theorem coindProjection_hom_hom_toLinearMap :
    (coindProjection φ X Y).hom.hom.toLinearMap = coindProjectionHom φ X.ρ Y.ρ :=
  (rfl)

/-- The backward direction of {name}`TauCeti.coindProjection` is {name}`TauCeti.coindProjectionInv`;
the element-level rule is {name}`TauCeti.coindProjectionInv_apply_coe`. -/
@[simp]
theorem coindProjection_inv_hom_toLinearMap :
    (coindProjection φ X Y).inv.hom.toLinearMap = coindProjectionInv φ X.ρ Y.ρ :=
  (rfl)

/-- The dual projection formula is natural in the coinduced variable, the {lean}`Rep k G` argument.
-/
theorem coindProjection_hom_naturality {X X' : Rep.{max v' w} k G} (f : X ⟶ X')
    (Y : Rep.{max v' w} k H) :
    (Rep.coindFunctor k φ).map ((Rep.ihom (Rep.res φ Y)).map f) ≫ (coindProjection φ X' Y).hom
      = (coindProjection φ X Y).hom ≫ (Rep.ihom Y).map ((Rep.coindFunctor k φ).map f) :=
  -- Both composites send `F` to `b ↦ (h ↦ f (F h (Y.ρ h b)))`. `Rep.ihom` exposes no evaluation
  -- rule for its action on morphisms (`Rep.ihom_map` states the value as a `Rep.ofHom`, which
  -- `Rep.hom_ofHom` cannot strip because `(Rep.ihom A).obj B` is not syntactically `Rep.of _`), so
  -- the last step is definitional.
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun _ =>
    LinearMap.ext fun _ => Subtype.ext (funext fun _ => (rfl))))

/-- The dual projection formula as a natural isomorphism: the functors
$`X \mapsto \operatorname{Coind}_{\varphi}(\operatorname{Hom}(\operatorname{Res}_{\varphi} Y, X))`
and $`X \mapsto \operatorname{Hom}(Y, \operatorname{Coind}_{\varphi} X)` from {lean}`Rep k G` to
{lean}`Rep k H` agree. -/
noncomputable def coindProjectionNatIso (Y : Rep.{max v' w} k H) :
    Rep.ihom (Rep.res φ Y) ⋙ Rep.coindFunctor k φ ≅ Rep.coindFunctor k φ ⋙ Rep.ihom Y :=
  NatIso.ofComponents (fun X => coindProjection φ X Y) fun {_ _} f =>
    coindProjection_hom_naturality φ f Y

/-- *The comparison with Mathlib's adjunction.* The dual projection formula carries the constant
function at an intertwiner $`f : \operatorname{Res}_{\varphi} Y \longrightarrow X` to the adjunct
{lean}`Rep.resCoindToHom φ Y X f` of Mathlib's $`\operatorname{Res} \dashv \operatorname{Coind}`
adjunction. So the hom-set bijection of {name}`Rep.resCoindAdjunction` is the restriction of
{name}`TauCeti.coindProjection` to the constant vectors, and the adjunction is consumed by the
formula rather than reproved by it. -/
theorem resCoindToHom_eq_coindProjectionHom (f : Rep.res φ Y ⟶ X) :
    (Rep.resCoindToHom φ Y X f).hom.toLinearMap
      = coindProjectionHom φ X.ρ Y.ρ (coindConst φ X.ρ Y.ρ f.hom) := by
  ext b h
  simp

end Rep

end TauCeti
