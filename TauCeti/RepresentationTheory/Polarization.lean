/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.MonoidAlgebra.Conjugation
public import TauCeti.RepresentationTheory.Character.Twist
import TauCeti.GroupTheory.GroupAction.ConjAct
import scripts.DocRoles

set_option doc.verso true

/-!
# Polarizations of representations of an index-two pair

Let $`G` be a normal subgroup of a group $`H` and $`c \in H` (in the applications $`c` has order
two, $`H = G \rtimes \{1, c\}` and $`c` is a complex conjugation, $`G` and $`H` being the absolute
Galois groups of a CM field and of its maximal totally real subfield). For a representation $`\rho`
of $`G` write $`\rho^c(g) = \rho(c g c^{-1})`. Given a character $`\psi : H \to A^x`, Skinner and
Urban call a nondegenerate bilinear form $`\Phi` on the space of $`\rho` a *$`\psi`-polarization* of
$`\rho` if $`\Phi(\rho(g) v, w) = \psi(g) \Phi(v, \rho^c(g^{-1}) w)` for all $`g \in G`.
Equivalently, $`w \mapsto \Phi(-, w)` intertwines $`\rho^c` with the twist $`\psi \otimes \rho^\vee`
of the dual representation, so a polarization realizes $`\rho^c \cong \psi \otimes \rho^\vee` when
$`\Phi` is perfect.

This file proves the basic facts about polarizations used to set up Skinner–Urban's lattice
construction of Galois extensions:

* when $`c \cdot c = 1` the transpose $`\Phi^t` of a $`\psi`-polarization is again a
  $`\psi`-polarization;
* if every endomorphism commuting with $`\rho` is a scalar (for instance $`\rho` absolutely
  irreducible), every bilinear form whose right map intertwines $`\rho^c` with
  $`\psi \otimes \rho^\vee` is a scalar multiple of a given perfect polarization $`\Phi`. In
  particular $`\Phi^t = a \Phi` with $`a \cdot a = 1`, so $`\Phi^t = \pm\Phi` over a domain, and
  whether $`\Phi^t = -\psi(c) \Phi` holds (the compatibility of $`\psi` with $`\Phi`) does not
  depend on the choice of the perfect polarization $`\Phi`;
* the polarization identity extends to the group algebra: with the anti-automorphism
  $`x \mapsto x^*` of $`A[G]` given by $`g^* = c g^{-1} c^{-1}` (an involution when
  $`c \cdot c = 1`) and the twist $`\rho^* = \psi^{-1} \otimes \rho`, one has
  $`\Phi(\rho(x) v, w) = \Phi(v, \rho^*(x^*) w)`.

It also introduces the *companion character* $`\chi' = \nu \chi^{-c}` of a character $`\chi` of $`G`
with respect to a character $`\nu` of $`H`, the character paired with $`\chi` by a
$`\nu`-polarization. When $`c \cdot c = 1`, taking the companion is an involution, and the form
$`(a, b), (a', b') \mapsto a b' + \varepsilon b a'` is a $`\nu`-polarization of $`\chi \oplus \chi'`
for every unit $`\varepsilon`.

## Conventions

Skinner and Urban assume $`c \cdot c = 1` throughout and write $`\rho^c(g) = \rho(c g c)`. Here
$`\rho^c` is precomposition with Mathlib's {name}`MulAut.conjNormal` $`c`, $`g \mapsto c g c^{-1}`,
which agrees with theirs when $`c \cdot c = 1` and is an automorphism of $`G` for every $`c`; the
hypothesis $`c \cdot c = 1` is added only where it is used. The hypothesis that every endomorphism
commuting with $`\rho` is a scalar is stated as surjectivity of
$`\operatorname{algebraMap}(A, \operatorname{IntertwiningMap}(\rho, \rho))`; for an irreducible
finite-dimensional representation over an algebraically closed field it is
{name}`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`. A
polarization is _perfect_ when its right map $`V \to V^\vee` is surjective; over a field this holds
for every nondegenerate form on a finite-dimensional space, by {name}`LinearMap.BilinForm.toDual`.

## Main definitions

* {forward}`Representation.IsPolarization` $`\rho` $`c` $`\psi` $`\Phi`:
  $`\Phi` is a $`\psi`-polarization of $`\rho`.
* {forward}`TauCeti.companionCharacter` $`c` $`\nu` $`\chi`:
  the companion character $`\chi' = \nu \chi^{-c}`.

## Main results

* {forward}`Representation.isPolarization_iff_isIntertwiningMap`: a polarization is a nondegenerate
  form whose right map intertwines $`\rho^c` with $`\psi \otimes \rho^\vee`.
* {forward}`Representation.IsPolarization.flip`: the transpose of a polarization is a polarization.
* {forward}`Representation.IsPolarization.smul` and {forward}`Representation.IsPolarization.congr`:
  unit multiples of a polarization, and its transport along an equivalence of representations, are
  polarizations.
* {forward}`Representation.IsPolarization.exists_eq_smul_of_isIntertwiningMap`: uniqueness of
  polarizations up to a scalar.
* {forward}`Representation.IsPolarization.exists_mul_self_eq_one_and_flip_eq_smul` and
  {forward}`Representation.IsPolarization.flip_eq_or_flip_eq_neg`: the sign of a polarization.
* {forward}`Representation.IsPolarization.flip_eq_neg_smul_iff`: compatibility of $`\psi` with a
  polarization does not depend on the polarization.
* {forward}`Representation.IsPolarization.apply_asAlgebraHom_left`: the adjoint identity
  $`\Phi(\rho(x) v, w) = \Phi(v, \rho^*(x^*) w)` on the group algebra.
* {forward}`TauCeti.companionCharacter_companionCharacter`: the companion of the companion is
  $`\chi`.
* {forward}`Representation.isPolarization_prod_companionCharacter`: the line of $`\chi` and the line
  of its companion are paired by a $`\nu`-polarization.

## References

* C. Skinner, E. Urban, _The Iwasawa main conjectures for GL₂_, Invent. Math. 195 (2014), §4.2.2
  (polarizations), §4.2.3 (the character $`\chi' = \nu \chi^{-c}`) and §4.2.4 (the pairing $`\Phi`
  and the involution $`x \mapsto x^*`).
-/

public section

open LinearMap (BilinForm)

namespace TauCeti

section Companion

variable {H M : Type*} [Group H] [CommGroup M] {G : Subgroup H} [G.Normal]

/-- The *companion character* $`\chi' = \nu \chi^{-c}` of a character {lean}`χ` of the normal
subgroup {lean}`G` of {lean}`H` with respect to a character {lean}`ν` of {lean}`H` and an element
$`c \in H`: $`\chi'(g) = \nu(g) \chi(c g c^{-1})^{-1}` (Skinner–Urban, §4.2.3(2)). -/
def companionCharacter (c : H) (ν : H →* M) (χ : G →* M) : G →* M :=
  ν.comp G.subtype * (χ.comp (MulAut.conjNormal c).toMonoidHom)⁻¹

variable (c : H) (ν : H →* M) (χ : G →* M)

@[simp]
theorem companionCharacter_apply (g : G) :
    companionCharacter c ν χ g = ν g * (χ (MulAut.conjNormal c g))⁻¹ :=
  (rfl)

/-- The defining relation of the companion character: $`\chi'(g) \chi(c g c^{-1}) = \nu(g)`. -/
theorem companionCharacter_mul_apply_conjNormal (g : G) :
    companionCharacter c ν χ g * χ (MulAut.conjNormal c g) = ν g := by
  simp

/-- The companion character is the unique character {lean}`χ'` with
$`\chi'(g) \chi(c g c^{-1}) = \nu(g)`. -/
theorem companionCharacter_eq_iff {χ' : G →* M} :
    companionCharacter c ν χ = χ' ↔ ∀ g, χ' g * χ (MulAut.conjNormal c g) = ν g := by
  refine ⟨fun h g ↦ h ▸ companionCharacter_mul_apply_conjNormal c ν χ g, fun h ↦ ?_⟩
  ext g
  rw [companionCharacter_apply, ← h g, mul_inv_cancel_right]

/-- Taking the companion commutes with a change of coefficients {lean}`φ : M →* N`, such as
reduction modulo an ideal: the companion of $`\varphi \circ \chi` with respect to
$`\varphi \circ \nu` is $`\varphi \circ \chi'`. -/
@[simp]
theorem companionCharacter_comp {N : Type*} [CommGroup N] (φ : M →* N) :
    φ.comp (companionCharacter c ν χ) = companionCharacter c (φ.comp ν) (φ.comp χ) := by
  ext g
  simp

variable {c}

/-- When $`c \cdot c = 1`, the companion character evaluated at $`c g c^{-1}` is
$`\nu(g) \chi(g)^{-1}`. -/
theorem companionCharacter_apply_conjNormal (hc : c * c = 1) (g : G) :
    companionCharacter c ν χ (MulAut.conjNormal c g) = ν g * (χ g)⁻¹ := by
  rw [companionCharacter_apply, MulAut.conjNormal_conjNormal_of_mul_self_eq_one hc]
  simp [mul_inv_cancel_comm]

/-- *Taking the companion is an involution* when $`c \cdot c = 1`: the companion of
$`\chi' = \nu \chi^{-c}` is {lean}`χ`. -/
@[simp]
theorem companionCharacter_companionCharacter (hc : c * c = 1) :
    companionCharacter c ν (companionCharacter c ν χ) = χ := by
  rw [companionCharacter_eq_iff]
  intro g
  rw [companionCharacter_apply_conjNormal ν χ hc, mul_inv_cancel_comm_assoc]

end Companion

end TauCeti

namespace Representation

open TauCeti

section CommSemiring

variable {A H V : Type*} [CommSemiring A] [Group H] {G : Subgroup H} [G.Normal]
  [AddCommMonoid V] [Module A V]

/-- A bilinear form {lean}`Φ` is a *{lean}`ψ`-polarization* of the representation {lean}`ρ` of the
normal subgroup {lean}`G` of {lean}`H`, relative to $`c \in H`, if it is nondegenerate and
$`\Phi(\rho(g) v, w) = \psi(g) \Phi(v, \rho(c g^{-1} c^{-1}) w)` for all $`g \in G` (Skinner–Urban,
§4.2.2). -/
@[mk_iff]
structure IsPolarization (ρ : Representation A G V) (c : H) (ψ : H →* Aˣ) (Φ : BilinForm A V) :
    Prop where
  /-- A polarization is nondegenerate. -/
  nondegenerate : Φ.Nondegenerate
  /-- The polarization identity $`\Phi(\rho(g) v, w) = \psi(g) \Phi(v, \rho(c g^{-1} c^{-1}) w)`. -/
  apply_left (g : G) (v w : V) :
    Φ (ρ g v) w = (ψ g : A) * Φ v (ρ (MulAut.conjNormal c g⁻¹) w)

variable {ρ : Representation A G V} {c : H} {ψ : H →* Aˣ} {Φ : BilinForm A V}

omit [G.Normal] in
/-- The functional $`\psi(g) \cdot g(\Phi(-, w))` of $`\psi \otimes \rho^\vee` is
$`v \mapsto \psi(g) \Phi(\rho(g^{-1}) v, w)`. -/
private theorem charTwist_dual_flip_apply (g : G) (v w : V) :
    charTwist (ψ.comp G.subtype) ρ.dual g (Φ.flip w) v = (ψ g : A) * Φ (ρ g⁻¹ v) w := by
  simp only [charTwist_apply, LinearMap.smul_apply, dual_apply, Module.Dual.transpose_apply,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.BilinForm.flip_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype, smul_eq_mul]

/-- The right map $`w \mapsto \Phi(-, w)` of a bilinear form intertwines $`\rho^c` with
$`\psi \otimes \rho^\vee` exactly when {lean}`Φ` satisfies the polarization identity
$`\Phi(\rho(g) v, w) = \psi(g) \Phi(v, \rho(c g^{-1} c^{-1}) w)`. This holds for every bilinear
form, not only for nondegenerate ones. -/
theorem isIntertwiningMap_flip_conjNormal_charTwist_dual_iff :
    IsIntertwiningMap (ρ.comp (MulAut.conjNormal c).toMonoidHom)
        (charTwist (ψ.comp G.subtype) ρ.dual) Φ.flip ↔
      ∀ (g : G) (v w : V), Φ (ρ g v) w = (ψ g : A) * Φ v (ρ (MulAut.conjNormal c g⁻¹) w) := by
  rw [isIntertwiningMap_iff]
  refine ⟨fun h g v w ↦ ?_, fun h g w ↦ LinearMap.ext fun v ↦ ?_⟩
  · have := LinearMap.congr_fun (h g⁻¹ w) v
    simp only [charTwist_dual_flip_apply, inv_inv, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, LinearMap.BilinForm.flip_apply] at this
    rw [this, InvMemClass.coe_inv, map_inv, Units.mul_inv_cancel_left]
  · simp only [charTwist_dual_flip_apply, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, LinearMap.BilinForm.flip_apply]
    rw [h, inv_inv, InvMemClass.coe_inv, map_inv, Units.mul_inv_cancel_left]

/-- *Polarizations as intertwining maps.* A bilinear form is a {lean}`ψ`-polarization of {lean}`ρ`
exactly when it is nondegenerate and its right map $`w \mapsto \Phi(-, w)` intertwines $`\rho^c`
with the twist $`\psi \otimes \rho^\vee` of the dual representation. -/
theorem isPolarization_iff_isIntertwiningMap :
    IsPolarization ρ c ψ Φ ↔ Φ.Nondegenerate ∧
      IsIntertwiningMap (ρ.comp (MulAut.conjNormal c).toMonoidHom)
        (charTwist (ψ.comp G.subtype) ρ.dual) Φ.flip := by
  rw [isPolarization_iff, isIntertwiningMap_flip_conjNormal_charTwist_dual_iff]

namespace IsPolarization

/-- The right map $`w \mapsto \Phi(-, w)` of a {lean}`ψ`-polarization intertwines $`\rho^c` with
$`\psi \otimes \rho^\vee`. -/
theorem isIntertwiningMap (h : IsPolarization ρ c ψ Φ) :
    IsIntertwiningMap (ρ.comp (MulAut.conjNormal c).toMonoidHom)
      (charTwist (ψ.comp G.subtype) ρ.dual) Φ.flip :=
  (isPolarization_iff_isIntertwiningMap.1 h).2

/-- *The transpose of a polarization is a polarization* when $`c \cdot c = 1` (Skinner–Urban,
§4.2.2). -/
theorem flip (h : IsPolarization ρ c ψ Φ) (hc : c * c = 1) : IsPolarization ρ c ψ Φ.flip := by
  refine ⟨h.nondegenerate.flip, fun g v w ↦ ?_⟩
  have key := h.apply_left (MulAut.conjNormal c g⁻¹) w v
  have hcc : MulAut.conjNormal c (MulAut.conjNormal c g⁻¹)⁻¹ = g := by
    rw [← map_inv, inv_inv, MulAut.conjNormal_conjNormal_of_mul_self_eq_one hc]
  have hψ : (ψ (MulAut.conjNormal c g⁻¹ : G) : A) = ((ψ g)⁻¹ : Aˣ) := by
    simp
  rw [hcc, hψ] at key
  rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.flip_apply, key,
    Units.mul_inv_cancel_left]

/-- A unit multiple of a {lean}`ψ`-polarization is a {lean}`ψ`-polarization. -/
theorem smul (h : IsPolarization ρ c ψ Φ) {a : A} (ha : IsUnit a) :
    IsPolarization ρ c ψ (a • Φ) := by
  refine ⟨⟨fun v hv ↦ h.nondegenerate.1 v fun w ↦ ha.mul_right_eq_zero.1 (by simpa using hv w),
    fun w hw ↦ h.nondegenerate.2 w fun v ↦ ha.mul_right_eq_zero.1 (by simpa using hw v)⟩,
    fun g v w ↦ ?_⟩
  simp [h.apply_left, mul_left_comm]

/-- *Transport of polarizations along an equivalence of representations.* If
$`e : \rho \simeq \rho'`, then $`\Phi(e^{-1} -, e^{-1} -)` is a {lean}`ψ`-polarization of {lean}`ρ'`
whenever {lean}`Φ` is a {lean}`ψ`-polarization of {lean}`ρ`. -/
theorem congr {W : Type*} [AddCommMonoid W] [Module A W] {ρ' : Representation A G W}
    (h : IsPolarization ρ c ψ Φ) (e : Equiv ρ ρ') :
    IsPolarization ρ' c ψ (LinearMap.BilinForm.congr e.toLinearEquiv Φ) := by
  refine ⟨h.nondegenerate.congr e.toLinearEquiv, fun g v w ↦ ?_⟩
  have he : ∀ (g : G) (x : W), e.symm (ρ' g x) = ρ g (e.symm x) :=
    e.symm.toIntertwiningMap.isIntertwining
  simp only [LinearMap.BilinForm.congr_apply, Equiv.coe_symm, he, h.apply_left]

/-- *The adjoint identity on the group algebra* (Skinner–Urban, §4.2.4). For a
{lean}`ψ`-polarization {lean}`Φ` of {lean}`ρ`, every $`x \in A[G]` satisfies
$`\Phi(\rho(x) v, w) = \Phi(v, \rho^*(x^*) w)`, where $`x \mapsto x^*` is the linear extension of
$`g \mapsto c g^{-1} c^{-1}` (the antipode followed by conjugation by {lean}`c`) and
$`\rho^* = \psi^{-1} \otimes \rho` is the twist of {lean}`ρ` by $`\psi^{-1}`. -/
theorem apply_asAlgebraHom_left (h : IsPolarization ρ c ψ Φ) (x : MonoidAlgebra A G)
    (v w : V) :
    Φ (ρ.asAlgebraHom x v) w =
      Φ v ((charTwist (ψ.comp G.subtype)⁻¹ ρ).asAlgebraHom
        (MonoidAlgebra.conjNormalAlgAut A A G c (HopfAlgebra.antipode A x)) w) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single g a =>
    simp only [asAlgebraHom_single, LinearMap.smul_apply, map_smul, MonoidAlgebra.antipode_single,
      CommSemiring.antipode_eq_id, LinearMap.id_apply, MonoidAlgebra.conjNormalAlgAut_single,
      charTwist_apply, smul_eq_mul, h.apply_left, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MonoidHom.inv_apply, map_inv, MulAut.conjNormal_apply, map_mul, mul_inv_cancel_comm, inv_inv]

end IsPolarization

end CommSemiring

section CommRing

variable {A H V : Type*} [CommRing A] [Group H] {G : Subgroup H} [G.Normal]
  [AddCommGroup V] [Module A V] {ρ : Representation A G V} {c : H} {ψ : H →* Aˣ}
  {Φ : BilinForm A V}

namespace IsPolarization

/-- *Uniqueness of polarizations up to a scalar.* Suppose every endomorphism of {lean}`V` commuting
with {lean}`ρ` is a scalar, and {lean}`Φ` is a {lean}`ψ`-polarization of {lean}`ρ` whose right map
$`V \to V^\vee` is surjective. Then every bilinear form {lean}`Φ'` whose right map intertwines
$`\rho^c` with $`\psi \otimes \rho^\vee` is a scalar multiple of {lean}`Φ` (Skinner–Urban, §4.2.2).
-/
theorem exists_eq_smul_of_isIntertwiningMap (h : IsPolarization ρ c ψ Φ)
    (hΦ : Function.Surjective Φ.flip)
    (hρ : Function.Surjective (algebraMap A (IntertwiningMap ρ ρ))) {Φ' : BilinForm A V}
    (h' : IsIntertwiningMap (ρ.comp (MulAut.conjNormal c).toMonoidHom)
      (charTwist (ψ.comp G.subtype) ρ.dual) Φ'.flip) :
    ∃ a : A, Φ' = a • Φ := by
  have hinj : Function.Injective Φ.flip :=
    LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp h.nondegenerate.2)
  -- The endomorphism `f = Φ^♭⁻¹ ∘ Φ'^♭` satisfies `Φ'(v, w) = Φ(v, f w)` and commutes with `ρ`.
  obtain ⟨f, hf⟩ : ∃ f : V →ₗ[A] V, ∀ w, Φ.flip (f w) = Φ'.flip w :=
    let e := LinearEquiv.ofBijective Φ.flip ⟨hinj, hΦ⟩
    ⟨e.symm.toLinearMap ∘ₗ Φ'.flip, fun _ ↦ e.apply_symm_apply _⟩
  have hcomm : ∀ g : G, f ∘ₗ ρ g = ρ g ∘ₗ f := fun g ↦ by
    obtain ⟨g, rfl⟩ := (MulAut.conjNormal c).surjective g
    refine LinearMap.ext fun w ↦ hinj ?_
    have h₁ := h'.isIntertwining g w
    have h₂ := h.isIntertwiningMap.isIntertwining g (f w)
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom] at h₁ h₂
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h₂, hf, hf, h₁]
  obtain ⟨a, ha⟩ := hρ ⟨f, hcomm⟩
  have hfa : ∀ w, f w = a • w := fun w ↦ by
    simpa using (congr_arg (fun F : IntertwiningMap ρ ρ ↦ F w) ha).symm
  refine ⟨a, LinearMap.ext₂ fun v w ↦ ?_⟩
  have := LinearMap.congr_fun (hf w) v
  rw [LinearMap.BilinForm.flip_apply, LinearMap.BilinForm.flip_apply, hfa, map_smul,
    smul_eq_mul] at this
  simp [← this]

/-- *The sign of a polarization.* If every endomorphism commuting with {lean}`ρ` is a scalar and
{lean}`Φ` is a perfect {lean}`ψ`-polarization of {lean}`ρ` on a nonzero free module, with
$`c \cdot c = 1`, then $`\Phi^t = a \Phi` for a scalar $`a` with $`a \cdot a = 1` (Skinner–Urban,
§4.2.2). -/
theorem exists_mul_self_eq_one_and_flip_eq_smul [Module.Free A V] [Nontrivial V]
    (h : IsPolarization ρ c ψ Φ) (hc : c * c = 1) (hΦ : Function.Surjective Φ.flip)
    (hρ : Function.Surjective (algebraMap A (IntertwiningMap ρ ρ))) :
    ∃ a : A, a * a = 1 ∧ Φ.flip = a • Φ := by
  obtain ⟨a, ha⟩ := h.exists_eq_smul_of_isIntertwiningMap hΦ hρ (h.flip hc).isIntertwiningMap
  refine ⟨a, ?_, ha⟩
  -- Transposing twice gives `Φ = (a * a) • Φ`; a coordinate functional of a basis is `Φ(-, w)`
  -- for some `w`, which forces `a * a = 1`.
  have hΦΦ : ∀ v w, Φ v w = (a * a) * Φ v w := fun v w ↦ by
    have h₁ := LinearMap.congr_fun₂ ha w v
    have h₂ := LinearMap.congr_fun₂ ha v w
    simp only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul] at h₁ h₂
    calc Φ v w = a * Φ w v := h₁
      _ = a * a * Φ v w := by rw [h₂, mul_assoc]
  let b := Module.Free.chooseBasis A V
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex A V) := b.index_nonempty
  obtain ⟨w, hw⟩ := hΦ (b.coord i)
  have := hΦΦ (b i) w
  rw [← LinearMap.BilinForm.flip_apply Φ, hw, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, mul_one] at this
  exact this.symm

/-- *Polarizations are symmetric or skew-symmetric.* Over a domain, if every endomorphism commuting
with {lean}`ρ` is a scalar and {lean}`Φ` is a perfect {lean}`ψ`-polarization of {lean}`ρ` on a
nonzero free module, with $`c \cdot c = 1`, then $`\Phi^t = \Phi` or $`\Phi^t = -\Phi`
(Skinner–Urban, §4.2.2). -/
theorem flip_eq_or_flip_eq_neg [IsDomain A] [Module.Free A V] [Nontrivial V]
    (h : IsPolarization ρ c ψ Φ) (hc : c * c = 1) (hΦ : Function.Surjective Φ.flip)
    (hρ : Function.Surjective (algebraMap A (IntertwiningMap ρ ρ))) :
    Φ.flip = Φ ∨ Φ.flip = -Φ := by
  obtain ⟨a, ha, hflip⟩ := h.exists_mul_self_eq_one_and_flip_eq_smul hc hΦ hρ
  rcases mul_self_eq_one_iff.1 ha with rfl | rfl
  · exact Or.inl (by rwa [one_smul] at hflip)
  · exact Or.inr (hflip.trans (neg_one_smul A Φ))

/-- *Compatibility does not depend on the polarization.* If every endomorphism commuting with
{lean}`ρ` is a scalar, then for two perfect {lean}`ψ`-polarizations {lean}`Φ` and {lean}`Φ'` of
{lean}`ρ`, {lean}`ψ` is compatible with {lean}`Φ`, in the sense that $`\Phi^t = -\psi(c) \Phi`,
exactly when it is compatible with {lean}`Φ'` (Skinner–Urban, §4.2.2). -/
theorem flip_eq_neg_smul_iff (h : IsPolarization ρ c ψ Φ) (hΦ : Function.Surjective Φ.flip)
    {Φ' : BilinForm A V} (h' : IsPolarization ρ c ψ Φ') (hΦ' : Function.Surjective Φ'.flip)
    (hρ : Function.Surjective (algebraMap A (IntertwiningMap ρ ρ))) :
    Φ.flip = -(ψ c : A) • Φ ↔ Φ'.flip = -(ψ c : A) • Φ' := by
  have key : ∀ {Φ₁ Φ₂ : BilinForm A V} (a : A), Φ₂ = a • Φ₁ →
      Φ₁.flip = -(ψ c : A) • Φ₁ → Φ₂.flip = -(ψ c : A) • Φ₂ := by
    rintro Φ₁ Φ₂ a rfl hΦ₁
    refine LinearMap.ext₂ fun v w ↦ ?_
    have := LinearMap.congr_fun₂ hΦ₁ v w
    simp only [LinearMap.BilinForm.flip_apply, LinearMap.smul_apply, smul_eq_mul] at this ⊢
    rw [this, mul_left_comm]
  obtain ⟨a, ha⟩ := h.exists_eq_smul_of_isIntertwiningMap hΦ hρ h'.isIntertwiningMap
  obtain ⟨b, hb⟩ := h'.exists_eq_smul_of_isIntertwiningMap hΦ' hρ h.isIntertwiningMap
  exact ⟨key a ha, key b hb⟩

end IsPolarization

/-- *The lines of a character and of its companion are paired by a polarization.* For a unit
{lean}`ε`, the form $`(a, b), (a', b') \mapsto a b' + \varepsilon b a'` on $`A \times A` is a
{lean}`ν`-polarization of the sum $`\chi \oplus \chi'` of the line of a character {lean}`χ` and the
line of its companion $`\chi' = \nu \chi^{-c}`, when $`c \cdot c = 1`. -/
theorem isPolarization_prod_companionCharacter (hc : c * c = 1) (ν : H →* Aˣ) (χ : G →* Aˣ)
    {ε : A} (hε : IsUnit ε) :
    IsPolarization ((ofLinearCharacter χ).prod (ofLinearCharacter (companionCharacter c ν χ))) c ν
      ((LinearMap.mul A A).compl₁₂ (LinearMap.fst A A A) (LinearMap.snd A A A) +
        ε • (LinearMap.mul A A).compl₁₂ (LinearMap.snd A A A) (LinearMap.fst A A A)) := by
  have hform : ∀ a b a' b' : A,
      ((LinearMap.mul A A).compl₁₂ (LinearMap.fst A A A) (LinearMap.snd A A A) +
        ε • (LinearMap.mul A A).compl₁₂ (LinearMap.snd A A A) (LinearMap.fst A A A))
        (a, b) (a', b') = a * b' + ε * b * a' := by
    simp [mul_assoc]
  refine ⟨⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩, fun g v w ↦ ?_⟩
  · obtain ⟨a, b⟩ := v
    have h₁ := hv (0, 1)
    have h₂ := hv (1, 0)
    simp only [hform] at h₁ h₂
    simp only [mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
    exact Prod.ext h₁ ((hε.mul_right_eq_zero).1 h₂)
  · obtain ⟨a', b'⟩ := w
    have h₁ := hw (0, 1)
    have h₂ := hw (1, 0)
    simp only [hform] at h₁ h₂
    simp only [one_mul, mul_one, zero_mul, add_zero, zero_add, mul_zero] at h₁ h₂
    exact Prod.ext ((hε.mul_right_eq_zero).1 h₁) h₂
  · have F₁ : (ν g : A) * companionCharacter c ν χ (MulAut.conjNormal c g⁻¹) = χ g := by
      rw [companionCharacter_apply_conjNormal ν χ hc, ← Units.val_mul]
      simp
    have F₂ : (ν g : A) * χ (MulAut.conjNormal c g⁻¹) = companionCharacter c ν χ g := by
      rw [map_inv, map_inv, companionCharacter_apply, Units.val_mul]
    obtain ⟨a, b⟩ := v
    obtain ⟨a', b'⟩ := w
    simp only [prod_apply_apply, ofLinearCharacter_apply, hform]
    linear_combination (-(a * b')) * F₁ + (-(ε * b * a')) * F₂

end CommRing

end Representation
