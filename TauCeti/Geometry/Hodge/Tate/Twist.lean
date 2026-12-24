/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hodge.WeilOperator
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate twists of pure Hodge structures

The $`m`-th Tate twist of a pure Hodge structure of weight $`n` has weight $`n - 2m` and filtration
$`F^p(V(m)) = F^{p+m}(V)`. The underlying lattice and complex vector space are unchanged: this
presents $`V \otimes \mathbb{Z}(m)` through the canonical identifications
$`V \otimes_{\mathbb{Z}} \mathbb{Z} \simeq V` and
$`V_{\mathbb{C}} \otimes_{\mathbb{C}} \mathbb{C} \simeq V_{\mathbb{C}}`. Thus the construction works
directly with the abstract base-change interface and introduces no choice of tensor-product
equivalence. Its complex Hodge components and filtration are those of the tensor product
{name (scope := "TauCeti.Geometry.Hodge.TensorProduct.Basic")}`TauCeti.Hodge.HodgeStructureOn.tensorProduct`
with $`\mathbb{Z}(m)` along Mathlib's right unitor: see
{name (scope := "TauCeti.Geometry.Hodge.Tate.TensorProduct")}`TauCeti.Hodge.HodgeStructureOn.tateTwist_piece_eq_comap`
and
{name (scope := "TauCeti.Geometry.Hodge.Tate.TensorProduct")}`TauCeti.Hodge.HodgeStructureOn.tateTwist_F_eq_comap`
in {module -checked}`TauCeti.Geometry.Hodge.Tate.TensorProduct`.

The shift carries Hodge components and Hodge numbers by the same translation. It also acts on
morphisms. A polarizing form for $`V` polarizes $`V(m)` unchanged: subtracting the even integer
$`2m` does not change the symmetry sign, while both the filtration indices and the exponent in the
Hodge–Riemann positivity relation shift compatibly.

The convention follows Voisin, _Hodge Theory and Complex Algebraic Geometry I_, §§7.1–7.2.

## Main declarations

* {forward}`TauCeti.Hodge.HodgeStructureOn.tateTwist`: the Tate twist of a pure Hodge structure.
* {forward}`TauCeti.Hodge.HodgeStructureOn.tateTwist_piece`: its component in degree $`p` is the
  original component in degree $`p + m`.
* {forward}`TauCeti.Hodge.HodgeStructureOn.tateTwist_weilOperator`: a Tate twist has the same Weil
  operator.
* {forward}`TauCeti.Hodge.HodgeStructure.Hom.tateTwist`: the induced operation on Hodge morphisms.
* {forward}`TauCeti.Hodge.IsPolarization.tateTwist`: a polarizing form remains polarizing after
  twisting.
* {forward}`TauCeti.Hodge.IsPolarization.of_F_eq_F_add`: the same for a structure that is a Tate
  twist only up to the identification of propositionally equal weights.
* {forward}`TauCeti.Hodge.Polarization.tateTwist`: the corresponding bundled polarization.
-/

public section

namespace TauCeti.Hodge

open scoped ComplexOrder

universe u v u₁ v₁ u₂ v₂ u₃ v₃

namespace HodgeStructureOn

variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W} {n : ℤ}

/-- The {lean}`m`-th Tate twist of a pure Hodge structure of weight {lean}`n`.

Its weight is $`n - 2m`, and its filtration is shifted by {lean}`m`. The unchanged underlying vector
space is the canonical presentation of tensoring with the one-dimensional Tate structure. -/
def tateTwist (hs : HodgeStructureOn W ω n) (m : ℤ) :
    HodgeStructureOn W ω (n - 2 * m) where
  F p := hs.F (p + m)
  F_antitone _ _ hpq := hs.F_antitone (by omega)
  F_top := by
    obtain ⟨p, hp⟩ := hs.F_top
    exact ⟨p - m, by simpa only [sub_add_cancel] using hp⟩
  opposed p := by
    have hindex : n - 2 * m + 1 - p + m = n + 1 - (p + m) := by ring
    simpa only [hindex] using hs.opposed (p + m)

/-- Weight normalization: a cast between Hodge structures whose weights are propositionally equal
is determined by the filtrations.

Weights that are equal only propositionally give _different_ types {lean}`HodgeStructureOn W ω a`
and {lean}`HodgeStructureOn W ω b`, so a normalization law such as {forward}`tateTwist_zero` or
{forward}`tateTwist_add` can only be stated after transporting one side along the type equality
{lean}`h`. Once the weights are identified by {lean}`hab`, definitional proof irrelevance makes
{lean}`h` interchangeable with {name}`rfl`, so no hypothesis relating {lean}`h` to {lean}`hab` is
needed and the cast disappears. -/
private theorem cast_eq_of_F {a b : ℤ} (hab : a = b)
    (h : HodgeStructureOn W ω a = HodgeStructureOn W ω b)
    (hs : HodgeStructureOn W ω a) (hs' : HodgeStructureOn W ω b)
    (hF : ∀ p, hs.F p = hs'.F p) : cast h hs = hs' := by
  subst hab
  exact HodgeStructureOn.ext (funext hF)

/-- Twisting by zero leaves a Hodge structure unchanged. -/
@[simp]
theorem tateTwist_zero (hs : HodgeStructureOn W ω n)
    {h : HodgeStructureOn W ω (n - 2 * 0) = HodgeStructureOn W ω n} :
    cast h (hs.tateTwist 0) = hs :=
  cast_eq_of_F (by ring) h _ _ fun p => by
    simp only [tateTwist, add_zero]

/-- Two successive Tate twists combine by adding their indices. -/
@[simp]
theorem tateTwist_add (hs : HodgeStructureOn W ω n) (m k : ℤ)
    {h : HodgeStructureOn W ω (n - 2 * m - 2 * k) =
      HodgeStructureOn W ω (n - 2 * (m + k))} :
    cast h ((hs.tateTwist m).tateTwist k) = hs.tateTwist (m + k) :=
  cast_eq_of_F (by ring) h _ _ fun p => by
    simp only [tateTwist]
    congr 1
    ring

/-- The Hodge filtration of a Tate twist is the translated original filtration. -/
@[simp]
theorem tateTwist_F (hs : HodgeStructureOn W ω n) (m p : ℤ) :
    (hs.tateTwist m).F p = hs.F (p + m) :=
  (rfl)

/-- The conjugate filtration of a Tate twist is translated by the same amount. -/
@[simp]
theorem tateTwist_conjF (hs : HodgeStructureOn W ω n) (m p : ℤ) :
    (hs.tateTwist m).conjF p = hs.conjF (p + m) := by
  rw [conjF_def, conjF_def, tateTwist_F]

/-- The {lean}`p`-th Hodge component of $`V(m)` is the $`(p+m)`-th component of $`V`. -/
@[simp]
theorem tateTwist_piece (hs : HodgeStructureOn W ω n) (m p : ℤ) :
    (hs.tateTwist m).piece p = hs.piece (p + m) := by
  rw [piece_def, piece_def, tateTwist_F, tateTwist_conjF]
  congr 2
  ring

/-- The Hodge numbers of a Tate twist are translated by {lean}`m`. -/
@[simp]
theorem tateTwist_hodgeNumber (hs : HodgeStructureOn W ω n) (m p : ℤ) :
    (hs.tateTwist m).hodgeNumber p = hs.hodgeNumber (p + m) := by
  rw [hodgeNumber_def, hodgeNumber_def, tateTwist_piece]

/-- A Tate twist is effective exactly when its translated zeroth filtration step is the whole space.
This is not a {tactic}`simp` lemma: with {name}`HodgeStructureOn.isEffective_iff` and
{name}`HodgeStructureOn.tateTwist_F` tagged, {tactic}`simp` already normalizes the left-hand side.
-/
theorem isEffective_tateTwist_iff (hs : HodgeStructureOn W ω n) (m : ℤ) :
    (hs.tateTwist m).IsEffective ↔ hs.F m = ⊤ := by
  rw [isEffective_iff, tateTwist_F, zero_add]

/-- Equivalently, a Tate twist is effective exactly when the translated filtration vanishes one
step above its new weight. -/
theorem isEffective_tateTwist_iff_F_eq_bot (hs : HodgeStructureOn W ω n) (m : ℤ) :
    (hs.tateTwist m).IsEffective ↔ hs.F (n + 1 - m) = ⊥ := by
  rw [isEffective_iff_F_eq_bot, tateTwist_F]
  have hindex : n - 2 * m + 1 + m = n + 1 - m := by ring
  rw [hindex]

/-- A Tate twist has the same Weil operator: on $`V(m)^{p, n-2m-p} = V^{p+m, n-m-p}` both act by
$`i^{2p+2m-n}`. -/
@[simp]
theorem tateTwist_weilOperator (hs : HodgeStructureOn W ω n) (m : ℤ) :
    (hs.tateTwist m).weilOperator = hs.weilOperator := by
  symm
  refine (hs.tateTwist m).weilOperator_unique _ fun p x hx ↦ ?_
  rw [tateTwist_piece] at hx
  rw [hs.weilOperator_apply_of_mem hx]
  congr 2
  ring

end HodgeStructureOn

namespace HodgeStructure.Hom

variable {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type u₃}
variable {W₁ : Type v₁} {W₂ : Type v₂} {W₃ : Type v₃}
variable [AddCommGroup V₁] [AddCommGroup V₂] [AddCommGroup V₃]
variable [AddCommGroup W₁] [Module ℂ W₁]
variable [AddCommGroup W₂] [Module ℂ W₂]
variable [AddCommGroup W₃] [Module ℂ W₃]
variable {ι₁ : V₁ →ₗ[ℤ] W₁} {ι₂ : V₂ →ₗ[ℤ] W₂} {ι₃ : V₃ →ₗ[ℤ] W₃}
variable {h₁ : IsBaseChange ℂ ι₁} {h₂ : IsBaseChange ℂ ι₂} {h₃ : IsBaseChange ℂ ι₃}
variable {n : ℤ}
variable {source : HodgeStructure h₁ n} {target : HodgeStructure h₂ n}
variable {third : HodgeStructure h₃ n}

/-- A Hodge morphism induces a morphism between the same Tate twists of its source and target. -/
noncomputable def tateTwist (f : Hom source target) (m : ℤ) :
    Hom (source.tateTwist m) (target.tateTwist m) where
  toIntLinearMap := f.toIntLinearMap
  map_mem_F p x hx := f.map_mem_F (p + m) x hx

/-- Twisting a morphism does not change its underlying integral linear map. -/
@[simp]
theorem tateTwist_toIntLinearMap (f : Hom source target) (m : ℤ) :
    (f.tateTwist m).toIntLinearMap = f.toIntLinearMap :=
  (rfl)

/-- Twisting a morphism does not change its action on the complexification. -/
@[simp]
theorem tateTwist_apply (f : Hom source target) (m : ℤ) (x : W₁) :
    f.tateTwist m x = f x := by
  have hmaps : (f.tateTwist m).toLinearMap = f.toLinearMap := by
    apply h₁.algHom_ext
    intro y
    simp
  exact LinearMap.congr_fun hmaps x

/-- Tate twist preserves identity morphisms. -/
@[simp]
theorem tateTwist_id (source : HodgeStructure h₁ n) (m : ℤ) :
    (id source).tateTwist m = id (source.tateTwist m) := by
  ext x
  simp

/-- Tate twist preserves composition of Hodge morphisms. -/
@[simp]
theorem tateTwist_comp (g : Hom target third) (f : Hom source target) (m : ℤ) :
    (g.comp f).tateTwist m = (g.tateTwist m).comp (f.tateTwist m) := by
  ext x
  simp

end HodgeStructure.Hom

variable {V : Type u} {Vℂ : Type v}
variable [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n}
variable {Q : LinearMap.BilinForm ℤ V}

namespace IsPolarization

/-- A form polarizing a pure Hodge structure also polarizes each of its Tate twists. -/
theorem tateTwist (hQ : IsPolarization hℂ hs Q) (m : ℤ) :
    IsPolarization hℂ (hs.tateTwist m) Q where
  symm_weight x y := by
    have hsign : (n - 2 * m).negOnePow = n.negOnePow := by
      rw [Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]
    rw [hsign]
    exact hQ.symm_weight x y
  nondegenerate := hQ.nondegenerate
  orthogonal p x hx y hy := by
    refine hQ.orthogonal (p + m) x hx y ?_
    have hindex : n - 2 * m + 1 - p + m = n + 1 - (p + m) := by ring
    simpa only [HodgeStructureOn.tateTwist_F, hindex] using hy
  positive p x hx hx0 := by
    have hx' : x ∈ hs.piece (p + m) := by simpa using hx
    have hexp : 2 * p - (n - 2 * m) = 2 * (p + m) - n := by ring
    rw [hexp]
    exact hQ.positive (p + m) x hx' hx0

/-- A form polarizing a pure Hodge structure also polarizes every Hodge structure on the same
complex vector space whose filtration is a translate of the original one by {lean}`m`, provided its
weight is $`n - 2m`. Such a structure is the Tate twist by {lean}`m` up to the identification of the
propositionally equal weights. -/
theorem of_F_eq_F_add (hQ : IsPolarization hℂ hs Q) {n' : ℤ} {hs' : HodgeStructure hℂ n'}
    (m : ℤ) (hn : n' = n - 2 * m) (hF : ∀ p, hs'.F p = hs.F (p + m)) :
    IsPolarization hℂ hs' Q := by
  subst hn
  obtain rfl : hs' = hs.tateTwist m := HodgeStructureOn.ext (funext hF)
  exact hQ.tateTwist m

end IsPolarization

namespace Polarization

/-- The polarization of a Tate twist obtained from a polarization of the original structure. -/
def tateTwist (P : Polarization hℂ hs) (m : ℤ) : Polarization hℂ (hs.tateTwist m) where
  Qint := P.Qint
  isPolarization := P.isPolarization.tateTwist m

/-- Tate twisting a polarization leaves its integral form unchanged. -/
@[simp]
theorem tateTwist_Qint (P : Polarization hℂ hs) (m : ℤ) :
    (P.tateTwist m).Qint = P.Qint :=
  (rfl)

/-- Tate twisting a polarization leaves its complex form unchanged. -/
@[simp]
theorem tateTwist_Q (P : Polarization hℂ hs) (m : ℤ) :
    (P.tateTwist m).Q = P.Q :=
  by rw [Q_def, Q_def, tateTwist_Qint]

end Polarization

/-- Every Tate twist of a polarizable Hodge structure is polarizable. -/
theorem IsPolarizable.tateTwist (h : IsPolarizable hℂ hs) (m : ℤ) :
    IsPolarizable hℂ (hs.tateTwist m) := by
  rw [isPolarizable_iff_nonempty] at h ⊢
  obtain ⟨P⟩ := h
  exact ⟨P.tateTwist m⟩

end TauCeti.Hodge
