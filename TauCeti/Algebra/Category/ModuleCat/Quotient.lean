/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.RingTheory.Ideal.Quotient.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# Quotient modules in {name}`ModuleCat`

An object $`A` of {name}`ModuleCat` $`R` is frequently _presented_ as a quotient $`X / p`, by an
isomorphism $`e : A \cong X / p` in {name}`ModuleCat` $`R` together with a projection
$`\pi : X \longrightarrow A` (from $`X` viewed as an object of {name}`ModuleCat` $`R`) playing
the role of {name}`Submodule.mkQ`, in the sense that $`\pi` followed by the forward map of $`e`
equals {name}`ModuleCat.ofHom` of {name}`Submodule.mkQ` $`p`. A linear map $`f : X_1 \to X_2`,
$`R`-linear, carrying $`p_1` into $`p_2` then induces a map $`A_1 \longrightarrow A_2`, namely
{name}`Submodule.mapQ` conjugated by the two presentations. Since the presentations are only given
up to isomorphism, such an induced map is computed through its effect on representatives: it sends
the class $`\pi_1 x` to the class $`\pi_2(f(x))`, which is Mathlib's {name}`Submodule.mapQ_mkQ`
transported along the two presentations.

The canonical short complex $`S \to M \to M / S` of a submodule is packaged as an abbreviation, so
that the categorical exactness and extension APIs apply to it directly, together with the
Mayer–Vietoris short complex of two submodules. For an element $`f` of a commutative ring $`A`,
multiplication by $`f` followed by the quotient map gives the short complex
$`A --f-\to A \longrightarrow A / (f)`, which is short exact when $`f` is a nonzerodivisor.

## Main statements

* {forward}`ModuleCat.comp_conj_mapQ`: the map induced by $`f` on two presented quotients composed
  with the projection of the source is the projection of the target composed with $`f`.
* {forward}`Submodule.shortExact_quotientShortComplex`: $`0 \to S \to M \to M / S \to 0` is short
  exact.
* {forward}`Submodule.shortExact_quotientInfSupShortComplex`: for submodules $`S` and $`T`, the
  Mayer–Vietoris sequence
  $`0 \to M / (S \sqcap T) \to M / S \times M / T \to M / (S \sqcup T) \to 0` is short exact.
* {forward}`IsLeftRegular.mulQuotientSpanSingletonShortComplex_shortExact`: for a nonzerodivisor
  $`f`, the sequence $`0 \longrightarrow A --f-\to A \longrightarrow A / (f) \longrightarrow 0` is
  short exact.
-/

public section

open CategoryTheory

universe u v

namespace ModuleCat

variable {R : Type v} [Ring R]

/-- A map conjugated from {lean}`Submodule.mapQ p₁ p₂ f` along presentations {lean}`e₁`, {lean}`e₂`
of two objects as the quotients sends the class $`\pi_1 x` of a representative to the class
$`\pi_2(f(x))`. This is {name}`Submodule.mapQ_mkQ` transported along the two presentations. On the
source side only the identity {lean}`π₁ ≫ e₁ = ofHom p₁.mkQ` is used, so {lean}`e₁` need not be an
isomorphism. -/
theorem comp_conj_mapQ {X₁ X₂ : Type u} [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂]
    [Module R X₂] {p₁ : Submodule R X₁} {p₂ : Submodule R X₂} {A₁ A₂ : ModuleCat.{u} R}
    (e₁ : A₁ ⟶ ModuleCat.of R (X₁ ⧸ p₁)) (e₂ : A₂ ≅ ModuleCat.of R (X₂ ⧸ p₂))
    {π₁ : ModuleCat.of R X₁ ⟶ A₁} {π₂ : ModuleCat.of R X₂ ⟶ A₂}
    (hπ₁ : π₁ ≫ e₁ = ModuleCat.ofHom p₁.mkQ) (hπ₂ : π₂ ≫ e₂.hom = ModuleCat.ofHom p₂.mkQ)
    (f : X₁ →ₗ[R] X₂) (hf : p₁ ≤ p₂.comap f) :
    π₁ ≫ e₁ ≫ ModuleCat.ofHom (p₁.mapQ p₂ f hf) ≫ e₂.inv = ModuleCat.ofHom f ≫ π₂ := by
  rw [← cancel_mono e₂.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, reassoc_of% hπ₁, hπ₂,
    ← ModuleCat.ofHom_comp, Submodule.mapQ_mkQ]

end ModuleCat

namespace Submodule

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

/-- The canonical short complex $`S \to M \to M / S`, with the inclusion and quotient maps. -/
abbrev quotientShortComplex (S : Submodule A M) : ShortComplex (ModuleCat.{v} A) :=
  ModuleCat.shortComplexOfCompEqZero S.subtype S.mkQ
    (LinearMap.exact_subtype_mkQ S).linearMap_comp_eq_zero

/-- The inclusion of a submodule and its quotient map form a short exact sequence. -/
theorem shortExact_quotientShortComplex (S : Submodule A M) :
    S.quotientShortComplex.ShortExact :=
  ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_mkQ S)
    S.injective_subtype S.mkQ_surjective

/-- The Mayer–Vietoris short complex $`M / (S \sqcap T) \to M / S \times M / T \to M / (S \sqcup T)`
of two submodules, sending $`x` to $`(x, x)` and $`(x, y)` to $`x - y`. -/
abbrev quotientInfSupShortComplex (S T : Submodule A M) : ShortComplex (ModuleCat.{v} A) :=
  ModuleCat.shortComplexOfCompEqZero
    ((factor (inf_le_left : S ⊓ T ≤ S)).prod (factor (inf_le_right : S ⊓ T ≤ T)))
    ((factor (le_sup_left : S ≤ S ⊔ T)).coprod (-factor (le_sup_right : T ≤ S ⊔ T))) (by
      ext x
      simp)

/-- The first map of the Mayer–Vietoris short complex is the pair of quotient factorizations. -/
theorem quotientInfSupShortComplex_f_hom (S T : Submodule A M) :
    (quotientInfSupShortComplex S T).f.hom =
      (factor (inf_le_left : S ⊓ T ≤ S)).prod (factor (inf_le_right : S ⊓ T ≤ T)) :=
  rfl

/-- The second map of the Mayer–Vietoris short complex is the difference of the quotient
factorizations. -/
theorem quotientInfSupShortComplex_g_hom (S T : Submodule A M) :
    (quotientInfSupShortComplex S T).g.hom =
      (factor (le_sup_left : S ≤ S ⊔ T)).coprod (-factor (le_sup_right : T ≤ S ⊔ T)) :=
  rfl

/-- The first map of the Mayer–Vietoris short complex sends the class of {lean}`x` to the diagonal
pair of its classes. -/
theorem quotientInfSupShortComplex_f_mk (S T : Submodule A M) (x : M) :
    (quotientInfSupShortComplex S T).f (Quotient.mk x) = (Quotient.mk x, Quotient.mk x) :=
  rfl

/-- The second map of the Mayer–Vietoris short complex sends a pair of classes to the class of
the difference of the representatives. -/
theorem quotientInfSupShortComplex_g_mk (S T : Submodule A M) (y z : M) :
    (quotientInfSupShortComplex S T).g (Quotient.mk y, Quotient.mk z) =
      Quotient.mk (y - z) := by
  simp [sub_eq_add_neg]

/-- The Mayer–Vietoris short complex of two submodules is short exact. -/
theorem shortExact_quotientInfSupShortComplex (S T : Submodule A M) :
    (quotientInfSupShortComplex S T).ShortExact := by
  refine ModuleCat.shortComplex_shortExact (quotientInfSupShortComplex S T) ?_ ?_ ?_
  · rintro ⟨y, z⟩
    induction y using Quotient.induction_on with | _ y
    induction z using Quotient.induction_on with | _ z
    rw [quotientInfSupShortComplex_g_mk, Quotient.mk_eq_zero]
    refine ⟨fun h ↦ ?_, ?_⟩
    · -- If `y - z = s + t` with `s ∈ S` and `t ∈ T`, then `y - s = z + t` maps to `(y, z)`.
      obtain ⟨s, hs, t, ht, hst⟩ := mem_sup.1 h
      refine ⟨Quotient.mk (y - s), ?_⟩
      rw [quotientInfSupShortComplex_f_mk]
      simp only [Prod.mk.injEq, Quotient.eq]
      exact ⟨by simpa using hs, by rwa [sub_right_comm, ← hst, add_sub_cancel_left]⟩
    · rintro ⟨x, hx⟩
      induction x using Quotient.induction_on with | _ x
      rw [quotientInfSupShortComplex_f_mk] at hx
      simp only [Prod.mk.injEq, Quotient.eq] at hx
      rw [show y - z = -(x - y) + (x - z) by abel]
      exact add_mem (neg_mem (mem_sup_left hx.1)) (mem_sup_right hx.2)
  · intro x y h
    induction x using Quotient.induction_on with | _ x
    induction y using Quotient.induction_on with | _ y
    rw [quotientInfSupShortComplex_f_mk, quotientInfSupShortComplex_f_mk] at h
    simpa only [Prod.mk.injEq, Quotient.eq, mem_inf] using h
  · intro z
    induction z using Quotient.induction_on with | _ z
    exact ⟨(Quotient.mk z, 0), by simp⟩

end Submodule

namespace TauCeti

variable {A : Type u} [CommRing A] (f : A)

/-- The short complex $`A --f-\to A \longrightarrow A / (f)` of {lean}`A`-modules: multiplication by
{lean}`f`, followed by the quotient map. -/
abbrev mulQuotientSpanSingletonShortComplex : ShortComplex (ModuleCat.{u} A) :=
  ModuleCat.shortComplexOfCompEqZero (LinearMap.mulLeft A f)
    (Ideal.Quotient.mkₐ A (Ideal.span {f})).toLinearMap
    (Ideal.exact_mulLeft_mkₐ_span_singleton f).linearMap_comp_eq_zero

end TauCeti

namespace IsLeftRegular

variable {A : Type u} [CommRing A] {f : A}

/-- For a nonzerodivisor {lean}`f`, the sequence
$`0 \longrightarrow A --f-\to A \longrightarrow A / (f) \longrightarrow 0` is short exact. -/
theorem mulQuotientSpanSingletonShortComplex_shortExact (hf : IsLeftRegular f) :
    (TauCeti.mulQuotientSpanSingletonShortComplex f).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (Ideal.exact_mulLeft_mkₐ_span_singleton f) hf
    (Ideal.Quotient.mkₐ_surjective A _)

end IsLeftRegular
