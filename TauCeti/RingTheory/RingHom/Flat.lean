/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat

import TauCeti.RingTheory.Flat.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat ring homomorphisms

A commutative square whose horizontal maps are isomorphisms transports flatness after localizing the
targets at corresponding submonoids ({forward}`RingHom.flat_localization_comp_iff_of_ringEquiv`).
Applied at corresponding primes, this lets symmetry arguments reduce flatness of a morphism to
flatness at one point.

The file also states the equational criterion for flatness for a ring homomorphism $`g` from $`A` to
$`B`, without an {name}`Algebra` instance from $`A` to $`B`
({forward}`RingHom.Flat.exists_eq_sum_mul_of_sum_mul_eq_zero`). This form applies to endomorphisms
such as Frobenius, where $`B = A` already carries its own $`A`-module structure. It is deduced from
{name}`Module.Flat.isTrivialRelation_of_sum_smul_eq_zero`.

Since a relation involves only finitely many elements, the equational criterion also shows that
flatness of a ring homomorphism $`f` from $`A` to $`B` is detected on subrings $`A' \subseteq A` and
$`B' \subseteq B` with $`f(A') \subseteq B'` containing any prescribed finite sets
({forward}`RingHom.Flat.of_forall_finite_exists_restrict`).

A map into a finite product is flat iff each of its components is ({forward}`TauCeti.flat_pi_iff`,
with {forward}`RingHom.Flat.of_pi` for any index type); the underlying identification with flatness
of the product module is {forward}`TauCeti.flat_pi_iff_module`.

## References

* [Stacks: Equational criterion for flatness](https://stacks.math.columbia.edu/tag/00HK)
-/

public section

namespace RingHom

variable {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']

/-- A commutative square {lean}`eS ∘ f = g ∘ eR` whose horizontal maps are ring isomorphisms
transports flatness after localizing the targets at corresponding submonoids: if
{lean}`M.map eS = M'`, {lean}`T` is a localization of {lean}`S` at {lean}`M` and {lean}`T'` is a
localization of {lean}`S'` at {lean}`M'`, then $`S \to T` after {lean}`f` is flat exactly when
$`S' \to T'` after {lean}`g` is. -/
theorem flat_localization_comp_iff_of_ringEquiv {T T' : Type*} [CommRing T] [CommRing T']
    [Algebra S T] [Algebra S' T'] (f : R →+* S) (g : R' →+* S') (eR : R ≃+* R') (eS : S ≃+* S')
    (h : eS.toRingHom.comp f = g.comp eR.toRingHom) {M : Submonoid S} {M' : Submonoid S'}
    [IsLocalization M T] [IsLocalization M' T'] (hM : M.map eS = M') :
    ((algebraMap S T).comp f).Flat ↔ ((algebraMap S' T').comp g).Flat := by
  let e := IsLocalization.ringEquivOfRingEquiv T T' eS hM
  have he : e.toRingHom.comp ((algebraMap S T).comp f) =
      ((algebraMap S' T').comp g).comp eR.toRingHom := by
    ext x
    exact (IsLocalization.ringEquivOfRingEquiv_eq hM (f x)).trans
      (congrArg (algebraMap S' T') (RingHom.congr_fun h x))
  rw [← Flat.comp_iff_of_bijective_left (g := e.toRingHom) e.bijective, he,
    Flat.comp_iff_of_bijective_right eR.bijective]

/-- *Equational criterion for flatness* of a ring homomorphism: if {lean}`g : A →+* B` is flat,
every relation $`\sum_j g(f_j) x_j = 0` in {lean}`B` is trivial, that is,
$`x_j = \sum_i g(a_{ji}) y_i` for some $`a_{ji} \in A` and $`y_i \in B` with
$`\sum_j f_j a_{ji} = 0` for every $`i`. -/
@[stacks 00HK]
theorem Flat.exists_eq_sum_mul_of_sum_mul_eq_zero {A B : Type*} [CommRing A] [CommRing B]
    {g : A →+* B} (hg : g.Flat) {ι : Type*} [Fintype ι] {f : ι → A} {x : ι → B}
    (h : ∑ j, g (f j) * x j = 0) :
    ∃ (k : ℕ) (a : ι → Fin k → A) (y : Fin k → B),
      (∀ j, x j = ∑ i, g (a j i) * y i) ∧ ∀ i, ∑ j, f j * a j i = 0 := by
  algebraize [g]
  obtain ⟨k, a, y, hxy, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A)
    (M := B) (f := f) (x := x) (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h)
  exact ⟨k, a, y, fun j ↦ by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hxy j, ha⟩

/-- *Flatness is detected on finitely generated pieces.* Let {lean}`f : A →+* B` be a ring
homomorphism such that any finite subsets $`s \subseteq A` and $`t \subseteq B` lie in subrings
$`A' \supseteq s` and $`B' \supseteq t` with $`f(A') \subseteq B'` and the restriction of $`f` as a
ring homomorphism from $`A'` to $`B'` flat. Then {lean}`f` is flat. -/
theorem Flat.of_forall_finite_exists_restrict {A B σA σB : Type*} [CommRing A] [CommRing B]
    [SetLike σA A] [SubringClass σA A] [SetLike σB B] [SubringClass σB B] {f : A →+* B}
    (h : ∀ s : Set A, s.Finite → ∀ t : Set B, t.Finite → ∃ (A' : σA) (B' : σB)
      (hf : ∀ x ∈ A', f x ∈ B'), s ⊆ A' ∧ t ⊆ B' ∧ (f.restrict A' B' hf).Flat) :
    f.Flat := by
  algebraize [f]
  rw [← RingHom.algebraMap_toAlgebra f, RingHom.flat_algebraMap_iff]
  -- A relation `∑ f(aᵢ) xᵢ = 0` in `B` is trivial in a flat stage `A' → B'` containing its data.
  refine Module.Flat.of_forall_isTrivialRelation fun {l a x} hax ↦ ?_
  obtain ⟨A', B', hAB, hs, ht, hflat⟩ := h _ (Set.finite_range a) _ (Set.finite_range x)
  let a' : Fin l → A' := fun i ↦ ⟨a i, hs ⟨i, rfl⟩⟩
  let x' : Fin l → B' := fun i ↦ ⟨x i, ht ⟨i, rfl⟩⟩
  have h0 : ∑ i, f.restrict A' B' hAB (a' i) * x' i = 0 :=
    Subtype.ext (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, a', x'] using hax)
  obtain ⟨k, c, y, hxy, hc⟩ := hflat.exists_eq_sum_mul_of_sum_mul_eq_zero h0
  refine ⟨k, fun i j ↦ c i j, fun j ↦ y j, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, x'] using congrArg Subtype.val (hxy i)
  · simpa [a'] using congrArg Subtype.val (hc j)

end RingHom

namespace TauCeti

/-- For the algebra structures induced by the components $`f(i)`, flatness of
{lean}`(RingHom.pi f : A →+* ∀ i, B i)` is flatness of the product module $`\prod_i B_i`: the
algebra structure induced by {lean}`RingHom.pi f` is the product algebra structure. -/
theorem flat_pi_iff_module {ι : Type*} {A : Type*} {B : ι → Type*} [CommRing A]
    [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    letI (i : ι) : Algebra A (B i) := (f i).toAlgebra
    (RingHom.pi f).Flat ↔ Module.Flat A (∀ i, B i) :=
  Iff.rfl

end TauCeti

namespace RingHom

/-- Each component of a flat map into a product is flat. No finiteness of {lean}`ι` is needed. -/
theorem Flat.of_pi {ι : Type*} {A : Type*} {B : ι → Type*} [CommRing A] [∀ i, CommRing (B i)]
    {f : ∀ i, A →+* B i} (h : (RingHom.pi f).Flat) (i : ι) : (f i).Flat := by
  classical
  let _ (i : ι) : Algebra A (B i) := (f i).toAlgebra
  have := (TauCeti.flat_pi_iff_module f).mp h
  rw [← RingHom.algebraMap_toAlgebra (f i), RingHom.flat_algebraMap_iff]
  -- The factor `B i` is a retract of the product.
  refine .of_retract (LinearMap.single A B i) (LinearMap.proj i) ?_
  ext
  simp

end RingHom

namespace TauCeti

/-- A map into a finite product is flat iff each of its components is. The finiteness of {lean}`ι`
cannot be dropped in the reverse direction: over a non-coherent ring an infinite product of flat
modules need not be flat. -/
theorem flat_pi_iff {ι : Type*} [_root_.Finite ι] {A : Type*} {B : ι → Type*} [CommRing A]
    [∀ i, CommRing (B i)] (f : ∀ i, A →+* B i) :
    (RingHom.pi f).Flat ↔ ∀ i, (f i).Flat := by
  refine ⟨_root_.RingHom.Flat.of_pi, fun h ↦ ?_⟩
  let _ (i : ι) : Algebra A (B i) := (f i).toAlgebra
  have (i : ι) : Module.Flat A (B i) := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact h i
  exact (flat_pi_iff_module f).mpr inferInstance

end TauCeti
