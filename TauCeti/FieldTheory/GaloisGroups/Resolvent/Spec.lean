/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.FieldTheory.GaloisGroups.Resolvent.Specialization

import Mathlib.Data.Fintype.Perm
import TauCeti.RingTheory.Polynomial.RootEnumeration
import scripts.DocRoles

set_option doc.verso true

/-!
# Resolvent specifications

A resolvent tests whether the Galois group of a polynomial of degree $`n`, viewed as a subgroup of
{forward_lean}`Equiv.Perm (Fin n)` through a numbering of the roots, lies in a conjugate of a
subgroup {forward (full := TauCeti.ResolventSpec.H)}`H`. The test is built from an invariant
{forward (full := TauCeti.ResolventSpec.Φ)}`Φ` in $`n` formal roots whose stabilizer under
permutation of the variables is _exactly_ {forward (full := TauCeti.ResolventSpec.H)}`H`: the orbit
of {forward (full := TauCeti.ResolventSpec.Φ)}`Φ` is then in bijection with the cosets of
{forward (full := TauCeti.ResolventSpec.H)}`H`, and the factorization of the orbit product records
how the Galois group permutes those cosets. A mere containment of
{forward (full := TauCeti.ResolventSpec.H)}`H` in the stabilizer would not let the resolvent detect
{forward (full := TauCeti.ResolventSpec.H)}`H`.

A {forward_lean}`TauCeti.ResolventSpec n` packages this universal data once, independently of any
polynomial or coefficient ring: the subgroup, the integral invariant, the exact stabilizer
statement, and the unique integral expression of the orbit product in the elementary symmetric
polynomials. The last field is determined by the invariant
({name}`MvPolynomial.existsUnique_orbitProduct`), and so is the subgroup, so a specification is
determined by its invariant ({forward}`TauCeti.ResolventSpec.ext`).

Specializing at a polynomial $`f` over any commutative ring substitutes the signed coefficients of
$`f` for the elementary symmetric polynomials. The result is monic of degree the index $`[S_n : H]`
over every nonzero ring, commutes with every ring morphism applied to the coefficients, and, when
the roots of $`f` are listed with multiplicity in a domain, is the orbit product of the values of
the orbit of {forward (full := TauCeti.ResolventSpec.Φ)}`Φ` at those roots.

## Main definitions

* {forward}`TauCeti.ResolventSpec`: a resolvent specification.
* {forward}`TauCeti.ResolventSeparationEvidence`: evidence that distinct symbolic orbit elements
  remain distinct after specialization at a polynomial.
* {forward}`TauCeti.ResolventSpec.mk'`: the specification attached to an invariant with prescribed
  exact stabilizer, with its orbit product supplied by the symmetric descent.
* {forward}`TauCeti.ResolventSpec.specialize`: the resolvent of a polynomial over a commutative
  ring.
* {forward}`TauCeti.ResolventSpec.rename`: the specification of a renamed invariant, for the
  conjugate subgroup.

## Main results

* {forward}`TauCeti.ResolventSpec.ext`: a specification is determined by its invariant.
* {forward}`TauCeti.ResolventSpec.specialize_map`: specialization commutes with base change.
* {forward}`TauCeti.ResolventSpec.monic_specialize` and
  {forward}`TauCeti.ResolventSpec.natDegree_specialize`: the resolvent is monic of degree
  $`[S_n : H]`.
* {forward}`TauCeti.ResolventSpec.map_specialize_eq_galResolvent`: the resolvent is the orbit
  product at the roots.
* {forward}`TauCeti.ResolventSpec.map_specialize_eq_galResolvent_numbering`: the same description at
  a degree-sized numbering of the distinct roots in a domain.
* {forward}`TauCeti.ResolventSpec.splits_specialize`: the resolvent splits in a domain containing
  the numbered distinct roots of a monic polynomial.
* {forward}`TauCeti.ResolventSpec.isRoot_specialize_eval₂_rename`: every orbit value at the roots is
  a root of the resolvent.
* {forward}`TauCeti.ResolventSpec.specialize_rename`: renaming the invariant does not change the
  resolvent.
-/

public section

open Polynomial

namespace TauCeti

open MvPolynomial (renameStabilizer renameOrbit universalResolvent galResolvent)

/-- A *resolvent specification* in degree {lean}`n`: a subgroup
{forward (full := TauCeti.ResolventSpec.H)}`H` of {lean}`Equiv.Perm (Fin n)`, an integral invariant
{forward (full := TauCeti.ResolventSpec.Φ)}`Φ` in {lean}`n` formal roots whose stabilizer under
renaming is exactly {forward (full := TauCeti.ResolventSpec.H)}`H`, and the integral expression of
the orbit product of {forward (full := TauCeti.ResolventSpec.Φ)}`Φ` in the elementary symmetric
polynomials. No polynomial and no coefficient ring appears; specialization is
{forward}`ResolventSpec.specialize`. -/
structure ResolventSpec (n : ℕ) where
  /-- The subgroup the resolvent tests membership in. -/
  H : Subgroup (Equiv.Perm (Fin n))
  /-- The invariant polynomial in the formal roots, with integral coefficients. -/
  Φ : MvPolynomial (Fin n) ℤ
  /-- The stabilizer of {name (full := TauCeti.ResolventSpec.Φ)}`Φ` is exactly
  {name (full := TauCeti.ResolventSpec.H)}`H`, not merely contained in it. -/
  stabilizer_eq : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename (⇑σ) Φ = Φ ↔ σ ∈ H
  /-- The orbit product of {name (full := TauCeti.ResolventSpec.Φ)}`Φ`, written in the elementary
  symmetric polynomials. It is determined by {name (full := TauCeti.ResolventSpec.Φ)}`Φ`: see
  {forward}`ResolventSpec.orbitProduct_unique`. -/
  orbitProduct : (MvPolynomial (Fin n) ℤ)[X]
  /-- Substituting the elementary symmetric polynomials recovers the universal resolvent. -/
  orbitProduct_esymm : orbitProduct.map (esymmSubst n) = universalResolvent Φ

namespace ResolventSpec

variable {n : ℕ} (spec : ResolventSpec n)

/-- The subgroup of a specification is the stabilizer of its invariant. -/
@[simp]
theorem renameStabilizer_eq : renameStabilizer spec.Φ = spec.H := by
  ext σ
  simpa only [MvPolynomial.mem_renameStabilizer] using spec.stabilizer_eq σ

/-- The integral expression of the orbit product is unique. -/
theorem orbitProduct_unique {D : (MvPolynomial (Fin n) ℤ)[X]}
    (hD : D.map (esymmSubst n) = universalResolvent spec.Φ) : D = spec.orbitProduct :=
  Polynomial.map_injective _ (esymmSubst_injective n) (hD.trans spec.orbitProduct_esymm.symm)

/-- A specification is determined by its invariant: the subgroup is the stabilizer of the
invariant, and the orbit product is its unique symmetric expression. -/
@[ext]
theorem ext {s t : ResolventSpec n} (h : s.Φ = t.Φ) : s = t := by
  obtain ⟨H, Φ, hH, D, hD⟩ := s
  obtain ⟨H', Φ', hH', D', hD'⟩ := t
  obtain rfl : Φ = Φ' := h
  obtain rfl : H = H' := Subgroup.ext fun σ => (hH σ).symm.trans (hH' σ)
  obtain rfl : D = D' :=
    Polynomial.map_injective _ (esymmSubst_injective n) (hD.trans hD'.symm)
  rfl

/-- The specification attached to an invariant {name}`Φ` whose stabilizer is exactly {name}`H`; its
orbit product is the unique one provided by the symmetric descent. -/
noncomputable def mk' (H : Subgroup (Equiv.Perm (Fin n))) (Φ : MvPolynomial (Fin n) ℤ)
    (h : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename (⇑σ) Φ = Φ ↔ σ ∈ H) :
    ResolventSpec n where
  H := H
  Φ := Φ
  stabilizer_eq := h
  orbitProduct := (MvPolynomial.existsUnique_orbitProduct Φ).exists.choose
  orbitProduct_esymm := (MvPolynomial.existsUnique_orbitProduct Φ).exists.choose_spec

@[simp]
theorem mk'_H (H : Subgroup (Equiv.Perm (Fin n))) (Φ : MvPolynomial (Fin n) ℤ)
    (h : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename (⇑σ) Φ = Φ ↔ σ ∈ H) :
    (mk' H Φ h).H = H :=
  (rfl)

@[simp]
theorem mk'_Φ (H : Subgroup (Equiv.Perm (Fin n))) (Φ : MvPolynomial (Fin n) ℤ)
    (h : ∀ σ : Equiv.Perm (Fin n), MvPolynomial.rename (⇑σ) Φ = Φ ↔ σ ∈ H) :
    (mk' H Φ h).Φ = Φ :=
  (rfl)

/-- The orbit of the invariant has $`[S_n : H]` elements. -/
theorem card_renameOrbit : (renameOrbit spec.Φ).card = spec.H.index := by
  rw [MvPolynomial.card_renameOrbit, renameStabilizer_eq]

/-- The integral orbit product is monic. -/
theorem monic_orbitProduct : spec.orbitProduct.Monic :=
  MvPolynomial.monic_of_map_esymmSubst_eq spec.orbitProduct_esymm

/-- The integral orbit product has degree $`[S_n : H]`. -/
@[simp]
theorem natDegree_orbitProduct : spec.orbitProduct.natDegree = spec.H.index := by
  rw [MvPolynomial.natDegree_of_map_esymmSubst_eq spec.orbitProduct_esymm, card_renameOrbit]

/-! ### Specialization at a polynomial -/

/-- The *resolvent* of a polynomial {lean}`f` over a commutative ring {lean}`R`: substitute the
signed coefficients of {lean}`f` for the elementary symmetric polynomials in the integral orbit
product. The definition is total; it is the orbit product at the roots when {lean}`f` is monic of
degree {lean}`n` ({forward}`ResolventSpec.map_specialize_eq_galResolvent`). -/
noncomputable def specialize (R : Type*) [CommRing R] (f : R[X]) : R[X] :=
  spec.orbitProduct.map (vietaHom n f)

theorem specialize_def (R : Type*) [CommRing R] (f : R[X]) :
    spec.specialize R f = spec.orbitProduct.map (vietaHom n f) :=
  (rfl)

/-- *Base change.* Specialization commutes with a ring morphism applied to the coefficients,
with no hypothesis on {lean}`f`. -/
@[simp]
theorem specialize_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : R[X]) :
    (spec.specialize R f).map φ = spec.specialize S (f.map φ) := by
  rw [specialize_def, specialize_def, Polynomial.map_map, vietaHom_map]

end ResolventSpec

/-- *Separation evidence for a specialized resolvent.* This records that the specialized
resolvent is separable. Under the usual monic degree-{lean}`n` splitting description, it says that
distinct elements of the symbolic orbit take distinct values at the roots of {lean}`f`. This is the
hypothesis that lets a root or a factorization of the resolvent constrain the Galois image;
specialization never loses degree, but its values can collide. -/
structure ResolventSeparationEvidence {F : Type*} [Field F] {n : ℕ} (spec : ResolventSpec n)
    (f : F[X]) : Prop where
  /-- The specialized resolvent is separable. -/
  specializationSeparated : (spec.specialize F f).Separable

namespace ResolventSeparationEvidence

variable {F K : Type*} [Field F] [Field K] {n : ℕ} {spec : ResolventSpec n} {f : F[X]}

/-- Separation evidence is precisely separability of the specialized resolvent. -/
theorem iff_separable_specialize :
    ResolventSeparationEvidence spec f ↔ (spec.specialize F f).Separable :=
  ⟨specializationSeparated, .mk⟩

/-- Separation evidence is preserved by mapping the coefficients to another field. -/
theorem map (h : ResolventSeparationEvidence spec f) (fφ : F →+* K) :
    ResolventSeparationEvidence spec (f.map fφ) := by
  constructor
  rw [← spec.specialize_map]
  exact h.specializationSeparated.map

end ResolventSeparationEvidence

namespace ResolventSpec

variable {n : ℕ} (spec : ResolventSpec n)

/-- The resolvent is monic, for every polynomial {lean}`f`. -/
theorem monic_specialize (R : Type*) [CommRing R] (f : R[X]) : (spec.specialize R f).Monic :=
  monic_map_vietaHom spec.orbitProduct_esymm f

/-- The resolvent has degree $`[S_n : H]` over every nonzero ring and for every polynomial
{lean}`f`: specialization can make orbit values coincide, but it never lowers the degree. -/
@[simp]
theorem natDegree_specialize (R : Type*) [CommRing R] [Nontrivial R] (f : R[X]) :
    (spec.specialize R f).natDegree = spec.H.index := by
  rw [specialize_def, natDegree_map_vietaHom spec.orbitProduct_esymm, card_renameOrbit]

/-- The resolvent is linear exactly when the specification tests the whole symmetric group. -/
theorem natDegree_specialize_eq_one_iff (R : Type*) [CommRing R] [Nontrivial R] (f : R[X]) :
    (spec.specialize R f).natDegree = 1 ↔ spec.H = ⊤ := by
  rw [natDegree_specialize, Subgroup.index_eq_one]

/-- For a specification testing the trivial subgroup, the resolvent has degree $`n!`. -/
theorem natDegree_specialize_of_H_eq_bot (h : spec.H = ⊥) (R : Type*) [CommRing R]
    [Nontrivial R] (f : R[X]) : (spec.specialize R f).natDegree = n.factorial := by
  rw [natDegree_specialize, h, Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

/-- *The resolvent is the orbit product at the roots.* If {lean}`f` is monic of degree {lean}`n` and
its image in a domain {lean}`L` has roots {lean}`x`, listed with multiplicity, then the image of the
resolvent of {lean}`f` is the product of $`X - \Psi(x)` over the orbit of the invariant. -/
theorem map_specialize_eq_galResolvent {R L : Type*} [CommRing R] [CommRing L] [IsDomain L]
    (φ : R →+* L) {f : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) {x : Fin n → L}
    (hx : (f.map φ).roots = Finset.univ.val.map x) :
    (spec.specialize R f).map φ = galResolvent spec.Φ x := by
  rw [specialize_map, specialize_def]
  exact map_vietaHom_eq_galResolvent_of_roots spec.orbitProduct_esymm (hf.map φ)
    (by rw [hf.natDegree_map, hdeg]) hx

/-- The resolvent is the orbit product at a numbering of all {lean}`n` distinct roots of a monic
polynomial of degree {lean}`n` in a domain. -/
theorem map_specialize_eq_galResolvent_numbering {R L : Type*} [CommRing R] [CommRing L]
    [IsDomain L] [Algebra R L] {f : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n)
    (e : f.rootSet L ≃ Fin n) :
    (spec.specialize R f).map (algebraMap R L) =
      galResolvent spec.Φ (fun i ↦ (e.symm i : L)) := by
  subst hdeg
  exact spec.map_specialize_eq_galResolvent _ hf rfl
    (Polynomial.isRootEnumeration_iff.mp (Polynomial.isRootEnumeration_numbering e.symm))

/-- The specialized resolvent splits over a domain with a degree-sized numbering of the root set of
a monic polynomial. The numbering requires {lean}`n` distinct roots in {lean}`L`;
{lean}`f.Separable` over {lean}`R` is not a premise, and no separability of the resolvent is
required. -/
theorem splits_specialize {R L : Type*} [CommRing R] [CommRing L] [IsDomain L] [Algebra R L]
    {f : R[X]} (hf : f.Monic) (hdeg : f.natDegree = n) (e : f.rootSet L ≃ Fin n) :
    ((spec.specialize R f).map (algebraMap R L)).Splits := by
  rw [spec.map_specialize_eq_galResolvent_numbering hf hdeg e, MvPolynomial.galResolvent_def]
  exact Splits.prod fun _ _ => Splits.X_sub_C _

/-- *Every orbit value is a root of the resolvent.* If {lean}`f` is the product of the linear
factors attached to a family {lean}`x`, then the value at {lean}`x` of every renaming of the
invariant is a root of the resolvent of {lean}`f`. -/
theorem isRoot_specialize_eval₂_rename {R : Type*} [CommRing R] {f : R[X]} {x : Fin n → R}
    (hf : f = ∏ i, (X - C (x i))) (σ : Equiv.Perm (Fin n)) :
    (spec.specialize R f).IsRoot
      (MvPolynomial.eval₂ (Int.castRingHom R) x (MvPolynomial.rename (⇑σ) spec.Φ)) := by
  rw [specialize_def, map_vietaHom_eq_galResolvent spec.orbitProduct_esymm hf,
    MvPolynomial.galResolvent_def, Polynomial.IsRoot, Polynomial.eval_prod]
  exact Finset.prod_eq_zero ((MvPolynomial.mem_renameOrbit _ _).mpr ⟨σ, rfl⟩) (by simp)

/-! ### Renaming the invariant -/

/-- The specification of the invariant renamed along {lean}`e`. Its subgroup is the conjugate of
{name}`H` by {lean}`e`, and its orbit product is unchanged, since the orbit is. -/
noncomputable def rename (e : Equiv.Perm (Fin n)) : ResolventSpec n where
  H := spec.H.map (MulAut.conj e).toMonoidHom
  Φ := MvPolynomial.rename (⇑e) spec.Φ
  stabilizer_eq σ := by
    rw [← MvPolynomial.mem_renameStabilizer, MvPolynomial.renameStabilizer_rename,
      renameStabilizer_eq]
  orbitProduct := spec.orbitProduct
  orbitProduct_esymm := by
    rw [MvPolynomial.universalResolvent_rename]
    exact spec.orbitProduct_esymm

@[simp]
theorem rename_H (e : Equiv.Perm (Fin n)) :
    (spec.rename e).H = spec.H.map (MulAut.conj e).toMonoidHom :=
  (rfl)

@[simp]
theorem rename_Φ (e : Equiv.Perm (Fin n)) :
    (spec.rename e).Φ = MvPolynomial.rename (⇑e) spec.Φ :=
  (rfl)

@[simp]
theorem rename_orbitProduct (e : Equiv.Perm (Fin n)) :
    (spec.rename e).orbitProduct = spec.orbitProduct :=
  (rfl)

/-- Renaming the invariant does not change the resolvent of any polynomial. -/
@[simp]
theorem specialize_rename (e : Equiv.Perm (Fin n)) (R : Type*) [CommRing R] (f : R[X]) :
    (spec.rename e).specialize R f = spec.specialize R f :=
  (rfl)

/-- Renaming the invariant preserves separation evidence. -/
@[simp]
theorem resolventSeparationEvidence_rename_iff {F : Type*} [Field F]
    (e : Equiv.Perm (Fin n)) (f : F[X]) :
    ResolventSeparationEvidence (spec.rename e) f ↔ ResolventSeparationEvidence spec f := by
  rw [ResolventSeparationEvidence.iff_separable_specialize,
    ResolventSeparationEvidence.iff_separable_specialize, specialize_rename]

end ResolventSpec

end TauCeti
