/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.GroupTheory.FreeAbelianGroup.FiberCancels

import Mathlib.Algebra.CharP.Algebra
import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import TauCeti.RingTheory.Spectrum.Prime.Topology

set_option doc.verso true

/-!
# Frobenius congruence relations for separated morphisms of schemes

A _Frobenius congruence relation_ modulo $`\mathfrak{w} \subseteq R` between morphisms
$`u \colon I \to (W \to Y)` over $`\operatorname{Spec} R`, with weights $`m \colon I \to \mathbb{Z}`
and exponents $`a \colon I \to \mathbb{N}`, says that for every field $`k` of characteristic $`p`
and point $`x \colon \operatorname{Spec} k \to W` annihilating $`\mathfrak{w}`, the formal sum
$`\sum_i m_i \cdot [u_i \circ x \circ \operatorname{Spec}(\mathrm{Frob}^{a_i})]` vanishes
({forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence`).

When $`Y \to \operatorname{Spec} R` is separated, this field-level relation propagates to every
prime quotient $`T / \mathfrak{p}` of characteristic $`p` containing the image of $`\mathfrak{w}`
({forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_quotient`), via dominance of
$`\operatorname{Spec} \kappa(\mathfrak{p}) \to \operatorname{Spec}(T / \mathfrak{p})` and
{name (full := AlgebraicGeometry.ext_of_isDominant_of_isSeparated)}`ext_of_isDominant_of_isSeparated`,
and then pulls back to any characteristic-$`p` ring $`D` along a map annihilating $`\mathfrak{p}`
({forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_of_eq_zero`).

## Main definitions and results

* {forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence`,
  {forward}`TauCeti.AlgebraicGeometry.frobeniusCongruence_def`,
  {forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence.mono_set`,
  {forward}`TauCeti.AlgebraicGeometry.frobeniusCongruence_span_iff`,
  {forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence.postcomp`,
  {forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence.precomp`: Frobenius congruence relations
  modulo $`\mathfrak{w} \subseteq R`, their defining equivalence, modulus monotonicity/ideal-span
  equivalence, and functoriality in $`W` and $`Y`.
* {forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_quotient`,
  {forward}`TauCeti.AlgebraicGeometry.FrobeniusCongruence.fiberCancels_of_eq_zero`: propagation to
  prime quotients $`T / \mathfrak{p}` and pullback to characteristic-$`p` rings $`D` for separated
  $`Y \to \operatorname{Spec} R`.

## References

* ShortProof: grh-lean, https://github.com/lsernau/grh-lean, files
  src/Lib/Cohomology/Etale/Basic.lean (the source's definition of congruence relations) and
  src/Lib/PadicComparison/CrystallineFrobenius.lean (the source's lemmas on cancellation in prime
  quotients for a congruence relation and on Frobenius-power compositions agreeing after a map of
  spectra); Apache 2.0, Copyright 2026 Anthropic, PBC. Generalized here from proper morphisms in
  {lean}`Type 0` to separated morphisms in an arbitrary universe.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry TauCeti

universe u

namespace TauCeti.AlgebraicGeometry

variable {I : Type*} [Fintype I] {R : CommRingCat.{u}} {W Y : Over (Spec R)}

/-- A Frobenius congruence relation modulo $`\mathfrak{w} \subseteq R` between morphisms
$`u : I \to (W \longrightarrow Y)` over {lean}`Spec R`, with integer weights $`m : I \to \mathbb{Z}`
and Frobenius exponents $`a : I \to \mathbb{N}`: for every field $`k : \operatorname{Type} u` of
characteristic {lean}`p` and every point $`x : \operatorname{Spec}(k) \longrightarrow`
{lean}`W.left` whose image in {lean}`Spec R` annihilates {lean}`𝔴`, the Frobenius-twisted points
$`\operatorname{Spec}(\operatorname{Frob}_k^{a(i)}) \gg x \gg u(i)_{\mathrm{left}}` satisfy
{lean}`FiberCancels m` (i.e.
$`\sum_i m(i) \cdot [\operatorname{Spec}(\operatorname{Frob}_k^{a(i)}) \gg x \gg u(i)_{\mathrm{left}}] = 0`).
-/
def FrobeniusCongruence (m : I → ℤ) (𝔴 : Set R) (p : ℕ) [Fact p.Prime] (a : I → ℕ)
    (u : I → (W ⟶ Y)) : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] (x : Spec (CommRingCat.of k) ⟶ W.left),
    (∀ r ∈ 𝔴, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
    FiberCancels m fun i ↦
      Spec.map (CommRingCat.ofHom (iterateFrobenius k p (a i))) ≫ x ≫ (u i).left

/-- Defining characterization of {name}`FrobeniusCongruence` in terms of field-valued points. -/
theorem frobeniusCongruence_def {m : I → ℤ} {𝔴 : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} :
    FrobeniusCongruence m 𝔴 p a u ↔
      ∀ (k : Type u) [Field k] [CharP k p] (x : Spec (CommRingCat.of k) ⟶ W.left),
        (∀ r ∈ 𝔴, (Spec.preimage (x ≫ W.hom)).hom r = 0) →
        FiberCancels m fun i ↦
          Spec.map (CommRingCat.ofHom (iterateFrobenius k p (a i))) ≫ x ≫ (u i).left :=
  Iff.rfl

namespace FrobeniusCongruence

/-- Enlarging the vanishing set {lean}`𝔴` weakens the Frobenius congruence condition. -/
theorem mono_set {m : I → ℤ} {𝔴 𝔴' : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} (h : FrobeniusCongruence m 𝔴 p a u) (h𝔴 : 𝔴 ⊆ 𝔴') :
    FrobeniusCongruence m 𝔴' p a u := fun k _ _ x hx ↦
  h k x fun r hr ↦ hx r (h𝔴 hr)

/-- A Frobenius congruence modulo {lean}`Ideal.span 𝔴` is equivalent to one modulo {lean}`𝔴`. -/
@[simp]
theorem _root_.TauCeti.AlgebraicGeometry.frobeniusCongruence_span_iff {m : I → ℤ} {𝔴 : Set R}
    {p : ℕ} [Fact p.Prime] {a : I → ℕ} {u : I → (W ⟶ Y)} :
    FrobeniusCongruence m (Ideal.span 𝔴 : Set R) p a u ↔ FrobeniusCongruence m 𝔴 p a u := by
  refine ⟨fun h k _ _ x hx ↦ h k x fun r hr ↦ ?_, fun h ↦ h.mono_set Ideal.subset_span⟩
  have hker : Ideal.span 𝔴 ≤ RingHom.ker (Spec.preimage (x ≫ W.hom)).hom :=
    Ideal.span_le.mpr fun s hs ↦ RingHom.mem_ker.mpr (hx s hs)
  exact RingHom.mem_ker.mp (hker hr)

/-- Postcomposing $`u i : W \longrightarrow Y` with $`g : Y \longrightarrow Z` over {lean}`Spec R`
preserves Frobenius congruences. -/
theorem postcomp {Z : Over (Spec R)} {m : I → ℤ} {𝔴 : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} (h : FrobeniusCongruence m 𝔴 p a u) (g : Y ⟶ Z) :
    FrobeniusCongruence m 𝔴 p a (fun i ↦ u i ≫ g) := fun k _ _ x hx ↦ by
  simpa [Function.comp_def, Category.assoc] using (h k x hx).comp (· ≫ g.left)

/-- Precomposing $`u i : W \longrightarrow Y` with $`f : W' \longrightarrow W` over {lean}`Spec R`
preserves Frobenius congruences. -/
theorem precomp {W' : Over (Spec R)} {m : I → ℤ} {𝔴 : Set R} {p : ℕ} [Fact p.Prime] {a : I → ℕ}
    {u : I → (W ⟶ Y)} (h : FrobeniusCongruence m 𝔴 p a u) (f : W' ⟶ W) :
    FrobeniusCongruence m 𝔴 p a (fun i ↦ f ≫ u i) := fun k _ _ x hx ↦ by
  have hxf : ∀ r ∈ 𝔴, (Spec.preimage ((x ≫ f.left) ≫ W.hom)).hom r = 0 := by
    simpa [Category.assoc, Over.w f] using hx
  simpa [Category.assoc] using h k (x ≫ f.left) hxf

/-- *Propagation to prime quotients.* Over a separated {lean}`R`-scheme {lean}`Y`, a Frobenius
congruence relation modulo {lean}`𝔴` holds already over $`T / \mathfrak{p}` for every prime
{lean}`𝔭` of characteristic {lean}`p` containing the image of {lean}`𝔴`. -/
theorem fiberCancels_quotient {p : ℕ} [Fact p.Prime] {m : I → ℤ} {a : I → ℕ} {u : I → (W ⟶ Y)}
    [IsSeparated Y.hom] {𝔴 : Set R} (h : FrobeniusCongruence m 𝔴 p a u)
    {T : CommRingCat.{u}} (t : Spec T ⟶ W.left) (𝔭 : Ideal T) [𝔭.IsPrime]
    (h𝔴 : ∀ r ∈ 𝔴, (Spec.preimage (t ≫ W.hom)).hom r ∈ 𝔭) [CharP (T ⧸ 𝔭) p] :
    FiberCancels m fun i : I ↦
      Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a i)).comp
        (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u i).left := by
  let K : Type u := 𝔭.ResidueField
  have : CharP K p := charP_of_injective_algebraMap 𝔭.injective_algebraMap_quotient_residueField p
  let ι : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (T ⧸ 𝔭)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (T ⧸ 𝔭) K))
  have : IsDominant ι :=
    ⟨RingHom.denseRange_comap_of_injective _ 𝔭.injective_algebraMap_quotient_residueField⟩
  have h_kills (r : R) (hr : r ∈ 𝔴) :
      (Spec.preimage ((Spec.map (CommRingCat.ofHom (algebraMap T K)) ≫ t) ≫ W.hom)).hom r = 0 := by
    rw [Category.assoc, Spec.preimage_comp, Spec.preimage_map]
    exact Ideal.algebraMap_residueField_eq_zero.mpr (h𝔴 r hr)
  let q (l : I) : Spec (CommRingCat.of (T ⧸ 𝔭)) ⟶ Y.left :=
    Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a l)).comp
      (Ideal.Quotient.mk 𝔭))) ≫ t ≫ (u l).left
  refine (h K _ h_kills).mono (v' := q) fun i i' heq ↦ ?_
  have frob_comm (l : I) :
      ι ≫ Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔭) p (a l)).comp
          (Ideal.Quotient.mk 𝔭))) =
        Spec.map (CommRingCat.ofHom (iterateFrobenius K p (a l))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap T K)) := by
    simpa only [ι, IsScalarTower.algebraMap_eq T (T ⧸ 𝔭) K, Ideal.Quotient.algebraMap_eq] using
      Scheme.Spec_map_comp_iterateFrobenius_comp (A := CommRingCat.of (T ⧸ 𝔭))
        (B := CommRingCat.of K) (C := T) p (a l) (algebraMap (T ⧸ 𝔭) K) (Ideal.Quotient.mk 𝔭)
  have h_pull : ι ≫ q i = ι ≫ q i' := by
    simpa only [q, Category.assoc, reassoc_of% frob_comm] using heq
  have h_base : q i ≫ Y.hom = q i' ≫ Y.hom :=
    ext_of_isDominant ι (by simpa only [Category.assoc] using congrArg (· ≫ Y.hom) h_pull)
  exact ext_of_isDominant_of_isSeparated Y.hom h_base ι h_pull

/-- *Pullback to characteristic-{lean}`p` rings.* Under the hypotheses of
{name}`fiberCancels_quotient`, if {lean}`ρ : T →+* D` maps into a characteristic-{lean}`p` ring
{lean}`D` killing {lean}`𝔮`, then the Frobenius-twisted {lean}`D`-points
$`\operatorname{Spec}(\operatorname{Frob}^{a(i)} \circ \rho) \gg t \gg u(i)` cancel with weights
{lean}`m`. -/
theorem fiberCancels_of_eq_zero {p : ℕ} [Fact p.Prime] {m : I → ℤ} {a : I → ℕ}
    {u : I → (W ⟶ Y)} [IsSeparated Y.hom] {𝔴 : Set R}
    (h : FrobeniusCongruence m 𝔴 p a u) {T : CommRingCat.{u}}
    (t : Spec T ⟶ W.left) (𝔮 : Ideal T) [𝔮.IsPrime]
    (h𝔴 : ∀ r ∈ 𝔴, (Spec.preimage (t ≫ W.hom)).hom r ∈ 𝔮) [CharP (T ⧸ 𝔮) p]
    {D : Type u} [CommRing D] [CharP D p] (ρ : T →+* D) (hρ : ∀ r ∈ 𝔮, ρ r = 0) :
    FiberCancels m fun i : I ↦
      Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫ t ≫ (u i).left := by
  let lift : T ⧸ 𝔮 →+* D := Ideal.Quotient.lift 𝔮 ρ hρ
  have h_point (i : I) :
      Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) ≫ t ≫ (u i).left =
        Spec.map (CommRingCat.ofHom lift) ≫
          Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔮) p (a i)).comp
            (Ideal.Quotient.mk 𝔮))) ≫ t ≫ (u i).left := by
    have h_comm : Spec.map (CommRingCat.ofHom lift) ≫
        Spec.map (CommRingCat.ofHom ((iterateFrobenius (T ⧸ 𝔮) p (a i)).comp
          (Ideal.Quotient.mk 𝔮))) =
        Spec.map (CommRingCat.ofHom ((iterateFrobenius D p (a i)).comp ρ)) := by
      rw [Scheme.Spec_map_comp_iterateFrobenius_comp (A := CommRingCat.of (T ⧸ 𝔮))
        (B := CommRingCat.of D) (C := T) p (a i) lift (Ideal.Quotient.mk 𝔮),
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      simp only [lift, Ideal.Quotient.lift_comp_mk]
    simp only [reassoc_of% h_comm]
  simp_rw [h_point]
  exact (h.fiberCancels_quotient t 𝔮 h𝔴).comp (Spec.map (CommRingCat.ofHom lift) ≫ ·)

end FrobeniusCongruence

end TauCeti.AlgebraicGeometry
