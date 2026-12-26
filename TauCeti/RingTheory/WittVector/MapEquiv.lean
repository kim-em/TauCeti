/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Witt vectors of a ring isomorphism

A ring isomorphism $`e : R \simeq_{+*} S` induces a ring isomorphism
$`\operatorname{WittVector}(p, R) \simeq_{+*} \operatorname{WittVector}(p, S)`, acting on Witt
coordinates by $`e`, with inverse induced by {name}`RingEquiv.symm` of $`e`. It upgrades Mathlib's
{name}`WittVector.map` to ring isomorphisms. Alongside Mathlib's {name}`WittVector.map_id`, it
records that {name}`WittVector.map` respects composition and commutes with the ghost components.

## Main definitions

* {forward}`WittVector.mapEquiv`: the ring isomorphism of Witt vectors induced by a ring
  isomorphism.
* {forward}`RingHom.wittVectorMapAlgHom`, {forward}`RingHom.wittVectorMapAlgHom_apply`: promote
  {name}`WittVector.map` $`f` to an $`R`-algebra homomorphism when it commutes with the $`R`-algebra
  structure maps.

## Main results

* {forward}`WittVector.map_comp`: $`W(g \circ f) = W(g) \circ W(f)`.
* {forward}`WittVector.map_map_algebraMap`: an $`R`-algebra map $`S \to T` carries the Witt vectors
  coming from $`R` over $`S` to the same Witt vectors over $`T`.
* {forward}`WittVector.ghostComponent_map`: $`W(f)` commutes with the ghost components.
* {forward}`WittVector.toRingHom_mapEquiv`: the underlying ring homomorphism of
  {forward}`WittVector.mapEquiv` $`e` is {name}`WittVector.map` $`e`.
-/

public section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- {name}`WittVector.map` respects composition: $`W(g \circ f) = W(g) \circ W(f)`. -/
theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) :
    map (p := p) (g.comp f) = (map g).comp (map f) :=
  RingHom.ext fun _ ↦ ext fun _ ↦ by simp only [map_coeff, RingHom.comp_apply]

/-- An {lean}`R`-algebra map $`S \to T` sends the Witt vectors coming from {lean}`R` over {lean}`S`
to the same Witt vectors over {lean}`T`; in particular an {lean}`R`-algebra automorphism of
{lean}`S` fixes them. -/
@[simp]
theorem map_map_algebraMap {T F : Type*} [CommRing T] [Algebra R S] [Algebra R T]
    [FunLike F S T] [AlgHomClass F R S T] (σ : F) (a : WittVector p R) :
    map (σ : S →+* T) (map (algebraMap R S) a) = map (algebraMap R T) a := by
  ext n
  simp [AlgHomClass.commutes]

/-- {name}`WittVector.map` commutes with the ghost components: $`w_n(W(f) x) = f (w_n(x))`. -/
@[simp]
theorem ghostComponent_map (f : R →+* S) (n : ℕ) (x : WittVector p R) :
    ghostComponent n (map f x) = f (ghostComponent n x) := by
  simp only [ghostComponent_apply, funext (map_coeff f x)]
  simpa only [RingHom.toIntAlgHom_apply] using
    (MvPolynomial.comp_aeval_apply x.coeff f.toIntAlgHom (wittPolynomial p ℤ n)).symm

/-- The ring isomorphism {lean}`WittVector p R ≃+* WittVector p S` induced by a ring isomorphism
{lean}`e : R ≃+* S`, acting on Witt coordinates by {lean}`e`. -/
noncomputable def mapEquiv (e : R ≃+* S) : WittVector p R ≃+* WittVector p S where
  __ := map (e : R →+* S)
  invFun := map (e.symm : S →+* R)
  left_inv x := ext fun n ↦ by simp [map_coeff]
  right_inv y := ext fun n ↦ by simp [map_coeff]

@[simp]
theorem mapEquiv_apply (e : R ≃+* S) (x : WittVector p R) :
    mapEquiv e x = map (e : R →+* S) x :=
  (rfl)

@[simp]
theorem toRingHom_mapEquiv (e : R ≃+* S) :
    (mapEquiv (p := p) e : WittVector p R →+* WittVector p S) = map (e : R →+* S) :=
  RingHom.ext fun _ ↦ mapEquiv_apply e _

@[simp]
theorem mapEquiv_symm (e : R ≃+* S) : (mapEquiv e).symm = mapEquiv (p := p) e.symm :=
  (rfl)

theorem coeff_mapEquiv (e : R ≃+* S) (x : WittVector p R) (n : ℕ) :
    (mapEquiv e x).coeff n = e (x.coeff n) :=
  map_coeff _ x n

end WittVector

namespace RingHom

/-- The functorial Witt-vector map {lean}`WittVector p K →+* WittVector p L` promoted to an
{lean}`R`-algebra homomorphism when it commutes with the {lean}`R`-algebra structure maps. -/
noncomputable def wittVectorMapAlgHom {p : ℕ} [Fact p.Prime] {R K L : Type*} [CommRing R]
    [CommRing K] [CommRing L] [Algebra R (WittVector p K)] [Algebra R (WittVector p L)]
    (f : K →+* L)
    (hf : ∀ r : R, WittVector.map f (algebraMap R (WittVector p K) r) =
      algebraMap R (WittVector p L) r) :
    WittVector p K →ₐ[R] WittVector p L where
  toRingHom := WittVector.map f
  commutes' := hf

/-- Applying {name}`RingHom.wittVectorMapAlgHom` agrees with {name}`WittVector.map`. -/
@[simp]
theorem wittVectorMapAlgHom_apply {p : ℕ} [Fact p.Prime] {R K L : Type*} [CommRing R]
    [CommRing K] [CommRing L] [Algebra R (WittVector p K)] [Algebra R (WittVector p L)]
    (f : K →+* L)
    (hf : ∀ r : R, WittVector.map f (algebraMap R (WittVector p K) r) =
      algebraMap R (WittVector p L) r) (x : WittVector p K) :
    f.wittVectorMapAlgHom hf x = WittVector.map f x := by
  rfl

end RingHom
