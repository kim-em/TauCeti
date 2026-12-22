/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Quaternion.NormForm
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.Algebra.Quaternion.Map
import TauCeti.Algebra.Quaternion.SymbolEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Quaternion algebras at real embeddings

Using {forward_lean (ns := TauCeti.QuaternionAlgebra.IsHamiltonAtAllRealEmbeddings)}`baseChange`,
{forward (full := TauCeti.QuaternionAlgebra.isDomain_of_algEquiv_quaternion)}`isDomain_of_algEquiv_quaternion`
descends the domain property from the Hamilton quaternions at one real embedding. The criterion
{forward (full := TauCeti.QuaternionAlgebra.IsHamiltonAtAllRealEmbeddings)}`IsHamiltonAtAllRealEmbeddings`
requires the quaternion algebra over a field to become Hamilton at each real embedding. If the field
has a real embedding,
{forward (full := TauCeti.QuaternionAlgebra.isDomain_of_isHamiltonAtAllRealEmbeddings)}`isDomain_of_isHamiltonAtAllRealEmbeddings`
gives the domain property.

A real symbol algebra $`\mathbb{H}[\mathbb{R},x,y]` is Hamilton exactly when $`x < 0` and $`y < 0`
({forward (full := TauCeti.QuaternionAlgebra.nonempty_algEquiv_quaternion_iff)}`nonempty_algEquiv_quaternion_iff`):
negative parameters rescale to $`-1` by real square roots, while a nonnegative parameter $`x = s^2`
gives the zero divisors $`(s + i)(s - i) = 0`. So a symbol algebra $`\mathbb{H}[K,a,b]` is Hamilton
at every real embedding exactly when $`a` and $`b` are negative under each of them
({forward (full := TauCeti.QuaternionAlgebra.isHamiltonAtAllRealEmbeddings_iff_forall_neg)}`isHamiltonAtAllRealEmbeddings_iff_forall_neg`),
and its norm form is then positive definite at every real embedding
({forward (full := TauCeti.QuaternionAlgebra.IsHamiltonAtAllRealEmbeddings.posDef_normForm)}`IsHamiltonAtAllRealEmbeddings.posDef_normForm`).
At a single ring homomorphism $`\sigma` making $`a` and $`b` negative, every nonzero quaternion has
reduced norm positive under $`\sigma`
({forward (full := TauCeti.QuaternionAlgebra.map_normForm_pos_of_neg)}`map_normForm_pos_of_neg`).
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

variable {K : Type*} [Field K]

/-- At every real embedding {lean}`∀ σ : K →+* ℝ, True`, the quaternion algebra with parameters
$`\sigma a`, $`\sigma b`, and $`\sigma c` is isomorphic to $`\mathbb{H}[\mathbb{R}]` as an
$`\mathbb{R}`-algebra. This condition does not assert that a real embedding exists. -/
def IsHamiltonAtAllRealEmbeddings (a b c : K) : Prop :=
  ∀ σ : K →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ])

/- Keep the named predicate in simp normal forms rather than expanding it into a quantifier. -/
/-- The all-real Hamilton condition holds if and only if the quaternion algebra at each real
embedding is isomorphic to the Hamilton quaternions as an $`\mathbb{R}`-algebra. -/
theorem isHamiltonAtAllRealEmbeddings_iff {a b c : K} :
    IsHamiltonAtAllRealEmbeddings a b c ↔
      ∀ σ : K →+* ℝ, Nonempty (ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) :=
  Iff.rfl

/-- If a quaternion algebra becomes Hamilton at one real embedding, then it has no zero
divisors, by injection into the Hamilton quaternions. -/
theorem isDomain_of_algEquiv_quaternion {a b c : K} (σ : K →+* ℝ)
    (e : ℍ[ℝ,σ a,σ b,σ c] ≃ₐ[ℝ] ℍ[ℝ]) : IsDomain ℍ[K,a,b,c] := by
  let _ : Algebra K ℝ := σ.toAlgebra
  let eσ : ℝ ⊗[K] ℍ[K,a,b,c] ≃ₐ[ℝ] ℍ[ℝ] := (baseChange K ℝ a b c).trans e
  let ι : ℍ[K,a,b,c] →ₐ[K] ℝ ⊗[K] ℍ[K,a,b,c] := Algebra.TensorProduct.includeRight
  have hι : Function.Injective ι :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K ℝ).injective
  exact Function.Injective.isDomain (eσ.toRingEquiv.toRingHom.comp ι.toRingHom)
    (eσ.injective.comp hι)

/-- Over a field with a real embedding, a quaternion algebra that is Hamilton at every real
embedding has no zero divisors. -/
theorem isDomain_of_isHamiltonAtAllRealEmbeddings [Nonempty (K →+* ℝ)] {a b c : K}
    (h : IsHamiltonAtAllRealEmbeddings a b c) : IsDomain ℍ[K,a,b,c] := by
  obtain ⟨σ⟩ := ‹Nonempty (K →+* ℝ)›
  obtain ⟨e⟩ := isHamiltonAtAllRealEmbeddings_iff.mp h σ
  exact isDomain_of_algEquiv_quaternion σ e

/-- *Hamilton symbol algebras over $`\mathbb{R}`.* The real quaternion algebra
$`\mathbb{H}[\mathbb{R},x,y]` is isomorphic to Hamilton's quaternions $`\mathbb{H}[\mathbb{R}]`
exactly when {lean}`x` and {lean}`y` are both negative. -/
theorem nonempty_algEquiv_quaternion_iff {x y : ℝ} :
    Nonempty (ℍ[ℝ,x,y] ≃ₐ[ℝ] ℍ[ℝ]) ↔ x < 0 ∧ y < 0 := by
  constructor
  · rintro ⟨e⟩
    -- `ℍ[ℝ,x,y]` embeds in the division ring `ℍ[ℝ]`, so it has no zero divisors.
    have : IsDomain ℍ[ℝ,x,y] := e.toRingEquiv.isDomain
    -- A square root `s` of a nonnegative parameter gives `(s + i)(s - i) = 0` or
    -- `(s + j)(s - j) = 0`.
    by_contra hneg
    rcases not_and_or.mp hneg with hx | hy
    · have hs := Real.mul_self_sqrt (not_lt.mp hx)
      have h := mul_eq_zero.mp (show (⟨√x, 1, 0, 0⟩ * ⟨√x, -1, 0, 0⟩ : ℍ[ℝ,x,y]) = 0 by
        ext <;> simp [hs])
      rcases h with h | h <;> simpa using congrArg QuaternionAlgebra.imI h
    · have hs := Real.mul_self_sqrt (not_lt.mp hy)
      have h := mul_eq_zero.mp (show (⟨√y, 0, 1, 0⟩ * ⟨√y, 0, -1, 0⟩ : ℍ[ℝ,x,y]) = 0 by
        ext <;> simp [hs])
      rcases h with h | h <;> simpa using congrArg QuaternionAlgebra.imJ h
  · rintro ⟨hx, hy⟩
    -- Write `x = u² · (-1)` and `y = v² · (-1)` and rescale `i` by `u` and `j` by `v`.
    have hunit {z : ℝ} (hz : z < 0) : ∃ u : ℝˣ, z = (u : ℝ) ^ 2 * -1 :=
      ⟨Units.mk0 √(-z) (Real.sqrt_ne_zero'.mpr (neg_pos.mpr hz)), by
        simp [Real.sq_sqrt (neg_nonneg.mpr hz.le)]⟩
    obtain ⟨u, rfl⟩ := hunit hx
    obtain ⟨v, rfl⟩ := hunit hy
    exact ⟨(QuaternionAlgebra.rescaleIEquiv (-1) _ u).trans
      (QuaternionAlgebra.rescaleJEquiv (-1) 0 (-1) v)⟩

/-- A symbol algebra $`\mathbb{H}[K,a,b]` is Hamilton at every real embedding exactly when {lean}`a`
and {lean}`b` are negative under every real embedding. -/
theorem isHamiltonAtAllRealEmbeddings_iff_forall_neg {a b : K} :
    IsHamiltonAtAllRealEmbeddings a 0 b ↔ ∀ σ : K →+* ℝ, σ a < 0 ∧ σ b < 0 := by
  refine isHamiltonAtAllRealEmbeddings_iff.trans (forall_congr' fun σ ↦ ?_)
  rw [map_zero, nonempty_algEquiv_quaternion_iff]

/-- *Definite norm forms.* If $`\mathbb{H}[K,a,b]` is Hamilton at every real embedding {lean}`σ`,
then the norm form of {lean}`ℍ[ℝ,σ a,σ b]`, the reduced norm at {lean}`σ`, is positive definite. -/
theorem IsHamiltonAtAllRealEmbeddings.posDef_normForm {a b : K}
    (h : IsHamiltonAtAllRealEmbeddings a 0 b) (σ : K →+* ℝ) :
    (_root_.QuaternionAlgebra.normForm (σ a) 0 (σ b)).PosDef :=
  _root_.QuaternionAlgebra.posDef_normForm_of_neg
    (isHamiltonAtAllRealEmbeddings_iff_forall_neg.mp h σ).1
    (isHamiltonAtAllRealEmbeddings_iff_forall_neg.mp h σ).2

/-- If {lean}`a` and {lean}`b` become negative under a ring homomorphism {lean}`σ` from a field to a
strictly ordered commutative ring, then every nonzero element of $`\mathbb{H}[K,a,b]` has reduced
norm positive under {lean}`σ`. -/
theorem map_normForm_pos_of_neg {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
    {a b : K} (σ : K →+* S) (ha : σ a < 0) (hb : σ b < 0) {x : ℍ[K,a,b]} (hx : x ≠ 0) :
    0 < σ (_root_.QuaternionAlgebra.normForm a 0 b x) := by
  rw [← normForm_map a 0 b σ rfl (map_zero σ) rfl]
  exact _root_.QuaternionAlgebra.posDef_normForm_of_neg ha hb _ fun hx' ↦ hx <| by
    simpa [QuaternionAlgebra.ext_iff] using hx'

/-- If $`\mathbb{H}[K,a,b]` is Hamilton at every real embedding {lean}`σ`, then every nonzero
element has reduced norm positive under {lean}`σ`. -/
theorem IsHamiltonAtAllRealEmbeddings.normForm_pos {a b : K}
    (h : IsHamiltonAtAllRealEmbeddings a 0 b) (σ : K →+* ℝ) {x : ℍ[K,a,b]} (hx : x ≠ 0) :
    0 < σ (_root_.QuaternionAlgebra.normForm a 0 b x) :=
  map_normForm_pos_of_neg σ (isHamiltonAtAllRealEmbeddings_iff_forall_neg.mp h σ).1
    (isHamiltonAtAllRealEmbeddings_iff_forall_neg.mp h σ).2 hx

end TauCeti.QuaternionAlgebra
