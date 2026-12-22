/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.HomologyIsoOfScMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Cochain and chain complexes matched in complementary degrees

Let $`C` be a cochain complex and $`D` a chain complex, both indexed by $`\mathbb{N}`, and let
$`n : \mathbb{N}`. Suppose given maps $`\varphi(i, k) : C_i \to D_k` that carry the differential of
$`C` from degree $`i` to degree $`i + 1` to the differential of $`D` from degree $`k + 1` to degree
$`k`, and that are isomorphisms on the antidiagonal $`i + k = n`. If moreover $`C_{n + 1}` and
$`D_{n + 1}` are zero, then the cohomology of $`C` in degree $`i` is isomorphic to the homology of
$`D` in degree $`k` whenever $`i + k = n` ({forward}`CochainComplex.homologyIsoOfAntidiagonal`), and
the isomorphism sends the class of a cocycle $`x` to the class of the cycle $`\varphi i k x`
({forward}`CochainComplex.homologyπ_comp_homologyIsoOfAntidiagonal_hom`). Only the (co)homology in
degrees at most $`n` is identified: the hypotheses say nothing about $`\varphi` off the antidiagonal
nor about the objects in degrees above $`n + 1`. The isomorphism is the one induced on homology by
the morphism of short complexes of differentials given by $`\varphi`
({name}`HomologicalComplex.homologyIsoOfScMap`).

This is the homological algebra behind the Morse-theoretic proof of Poincaré duality, where $`C` is
the Morse cochain complex of a function $`f` and $`D` the Morse chain complex of $`-f`.

## Main declarations

* {forward}`CochainComplex.iCycles_comp_comp_d_of_comm`: such maps send cocycles of $`C` to cycles
  of $`D`.
* {forward}`CochainComplex.homologyIsoOfAntidiagonal`: the cohomology of $`C` in degree $`i` is the
  homology of $`D` in degree $`k`, for $`i + k = n`.
* {forward}`CochainComplex.homologyπ_comp_homologyIsoOfAntidiagonal_hom`: the isomorphism on
  classes.
-/

public section

open CategoryTheory Limits

namespace CochainComplex

variable {V : Type*} [Category V] [HasZeroMorphisms V] (C : CochainComplex V ℕ)
  (D : ChainComplex V ℕ) (φ : ∀ i k, C.X i ⟶ D.X k)

section Cycles

variable [CategoryWithHomology V]

/-- Maps from a cochain complex {lean}`C` to a chain complex {lean}`D` that carry the differential
of {lean}`C` from degree {lean}`i` to degree $`i + 1` to the differential of {lean}`D` from degree
$`k + 1` to degree {lean}`k` send the cocycles of {lean}`C` to cycles of {lean}`D`. -/
theorem iCycles_comp_comp_d_of_comm
    (comm : ∀ i k, C.d i (i + 1) ≫ φ (i + 1) k = φ i (k + 1) ≫ D.d (k + 1) k) (i k : ℕ) :
    (C.iCycles i ≫ φ i k) ≫ D.d k (k - 1) = 0 := by
  rcases k with _ | k
  · rw [D.shape _ _ (by simp), comp_zero]
  · rw [Category.assoc, Nat.add_sub_cancel, ← comm, C.iCycles_d_assoc, zero_comp]

end Cycles

variable {n : ℕ}

/-- The morphism of short complexes, from the differentials of {lean}`C` into and out of degree
{lean}`i` to the differentials of {lean}`D` into and out of degree {lean}`k`, given by {lean}`φ`. At
the ends $`i = 0` and $`k = 0` it uses that {lean}`D.X (n + 1)` and {lean}`C.X (n + 1)` are zero. -/
private noncomputable def scMapOfAntidiagonal
    (comm : ∀ i k, C.d i (i + 1) ≫ φ (i + 1) k = φ i (k + 1) ≫ D.d (k + 1) k)
    (hC : IsZero (C.X (n + 1))) (hD : IsZero (D.X (n + 1))) {i k : ℕ} (hik : i + k = n) :
    C.sc' (i - 1) i (i + 1) ⟶ D.sc' (k + 1) k (k - 1) where
  τ₁ := φ (i - 1) (k + 1)
  τ₂ := φ i k
  τ₃ := φ (i + 1) (k - 1)
  comm₁₂ := by
    rcases i with _ | i
    · -- At `i = 0` no differential of `C` enters degree `0`, and `D.X (n + 1)` is zero.
      obtain rfl : k = n := by omega
      have hd : (C.sc' (0 - 1) 0 (0 + 1)).f = 0 := C.shape _ _ (by simp)
      rw [hd, zero_comp, hD.eq_of_tgt (φ (0 - 1) (k + 1)) 0, zero_comp]
    · exact (comm i k).symm
  comm₂₃ := by
    rcases k with _ | k
    · -- At `k = 0` no differential of `D` leaves degree `0`, and `C.X (n + 1)` is zero.
      obtain rfl : i = n := by omega
      have hd : (D.sc' (0 + 1) 0 (0 - 1)).g = 0 := D.shape _ _ (by simp)
      rw [hd, comp_zero, hC.eq_of_src (φ (i + 1) (0 - 1)) 0, comp_zero]
    · exact (comm i k).symm

/-- The first component of {name}`scMapOfAntidiagonal` is an epimorphism: at $`i = 0` its target
{lean}`D.X (n + 1)` is zero, and otherwise it is the isomorphism {lean}`φ (i - 1) (k + 1)`. -/
private theorem epi_scMapOfAntidiagonal_τ₁
    (comm : ∀ i k, C.d i (i + 1) ≫ φ (i + 1) k = φ i (k + 1) ≫ D.d (k + 1) k)
    (iso : ∀ i k, i + k = n → IsIso (φ i k)) (hC : IsZero (C.X (n + 1)))
    (hD : IsZero (D.X (n + 1))) {i k : ℕ} (hik : i + k = n) :
    Epi (scMapOfAntidiagonal C D φ comm hC hD hik).τ₁ := by
  rcases i with _ | i
  · obtain rfl : k = n := by omega
    exact hD.epi _
  · -- `τ₁` is `φ (i + 1 - 1) (k + 1)`, and `i + 1 - 1` reduces to `i` by definition.
    have := iso i (k + 1) (by omega)
    exact inferInstanceAs (Epi (φ i (k + 1)))

/-- The last component of {name}`scMapOfAntidiagonal` is a monomorphism: at $`k = 0` its source
{lean}`C.X (n + 1)` is zero, and otherwise it is the isomorphism {lean}`φ (i + 1) (k - 1)`. -/
private theorem mono_scMapOfAntidiagonal_τ₃
    (comm : ∀ i k, C.d i (i + 1) ≫ φ (i + 1) k = φ i (k + 1) ≫ D.d (k + 1) k)
    (iso : ∀ i k, i + k = n → IsIso (φ i k)) (hC : IsZero (C.X (n + 1)))
    (hD : IsZero (D.X (n + 1))) {i k : ℕ} (hik : i + k = n) :
    Mono (scMapOfAntidiagonal C D φ comm hC hD hik).τ₃ := by
  rcases k with _ | k
  · obtain rfl : i = n := by omega
    exact hC.mono _
  · -- `τ₃` is `φ (i + 1) (k + 1 - 1)`, and `k + 1 - 1` reduces to `k` by definition.
    have := iso (i + 1) k (by omega)
    exact inferInstanceAs (Mono (φ (i + 1) k))

variable [CategoryWithHomology V]

/-- *Cochain and chain complexes matched in complementary degrees have the same (co)homology.* Let
{lean}`φ i k : C.X i ⟶ D.X k` carry the differential of the cochain complex {lean}`C` from degree
{lean}`i` to degree $`i + 1` to the differential of the chain complex {lean}`D` from degree $`k + 1`
to degree {lean}`k`, and be an isomorphism when $`i + k = n`. If {lean}`C.X (n + 1)` and
{lean}`D.X (n + 1)` are zero, then for $`i + k = n` the cohomology of {lean}`C` in degree {lean}`i`
is isomorphic to the homology of {lean}`D` in degree {lean}`k`. -/
noncomputable def homologyIsoOfAntidiagonal
    (comm : ∀ i k, C.d i (i + 1) ≫ φ (i + 1) k = φ i (k + 1) ≫ D.d (k + 1) k)
    (iso : ∀ i k, i + k = n → IsIso (φ i k)) (hC : IsZero (C.X (n + 1)))
    (hD : IsZero (D.X (n + 1))) {i k : ℕ} (hik : i + k = n) :
    C.homology i ≅ D.homology k :=
  haveI := epi_scMapOfAntidiagonal_τ₁ C D φ comm iso hC hD hik
  haveI : IsIso (scMapOfAntidiagonal C D φ comm hC hD hik).τ₂ := iso i k hik
  haveI := mono_scMapOfAntidiagonal_τ₃ C D φ comm iso hC hD hik
  C.homologyIsoOfScMap D (by rcases i with _ | i <;> simp) (by simp) (by simp)
    (by rcases k with _ | k <;> simp) (scMapOfAntidiagonal C D φ comm hC hD hik)

/-- *The identification of the cohomology of {lean}`C` with the homology of {lean}`D` on classes.*
For $`i + k = n`, {name}`CochainComplex.homologyIsoOfAntidiagonal` sends the class of a cocycle $`x`
of {lean}`C` of degree {lean}`i` to the class of the cycle $`\varphi i k x` of {lean}`D` of degree
{lean}`k`. -/
@[reassoc (attr := simp)]
theorem homologyπ_comp_homologyIsoOfAntidiagonal_hom
    (comm : ∀ i k, C.d i (i + 1) ≫ φ (i + 1) k = φ i (k + 1) ≫ D.d (k + 1) k)
    (iso : ∀ i k, i + k = n → IsIso (φ i k)) (hC : IsZero (C.X (n + 1)))
    (hD : IsZero (D.X (n + 1))) {i k : ℕ} (hik : i + k = n) :
    C.homologyπ i ≫ (C.homologyIsoOfAntidiagonal D φ comm iso hC hD hik).hom =
      D.liftCycles (C.iCycles i ≫ φ i k) (k - 1) (by rcases k with _ | k <;> simp)
          (C.iCycles_comp_comp_d_of_comm D φ comm i k) ≫ D.homologyπ k :=
  haveI := epi_scMapOfAntidiagonal_τ₁ C D φ comm iso hC hD hik
  haveI : IsIso (scMapOfAntidiagonal C D φ comm hC hD hik).τ₂ := iso i k hik
  haveI := mono_scMapOfAntidiagonal_τ₃ C D φ comm iso hC hD hik
  -- The middle component of `scMapOfAntidiagonal` is `φ i k`.
  C.homologyπ_comp_homologyIsoOfScMap_hom D _ _ _ _ _

end CochainComplex
