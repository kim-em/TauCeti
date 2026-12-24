/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane
public import TauCeti.Geometry.Manifold.Morse.Boundary.SignedKunneth
public import TauCeti.RingTheory.Regular.Tor
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.CategoryTheory.GradedObject.Monoidal
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral Morse homology of $`\mathbb{RP}^2 \times \mathbb{RP}^2` in degrees three and above

Let $`f` be the moment function on the real projective plane $`\mathbb{RP}^2` with distinct weights,
with an adapted pseudo-gradient $`X` commuting with the reflection negating the saddle coordinate
and any orientation data. Its integral Morse homology is $`\mathbb{Z}`, $`\mathbb{Z}/2`, $`0` in
degrees $`0`, $`1`, $`2` ({module}`TauCeti.Geometry.Manifold.Morse.Boundary.RealProjectivePlane`).
On the product $`\mathbb{RP}^2 \times \mathbb{RP}^2` take the separated sum
$`f \circ \operatorname{fst} + f \circ \operatorname{snd}` with the product field $`(X, X)` and the
product orientation data. The Künneth sequence of integral Morse homology
({name}`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseHomologyKunnethShortComplex_shortExact`)

$`0 \to \bigoplus_{p + q = m + 1} H_p \otimes H_q \to H_{m+1}(\mathbb{RP}^2 \times \mathbb{RP}^2) \to \bigoplus_{p + q = m} \operatorname{Tor}_1(H_p, H_q) \to 0`

computes the product in degrees three and above:

* *Degree three is all $`\operatorname{Tor}`.* For $`n \ge 3`, every summand $`H_p \otimes H_q` with
  $`p + q = n` has a factor of degree at least $`2`, which vanishes
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le)}`isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le`),
  so the homology cross product does not reach degree three, and the map to $`\operatorname{Tor}` is
  an isomorphism
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real)}`isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`). The only nonzero $`\operatorname{Tor}`
  summand with $`p + q = 2` is
  $`\operatorname{Tor}_1(H_1, H_1) = \operatorname{Tor}_1(\mathbb{Z}/2, \mathbb{Z}/2) = \mathbb{Z}/2`,
  so $`H_3(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z}) = \mathbb{Z}/2`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.nonempty_linearEquiv_homology_three_signedMorseComplex_prod_projectiveMomentFunction_real)}`nonempty_linearEquiv_homology_three_signedMorseComplex_prod_projectiveMomentFunction_real`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`).
* *Degrees four and above vanish.* For $`n \ge 3` the $`\operatorname{Tor}` term
  $`\bigoplus_{p + q = n} \operatorname{Tor}_1(H_p, H_q)` vanishes for the same reason
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le)}`isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le`),
  so in every degree $`n \ge 4` both outer terms of the sequence vanish and
  $`H_n(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z}) = 0`
  ({forward (full := TauCeti.IsAdaptedPseudoGradient.isZero_homology_signedMorseComplex_prod_projectiveMomentFunction_real_of_four_le)}`isZero_homology_signedMorseComplex_prod_projectiveMomentFunction_real_of_four_le`,
  in the namespace {name}`TauCeti.IsAdaptedPseudoGradient`); in degree four this is the vanishing of
  the top integral homology of a closed nonorientable four-manifold.

So the integral Morse homology of a product is not the tensor product of the integral Morse
homologies of the factors: here $`\bigoplus_{p + q = 3} H_p \otimes H_q = 0` while
$`H_3 = \mathbb{Z}/2`. The class lost when one forms the homology of the factors before taking the
product is the $`\operatorname{Tor}_1` term, which is why the integral product comparison has to
retain $`\operatorname{Tor}`.

## Main results

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le)}`isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le`,
  {forward (full := TauCeti.IsAdaptedPseudoGradient.isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le)}`isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le`:
  for $`n \ge 3`, the cross product term $`\bigoplus_{p + q = n} H_p \otimes H_q` and the
  $`\operatorname{Tor}` term $`\bigoplus_{p + q = n} \operatorname{Tor}_1(H_p, H_q)` vanish.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real)}`isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real`:
  the map from $`H_3(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z})` to
  $`\bigoplus_{p + q = 2} \operatorname{Tor}_1(H_p, H_q)` is an isomorphism.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.nonempty_linearEquiv_homology_three_signedMorseComplex_prod_projectiveMomentFunction_real)}`nonempty_linearEquiv_homology_three_signedMorseComplex_prod_projectiveMomentFunction_real`:
  $`H_3(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z}) = \mathbb{Z}/2`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.isZero_homology_signedMorseComplex_prod_projectiveMomentFunction_real_of_four_le)}`isZero_homology_signedMorseComplex_prod_projectiveMomentFunction_real_of_four_le`:
  $`H_n(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z}) = 0` for $`n \ge 4`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3, Exercise 2 (the Morse complex of a product and the Künneth
  theorem).
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 3.B
  (the Künneth formula over $`\mathbb{Z}`, whose $`\operatorname{Tor}` term computes the homology of
  products of real projective spaces).
-/

public section

open CategoryTheory Limits MonoidalCategory HomologicalComplex
open scoped ContDiff LinearAlgebra.Projectivization Manifold

namespace TauCeti

namespace IsAdaptedPseudoGradient

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

variable {w : Fin 3 → ℝ} {X : (x : ℙ ℝ (Fin 3 → ℝ)) → TangentSpace 𝓘(ℝ, Fin 2 → ℝ) x}
  (hX : IsAdaptedPseudoGradient (projectiveMomentFunction ℝ w) X)
  (hXσ : ∀ b : Fin 3, manifoldMorseIndex 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w)
      (Projectivization.mk ℝ (Pi.single b 1 : Fin 3 → ℝ) (by simp)) = 1 →
    ∀ x, mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ)
      ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • ·) x (X x) = X ((Pi.mulSingle b (-1) : Fin 3 → ℤˣ) • x))
  (hf : IsMorse 𝓘(ℝ, Fin 2 → ℝ) (projectiveMomentFunction ℝ w))
  (𝔬 : MorseOrientation (projectiveMomentFunction ℝ w) X)

/-- Every pseudo-gradient adapted to the moment function on `ℝℙ²` is Morse–Smale. -/
local notation "hMS" =>
  isMorseSmale_projectiveMomentFunction_real (Iff.mp isMorse_projectiveMomentFunction_iff hf) hX

/-- The integral Morse complex of `ℝℙ²`. -/
local notation "𝒦" => IsMorseSmale.signedMorseComplex 𝔬 hf ℤ hMS

/-- The integral Morse complex of `ℝℙ² × ℝℙ²`, for the separated sum, the product field and the
product orientation data. -/
local notation "𝒫" =>
  IsMorseSmale.signedMorseComplex (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
    (IsMorse.comp_fst_add_comp_snd_chartedSpaceProd hf hf) ℤ (IsMorseSmale.prod hMS hMS)

include hXσ

/-- For the integral Morse homology $`H` of $`\mathbb{RP}^2`, $`H_p \otimes H_q = 0` as soon as
$`p \ge 2` or $`q \ge 2`. -/
private theorem isZero_tensorObj_homology_projectiveMomentFunction_real {p q : ℕ}
    (h : 2 ≤ p ∨ 2 ≤ q) : IsZero ((𝒦).homology p ⊗ (𝒦).homology q) := by
  obtain hp | hq := h
  · exact (tensorRight _).map_isZero <|
      isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le hX hXσ hf 𝔬 hp
  · exact (tensorLeft _).map_isZero <|
      isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le hX hXσ hf 𝔬 hq

/-- For the integral Morse homology $`H` of $`\mathbb{RP}^2`, $`\operatorname{Tor}_1(H_p, H_q) = 0`
as soon as $`p \ge 2` or $`q \ge 2`. -/
private theorem isZero_Tor_homology_projectiveMomentFunction_real {p q : ℕ}
    (h : 2 ≤ p ∨ 2 ≤ q) :
    IsZero (((Tor (ModuleCat.{0} ℤ) 1).obj ((𝒦).homology p)).obj ((𝒦).homology q)) := by
  obtain hp | hq := h
  · exact isZero_Tor_of_isZero_left
      (isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le hX hXσ hf 𝔬
        hp) _ 1
  · exact ((Tor (ModuleCat.{0} ℤ) 1).obj _).map_isZero <|
      isZero_homology_signedMorseComplex_projectiveMomentFunction_real_of_two_le hX hXσ hf 𝔬 hq

/-- *The cross product misses degrees three and above.* For the integral Morse homology $`H` of
$`\mathbb{RP}^2`, the term $`\bigoplus_{p + q = n} H_p \otimes H_q` of the Künneth sequence vanishes
for $`n \ge 3`, since $`H_p = 0` for $`p \ge 2`. -/
theorem isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le
    {n : ℕ} (hn : 3 ≤ n) :
    IsZero (GradedObject.Monoidal.tensorObj (fun p ↦ (𝒦).homology p) (fun q ↦ (𝒦).homology q) n) :=
  GradedObject.isZero_mapBifunctorMapObj _ _ _ _ fun p q hpq ↦
    isZero_tensorObj_homology_projectiveMomentFunction_real hX hXσ hf 𝔬 <| by
      dsimp only at hpq
      omega

/-- *The {name}`Tor` term vanishes in degrees three and above.* For the integral Morse homology $`H`
of $`\mathbb{RP}^2`, the term $`\bigoplus_{p + q = n} \operatorname{Tor}_1(H_p, H_q)` of the Künneth
sequence vanishes for $`n \ge 3`, since $`H_p = 0` for $`p \ge 2`. -/
theorem isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le
    {n : ℕ} (hn : 3 ≤ n) : IsZero (homologyTor 𝒦 𝒦 n) :=
  GradedObject.isZero_mapBifunctorMapObj _ _ _ _ fun p q hpq ↦
    isZero_Tor_homology_projectiveMomentFunction_real hX hXσ hf 𝔬 <| by
      dsimp only at hpq
      omega

/-- *$`H_3(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z})` is all {name}`Tor`.* The map
$`H_3(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z}) \to \bigoplus_{p + q = 2} \operatorname{Tor}_1(H_p, H_q)`
of the Künneth sequence of integral Morse homology is an isomorphism, since the cross product term
in degree three vanishes. -/
theorem isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real :
    IsIso (IsMorseSmale.signedMorseHomologyToTor hMS hMS hf hf 𝔬 𝔬 ℤ 2) :=
  (IsMorseSmale.signedMorseHomologyKunnethShortComplex_shortExact (hXs := hMS) (hYs := hMS)
    (hf := hf) (hg := hf) (𝔬 := 𝔬) (𝔬' := 𝔬) 2).isIso_g_iff.2 <|
      isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le hX hXσ
        hf 𝔬 le_rfl

/-- In $`\bigoplus_{p + q = 2} \operatorname{Tor}_1(H_p, H_q)` for the integral Morse homology $`H`
of $`\mathbb{RP}^2`, the summand $`\operatorname{Tor}_1(H_1, H_1)` is everything, since the other
summands have a factor $`H_2 = 0`.
-/
private theorem isIso_ιMapBifunctorMapObj_homologyTor_projectiveMomentFunction_real :
    IsIso (GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{0} ℤ) 1) (fun x ↦ x.1 + x.2)
      (fun p ↦ (𝒦).homology p) (fun q ↦ (𝒦).homology q) 1 1 2 rfl) :=
  GradedObject.isIso_ιMapBifunctorMapObj_of_isZero _ _ _ _ _ fun p q hpq hne ↦
    isZero_Tor_homology_projectiveMomentFunction_real hX hXσ hf 𝔬 <| by
      dsimp only at hpq
      by_contra! h
      exact hne (Prod.ext (by omega) (by omega))

/-- *$`H_3(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z}) = \mathbb{Z}/2`.* For an adapted
pseudo-gradient {name}`X` of the moment function on the real projective plane which commutes with
the reflection negating the saddle coordinate, and every choice of orientations, the integral Morse
homology of $`\mathbb{RP}^2 \times \mathbb{RP}^2` in degree three, for the separated sum, the
product field $`(X, X)` and the product orientations, is $`\mathbb{Z}/2`. It is the term
$`\operatorname{Tor}_1(H_1(\mathbb{RP}^2), H_1(\mathbb{RP}^2)) = \operatorname{Tor}_1(\mathbb{Z}/2, \mathbb{Z}/2)`
of the Künneth sequence: no cross product reaches it
({name}`isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le`).
-/
theorem nonempty_linearEquiv_homology_three_signedMorseComplex_prod_projectiveMomentFunction_real :
    Nonempty ((𝒫).homology 3 ≃ₗ[ℤ] ZMod 2) := by
  have := isIso_signedMorseHomologyToTor_two_prod_projectiveMomentFunction_real hX hXσ hf 𝔬
  have := isIso_ιMapBifunctorMapObj_homologyTor_projectiveMomentFunction_real hX hXσ hf 𝔬
  obtain ⟨e⟩ :=
    nonempty_linearEquiv_homology_one_signedMorseComplex_projectiveMomentFunction_real hX hXσ hf 𝔬
  -- `H₁(ℝℙ²; ℤ) = ℤ/2` is killed by `2` and is the cyclic module `ℤ ⧸ (2)`.
  have htors : Module.IsTorsionBy ℤ ((𝒦).homology 1) ((2 : ℕ) : ℤ) := fun x ↦
    e.injective <| by simp [map_smul, show (2 : ZMod 2) = 0 from rfl]
  let e₂ : (𝒦).homology 1 ≅ ModuleCat.of ℤ (ℤ ⧸ Ideal.span {((2 : ℕ) : ℤ)}) :=
    (e.trans (Int.quotientSpanNatEquivZMod 2).symm.toAddEquiv.toIntLinearEquiv).toModuleIso
  -- `H₃ ≅ ⨁_{p + q = 2} Tor₁(Hₚ, H_q) ≅ Tor₁(H₁, H₁) ≅ Tor₁(H₁, ℤ ⧸ (2)) ≅ H₁ ≅ ℤ/2`.
  exact ⟨(asIso (IsMorseSmale.signedMorseHomologyToTor hMS hMS hf hf 𝔬 𝔬 ℤ 2) ≪≫
    (asIso (GradedObject.ιMapBifunctorMapObj (Tor (ModuleCat.{0} ℤ) 1) (fun x ↦ x.1 + x.2)
      (fun p ↦ (𝒦).homology p) (fun q ↦ (𝒦).homology q) 1 1 2 rfl)).symm ≪≫
    ((Tor (ModuleCat.{0} ℤ) 1).obj _).mapIso e₂ ≪≫
    ModuleCat.torOneQuotientSpanSingletonIsoOfIsTorsionBy
      (IsSMulRegular.of_ne_zero (by norm_num)) htors).toLinearEquiv.trans e⟩

/-- *$`H_n(\mathbb{RP}^2 \times \mathbb{RP}^2; \mathbb{Z}) = 0` for $`n \ge 4`.* For an adapted
pseudo-gradient of the moment function on the real projective plane which commutes with the
reflection negating the saddle coordinate, and every choice of orientations, the integral Morse
homology of $`\mathbb{RP}^2 \times \mathbb{RP}^2` vanishes in every degree $`n \ge 4`: both outer
terms of the Künneth sequence vanish, since each of their summands has a factor of degree at least
two. -/
theorem isZero_homology_signedMorseComplex_prod_projectiveMomentFunction_real_of_four_le {n : ℕ}
    (hn : 4 ≤ n) : IsZero ((𝒫).homology n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hS := IsMorseSmale.signedMorseHomologyKunnethShortComplex_shortExact (hXs := hMS)
    (hYs := hMS) (hf := hf) (hg := hf) (𝔬 := 𝔬) (𝔬' := 𝔬) (R := ℤ) (m + 3)
  exact hS.exact.isZero_X₂
    ((isZero_tensorObj_homology_signedMorseComplex_projectiveMomentFunction_real_of_three_le hX hXσ
      hf 𝔬 (by omega)).eq_of_src _ _)
    ((isZero_homologyTor_signedMorseComplex_projectiveMomentFunction_real_of_three_le hX hXσ hf 𝔬
      (by omega)).eq_of_tgt _ _)

end IsAdaptedPseudoGradient

end TauCeti
