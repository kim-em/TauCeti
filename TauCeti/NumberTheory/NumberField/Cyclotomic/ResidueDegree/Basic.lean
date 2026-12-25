/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
public import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import scripts.DocRoles

set_option doc.verso true

/-!
# The residue degree in a cyclotomic extension

The classical cyclotomic splitting law: at a prime $`\mathfrak{p}` not dividing $`m`, the residue
degree of a prime of $`F` above $`\mathfrak{p}` is the multiplicative order of
$`\mathfrak{N}\mathfrak{p}` modulo $`m`. Over $`\mathbb{Q}` this is the familiar statement that
$`f(p)` is the order of $`p` in {forward_lean}`(ZMod m)ˣ` — so $`p` splits completely exactly when
$`p \equiv 1 (\operatorname{mod}(m))`, and is inert exactly when $`p` generates
{forward_lean}`(ZMod m)ˣ`.

The law is stated twice: once with the residue degree as the order of the cyclotomic character at a
Frobenius element, and once with it as the order of a unit of {forward_lean}`ZMod m` reducing to
$`\mathfrak{N}\mathfrak{p}`. The second form is the computational one — it turns a question about
prime splitting into a multiplicative order in {forward_lean}`(ZMod m)ˣ` — and takes that unit from
the caller, together with the proof that it reduces to $`\mathfrak{N}\mathfrak{p}`, so that a caller
may pass whichever presentation it holds. Over $`\mathbb{Q}` that is typically
{forward_lean}`ZMod.unitOfCoprime p`.

## Main results

* {forward}`IsPrimitiveRoot.inertiaDeg_eq_orderOf_autToPow`: the residue degree is the order of the
  cyclotomic character at a Frobenius element at $`Q`.
* {forward}`IsPrimitiveRoot.inertiaDeg_eq_orderOf_of_val_eq_absNorm`: equivalently, the order of
  $`\mathfrak{N}\mathfrak{p}` in {forward_lean}`(ZMod m)ˣ`.

## References

* J. Neukirch, _Algebraic Number Theory_, Chapter I, §10.
-/

public section

open IsDedekindDomain NumberField

open scoped NumberField

namespace IsPrimitiveRoot

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F]
  [Algebra K F] [IsGalois K F]

/-- *The residue degree of {lean}`Q` is the order of the cyclotomic character at a Frobenius element
at {lean}`Q`*, for {lean}`Q` unramified over {lean}`𝓞 K`. -/
theorem inertiaDeg_eq_orderOf_autToPow {m : ℕ} [NeZero m] {ζ : F} (hζ : IsPrimitiveRoot ζ m)
    [IsCyclotomicExtension {m} K F]
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Algebra.IsUnramifiedAt (𝓞 K) Q]
    {σ : F ≃ₐ[K] F} (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 K) = orderOf (hζ.autToPow K σ) := by
  -- The character is injective, hence order-preserving.
  rw [orderOf_injective _ (hζ.autToPow_injective K),
    Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt Q hσ]

/-- *The cyclotomic splitting law.* At a prime {lean}`𝔭` not dividing {lean}`m`, the residue degree
of {lean}`Q` above {lean}`𝔭` is the multiplicative order in {lean}`(ZMod m)ˣ` of any unit {lean}`u`
reducing to $`\mathfrak{N}\mathfrak{p}`. -/
theorem inertiaDeg_eq_orderOf_of_val_eq_absNorm {m : ℕ} [NeZero m] {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) [IsCyclotomicExtension {m} K F]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hm : (m : 𝓞 K) ∉ 𝔭.asIdeal)
    (Q : Ideal (𝓞 F)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal]
    {σ : F ≃ₐ[K] F} (hσ : IsArithFrobAt (𝓞 K) σ Q)
    (u : (ZMod m)ˣ) (hu : (u : ZMod m) = Ideal.absNorm 𝔭.asIdeal) :
    Q.inertiaDeg (𝓞 K) = orderOf u := by
  have := IsCyclotomicExtension.isUnramifiedAt_of_natCast_notMem F m hm Q
  -- A unit of `ZMod m` is determined by its value, so `u` is the character at `σ`.
  have hueq : u = hζ.autToPow K σ :=
    Units.ext (by rw [hu, hσ.autToPow_eq_absNorm hζ 𝔭 hm Q])
  rw [hueq, hζ.inertiaDeg_eq_orderOf_autToPow Q hσ]

end IsPrimitiveRoot

end
