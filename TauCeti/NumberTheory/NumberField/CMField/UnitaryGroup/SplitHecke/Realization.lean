/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Retraction
import scripts.DocRoles

set_option doc.verso true

/-!
# Realization of split Hecke operator compositions

Left-composing a realized Hecke operator $`T` of $`\psi \cdot \varphi` on the $`L`-fixed vectors
$`W^L` of a representation $`\rho` of $`G_f` =
{forward_lean (ns := TauCeti)}`finiteAdelicUnitaryGroup E (Fin n)` with a $`W^L`-preserving
split-place Hecke operator $`T_{w, m}` yields a realized Hecke operator whose realizing function is
$`\psi` times $`T_{w, m} \varphi` in the {name (full := Representation.funLeft)}`funLeft`
representation — that is, the sum of left translates of $`\varphi` over the chosen
{name}`Quotient.out` (of $`q`) representatives of the left cosets in the local double coset
$`\operatorname{GL}_n(\mathcal{O}_w)\, \operatorname{minusculeDiag}(\pi, n, m)\, \operatorname{GL}_n(\mathcal{O}_w)`
— provided $`\psi` is left-invariant under the embedded elements of that double coset.

## Main results

* {forward}`Representation.IsHeckeOperatorOf.splitHeckeOperator_mul`: left-composing a realized
  Hecke operator of $`\psi \cdot \varphi` on $`W^L` with a $`W^L`-preserving split-place Hecke
  operator $`T_{w, m}` realizes $`\psi` times $`T_{w, m} \varphi` in the
  {name (full := Representation.funLeft)}`funLeft` representation (summed over the chosen
  {name}`Quotient.out` (of $`q`) left-coset representatives in the local double coset), provided
  $`\psi` is left-invariant under {name}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace` applied to
  $`w`, $`hw` and $`h` for $`h` in that double coset.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace Representation

open TauCeti TauCeti.finiteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]

/-- Left-composing a realized Hecke operator of $`\psi \cdot \varphi` on $`W^L` with a split-place
Hecke operator $`T_{w, m}` that preserves $`W^L` realizes {lean}`ψ` times $`T_{w, m} \varphi` in the
{name}`funLeft` representation (summed over the chosen {name}`Quotient.out` (of $`q`)
representatives of the left cosets in the local double coset
$`\operatorname{GL}_n(\mathcal{O}_w)\, \operatorname{minusculeDiag}(\pi, n, m)\, \operatorname{GL}_n(\mathcal{O}_w)`),
provided {lean}`ψ` is left-invariant under {name}`ofSplitPlace` applied to {lean}`E`, {lean}`Fin n`,
{lean}`w`, {lean}`hw` and $`h` for every $`h` in that double coset. -/
theorem IsHeckeOperatorOf.splitHeckeOperator_mul
    {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W}
    {L : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}
    {T : Module.End A (weightSpace (ρ.comp L.subtype) 1)}
    {ψ φ : finiteAdelicUnitaryGroup E (Fin n) → A}
    (hT : IsHeckeOperatorOf ρ L T (ψ * φ))
    {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
    {ϖ : w.adicCompletionIntegers E} {π : (w.adicCompletion E)ˣ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap _ (w.adicCompletion E) ϖ = π) (m : ℕ)
    (hψ : ∀ h ∈ DoubleCoset.doubleCoset (HeckeRing.GLn.minusculeDiag π n m)
      (HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n))
      (HeckeRing.GLn.integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)),
      ∀ x : finiteAdelicUnitaryGroup E (Fin n), ψ ((ofSplitPlace E (Fin n) w hw h)⁻¹ * x) = ψ x)
    (h_mem : ∀ v ∈ weightSpace (ρ.comp L.subtype) 1,
      ρ.splitHeckeOperator w hw m v ∈ weightSpace (ρ.comp L.subtype) 1) :
    IsHeckeOperatorOf ρ L ((ρ.splitHeckeOperator w hw m).restrict h_mem * T)
      (ψ * (funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))).splitHeckeOperator w hw m φ) := by
  have hstep := hT.heckeOperator_mul_of_leftInvariant (a := ofSplitPlace E (Fin n) w hw)
    (w.finite_support_indicator_doubleCoset_integralGL
      (HeckeRing.GLn.minusculeDiag π n m))
    (fun h hh x ↦ hψ h (Set.mem_of_indicator_ne_zero hh) x) (fun v hv ↦ by
      have hm := h_mem v hv
      rwa [splitHeckeOperator_eq hw ρ hϖ hπ m, doubleCosetOperator_def] at hm)
  simpa only [splitHeckeOperator_eq hw ρ hϖ hπ m,
    splitHeckeOperator_eq hw
      (funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))) hϖ hπ m,
    doubleCosetOperator_def] using hstep

end Representation
