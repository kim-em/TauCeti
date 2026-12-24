/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Range
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.ProP
public import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclotomic orientation of the maximal pro-$`p` Galois group

Let $`K` be a field containing a primitive $`p`-th root of unity $`\zeta`. Every $`\sigma` in the
absolute Galois group fixes $`\zeta`, and the cyclotomic character reduced modulo $`p` records the
exponent $`j` with $`\sigma \zeta = \zeta^j`. Hence every value of
$`\operatorname{localCyclotomicCharacter}(p, K)` is a principal unit $`\equiv 1 \bmod p`, and the
image of the character is a pro-$`p` subgroup of $`\mathbb{Z}_p^x`. A continuous homomorphism to the
profinite pro-$`p` group $`1 + p\mathbb{Z}_p` kills the pro-$`p` kernel of the absolute Galois
group, so the character descends to its maximal pro-$`p` quotient $`G_K(p)`.

The descended character $`\operatorname{cyclotomicOrientation}(p, K, hmu)`, a continuous
homomorphism from $`G_K(p)` to $`\mathbb{Z}_p^\times` is the arithmetic orientation of $`G_K(p)`,
the character to compare with the canonical character of $`G_K(p)` when it is a Demushkin group. It
is a continuous homomorphism, the form taken by the twisted coefficients
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist")}`TauCeti.ZModTwist` and
the prescription property
{name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.Prescription.Basic")}`TauCeti.HasPrescriptionProperty`.
It takes the roots-of-unity witness $`\mathrm{hmu}` as an explicit argument, and no unconditional
descent of the full character is provided: for odd $`p` and $`K = \mathbb{Q}_p` the character
reduced modulo $`p` maps the absolute Galois group onto $`(\mathbb{Z}/p\mathbb{Z})^\times`, a
nontrivial group of order prime to $`p`, so it does not factor through any pro-$`p` group.

## Main definitions

* {forward}`TauCeti.cyclotomicOrientation` applied to $`p`, $`K` and $`hmu`: the cyclotomic
  character descended to $`\operatorname{absoluteGaloisGroupProP}(p, K)`.

## Main results

* {forward}`TauCeti.isProP_range_localCyclotomicCharacter`: if $`\mu_p \subseteq K`, the image of
  the cyclotomic character is pro-$`p`.
* {forward}`TauCeti.proPKernel_le_ker_localCyclotomicCharacter`: if $`\mu_p \subseteq K`, the
  pro-$`p` kernel of the absolute Galois group lies in the kernel of the cyclotomic character.
* {forward}`TauCeti.cyclotomicOrientation_mk`,
  {forward}`TauCeti.cyclotomicOrientation_comp_absoluteGaloisGroupProPQuotientMap`,
  {forward}`TauCeti.cyclotomicOrientation_range`: the orientation agrees with the character on
  classes, pulls back to the continuous character along the quotient map, and has the same image as
  the character.
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]

variable (p K) in
/-- If {lean}`K` contains a primitive {lean}`p`-th root of unity, the image of the cyclotomic
character of {lean}`K` is a pro-{lean}`p` subgroup of $`\mathbb{Z}_p^x`. -/
theorem isProP_range_localCyclotomicCharacter (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    IsProP p (localCyclotomicCharacter p K).range :=
  (isProP_iff_le_unitsPrincipal_one _).mpr
    (range_localCyclotomicCharacter_le_unitsPrincipal (n := 1) (by simpa using hmu))

variable (p K) in
/-- If {lean}`K` contains a primitive {lean}`p`-th root of unity, the pro-{lean}`p` kernel of the
absolute Galois group of {lean}`K` lies in the kernel of the cyclotomic character. -/
theorem proPKernel_le_ker_localCyclotomicCharacter (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    proPKernel p (Field.absoluteGaloisGroup K) ≤ (localCyclotomicCharacter p K).ker := by
  have hmem := localCyclotomicCharacter_mem_unitsPrincipal (n := 1) (by simpa using hmu)
  -- Corestrict the character to the profinite pro-`p` group `1 + pℤ_p`.
  let χ₁ := (localCyclotomicCharacter p K).codRestrict (unitsPrincipal p 1) hmem
  have hχ₁ : Continuous χ₁ := (localCyclotomicCharacter_continuous p K).subtype_mk hmem
  rw [← MonoidHom.ker_codRestrict _ _ hmem]
  exact proPKernel_le_ker (isProP_unitsPrincipal p one_pos) χ₁ hχ₁

variable (p K) in
/-- The *cyclotomic orientation* of the maximal pro-{lean}`p` Galois group: when {lean}`K` contains
a primitive {lean}`p`-th root of unity, the continuous cyclotomic character
{lean}`continuousLocalCyclotomicCharacter p K` descends to a continuous homomorphism on
{lean}`absoluteGaloisGroupProP p K`. -/
noncomputable def cyclotomicOrientation (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    absoluteGaloisGroupProP p K →ₜ* ℤ_[p]ˣ :=
  ContinuousMonoidHom.quotientLift (continuousLocalCyclotomicCharacter p K) _ fun g hg ↦ by
    -- The two kernels agree, since the bundled character has the values of the plain one.
    simpa using proPKernel_le_ker_localCyclotomicCharacter p K hmu hg

/-- The cyclotomic orientation of the class of {lean}`g` is the cyclotomic character of {lean}`g`.
-/
@[simp]
theorem cyclotomicOrientation_mk (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p)
    (g : Field.absoluteGaloisGroup K) :
    cyclotomicOrientation p K hmu (QuotientGroup.mk g) = localCyclotomicCharacter p K g := by
  simp [cyclotomicOrientation]

/-- The cyclotomic orientation pulls back to the continuous cyclotomic character along the
quotient map from the absolute Galois group to its maximal pro-{lean}`p` quotient. -/
@[simp]
theorem cyclotomicOrientation_comp_absoluteGaloisGroupProPQuotientMap
    (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    (cyclotomicOrientation p K hmu).comp (absoluteGaloisGroupProPQuotientMap p K) =
      continuousLocalCyclotomicCharacter p K := by
  ext g
  simp

/-- The cyclotomic orientation and the cyclotomic character have the same image in
$`\mathbb{Z}_p^x`, because the quotient map onto the maximal pro-{lean}`p` Galois group is
surjective. -/
@[simp]
theorem cyclotomicOrientation_range (hmu : ∃ ζ : K, IsPrimitiveRoot ζ p) :
    (cyclotomicOrientation p K hmu : absoluteGaloisGroupProP p K →* ℤ_[p]ˣ).range =
      (localCyclotomicCharacter p K).range := by
  ext u
  constructor
  · rintro ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with
    | H g => exact ⟨g, (cyclotomicOrientation_mk hmu g).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨QuotientGroup.mk g, cyclotomicOrientation_mk hmu g⟩

end TauCeti
