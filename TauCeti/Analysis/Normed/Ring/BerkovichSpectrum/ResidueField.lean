/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.ResidueField
import scripts.DocRoles

set_option doc.verso true

/-!
# Completed residue fields of points of the Berkovich spectrum

For a point $`x` of the Berkovich spectrum $`M(A)` of a seminormed commutative ring $`A`, the
completed residue field $`\mathcal{H}(x)` is the completed residue field
{name}`MulRingSeminorm.ResidueField` of the underlying multiplicative seminorm, and the ring
homomorphism {name}`MulRingSeminorm.residueMap` from $`A` to $`\mathcal{H}(x)` of $`x` (via
x.toMulRingSeminorm) is the evaluation at $`x`. Because $`x` is dominated by the norm, evaluation is
a bounded, indeed contractive, ring homomorphism ({forward}`TauCeti.Spectrum.isBounded_residueMap`,
{forward}`TauCeti.Spectrum.norm_residueMap_le`), and pulling back the norm of $`\mathcal{H}(x)`
along it recovers $`x` ({forward}`TauCeti.Spectrum.comap_residueMap_normPoint`). So every point of
$`M(A)` comes from a bounded map to a complete valued field, and by the universal property
{name}`MulRingSeminorm.residueFieldLift` every such map realizing $`x` factors isometrically through
$`\mathcal{H}(x)`. A bounded ring homomorphism $`f` from $`A` to $`B` with $`y \in M(B)` induces the
isometric embedding {name}`MulRingSeminorm.residueFieldMap` from
$`\mathcal{H}(f^* y)` to $`\mathcal{H}(y)`.

## References

* V. G. Berkovich, _Spectral theory and analytic geometry over non-Archimedean fields_,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.2.
* M. Temkin, _Introduction to Berkovich analytic spaces_, §2.2.2.
-/

public section

namespace TauCeti.Spectrum

variable {A : Type*} [SeminormedCommRing A]

/-- Evaluation at a point of the Berkovich spectrum, the map to its completed residue field, does
not increase norms. -/
theorem norm_residueMap_le (x : Spectrum A) (a : A) : ‖x.toMulRingSeminorm.residueMap a‖ ≤ ‖a‖ := by
  simpa using x.apply_le_norm a

/-- Evaluation at a point of the Berkovich spectrum, the map to its completed residue field, is
bounded: it does not increase norms ({name}`TauCeti.Spectrum.norm_residueMap_le`). -/
theorem isBounded_residueMap (x : Spectrum A) : x.toMulRingSeminorm.residueMap.IsBounded :=
  ⟨1, one_pos, fun a ↦ by simpa using x.norm_residueMap_le a⟩

/-- Pulling back the norm of the completed residue field $`\mathcal{H}(x)` along evaluation at
{lean}`x` gives back the point {lean}`x`. -/
@[simp]
theorem comap_residueMap_normPoint (x : Spectrum A) :
    comap x.toMulRingSeminorm.residueMap x.isBounded_residueMap normPoint = x :=
  ext fun a ↦ by simp

end TauCeti.Spectrum
