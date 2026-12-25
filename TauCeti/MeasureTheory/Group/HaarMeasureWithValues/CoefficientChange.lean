/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution
public import TauCeti.Topology.LocallyConstant.CompactSupport.MapCoeff
import scripts.DocRoles

set_option doc.verso true

/-!
# Change of coefficients for Hecke algebras

Let $`\varphi \colon A \to B` be a homomorphism of commutative semirings and $`\mu` an $`A`-valued
Haar measure on a Hausdorff topological group $`G`. Composing with $`\varphi` sends a test function
$`f \in C_c^{\infty}(G, A)` to $`\varphi \circ f \in C_c^{\infty}(G, B)`
({name}`LocallyConstant.compactlySupported.map` along $`\varphi`, viewed as a $`\varphi`-semilinear
map $`A \to B`), and the $`B`-valued Haar measure $`\varphi \mu`, that is
{name}`TauCeti.HaarMeasureWithValues.map` of $`\mu` along $`\varphi`, integrates it to the image of
the integral, by naturality of the integral under semilinear maps
({name}`TauCeti.CompactOpensAddContent.integral_comp_commSL`). Hence composing with $`\varphi` turns
convolution against $`\mu` into convolution against $`\varphi \mu`
({forward}`TauCeti.HaarMeasureWithValues.convolution_map_map`), and is a homomorphism of non-unital
semirings $`H(G, A) \to H(G, B)` (of non-unital rings when $`A` and $`B` are rings)
({forward}`TauCeti.HeckeAlgebra.mapCoeff`), semilinear over $`\varphi`. This is the
coefficient-change map underlying $`H(G, A) \otimes_A B \cong H(G, B)`.

## References

* J. Bernstein, _Representations of p-adic groups_, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, pp. 11–12.
-/

public section

open LocallyConstant

namespace TauCeti

variable {A B G : Type*} [CommSemiring A] [CommSemiring B] [TopologicalSpace G]

namespace HaarMeasureWithValues

variable (φ : A →+* B) [Group G] [IsTopologicalGroup G] [T2Space G]
  (μ : HaarMeasureWithValues A G)

/-- *Convolution commutes with change of coefficients*:
$`(\varphi \circ f_1) \star_{\varphi \mu} (\varphi \circ f_2) = \varphi \circ (f_1 \star_{\mu} f_2)`.
-/
@[simp]
theorem convolution_map_map (f₁ f₂ : compactlySupported A G A) :
    (μ.map (φ : A →+ B)).convolution (compactlySupported.map φ.toSemilinearMap f₁)
        (compactlySupported.map φ.toSemilinearMap f₂) =
      compactlySupported.map φ.toSemilinearMap (μ.convolution f₁ f₂) := by
  ext x
  rw [convolution_apply, compactlySupported.map_apply, convolution_apply,
    toCompactOpensAddContent_map, ← μ.integral_comp_commSL φ φ.toSemilinearMap]
  congr 1
  ext y
  simp

end HaarMeasureWithValues

namespace HeckeAlgebra

variable [Group G] [IsTopologicalGroup G] [T2Space G] (φ : A →+* B)
  (μ : HaarMeasureWithValues A G)

/-- *Change of coefficients for Hecke algebras*: composing with a ring homomorphism
{lean}`φ : A →+* B` is a homomorphism of non-unital semirings $`H(G, A) \to H(G, B)` (of non-unital
rings when {lean}`A` and {lean}`B` are rings), the Hecke algebra of {lean}`G` with respect to
{lean}`μ` mapping to that with respect to $`\varphi \mu`. -/
noncomputable def mapCoeff :
    HeckeAlgebra μ →ₙ+* HeckeAlgebra (μ.map (φ : A →+ B)) where
  toFun f := ⟨compactlySupported.map φ.toSemilinearMap f.toCompactlySupported⟩
  map_mul' f₁ f₂ := by
    ext1
    exact (HaarMeasureWithValues.convolution_map_map φ μ _ _).symm
  map_zero' := by
    ext1
    simp
  map_add' f₁ f₂ := by
    ext1
    simp

/-- {lean}`mapCoeff φ μ f` is $`\varphi \circ f`. -/
@[simp]
theorem toCompactlySupported_mapCoeff (f : HeckeAlgebra μ) :
    (mapCoeff φ μ f).toCompactlySupported =
      compactlySupported.map φ.toSemilinearMap f.toCompactlySupported :=
  (rfl)

/-- {lean}`mapCoeff φ μ` is {lean}`φ`-semilinear. -/
@[simp]
theorem mapCoeff_smul (c : A) (f : HeckeAlgebra μ) :
    mapCoeff φ μ (c • f) = φ c • mapCoeff φ μ f := by
  ext1
  exact (compactlySupported.map φ.toSemilinearMap).map_smulₛₗ c f.toCompactlySupported

end HeckeAlgebra

end TauCeti
