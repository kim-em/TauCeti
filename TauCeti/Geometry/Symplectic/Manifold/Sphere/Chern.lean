/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Chern
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chern.Prod
public import TauCeti.Geometry.Symplectic.Manifold.Rescale
import scripts.DocRoles

set_option doc.verso true

/-!
# The classes $`[S^2 \times pt]` and $`[pt \times S^2]` have first Chern number $`2`

Let $`\sigma` be a fiberwise nondegenerate two-form on the Riemann sphere $`S^2` =
{lean}`OnePoint ℂ` taming its complex structure, for instance $`a \cdot \omega_{FS}` for $`a > 0`,
and let $`\tau` be a fiberwise nondegenerate two-form on a manifold $`M`. In the product
$`S^2 \times M`, with the product form $`\operatorname{pr}_1^*\sigma + \operatorname{pr}_2^*\tau`,
the class $`[S^2 \times pt]` of the standard sphere {name}`TauCeti.riemannSphereSquare` at height
$`m`, the image of the sphere under $`z \mapsto (z, m)`, has first Chern number $`2`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const_riemannSphereSquare`),
and so does the class $`[pt \times S^2]` in $`M \times S^2`
({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_const_prodMk_riemannSphereSquare`).
The standard sphere carries the complex orientation.

Indeed the first Chern number of a product on a sphere of one factor is that of the factor
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const`), and the first
Chern number of the Riemann sphere is $`2` for every two-form taming its complex structure
({name}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_apply_mk_riemannSphereSquare`).

For $`\sigma = a \cdot \omega_{FS}` this is the value of $`c_1` on the class $`A = [S^2 \times pt]`
of $`S^2(a) \times T^{2n-2}` in Gromov's proof of the nonsqueezing theorem, and on the two ruling
classes of $`S^2(a) \times S^2(b)`
({forward}`TauCeti.firstChernHom_smul_fubiniStudyForm_prod_map_prodMk_const`,
{forward}`TauCeti.firstChernHom_prod_smul_fubiniStudyForm_map_const_prodMk`). With it, the
unparametrized spheres of such a class in a product of dimension $`2n` have the expected dimension
$`2n + 2 c_1 - 6 = 2n - 2`, and the one-marked ones the dimension $`2n` of the target.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const_riemannSphereSquare`:
  $`c_1[S^2 \times pt] = 2` in $`S^2 \times M`.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_const_prodMk_riemannSphereSquare`:
  $`c_1[pt \times S^2] = 2` in $`M \times S^2`.
* {forward}`TauCeti.firstChernHom_smul_fubiniStudyForm_prod_map_prodMk_const`,
  {forward}`TauCeti.firstChernHom_prod_smul_fubiniStudyForm_map_const_prodMk`: the case
  $`\sigma = a \cdot \omega_{FS}`.

## References

* M. Gromov, _Pseudo holomorphic curves in symplectic manifolds_, Invent. Math. *82* (1985),
  307–347, §0.3.A (nonsqueezing).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number of a bundle over a surface by clutching).
-/

public section

open scoped ContDiff Manifold Topology.Homotopy TauCeti.ComplexManifold

namespace TauCeti

variable {F H' M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] [T2Space M] [SigmaCompactSpace M] {τ : SmoothTwoForm I' M}

namespace SmoothTwoForm.IsNondegenerate

open SmoothAlmostComplexStructure

variable {σ : SmoothTwoForm 𝓘(ℝ, ℂ) (OnePoint ℂ)}

/-- *The class $`[S^2 \times pt]` has first Chern number $`2`.* Let {lean}`σ` be a nondegenerate
two-form on the Riemann sphere taming its complex structure, and {lean}`τ` a nondegenerate two-form
on {lean}`M`. For the product form on $`S^2 \times M`, the image of the standard sphere under
$`z \mapsto (z, m)` has first Chern number $`2`. -/
theorem firstChernHom_prod_map_prodMk_const_riemannSphereSquare (hσ : σ.IsNondegenerate)
    (hJ : σ.Tames (ofComplexManifold ℂ (OnePoint ℂ))) (hτ : τ.IsNondegenerate) (m : M) :
    (hσ.prod hτ).firstChernHom (OnePoint.infty, m)
        (.ofMul (HomotopyGroup.map ⟨(·, m), continuous_id.prodMk continuous_const⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 :=
  (hσ.firstChernHom_prod_map_prodMk_const hτ _ m _).trans
    (hσ.firstChernHom_apply_mk_riemannSphereSquare hJ)

/-- *The class $`[pt \times S^2]` has first Chern number $`2`.* Let {lean}`τ` be a nondegenerate
two-form on {lean}`M`, and {lean}`σ` a nondegenerate two-form on the Riemann sphere taming its
complex structure. For the product form on $`M \times S^2`, the image of the standard sphere under
$`z \mapsto (m, z)` has first Chern number $`2`. -/
theorem firstChernHom_prod_map_const_prodMk_riemannSphereSquare (hτ : τ.IsNondegenerate)
    (hσ : σ.IsNondegenerate) (hJ : σ.Tames (ofComplexManifold ℂ (OnePoint ℂ))) (m : M) :
    (hτ.prod hσ).firstChernHom (m, OnePoint.infty)
        (.ofMul (HomotopyGroup.map ⟨(m, ·), continuous_const.prodMk continuous_id⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 :=
  (hτ.firstChernHom_prod_map_const_prodMk hσ m _ _).trans
    (hσ.firstChernHom_apply_mk_riemannSphereSquare hJ)

end SmoothTwoForm.IsNondegenerate

variable {a : ℝ}

/-- In $`S^2(a) \times M`, with $`a > 0` times the Fubini–Study form on the sphere, the class
$`[S^2 \times pt]` of the standard sphere at height {lean}`m` has first Chern number $`2`. -/
theorem firstChernHom_smul_fubiniStudyForm_prod_map_prodMk_const (ha : 0 < a)
    (hτ : τ.IsNondegenerate) (m : M) :
    ((OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne').prod hτ).firstChernHom
        (OnePoint.infty, m)
        (.ofMul (HomotopyGroup.map ⟨(·, m), continuous_id.prodMk continuous_const⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 :=
  SmoothTwoForm.IsNondegenerate.firstChernHom_prod_map_prodMk_const_riemannSphereSquare
    (OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne')
    (OnePoint.compatible_fubiniStudyForm.tames.smul ha) hτ m

/-- In $`M \times S^2(a)`, with $`a > 0` times the Fubini–Study form on the sphere, the class
$`[pt \times S^2]` of the standard sphere at the point {lean}`m` has first Chern number $`2`. -/
theorem firstChernHom_prod_smul_fubiniStudyForm_map_const_prodMk (ha : 0 < a)
    (hτ : τ.IsNondegenerate) (m : M) :
    (hτ.prod (OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne')).firstChernHom
        (m, OnePoint.infty)
        (.ofMul (HomotopyGroup.map ⟨(m, ·), continuous_const.prodMk continuous_id⟩ rfl
          (⟦riemannSphereSquare⟧ : HomotopyGroup (Fin 2) (OnePoint ℂ) OnePoint.infty))) = 2 :=
  hτ.firstChernHom_prod_map_const_prodMk_riemannSphereSquare
    (OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate.smul a ha.ne')
    (OnePoint.compatible_fubiniStudyForm.tames.smul ha) m

end TauCeti
