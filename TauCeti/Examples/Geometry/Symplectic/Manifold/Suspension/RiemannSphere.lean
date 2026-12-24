/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Chern
public import TauCeti.Geometry.Symplectic.Floer.Seamed.ConleyZehnder
import scripts.DocRoles

set_option doc.verso true

/-!
# Example: the Chern transgression and the index shift of the identity of the two-sphere

The mapping torus of the identity of the Riemann sphere $`S^2` = {lean}`OnePoint ℂ`, with its
Fubini–Study form, is $`S^2 \times S^1`. A loop of free loops of $`S^2` whose swept torus
$`T^2 \to S^2` has degree one represents the class $`A = [S^2]` of
$`H_2(S^2 \times S^1; \mathbb{Z})`, and its Chern transgression is the first Chern number
$`\psi_c(A) = \langle c_1(TS^2), [S^2] \rangle = 2` of the vertical tangent bundle on $`A`. This
file checks this on the loop $`t \mapsto (s \mapsto p (s, t))` traced by the standard sphere $`p` of
the Riemann sphere, the based sphere {name}`TauCeti.riemannSphereSquare` of degree one with the
complex orientation
({forward}`TauCeti.Examples.RiemannSphereTransgression.chernTransgression_sphereLoop_riemannSphereSquare`).
Read on $`H_2`, the vertical Chern number $`\psi_c` takes the value $`2` on the torus class $`A` of
this loop (namespace TauCeti.Examples.RiemannSphereTransgression:
{forward (full := TauCeti.Examples.RiemannSphereTransgression.verticalChernNumberHom_torusClassHom_sphereLoop_riemannSphereSquare)}`verticalChernNumberHom_torusClassHom_sphereLoop_riemannSphereSquare`).

In the Floer theory of the identity of $`S^2` the Conley–Zehnder index on the universal cover of the
component of the constant loop at $`\infty` changes under recapping by $`A` by twice the Chern
number, $`2 \psi_c(A) = 4`, the index shift of a cap change by a sphere in capped Floer theory
({forward (full := TauCeti.Examples.RiemannSphereTransgression.universalCoverConleyZehnderIndex_sphereLoopClass_riemannSphereSquare_smul)}`universalCoverConleyZehnderIndex_sphereLoopClass_riemannSphereSquare_smul`
in the namespace TauCeti.Examples.RiemannSphereTransgression). This holds for every reference
cylinder, seamed frame along the constant loop and family $`\Phi` of symplectic maps along the
generator. The index shift is even: it is not the Chern number $`2` itself, but twice it.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS (2012),
  Appendix C.1 (the first Chern number by clutching, and $`c_1(TS^2) = 2`).
-/

public section

noncomputable section

open Module TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti.Examples.RiemannSphereTransgression

/-- *The Chern transgression of the identity of $`S^2` on the class of $`S^2` is $`2`.* For the
identity of the Riemann sphere with its Fubini–Study form, the loop of free loops
$`t \mapsto (s \mapsto p (s, t))` traced by the standard sphere $`p` at $`\infty` has Chern
transgression $`c_1(TS^2)[S^2] = 2`, for any complex model fibre {lean}`G` of the vertical bundle.
-/
theorem chernTransgression_sphereLoop_riemannSphereSquare (G : Type*) [NormedAddCommGroup G]
    [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ ℂ) → ℝ) = 2 * finrank ℂ G)] :
    SmoothMappingTorus.chernTransgression (SmoothForm.mpullback_refl OnePoint.fubiniStudyForm)
        OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate G
        (SeamedPath.const OnePoint.infty (SmoothMappingTorus.isFixedPt_refl_symm _))
        (Additive.ofMul
          ⟦SeamedPath.sphereLoop (SmoothMappingTorus.isFixedPt_refl_symm _) riemannSphereSquare⟧) =
      2 := by
  rw [SmoothMappingTorus.chernTransgression_refl_sphereLoop,
    OnePoint.firstChernHom_fubiniStudyForm_apply_mk_riemannSphereSquare]

/-- *The vertical Chern number of the identity of $`S^2` on the class of $`S^2` is $`2`.* For the
identity of the Riemann sphere with its Fubini–Study form, the vertical Chern number $`\psi_c` takes
the value $`c_1(TS^2)[S^2] = 2` on the torus class $`A \in H_2(S^2 \times S^1; \mathbb{Z})` of the
loop of free loops $`t \mapsto (s \mapsto p (s, t))` traced by the standard sphere $`p` at
$`\infty`, for any complex model fibre {lean}`G` of the vertical bundle. -/
theorem verticalChernNumberHom_torusClassHom_sphereLoop_riemannSphereSquare (G : Type*)
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ ℂ) → ℝ) = 2 * finrank ℂ G)] :
    SmoothMappingTorus.verticalChernNumberHom (SmoothForm.mpullback_refl OnePoint.fubiniStudyForm)
        OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate G
        (SeamedPath.torusClassHom _
          (SeamedPath.const OnePoint.infty (SmoothMappingTorus.isFixedPt_refl_symm _))
          (Additive.ofMul ⟦SeamedPath.sphereLoop (SmoothMappingTorus.isFixedPt_refl_symm _)
            riemannSphereSquare⟧)) =
      2 := by
  rw [SmoothMappingTorus.verticalChernNumberHom_torusClassHom,
    chernTransgression_sphereLoop_riemannSphereSquare]

/-- *The index shift of a cap change by the sphere on $`S^2` is $`4`.* For the identity of the
Riemann sphere with its Fubini–Study form and the constant reference loop at $`\infty`, recapping a
point {lean}`e` of the universal cover of its path component by the loop of free loops traced by the
standard sphere $`p` raises the Conley–Zehnder index by $`2 c_1(TS^2)[S^2] = 4`, for every reference
cylinder, seamed symplectic frame along the constant loop and family {lean}`Φ` of symplectic maps
along the generator {lean}`γ`. -/
theorem universalCoverConleyZehnderIndex_sphereLoopClass_riemannSphereSquare_smul
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ (Fin (finrank ℝ ℂ) → ℝ) = 2 * finrank ℂ G)]
    {γ : SeamedPath (Diffeomorph.refl 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞).toHomeomorph.symm}
    {u : ℝ × ℝ → OnePoint ℂ}
    (hu : Floer.IsSmoothReferenceCylinder 𝓘(ℝ, ℂ)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞).toHomeomorph.symm γ
      (SeamedPath.const OnePoint.infty (SmoothMappingTorus.isFixedPt_refl_symm _)) u)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {ω₀ : SymplecticForm W}
    {D : ∀ x : OnePoint ℂ, TangentSpace 𝓘(ℝ, ℂ) x ≃L[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) ((Diffeomorph.refl 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞).symm x)}
    (hD : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ) ↦
      (⟨(Diffeomorph.refl 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞).symm v.proj, D v.proj v.snd⟩ :
        TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ)))
    (hDσ : ∀ x v w, OnePoint.fubiniStudyForm.eval₂
      ((Diffeomorph.refl 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞).symm x) (D x v) (D x w) =
        OnePoint.fubiniStudyForm.eval₂ x v w)
    {φ₀ : ∀ t : unitInterval, W ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ)
      ((SeamedPath.const OnePoint.infty
        (SmoothMappingTorus.isFixedPt_refl_symm (I := 𝓘(ℝ, ℂ)) OnePoint.infty)).val t)}
    (hφ₀ : SmoothTwoForm.IsSymplecticFrame OnePoint.fubiniStudyForm ω₀
      (fun t : unitInterval ↦ (SeamedPath.const OnePoint.infty
        (SmoothMappingTorus.isFixedPt_refl_symm (I := 𝓘(ℝ, ℂ)) OnePoint.infty)).val t) φ₀)
    (hφ₀₁ : ∀ v, φ₀ 1 v = D ((SeamedPath.const OnePoint.infty
      (SmoothMappingTorus.isFixedPt_refl_symm (I := 𝓘(ℝ, ℂ)) OnePoint.infty)).val 0) (φ₀ 0 v))
    {Φ : ∀ t : unitInterval, TangentSpace 𝓘(ℝ, ℂ) (γ.val 0) ≃L[ℝ]
      TangentSpace 𝓘(ℝ, ℂ) (γ.val t)}
    (hΦ : Continuous fun q : unitInterval × TangentSpace 𝓘(ℝ, ℂ) (γ.val 0) ↦
      (⟨γ.val q.1, Φ q.1 q.2⟩ : TangentBundle 𝓘(ℝ, ℂ) (OnePoint ℂ)))
    (hΦσ : ∀ (t : unitInterval) a b, OnePoint.fubiniStudyForm.eval₂ (γ.val t) (Φ t a) (Φ t b) =
      OnePoint.fubiniStudyForm.eval₂ (γ.val 0) a b)
    (e : (UniversalCover.proj : UniversalCover (pathComponentSelf (SeamedPath.const OnePoint.infty
      (SmoothMappingTorus.isFixedPt_refl_symm (I := 𝓘(ℝ, ℂ)) OnePoint.infty))) →
        pathComponent _) ⁻¹' {⟨γ, hu.mem_pathComponent⟩}) :
    hu.universalCoverConleyZehnderIndex (SmoothForm.mpullback_refl OnePoint.fubiniStudyForm)
        OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ
        ⟨SeamedPath.sphereLoopClass
            (SmoothMappingTorus.isFixedPt_refl_symm (I := 𝓘(ℝ, ℂ)) OnePoint.infty)
            riemannSphereSquare •
          (e : UniversalCover (pathComponentSelf (SeamedPath.const OnePoint.infty
            (SmoothMappingTorus.isFixedPt_refl_symm (I := 𝓘(ℝ, ℂ)) OnePoint.infty)))), by
          rw [Set.mem_preimage, UniversalCover.proj_smul]
          exact e.property⟩ =
      hu.universalCoverConleyZehnderIndex (SmoothForm.mpullback_refl OnePoint.fubiniStudyForm)
        OnePoint.isSymplectic_fubiniStudyForm.isNondegenerate G hD hDσ hφ₀ hφ₀₁ hΦ hΦσ e + 4 := by
  rw [Floer.IsSmoothReferenceCylinder.universalCoverConleyZehnderIndex_sphereLoopClass_smul,
    OnePoint.firstChernHom_fubiniStudyForm_apply_mk_riemannSphereSquare]
  norm_num

end TauCeti.Examples.RiemannSphereTransgression
