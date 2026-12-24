/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.FiniteCWType
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.EulerClass
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.RestrictScalars
import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler class of the tangent bundle of a complex manifold

Let $`M` be a complex manifold modelled on $`\mathcal{I}(\mathbb{C}, E)`, with $`E` of complex
dimension $`r + 1`. Its holomorphic tangent bundle $`TM`, with fibres
$`\operatorname{TangentSpace}(\mathcal{I}(\mathbb{C}, E), x)`, is a complex vector bundle, so it has
an Euler class {name}`TauCeti.complexEulerClass`, that of its underlying real bundle with the
canonical complex orientation. With the same charts $`M` is a real manifold, whose tangent bundle,
with fibres $`\operatorname{TangentSpace}(\mathcal{I}(\mathbb{R}, E), x)`, carries the orientation
induced by the canonical orientation of $`M` ({name}`TauCeti.complexManifoldOrientation`).

The two bundles are the same real oriented bundle: the identity of $`E` on fibres is continuous on
total spaces in both directions ({name}`TangentBundle.restrictScalarsHomeomorph`), and it carries
the complex orientation of each fibre to the canonical orientation of $`M` at that point, which in
the preferred chart is the complex orientation of $`E`
({name}`TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation`). So the complex
Euler class of $`TM` is the Euler class of the oriented real tangent bundle
({forward}`TauCeti.complexEulerClass_tangentSpace_eq_eulerClass`).

For a compact Riemann surface $`M`, evaluating on the fundamental class $`[M]` of the complex
orientation and applying $`e(TM)[M] = \chi(M)`
({name}`TauCeti.Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar`) gives
$`\langle e(TM), [M]\rangle = \chi(M)`
({forward}`TauCeti.evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar`), the Euler
characteristic of a finite CW model of $`M`. Since {name}`TauCeti.complexEulerClass` defines the
first Chern class of a complex line bundle, this is $`c_1(TM)[M] = \chi(M)`.

## Main definitions

* {forward}`TauCeti.riemannSurfaceTangentOrientation`: the canonical orientation of the real tangent
  bundle of a Riemann surface, indexed by {lean}`Fin 2`.

## Main results

* {forward}`TauCeti.complexEulerClass_tangentSpace_eq_eulerClass`: the complex Euler class of the
  tangent bundle of a complex manifold is the Euler class of its oriented real tangent bundle.
* {forward}`TauCeti.evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar`: on a compact
  Riemann surface, $`\langle e(TM), [M]\rangle = \chi(M)`.
* {forward}`TauCeti.evalFundamentalClass_eulerClass_riemannSurfaceTangentOrientation`: the same for
  the real tangent bundle of a Riemann surface with its canonical orientation
  {forward}`TauCeti.riemannSurfaceTangentOrientation`, which the tangent trivialization at each
  point reads as {name}`Complex.orientation` there
  ({forward}`TauCeti.mapOrientation_trivializationAt_riemannSurfaceTangentOrientation_self`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, Theorem
  C.1.10 (the Riemann–Roch formula, whose closed case uses $`c_1(T\Sigma)[\Sigma] = \chi(\Sigma)`).
* J. W. Milnor, J. D. Stasheff, _Characteristic Classes_, Annals of Mathematics Studies 76,
  Princeton (1974), §14 (the canonical orientation of a complex vector bundle) and Corollary 11.12.
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold ContDiff

universe w

namespace TauCeti

section General

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]

local instance instVectorBundleRealTangentSpaceComplex :
    VectorBundle ℝ E (TangentSpace 𝓘(ℂ, E) : M → Type w) :=
  VectorBundle.restrictScalars ℝ ℂ E _

/-- *The complex Euler class of the tangent bundle of a complex manifold is its real Euler class.*
The Euler class of the holomorphic tangent bundle of a complex manifold {lean}`M` modelled on
$`\mathcal{I}(\mathbb{C}, E)`, of complex dimension $`r + 1`, as a complex vector bundle
({name}`TauCeti.complexEulerClass`), is the Euler class of the tangent bundle of the underlying real
manifold, oriented by the canonical orientation of {lean}`M`. -/
theorem complexEulerClass_tangentSpace_eq_eulerClass [IsManifold 𝓘(ℝ, E) 1 M] {r : ℕ}
    (hE : finrank ℂ E = r + 1) :
    complexEulerClass E (TangentSpace 𝓘(ℂ, E) : M → Type w) hE =
      ((complexManifoldOrientation E M).reindex
        (finCongr (by rw [hE]; omega))).toVectorBundleOrientation.eulerClass
        (by rw [finrank_real_eq_two_mul_finrank_complex, hE]; ring) := by
  rw [complexEulerClass_def]
  -- `φ` is the identity of `E` on fibres, read through the two tangent-space model
  -- identifications.
  let φ : ∀ x : M, TangentSpace 𝓘(ℂ, E) x ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
    TangentSpace.complexToRealEquiv
  -- On total spaces `φ` is the scalar-restriction homeomorphism of tangent bundles.
  have hφ : Continuous fun v : TangentBundle 𝓘(ℂ, E) M ↦
      (TotalSpace.mk' E v.proj (φ v.proj v.snd) : TangentBundle 𝓘(ℝ, E) M) := by
    have h : (fun v : TangentBundle 𝓘(ℂ, E) M ↦
        (TotalSpace.mk' E v.proj (φ v.proj v.snd) : TangentBundle 𝓘(ℝ, E) M)) =
          TangentBundle.restrictScalarsHomeomorph ℝ M :=
      funext fun v ↦ by
        rw [TangentSpace.complexToRealEquiv_apply]
        exact (TangentBundle.restrictScalarsHomeomorph_apply ℝ M v.proj v.snd).symm
    rw [h]
    exact (TangentBundle.restrictScalarsHomeomorph ℝ M).continuous
  refine VectorBundleOrientation.eulerClass_eq_of_fiberwise _ _ _ _ (φ := φ) hφ fun x ↦ ?_
  rw [Manifold.Orientation.toVectorBundleOrientation_apply,
    Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation,
    VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
    Orientation.reindex_finCongr_reindex_finCongr, Orientation.map_reindex]
  -- `φ x` is the identity of `E`, which is complex linear once the real tangent space is given
  -- the complex structure of `E`.
  let : Module ℂ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (Module ℂ E)
  have : IsScalarTower ℝ ℂ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (IsScalarTower ℝ ℂ E)
  have : FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) x) := inferInstanceAs (FiniteDimensional ℂ E)
  let ψ : TangentSpace 𝓘(ℂ, E) x ≃ₗ[ℂ] TangentSpace 𝓘(ℝ, E) x := LinearEquiv.refl ℂ E
  have hψ : (φ x).toLinearEquiv = ψ.restrictScalars ℝ :=
    LinearEquiv.ext fun v ↦ TangentSpace.complexToRealEquiv_apply x v
  rw [hψ, LinearEquiv.map_complexOrientation, Orientation.reindex_finCongr_reindex_finCongr]
  -- Both sides reindex the canonical orientation of `E`, seen on the tangent space `T_x M = E`.
  rfl

end General

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) 1 M]

section RiemannSurface

open scoped TauCeti.ComplexManifold

variable (M) in
/-- The canonical orientation of the tangent bundle of the Riemann surface {lean}`M`, as a real
plane bundle, indexed by {lean}`Fin 2`. -/
def riemannSurfaceTangentOrientation :
    VectorBundleOrientation ℂ (TangentSpace 𝓘(ℝ, ℂ) : M → Type) (Fin (1 + 1)) :=
  ((complexManifoldOrientation ℂ M).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
    ).toVectorBundleOrientation

variable (M) in
/-- The canonical orientation of the tangent bundle of a Riemann surface is the canonical
orientation of the complex manifold {lean}`M`, reindexed by {lean}`Fin 2`. -/
theorem riemannSurfaceTangentOrientation_def :
    riemannSurfaceTangentOrientation M =
      ((complexManifoldOrientation ℂ M).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))
        ).toVectorBundleOrientation :=
  (rfl)

/-- The tangent trivialization at {lean}`z` reads the canonical orientation of {lean}`M` at
{lean}`z` as the standard orientation of $`\mathbb{C}`. -/
theorem mapOrientation_trivializationAt_riemannSurfaceTangentOrientation_self (z : M) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z).mapOrientation (Fin (1 + 1))
        (FiberBundle.mem_baseSet_trivializationAt' z) (riemannSurfaceTangentOrientation M z) =
      Complex.orientation := by
  set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z
  have hz : z ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' z
  -- At its own base point the tangent trivialization is the identity of the tangent space, which
  -- is `ℂ` by definition.
  have hL : e.linearEquivAt ℝ z hz = LinearEquiv.refl ℝ (TangentSpace 𝓘(ℝ, ℂ) z) :=
    LinearEquiv.ext fun v ↦ by
      rw [e.linearEquivAt_apply, ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz,
        Manifold.continuousLinearMapAt_trivializationAt_self]
      exact (LinearEquiv.refl_apply v).symm
  rw [Trivialization.mapOrientation_apply, hL]
  -- Transporting along the identity of the tangent space at `z`, read as `ℂ`, does nothing.
  refine congr($(Orientation.map_refl (R := ℝ) (M := TangentSpace 𝓘(ℝ, ℂ) z) (Fin (1 + 1)))
    (riemannSurfaceTangentOrientation M z)).trans ?_
  rw [Equiv.refl_apply, riemannSurfaceTangentOrientation_def,
    Manifold.Orientation.toVectorBundleOrientation_apply,
    orientationAt_reindex_complexManifoldOrientation_complex]

variable [T2Space M] [CompactSpace M]

/-- *The Euler number of the oriented real tangent bundle of a compact Riemann surface is its Euler
characteristic.* The Euler class of the tangent bundle of {lean}`M`, as a real plane bundle with the
canonical orientation {name}`TauCeti.riemannSurfaceTangentOrientation`, evaluated on the fundamental
class of the canonical orientation, is the Euler characteristic of {lean}`M`: $`e(TM)[M] = \chi(M)`.
-/
theorem evalFundamentalClass_eulerClass_riemannSurfaceTangentOrientation :
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
      ((riemannSurfaceTangentOrientation M).eulerClass Complex.finrank_real_complex)).down =
      eulerChar M := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
  rw [complexHomologicalOrientation_def, riemannSurfaceTangentOrientation_def]
  exact Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar
    Complex.finrank_real_complex _

end RiemannSurface

variable [T2Space M] [CompactSpace M]

/-- *The Euler number of the tangent bundle of a compact Riemann surface is its Euler
characteristic.* For a compact Riemann surface {lean}`M`, the Euler class of its holomorphic tangent
bundle ({name}`TauCeti.complexEulerClass`, which defines $`c_1(TM)`), evaluated on the fundamental
class of the canonical orientation, is the Euler characteristic of {lean}`M`:
$`c_1(TM)[M] = \chi(M)`. -/
theorem evalFundamentalClass_complexEulerClass_tangentSpace_eq_eulerChar :
    ((complexHomologicalOrientation M).evalFundamentalClass Complex.finrank_real_complex
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (complexEulerClass ℂ (TangentSpace 𝓘(ℂ, ℂ) : M → Type) (r := 0)
          (finrank_self ℂ))).down = eulerChar M := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ M := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›
  rw [complexEulerClass_tangentSpace_eq_eulerClass, complexHomologicalOrientation_def]
  exact Manifold.Orientation.evalFundamentalClass_eulerClass_eq_eulerChar
    Complex.finrank_real_complex
    ((complexManifoldOrientation ℂ M).reindex (finCongr (by simp)))

end TauCeti
