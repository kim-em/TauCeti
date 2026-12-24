/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.VectorBundle.TensorProduct
public import TauCeti.Analysis.Normed.Module.TensorProduct.Associator
public import TauCeti.Topology.VectorBundle.Coordinates
import scripts.DocRoles

set_option doc.verso true

/-!
# The tensor and dual laws for the line bundles $`\mathcal{O}(k)` on projective space

Let $`\mathbb{k}` be a complete nontrivially normed field and
$`\mathbb{P}^n = \mathbb{P}(\mathbb{k}, \operatorname{Fin}(n + 1) \to \mathbb{k})`. The transition
function of $`\mathcal{O}(k)` from the chart $`i` to the chart $`j` is $`[v] \mapsto (v i / v j)^k`
({name}`Projectivization.twistTransition`), so the transitions of $`\mathcal{O}(a + b)` are the
products of those of $`\mathcal{O}(a)` and $`\mathcal{O}(b)`, and those of $`\mathcal{O}(-k)` are
the inverses of those of $`\mathcal{O}(k)`. This file turns these identities of cocycles into
isomorphisms of analytic line bundles,

$`\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)` and
$`\mathcal{O}(k)^* \simeq \mathcal{O}(-k)`,

for all integers $`a`, $`b` and $`k`, where $`\mathcal{O}(k)^*` is the bundle of linear maps from
$`\mathcal{O}(k)` to the trivial line. For $`\mathbb{k} = \mathbb{C}` they are holomorphic
isomorphisms of holomorphic line bundles on $`\mathbb{C}P^n`.

*The tensor law.* At $`x`, the fibre map {forward}`Projectivization.twistTensorEquiv` applied to
$`a`, $`b` and $`x` multiplies the coordinates in the frames of the preferred chart:
$`c \otimes d \mapsto c \cdot d`. In the trivializations at any $`x_0` it is again the product of
coordinates ({forward}`Projectivization.trivializationAt_twistTensorEquiv_tmul`), because the
transition functions satisfy
$`\operatorname{twistTransition}(a + b) = \operatorname{twistTransition}(a) \cdot \operatorname{twistTransition}(b)`.
Its expression in these trivializations is therefore the constant map
{name (full := TauCeti.ProjectiveTensor.lid)}`ProjectiveTensor.lid`
({forward}`Projectivization.inCoordinates_twistTensorEquiv`), so it is an analytic section of the
Hom bundle ({forward}`Projectivization.contMDiff_twistTensorEquiv`) and gives an analytic
diffeomorphism of total spaces ({forward}`Projectivization.twistTensorDiffeomorph`). The tensor
product of the sections defined by two polynomials is the section defined by their product
({forward}`Projectivization.twistTensorEquiv_homogeneousSection_tmul`).

*The dual law.* At $`x`, the fibre map {forward}`Projectivization.twistDualEquiv` applied to $`k`
and $`x` evaluates a linear form on $`\mathcal{O}(k)` at the frame of the preferred chart; its
inverse sends $`c` to the form $`d \mapsto d \cdot c`. Read in the trivializations at $`x_0`, it
evaluates the coordinate expression of the form at $`1`
({forward}`Projectivization.trivializationAt_twistDualEquiv`), since
$`\operatorname{twistTransition}(-k, i, j) = \operatorname{twistTransition}(k, j, i)`. Its
expression in coordinates is the constant evaluation map from continuous $`\mathbb{k}`-linear maps
from $`\mathbb{k}` to $`\mathbb{k}`, to $`\mathbb{k}`, at $`1`
({forward}`Projectivization.inCoordinates_twistDualEquiv`), so it gives an analytic diffeomorphism
of total spaces ({forward}`Projectivization.twistDualDiffeomorph`).

The tensor product fibres $`\mathcal{O}(a)_x \otimes \mathcal{O}(b)_x` are assumed to carry the
$`\mathbb{k}`-module topology, as for the tensor product bundle in
{module}`TauCeti.Geometry.Manifold.VectorBundle.TensorProduct`; opening the namespace
TauCeti.ModuleTopology provides it.

## Main declarations

* {forward}`Projectivization.twistTensorEquiv`: the fibrewise isomorphism
  $`\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)`.
* {forward}`Projectivization.twistTensorDiffeomorph`: the analytic diffeomorphism of total spaces.
* {forward}`Projectivization.twistDualEquiv`: the fibrewise isomorphism
  $`\mathcal{O}(k)^* \simeq \mathcal{O}(-k)`.
* {forward}`Projectivization.twistDualDiffeomorph`: the analytic diffeomorphism of total spaces.

## References

* P. Griffiths and J. Harris, _Principles of Algebraic Geometry_, Wiley, 1978, Chapter 0, §5
  (transition functions of tensor products and duals of vector bundles).
* Daniel Huybrechts, _Complex Geometry: An Introduction_, Springer, 2005, Section 2.2 (holomorphic
  line bundles by cocycles, and the line bundles $`\mathcal{O}(k)` on projective space).
-/

public noncomputable section

open Bundle Set TauCeti
open scoped Manifold ContDiff LinearAlgebra.Projectivization TensorProduct

namespace Projectivization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ}

section Tensor

variable (a b : ℤ)
  [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
    TopologicalSpace ((twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)]
  [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
    IsModuleTopology 𝕜 ((twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)]

/-- *The fibres of $`\mathcal{O}(a) \otimes \mathcal{O}(b)` and $`\mathcal{O}(a + b)`.* At
{lean}`x`, the tensor product of vectors with coordinates $`c` and $`d` in the frames of the
preferred chart goes to the vector with coordinate $`c \cdot d`
({forward}`Projectivization.twistTensorEquiv_tmul`). -/
def twistTensorEquiv (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    (twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x ≃L[𝕜] (twistCore (a + b)).Fiber x :=
  haveI : IsModuleTopology 𝕜 ((twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber x) :=
    inferInstanceAs (IsModuleTopology 𝕜 𝕜)
  -- The fibres of a vector bundle core are its model fibre `𝕜`, by definition.
  (((LinearEquiv.refl 𝕜 ((twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)).trans
    (TensorProduct.lid 𝕜 𝕜)).trans
      (LinearEquiv.refl 𝕜 ((twistCore (a + b)).Fiber x))).toContinuousLinearEquivOfIsModuleTopology

/-- The isomorphism $`\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)` multiplies
the coordinates in the frames of the preferred chart. -/
@[simp]
theorem twistTensorEquiv_tmul (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (c d : 𝕜) :
    twistTensorEquiv a b x (c ⊗ₜ d) = c * d := by
  simp only [twistTensorEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  -- The two identity equivalences only identify the fibres with `𝕜`.
  exact TensorProduct.lid_tmul d c

/-- The inverse isomorphism $`\mathcal{O}(a + b) \simeq \mathcal{O}(a) \otimes \mathcal{O}(b)` sends
a vector with coordinate {lean}`c` in the frame of the preferred chart to the frame of
$`\mathcal{O}(a)` tensored with the vector of $`\mathcal{O}(b)` with coordinate {lean}`c`. -/
@[simp]
theorem twistTensorEquiv_symm_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (c : 𝕜) :
    (twistTensorEquiv a b x).symm c = (1 : 𝕜) ⊗ₜ c := by
  simp only [twistTensorEquiv, LinearEquiv.symm_toContinuousLinearEquivOfIsModuleTopology,
    LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  exact TensorProduct.lid_symm_apply c

/-- *The tensor law in the trivializations of a chart.* Read in the trivializations at {lean}`x₀`,
the isomorphism $`\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)` again multiplies
the coordinates, since the transition functions of $`\mathcal{O}(a + b)` are the products of those
of $`\mathcal{O}(a)` and $`\mathcal{O}(b)`. -/
theorem trivializationAt_twistTensorEquiv_tmul {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber x₀).baseSet)
    (c d : 𝕜) :
    (trivializationAt 𝕜 (twistCore (a + b)).Fiber x₀ ⟨x, twistTensorEquiv a b x (c ⊗ₜ d)⟩).2 =
      (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) a).Fiber x₀ ⟨x, c⟩).2 *
        (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) b).Fiber x₀ ⟨x, d⟩).2 := by
  have hx' := mem_affineOpen_twistCore_indexAt (𝕜 := 𝕜) (n := n) (a + b) x
  rw [twistCore_trivializationAt_baseSet] at hx
  simp only [twistCore_indexAt] at hx hx'
  simp only [twistTensorEquiv_tmul, twistCore_trivializationAt_apply_snd, twistCore_indexAt,
    twistTransition_add a b hx' hx]
  ring

variable [CompleteSpace 𝕜]

/-- *The tensor law in coordinates.* In the trivializations of
$`\mathcal{O}(a) \otimes \mathcal{O}(b)` and $`\mathcal{O}(a + b)` at {lean}`x₀`, the isomorphism
$`\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)` is the constant map
$`c \otimes d \mapsto c \cdot d` on the model fibres. -/
theorem inCoordinates_twistTensorEquiv {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber x₀).baseSet) :
    ContinuousLinearMap.inCoordinates (ProjectiveTensor 𝕜 𝕜 𝕜)
        (fun y ↦ (twistCore a).Fiber y ⊗[𝕜] (twistCore b).Fiber y) 𝕜 (twistCore (a + b)).Fiber
        x₀ x x₀ x (twistTensorEquiv a b x).toContinuousLinearMap =
      ((ProjectiveTensor.lid 𝕜 𝕜 : ProjectiveTensor 𝕜 𝕜 𝕜 ≃ₗᵢ[𝕜] 𝕜) :
        ProjectiveTensor 𝕜 𝕜 𝕜 →L[𝕜] 𝕜) := by
  have hx₁ : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) a).Fiber x₀).baseSet :=
    (twistCore_trivializationAt_baseSet_eq (a + b) a x₀).subset hx
  have hx₂ : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) b).Fiber x₀).baseSet :=
    (twistCore_trivializationAt_baseSet_eq (a + b) b x₀).subset hx
  ext u v
  rw [inCoordinates_apply_tmul hx₁ hx₂ hx, Trivialization.linearEquivAt_symm_apply,
    Trivialization.linearEquivAt_symm_apply]
  refine (trivializationAt_twistTensorEquiv_tmul a b hx _ _).trans ?_
  rw [Trivialization.apply_mk_symm _ hx₁, Trivialization.apply_mk_symm _ hx₂]
  simp

/-- *The tensor law is analytic.* The fibrewise isomorphisms
$`\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)` form an analytic section of the
Hom bundle; for $`\mathbb{k} = \mathbb{C}` it is holomorphic. -/
theorem contMDiff_twistTensorEquiv :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, ProjectiveTensor 𝕜 𝕜 𝕜 →L[𝕜] 𝕜)) ω
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ TotalSpace.mk' (ProjectiveTensor 𝕜 𝕜 𝕜 →L[𝕜] 𝕜)
        (E := fun y ↦ ((twistCore a).Fiber y ⊗[𝕜] (twistCore b).Fiber y) →L[𝕜]
          (twistCore (a + b)).Fiber y)
        x (twistTensorEquiv a b x).toContinuousLinearMap) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ((ProjectiveTensor.lid 𝕜 𝕜 : ProjectiveTensor 𝕜 𝕜 𝕜 ≃ₗᵢ[𝕜] 𝕜) :
      ProjectiveTensor 𝕜 𝕜 𝕜 →L[𝕜] 𝕜))
    fun _ _ _ hx ↦ inCoordinates_twistTensorEquiv a b hx

/-- *$`\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)`.* The fibrewise isomorphisms
{name}`Projectivization.twistTensorEquiv` form an analytic diffeomorphism from the total space of
$`\mathcal{O}(a) \otimes \mathcal{O}(b)` to that of $`\mathcal{O}(a + b)`, covering the identity of
projective space. For $`\mathbb{k} = \mathbb{C}` it is the holomorphic isomorphism
$`\mathcal{O}(a) \otimes \mathcal{O}(b) \simeq \mathcal{O}(a + b)` of line bundles on
$`\mathbb{C}P^n`. -/
def twistTensorDiffeomorph :
    TotalSpace (ProjectiveTensor 𝕜 𝕜 𝕜)
        (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ (twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)
      ≃ₘ^ω⟮𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, ProjectiveTensor 𝕜 𝕜 𝕜), 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber :=
  bundleDiffeomorphOfHom (twistTensorEquiv a b) (contMDiff_twistTensorEquiv a b)

@[simp]
theorem twistTensorDiffeomorph_apply
    (p : TotalSpace (ProjectiveTensor 𝕜 𝕜 𝕜)
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ (twistCore a).Fiber x ⊗[𝕜] (twistCore b).Fiber x)) :
    twistTensorDiffeomorph a b p = ⟨p.proj, twistTensorEquiv a b p.proj p.snd⟩ :=
  bundleDiffeomorphOfHom_apply _ _ p

@[simp]
theorem twistTensorDiffeomorph_symm_apply
    (p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (a + b)).Fiber) :
    (twistTensorDiffeomorph a b).symm p = ⟨p.proj, (twistTensorEquiv a b p.proj).symm p.snd⟩ :=
  bundleDiffeomorphOfHom_symm_apply _ _ p

end Tensor

/-- *Products of homogeneous sections.* Under the isomorphism
$`\mathcal{O}(d) \otimes \mathcal{O}(e) \simeq \mathcal{O}(d + e)`, the tensor product of the
sections of $`\mathcal{O}(d)` and $`\mathcal{O}(e)` defined by polynomials {lean}`P` and {lean}`Q`
is the section of $`\mathcal{O}(d + e)` defined by $`P \cdot Q`. -/
theorem twistTensorEquiv_homogeneousSection_tmul (d e : ℕ)
    [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
      TopologicalSpace ((twistCore (d : ℤ)).Fiber x ⊗[𝕜] (twistCore (e : ℤ)).Fiber x)]
    [∀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜),
      IsModuleTopology 𝕜 ((twistCore (d : ℤ)).Fiber x ⊗[𝕜] (twistCore (e : ℤ)).Fiber x)]
    (P Q : MvPolynomial (Fin (n + 1)) 𝕜) (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    twistTensorEquiv d e x
        (homogeneousSection (𝕜 := 𝕜) d P x ⊗ₜ homogeneousSection (𝕜 := 𝕜) e Q x) =
      homogeneousSection (d + e) (P * Q) x := by
  rw [twistTensorEquiv_tmul]
  simp only [homogeneousSection_def, twistCore_indexAt, map_mul, pow_add]
  exact div_mul_div_comm (α := 𝕜) _ _ _ _

section Dual

variable (k : ℤ)

/-- *The fibres of $`\mathcal{O}(k)^*` and $`\mathcal{O}(-k)`.* At {lean}`x`, a linear form
$`\varphi` on the fibre of $`\mathcal{O}(k)` goes to the vector of $`\mathcal{O}(-k)` whose
coordinate in the frame of the preferred chart is the value $`\varphi 1` of $`\varphi` on the frame
of $`\mathcal{O}(k)` ({forward}`Projectivization.twistDualEquiv_apply`). -/
def twistDualEquiv (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) :
    ((twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x) ≃L[𝕜]
      (twistCore (-k)).Fiber x :=
  -- The fibres of a vector bundle core and of the trivial bundle are `𝕜`, by definition.
  ((ContinuousLinearEquiv.refl 𝕜
      ((twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x)).trans
    (ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).symm.toContinuousLinearEquiv).trans
      (ContinuousLinearEquiv.refl 𝕜 ((twistCore (-k)).Fiber x))

/-- The isomorphism $`\mathcal{O}(k)^* \simeq \mathcal{O}(-k)` evaluates a linear form at the frame
of the preferred chart. -/
@[simp]
theorem twistDualEquiv_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜))
    (φ : (twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x) :
    twistDualEquiv k x φ = φ (1 : 𝕜) :=
  (rfl)

/-- The inverse isomorphism $`\mathcal{O}(-k) \simeq \mathcal{O}(k)^*` sends a vector with
coordinate {lean}`c` to the linear form multiplying coordinates by {lean}`c`. -/
@[simp]
theorem twistDualEquiv_symm_apply_apply (x : ℙ 𝕜 (Fin (n + 1) → 𝕜)) (c d : 𝕜) :
    (twistDualEquiv k x).symm c d = d * c :=
  (rfl)

/-- *The dual law in the trivializations of a chart.* Read in the trivializations at {lean}`x₀`, the
isomorphism $`\mathcal{O}(k)^* \simeq \mathcal{O}(-k)` evaluates the coordinate expression of a
linear form at $`1`, since the transition functions of $`\mathcal{O}(-k)` are those of
$`\mathcal{O}(k)` in the opposite direction. -/
theorem trivializationAt_twistDualEquiv {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (-k)).Fiber x₀).baseSet)
    (φ : (twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x) :
    (trivializationAt 𝕜 (twistCore (-k)).Fiber x₀ ⟨x, twistDualEquiv k x φ⟩).2 =
      (trivializationAt (𝕜 →L[𝕜] 𝕜)
        (fun y ↦ (twistCore k).Fiber y →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 y) x₀
          ⟨x, φ⟩).2 1 := by
  have hxk : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) k).Fiber x₀).baseSet :=
    (twistCore_trivializationAt_baseSet_eq (-k) k x₀).subset hx
  simp only [twistCore_trivializationAt_apply_snd, twistDualEquiv_apply]
  rw [hom_trivializationAt, Trivialization.continuousLinearMap_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) (e := _) (mem_univ x)]
  -- The preferred charts of `𝒪(-k)` and `𝒪(k)` agree, so this is `twistTransition_neg_swap`.
  have h : twistTransition (-k) ((twistCore (-k)).indexAt x) ((twistCore (-k)).indexAt x₀) x =
      twistTransition k ((twistCore (𝕜 := 𝕜) (n := n) k).indexAt x₀)
        ((twistCore (𝕜 := 𝕜) (n := n) k).indexAt x) x := by
    simp only [twistCore_indexAt, twistTransition_neg_swap]
  -- The trivialization of the trivial bundle is the identity on fibres, and the coordinate change
  -- of `𝒪(k)` is multiplication by its transition function, so both sides agree by linearity of
  -- `φ`. The fibres of `𝒪(k)` and of the trivial bundle are `𝕜` by definition; rewriting under `φ`
  -- would break this identification, so the chain is assembled with `Eq.trans`.
  exact (congrArg (· * φ (1 : 𝕜)) h).trans ((φ.map_smul _ (1 : 𝕜)).symm.trans
    ((congrArg (fun y : 𝕜 ↦ φ y) (twistCore_coordChange_apply k _ _ x 1).symm).trans
      (congrArg (fun L : 𝕜 →L[𝕜] (twistCore k).Fiber x ↦ φ (L 1))
        (VectorBundleCore.trivializationAt_symmL _ hxk).symm)))

/-- *The dual law in coordinates.* In the trivializations of $`\mathcal{O}(k)^*` and
$`\mathcal{O}(-k)` at {lean}`x₀`, the isomorphism $`\mathcal{O}(k)^* \simeq \mathcal{O}(-k)` is the
constant map $`\psi \mapsto \psi 1` on the model fibres. -/
theorem inCoordinates_twistDualEquiv {x₀ x : ℙ 𝕜 (Fin (n + 1) → 𝕜)}
    (hx : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (-k)).Fiber x₀).baseSet) :
    ContinuousLinearMap.inCoordinates (𝕜 →L[𝕜] 𝕜)
        (fun y ↦ (twistCore k).Fiber y →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 y) 𝕜
        (twistCore (-k)).Fiber x₀ x x₀ x (twistDualEquiv k x).toContinuousLinearMap =
      ((ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).symm.toContinuousLinearEquiv :
        (𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜) := by
  have hxk : x ∈ (trivializationAt 𝕜 (twistCore (𝕜 := 𝕜) (n := n) k).Fiber x₀).baseSet :=
    (twistCore_trivializationAt_baseSet_eq (-k) k x₀).subset hx
  have hxd : x ∈ (trivializationAt (𝕜 →L[𝕜] 𝕜)
      (fun y ↦ (twistCore (𝕜 := 𝕜) (n := n) k).Fiber y →L[𝕜]
        Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 y) x₀).baseSet := by
    rw [hom_trivializationAt_baseSet]
    exact ⟨hxk, mem_univ _⟩
  ext ψ
  rw [ContinuousLinearMap.inCoordinates_eq hxd hx]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    Trivialization.symm_continuousLinearEquivAt_eq, Trivialization.coe_continuousLinearEquivAt_eq]
  rw [Trivialization.symmL_apply _ hxd,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) (e := _) hx,
    trivializationAt_twistDualEquiv k hx, Trivialization.apply_mk_symm _ hxd]
  simp

/-- *The dual law is analytic.* The fibrewise isomorphisms
$`\mathcal{O}(k)^* \simeq \mathcal{O}(-k)` form an analytic section of the Hom bundle; for
$`\mathbb{k} = \mathbb{C}` it is holomorphic. -/
theorem contMDiff_twistDualEquiv :
    ContMDiff 𝓘(𝕜, Fin n → 𝕜) (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, (𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜)) ω
      (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦ TotalSpace.mk' ((𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜)
        (E := fun y ↦ ((twistCore k).Fiber y →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 y) →L[𝕜]
          (twistCore (-k)).Fiber y)
        x (twistDualEquiv k x).toContinuousLinearMap) :=
  contMDiff_hom_bundle_of_inCoordinates_eq_const
    (c := fun _ ↦ ((ContinuousLinearMap.toSpanSingletonLIE 𝕜 𝕜).symm.toContinuousLinearEquiv :
      (𝕜 →L[𝕜] 𝕜) →L[𝕜] 𝕜))
    fun _ _ _ hx ↦ inCoordinates_twistDualEquiv k hx

variable [CompleteSpace 𝕜]

/-- *$`\mathcal{O}(k)^* \simeq \mathcal{O}(-k)`.* The fibrewise isomorphisms
{name}`Projectivization.twistDualEquiv` form an analytic diffeomorphism from the total space of the
dual $`\mathcal{O}(k)^*` of $`\mathcal{O}(k)` to that of $`\mathcal{O}(-k)`, covering the identity
of projective space. For $`\mathbb{k} = \mathbb{C}` it is the holomorphic isomorphism
$`\mathcal{O}(k)^* \simeq \mathcal{O}(-k)` of line bundles on $`\mathbb{C}P^n`. -/
def twistDualDiffeomorph :
    TotalSpace (𝕜 →L[𝕜] 𝕜)
        (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦
          (twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x)
      ≃ₘ^ω⟮𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, 𝕜 →L[𝕜] 𝕜), 𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜)⟯
      TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (-k)).Fiber :=
  bundleDiffeomorphOfHom (twistDualEquiv k) (contMDiff_twistDualEquiv k)

@[simp]
theorem twistDualDiffeomorph_apply
    (p : TotalSpace (𝕜 →L[𝕜] 𝕜) (fun x : ℙ 𝕜 (Fin (n + 1) → 𝕜) ↦
      (twistCore k).Fiber x →L[𝕜] Trivial (ℙ 𝕜 (Fin (n + 1) → 𝕜)) 𝕜 x)) :
    twistDualDiffeomorph k p = ⟨p.proj, twistDualEquiv k p.proj p.snd⟩ :=
  bundleDiffeomorphOfHom_apply _ _ p

@[simp]
theorem twistDualDiffeomorph_symm_apply
    (p : TotalSpace 𝕜 (twistCore (𝕜 := 𝕜) (n := n) (-k)).Fiber) :
    (twistDualDiffeomorph k).symm p = ⟨p.proj, (twistDualEquiv k p.proj).symm p.snd⟩ :=
  bundleDiffeomorphOfHom_symm_apply _ _ p

end Dual

end Projectivization
