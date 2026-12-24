/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
public import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
public import TauCeti.Geometry.Manifold.VectorBundle.FiberScaling
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative Poincaré lemma on the total space of a vector bundle

Let $`V \to B` be a smooth real vector bundle. Fibre scaling $`H : V \times [0, 1] \to V`,
$`(v, t) \mapsto t \cdot v` ({name}`TauCeti.vectorBundleFiberScaling`), is a smooth homotopy from
the retraction $`\rho = 0 \circ \pi` of $`V` onto its zero section to the identity, and it fixes the
zero section at all times. Applying the homotopy operator of the cylinder $`V \times [0, 1]` to
$`H^* \eta` gives the _relative Poincaré operator_ $`P`
({forward}`TauCeti.vectorBundlePoincareHomotopy`)

$`\beta = P \eta = h(H^* \eta)`,
$`\beta(v)(w_1, \ldots, w_k) = \int_0^1 \eta(t \cdot v)(dH\,\partial_t, dH\,w_1, \ldots, dH\,w_k)\,dt`.

Since $`H` is constant in time along the zero section, $`dH\,\partial_t = 0` there, so $`\beta`
vanishes at every point of the zero section as a full ambient tensor, for every form $`\eta`
({forward}`TauCeti.vectorBundlePoincareHomotopy_zeroSection`), even when $`\eta` does not. For a
$`C^1` form $`\eta` of positive degree, the cochain-homotopy identity of the homotopy operator gives

$`d(P \eta) + P(d \eta) = \eta - \rho^* \eta`

({forward}`TauCeti.mextDeriv_vectorBundlePoincareHomotopy_add_vectorBundlePoincareHomotopy_mextDeriv`),
so $`d \beta = \eta - \rho^* \eta` when $`\eta` is closed
({forward}`TauCeti.mextDeriv_vectorBundlePoincareHomotopy`), and $`\rho^* \eta = \pi^*(i^* \eta)`
only depends on the restriction $`i^* \eta` of $`\eta` to the zero section $`i`
({name}`TauCeti.mpullback_zeroSection_comp_proj`). Hence $`d \beta = \eta` as soon as
$`i^* \eta = 0`
({forward}`TauCeti.mextDeriv_vectorBundlePoincareHomotopy_of_mpullback_zeroSection_eq_zero`),
although $`\eta` need not vanish as a full ambient tensor along the zero section. The operator
preserves $`C^r` regularity over a $`C^{r + 1}` bundle
({forward}`TauCeti.IsSmoothForm.vectorBundlePoincareHomotopy`) and is additive on continuous forms
({forward}`TauCeti.vectorBundlePoincareHomotopy_add`). The identities above need only a $`C^2`
bundle.

The transport of these primitives along a diffeomorphism from the total space onto a manifold,
such as a tubular neighbourhood of an embedded submanifold, together with their first jets, is in
{module -checked}`TauCeti.Geometry.Manifold.DifferentialForm.Relative.FirstJet`.

The flat counterpart on an open set stable under scaling the normal coordinate is
{name (scope := "TauCeti.Analysis.Calculus.DifferentialForm.Relative.Basic")}`IsOpen.exists_contDiffOn_relative_primitive`.
The base may have boundary or corners and the coefficient space is any Banach space.

## Main declarations

* {forward}`TauCeti.vectorBundlePoincareHomotopy`: the relative Poincaré operator
  $`\beta = h(H^* \eta)`.
* {forward}`TauCeti.vectorBundlePoincareHomotopy_zeroSection`: $`\beta` vanishes along the zero
  section.
* {forward}`TauCeti.mextDeriv_vectorBundlePoincareHomotopy_add_vectorBundlePoincareHomotopy_mextDeriv`:
  $`d(P \eta) + P(d \eta) = \eta - \rho^* \eta`.
* {forward}`TauCeti.mextDeriv_vectorBundlePoincareHomotopy`: $`d \beta = \eta - \rho^* \eta` for
  closed $`\eta`.

## References

* A. Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, §6.2 (the relative Poincaré lemma by fibre scaling).
* R. Bott and L. W. Tu, _Differential Forms in Algebraic Topology_, GTM 82, §4.
-/

public section

noncomputable section

open Set Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {B FV : Type*} {V : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup FV] [NormedSpace ℝ FV]
  [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace FV V)] [FiberBundle FV V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ### The relative Poincaré operator -/

/-- The *relative Poincaré operator* of a vector bundle: the homotopy operator of the cylinder
$`V \times [0, 1]` applied to the pullback of {lean}`η` by fibre scaling $`H(v, t) = t \cdot v`,

$`\beta(v)(w_1, \ldots, w_k) = \int_0^1 \eta(t \cdot v)(dH\,\partial_t, dH(w_1, 0), \ldots, dH(w_k, 0))\,dt`.

It vanishes along the zero section ({forward}`TauCeti.vectorBundlePoincareHomotopy_zeroSection`),
and for a closed $`C^1` form {lean}`η`, $`d \beta = \eta - \rho^* \eta` with $`\rho` the retraction
onto the zero section ({forward}`TauCeti.mextDeriv_vectorBundlePoincareHomotopy`). -/
def vectorBundlePoincareHomotopy
    (η : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)) :
    RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F k :=
  homotopyOperator
    (mpullback ((IB.prod 𝓘(ℝ, FV)).prod (𝓡∂ 1)) (IB.prod 𝓘(ℝ, FV))
      (vectorBundleFiberScaling FV V) η)

/-- The relative Poincaré operator is the homotopy operator of the pullback by fibre scaling. -/
theorem vectorBundlePoincareHomotopy_def
    (η : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)) :
    vectorBundlePoincareHomotopy η =
      homotopyOperator (mpullback ((IB.prod 𝓘(ℝ, FV)).prod (𝓡∂ 1)) (IB.prod 𝓘(ℝ, FV))
        (vectorBundleFiberScaling FV V) η) :=
  (rfl)

/-- The relative Poincaré operator of the zero form is zero. -/
@[simp]
theorem vectorBundlePoincareHomotopy_zero :
    vectorBundlePoincareHomotopy
      (0 : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)) = 0 := by
  rw [vectorBundlePoincareHomotopy_def, map_zero, homotopyOperator_zero]

/-- The relative Poincaré operator commutes with real scalar multiplication of forms. -/
@[simp]
theorem vectorBundlePoincareHomotopy_smul (c : ℝ)
    (η : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)) :
    vectorBundlePoincareHomotopy (c • η) = c • vectorBundlePoincareHomotopy η := by
  rw [vectorBundlePoincareHomotopy_def, mpullback_smul, homotopyOperator_smul,
    vectorBundlePoincareHomotopy_def]

variable [VectorBundle ℝ FV V]

/-- *The relative Poincaré operator vanishes along the zero section*, as a full ambient tensor,
for every form {lean}`η`: fibre scaling kills the time direction there. -/
@[simp]
theorem vectorBundlePoincareHomotopy_zeroSection
    (η : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)) (b : B) :
    vectorBundlePoincareHomotopy η (zeroSection FV V b) = 0 :=
  homotopyOperator_apply_eq_zero fun t _ ↦ by
    rw [mpullback_apply]
    exact (η _).map_coord_zero 0 (mfderiv_vectorBundleFiberScaling_zeroSection_time b t _)

/-- The relative Poincaré operator is additive on continuous forms, over a $`C^1` vector bundle on a
$`C^1` base. -/
theorem vectorBundlePoincareHomotopy_add [IsManifold IB 1 B] [ContMDiffVectorBundle 1 FV V IB]
    {η₁ η₂ : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)}
    (h₁ : IsSmoothForm (IB.prod 𝓘(ℝ, FV)) 0 η₁) (h₂ : IsSmoothForm (IB.prod 𝓘(ℝ, FV)) 0 η₂) :
    vectorBundlePoincareHomotopy (η₁ + η₂) =
      vectorBundlePoincareHomotopy η₁ + vectorBundlePoincareHomotopy η₂ := by
  rw [vectorBundlePoincareHomotopy_def, map_add,
    homotopyOperator_add (h₁.mpullback contMDiff_vectorBundleFiberScaling)
      (h₂.mpullback contMDiff_vectorBundleFiberScaling)]
  rfl

/-- The relative Poincaré operator preserves $`C^r` regularity of forms, over a $`C^{r + 1}` vector
bundle on a $`C^{r + 1}` base. -/
theorem IsSmoothForm.vectorBundlePoincareHomotopy {r : ℕ∞} [IsManifold IB 1 B]
    [ContMDiffVectorBundle 1 FV V IB] [IsManifold IB (r + 1) B]
    [ContMDiffVectorBundle (r + 1) FV V IB]
    {η : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)}
    (hη : IsSmoothForm (IB.prod 𝓘(ℝ, FV)) r η) :
    IsSmoothForm (IB.prod 𝓘(ℝ, FV)) r (vectorBundlePoincareHomotopy η) := by
  exact IsSmoothForm.homotopyOperator (hη.mpullback contMDiff_vectorBundleFiberScaling)

variable [CompleteSpace F]

/-- *The relative cochain-homotopy identity.* For a $`C^1` form {lean}`η` of positive degree on the
total space of a $`C^2` vector bundle over a $`C^2` base,
$`d \beta + P(d \eta) = \eta - \rho^* \eta`, where $`P` is the relative Poincaré operator,
$`\beta = P \eta`, and $`\rho = 0 \circ \pi` is the retraction onto the zero section. -/
theorem mextDeriv_vectorBundlePoincareHomotopy_add_vectorBundlePoincareHomotopy_mextDeriv
    [IsManifold IB 2 B] [ContMDiffVectorBundle 2 FV V IB]
    {η : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)}
    (hη : IsSmoothForm (IB.prod 𝓘(ℝ, FV)) 1 η) :
    mextDeriv (vectorBundlePoincareHomotopy η) + vectorBundlePoincareHomotopy (mextDeriv η) =
      η - mpullback (IB.prod 𝓘(ℝ, FV)) (IB.prod 𝓘(ℝ, FV))
        (zeroSection FV V ∘ TotalSpace.proj) η := by
  have h := mextDeriv_homotopyOperator_mpullback_add_homotopyOperator_mpullback_mextDeriv
    contMDiff_vectorBundleFiberScaling hη
  have h₁ : (fun v ↦ vectorBundleFiberScaling FV V (v, 1)) = id :=
    funext vectorBundleFiberScaling_one
  have h₀ : (fun v ↦ vectorBundleFiberScaling FV V (v, 0)) = zeroSection FV V ∘ TotalSpace.proj :=
    funext vectorBundleFiberScaling_zero
  rwa [← vectorBundlePoincareHomotopy_def, ← vectorBundlePoincareHomotopy_def, h₁, h₀,
    mpullback_id] at h

/-- *The relative Poincaré identity.* For a closed $`C^1` form {lean}`η` of positive degree on the
total space of a $`C^2` vector bundle over a $`C^2` base, $`d \beta = \eta - \rho^* \eta`, where
$`\beta` is the relative Poincaré operator of {lean}`η` and $`\rho = 0 \circ \pi` is the retraction
onto the zero section. -/
theorem mextDeriv_vectorBundlePoincareHomotopy [IsManifold IB 2 B]
    [ContMDiffVectorBundle 2 FV V IB]
    {η : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)}
    (hη : IsSmoothForm (IB.prod 𝓘(ℝ, FV)) 1 η) (hclosed : mextDeriv η = 0) :
    mextDeriv (vectorBundlePoincareHomotopy η) =
      η - mpullback (IB.prod 𝓘(ℝ, FV)) (IB.prod 𝓘(ℝ, FV))
        (zeroSection FV V ∘ TotalSpace.proj) η := by
  rw [← mextDeriv_vectorBundlePoincareHomotopy_add_vectorBundlePoincareHomotopy_mextDeriv hη,
    hclosed, vectorBundlePoincareHomotopy_zero, add_zero]

/-- *The relative Poincaré lemma on the total space of a vector bundle.* If a closed $`C^1` form
{lean}`η` of positive degree, on the total space of a $`C^2` vector bundle over a $`C^2` base,
restricts to zero on the zero section, then the relative Poincaré operator is a primitive of
{lean}`η`, which vanishes along the zero section as a full ambient tensor. The form {lean}`η` itself
need not vanish as an ambient tensor there. -/
theorem mextDeriv_vectorBundlePoincareHomotopy_of_mpullback_zeroSection_eq_zero
    [IsManifold IB 2 B] [ContMDiffVectorBundle 2 FV V IB]
    {η : RoughForm (IB.prod 𝓘(ℝ, FV)) (TotalSpace FV V) F (k + 1)}
    (hη : IsSmoothForm (IB.prod 𝓘(ℝ, FV)) 1 η) (hclosed : mextDeriv η = 0)
    (hi : mpullback IB (IB.prod 𝓘(ℝ, FV)) (zeroSection FV V) η = 0) :
    mextDeriv (vectorBundlePoincareHomotopy η) = η := by
  rw [mextDeriv_vectorBundlePoincareHomotopy hη hclosed, mpullback_zeroSection_comp_proj, hi,
    map_zero, sub_zero]

end TauCeti
