/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.PoissonBracket
public import TauCeti.Geometry.Symplectic.Manifold.SymplecticMap
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian dynamics under symplectic maps (canonical transformations)

Let $`\varphi : M \to M'` be a symplectic map from a smooth two-form $`\sigma` to a smooth two-form
$`\sigma'` ({name}`TauCeti.SmoothTwoForm.IsSymplecticMap`). At a point $`x` where the differential
$`d\varphi_x` is invertible, the flat map of $`\sigma` is that of $`\sigma'` conjugated by
$`d\varphi_x`, so the inverse flat maps correspond too:
$`d\varphi_x((\sigma^\flat_x)^{-1}(\ell \circ d\varphi_x)) = (\sigma'^\flat_{\varphi(x)})^{-1}(\ell)`
for every covector $`\mathcal{l}`
({forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.mfderiv_inverse_flat_comp`). When one flat map is
not invertible neither is the other, and both inverses are zero, so this needs no nondegeneracy of
either form and holds on any model, Banach or not.

Consequently, with $`X_h = (\sigma'^\flat)^{-1}(dh)`, wherever $`d\varphi_x` is invertible and $`h`
is differentiable at $`\varphi x`:
* $`d\varphi_x(X_{h \circ \varphi}(x)) = X_h(\varphi(x))`
  ({forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.mfderiv_hamiltonianVectorField_comp`);
* $`\{h \circ \varphi, h' \circ \varphi\}(x) = \{h, h'\}(\varphi(x))`
  ({forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.poissonBracket_comp`);
* $`\varphi` carries integral curves of $`X_{h \circ \varphi}` to integral curves of $`X_h`, on any
  set of times
  ({forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.isMIntegralCurveOn_comp_hamiltonianVectorField`),
  near a time
  ({forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.isMIntegralCurveAt_comp_hamiltonianVectorField`)
  and for all times
  ({forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.isMIntegralCurve_comp_hamiltonianVectorField`).

For the equation $`\iota_X \sigma = dh` itself
({name}`TauCeti.SmoothTwoForm.IsHamiltonianVectorField`), which is the meaningful notion for weakly
nondegenerate forms, a differentiable symplectic map with invertible differentials pulls a
Hamiltonian vector field $`V` of $`h`, through {name}`VectorField.mpullback`, back to a Hamiltonian
vector field of $`h \circ \varphi`
({forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.isHamiltonianVectorField_mpullback`).

For a symplectomorphism of nonzero order ({name}`TauCeti.SmoothTwoForm.IsSymplectomorphism`) the
differentiability hypotheses drop: where $`h` is not differentiable neither is $`h \circ \varphi`,
and both differentials vanish. So $`X_{h \circ \varphi} = \varphi^* X_h` and
$`\{h \circ \varphi, h' \circ \varphi\} = \{h, h'\} \circ \varphi` for all functions, and a vector
field is a Hamiltonian vector field of $`h` exactly when its pullback is one of $`h \circ \varphi`.

The finite-dimensional statements of {module}`TauCeti.Geometry.Symplectic.Hamiltonian.Manifold`
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality")}`TauCeti.SmoothTwoForm.IsNondegenerate.mfderiv_hamiltonianVectorField_comp`
and its companions) assume nondegenerate forms and a smooth map; the statements here are their
versions on arbitrary models, for arbitrary forms and maps with invertible differentials, such as
symplectomorphisms and inclusions of open submanifolds.

## Main declarations

* {forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.mfderiv_hamiltonianVectorField_comp` and
  {forward}`TauCeti.SmoothTwoForm.IsSymplectomorphism.hamiltonianVectorField_comp`: naturality of
  Hamiltonian vector fields.
* {forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.poissonBracket_comp` and
  {forward}`TauCeti.SmoothTwoForm.IsSymplectomorphism.poissonBracket_comp`: naturality of Poisson
  brackets.
* {forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.isMIntegralCurveOn_comp_hamiltonianVectorField`
  and
  {forward}`TauCeti.SmoothTwoForm.IsSymplectomorphism.isMIntegralCurveOn_comp_hamiltonianVectorField`,
  with their {name}`IsMIntegralCurveAt` and {name}`IsMIntegralCurve` versions: transport of
  Hamiltonian integral curves.
* {forward}`TauCeti.SmoothTwoForm.IsSymplecticMap.isHamiltonianVectorField_mpullback` and
  {forward}`TauCeti.SmoothTwoForm.IsSymplectomorphism.isHamiltonianVectorField_mpullback_iff`:
  pullback of Hamiltonian vector fields.

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.1.
* R. Abraham, J. E. Marsden, _Foundations of Mechanics_, 2nd ed., Benjamin/Cummings, 1978,
  Section 3.3 (canonical transformations).
* P. R. Chernoff, J. E. Marsden, _Properties of Infinite Dimensional Hamiltonian Systems_,
  Lecture Notes in Mathematics 425, Springer, 1974 (weak and strong nondegeneracy).
-/

public section

noncomputable section

open scoped ContDiff Manifold Topology

namespace TauCeti

namespace SmoothTwoForm

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {σ : SmoothTwoForm I M} {σ' : SmoothTwoForm I' M'} {φ : M → M'}

/-! ### Symplectic maps with invertible differentials -/

namespace IsSymplecticMap

/-- *Inverse flat maps through a symplectic map.* At a point where the differential $`d\varphi_x` of
a symplectic map is invertible,
$`d\varphi_x((\sigma^\flat_x)^{-1}(\ell \circ d\varphi_x)) = (\sigma'^\flat_{\varphi(x)})^{-1}(\ell)`
for every covector {lean}`ℓ` at {lean}`φ x`. No nondegeneracy is assumed: when the flat maps are not
invertible, both inverses are zero. -/
theorem mfderiv_inverse_flat_comp (h : σ.IsSymplecticMap σ' φ) {x : M}
    (hx : (mfderiv I I' φ x).IsInvertible) (ℓ : TangentSpace I' (φ x) →L[ℝ] ℝ) :
    mfderiv I I' φ x ((σ.flat x).inverse (ℓ.comp (mfderiv I I' φ x))) =
      (σ'.flat (φ x)).inverse ℓ := by
  obtain ⟨e, he⟩ := hx
  -- Precomposition with `e` identifies the dual of `T_{φ x} M'` with the dual of `T_x M`, and
  -- conjugates the flat map of `σ'` into that of `σ`.
  let A := e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hflat : σ.flat x =
      (A.symm : _ →L[ℝ] _).comp ((σ'.flat (φ x)).comp (e : _ →L[ℝ] _)) := by
    ext v w
    simp [A, h.flat_apply, ← he]
  have hA : A (ℓ.comp (e : _ →L[ℝ] _)) = ℓ := ContinuousLinearMap.ext fun u ↦ by simp [A]
  rw [hflat, ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv, ← he]
  simp [hA]

/-- *Hamiltonian vector fields through a symplectic map.* Let {lean}`φ` be a symplectic map,
differentiable at {lean}`x` with invertible differential there. For a function {lean}`h`
differentiable at {lean}`φ x`, the differential of {lean}`φ` carries the Hamiltonian vector field of
$`h \circ \varphi` at {lean}`x` to the Hamiltonian vector field of {lean}`h` at {lean}`φ x`. No
nondegeneracy of the forms is assumed. -/
theorem mfderiv_hamiltonianVectorField_comp (h : σ.IsSymplecticMap σ' φ) {x : M}
    (hφ : MDifferentiableAt I I' φ x) (hx : (mfderiv I I' φ x).IsInvertible) {g : M' → ℝ}
    (hg : MDifferentiableAt I' 𝓘(ℝ) g (φ x)) :
    mfderiv I I' φ x (σ.hamiltonianVectorField (g ∘ φ) x) =
      σ'.hamiltonianVectorField g (φ x) := by
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def, mvfderiv_comp x hg hφ]
  exact h.mfderiv_inverse_flat_comp hx _

/-- *Poisson brackets through a symplectic map.* Let {lean}`φ` be a symplectic map, differentiable
at {lean}`x` with invertible differential there. For functions {lean}`g` and {lean}`k`
differentiable at {lean}`φ x`, the Poisson bracket of $`g \circ \varphi` and $`k \circ \varphi` at
{lean}`x` is the Poisson bracket of {lean}`g` and {lean}`k` at {lean}`φ x`. -/
theorem poissonBracket_comp (h : σ.IsSymplecticMap σ' φ) {x : M}
    (hφ : MDifferentiableAt I I' φ x) (hx : (mfderiv I I' φ x).IsInvertible) {g k : M' → ℝ}
    (hg : MDifferentiableAt I' 𝓘(ℝ) g (φ x)) (hk : MDifferentiableAt I' 𝓘(ℝ) k (φ x)) :
    σ.poissonBracket (g ∘ φ) (k ∘ φ) x = σ'.poissonBracket g k (φ x) := by
  rw [poissonBracket_def, poissonBracket_def, ← h.apply x,
    h.mfderiv_hamiltonianVectorField_comp hφ hx hg, h.mfderiv_hamiltonianVectorField_comp hφ hx hk]

/-- *Hamiltonian integral curves on a set of times through a symplectic map.* Let {lean}`φ` be a
symplectic map and {lean}`γ` an integral curve of the Hamiltonian vector field of $`g \circ \varphi`
on a set {lean}`s` of times. If for the times in {lean}`s` the map {lean}`φ` is differentiable at
{lean}`γ t` with invertible differential and {lean}`g` is differentiable at {lean}`φ (γ t)`, then
$`\varphi \circ \gamma` is an integral curve of the Hamiltonian vector field of {lean}`g` on
{lean}`s`. -/
theorem isMIntegralCurveOn_comp_hamiltonianVectorField (h : σ.IsSymplecticMap σ' φ)
    {g : M' → ℝ} {γ : ℝ → M} {s : Set ℝ} (hφ : ∀ t ∈ s, MDifferentiableAt I I' φ (γ t))
    (hx : ∀ t ∈ s, (mfderiv I I' φ (γ t)).IsInvertible)
    (hg : ∀ t ∈ s, MDifferentiableAt I' 𝓘(ℝ) g (φ (γ t)))
    (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (g ∘ φ)) s) :
    IsMIntegralCurveOn (φ ∘ γ) (σ'.hamiltonianVectorField g) s :=
  hγ.map_of_mfderiv_eq hφ
    fun t ht ↦ h.mfderiv_hamiltonianVectorField_comp (hφ t ht) (hx t ht) (hg t ht)

/-- *Local Hamiltonian integral curves through a symplectic map.* Let {lean}`φ` be a symplectic map
and {lean}`γ` a local integral curve at {lean}`t₀` of the Hamiltonian vector field of
$`g \circ \varphi`. If for times near {lean}`t₀` the map {lean}`φ` is differentiable at $`\gamma t`
with invertible differential and {lean}`g` is differentiable at $`\varphi(\gamma(t))`, then
$`\varphi \circ \gamma` is a local integral curve at {lean}`t₀` of the Hamiltonian vector field of
{lean}`g`. -/
theorem isMIntegralCurveAt_comp_hamiltonianVectorField (h : σ.IsSymplecticMap σ' φ)
    {g : M' → ℝ} {γ : ℝ → M} {t₀ : ℝ} (hφ : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt I I' φ (γ t))
    (hx : ∀ᶠ t in 𝓝 t₀, (mfderiv I I' φ (γ t)).IsInvertible)
    (hg : ∀ᶠ t in 𝓝 t₀, MDifferentiableAt I' 𝓘(ℝ) g (φ (γ t)))
    (hγ : IsMIntegralCurveAt γ (σ.hamiltonianVectorField (g ∘ φ)) t₀) :
    IsMIntegralCurveAt (φ ∘ γ) (σ'.hamiltonianVectorField g) t₀ :=
  hγ.map_of_mfderiv_eq hφ <| (hφ.and (hx.and hg)).mono fun _ ht ↦
    h.mfderiv_hamiltonianVectorField_comp ht.1 ht.2.1 ht.2.2

/-- *Hamiltonian integral curves through a symplectic map.* Let {lean}`φ` be a symplectic map and
{lean}`γ` an integral curve of the Hamiltonian vector field of $`g \circ \varphi`. If along
{lean}`γ` the map {lean}`φ` is differentiable with invertible differentials and {lean}`g` is
differentiable at the image points, then $`\varphi \circ \gamma` is an integral curve of the
Hamiltonian vector field of {lean}`g`. -/
theorem isMIntegralCurve_comp_hamiltonianVectorField (h : σ.IsSymplecticMap σ' φ) {g : M' → ℝ}
    {γ : ℝ → M} (hφ : ∀ t, MDifferentiableAt I I' φ (γ t))
    (hx : ∀ t, (mfderiv I I' φ (γ t)).IsInvertible)
    (hg : ∀ t, MDifferentiableAt I' 𝓘(ℝ) g (φ (γ t)))
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (g ∘ φ))) :
    IsMIntegralCurve (φ ∘ γ) (σ'.hamiltonianVectorField g) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact h.isMIntegralCurveOn_comp_hamiltonianVectorField (fun t _ ↦ hφ t) (fun t _ ↦ hx t)
    (fun t _ ↦ hg t) hγ

/-- *Hamiltonian vector fields pull back along symplectic maps.* Let {lean}`φ` be a differentiable
symplectic map whose differentials are all invertible, and {lean}`V` a Hamiltonian vector field of
{lean}`g` for {lean}`σ'`, with {lean}`g` differentiable along {lean}`φ`. Then the pullback of
{lean}`V` along {lean}`φ` is a Hamiltonian vector field of $`g \circ \varphi` for {lean}`σ`. No
nondegeneracy of the forms is assumed. -/
theorem isHamiltonianVectorField_mpullback (h : σ.IsSymplecticMap σ' φ)
    (hφ : MDifferentiable I I' φ) (hx : ∀ x, (mfderiv I I' φ x).IsInvertible) {g : M' → ℝ}
    {V : (y : M') → TangentSpace I' y} (hV : σ'.IsHamiltonianVectorField g V)
    (hg : ∀ x, MDifferentiableAt I' 𝓘(ℝ) g (φ x)) :
    σ.IsHamiltonianVectorField (g ∘ φ) (VectorField.mpullback I I' φ V) :=
  isHamiltonianVectorField_iff.2 fun x w ↦ by
    rw [← h.apply x, VectorField.mpullback_apply, (hx x).self_apply_inverse,
      isHamiltonianVectorField_iff.1 hV, mvfderiv_comp_apply x (hg x) (hφ x)]

end IsSymplecticMap

/-! ### Symplectomorphisms -/

namespace IsSymplectomorphism

variable {n : ℕ∞ω} {φ : M ≃ₘ^n⟮I, I'⟯ M'}

/-- *Hamiltonian vector fields through a symplectomorphism.* The differential of a symplectomorphism
of nonzero order carries the Hamiltonian vector field of $`g \circ \varphi` at {lean}`x` to the
Hamiltonian vector field of {lean}`g` at {lean}`φ x`, for every function {lean}`g`: where {lean}`g`
is not differentiable, neither is $`g \circ \varphi`, and both fields vanish. -/
theorem mfderiv_hamiltonianVectorField_comp (h : σ.IsSymplectomorphism σ' φ) (hn : n ≠ 0)
    (g : M' → ℝ) (x : M) :
    mfderiv I I' φ x (σ.hamiltonianVectorField (g ∘ φ) x) =
      σ'.hamiltonianVectorField g (φ x) := by
  rw [hamiltonianVectorField_def, hamiltonianVectorField_def,
    (φ.isLocalDiffeomorph x).mvfderiv_comp hn]
  exact h.isSymplecticMap.mfderiv_inverse_flat_comp (φ.isInvertible_mfderiv hn (x := x)) _

/-- *The Hamiltonian vector field of a composite with a symplectomorphism* of nonzero order is the
pullback of the Hamiltonian vector field: $`X_{g \circ \varphi} = \varphi^* X_g`, for every function
{lean}`g`. -/
theorem hamiltonianVectorField_comp (h : σ.IsSymplectomorphism σ' φ) (hn : n ≠ 0)
    (g : M' → ℝ) :
    σ.hamiltonianVectorField (g ∘ φ) =
      VectorField.mpullback I I' φ (σ'.hamiltonianVectorField g) :=
  funext fun x ↦ (φ.isInvertible_mfderiv hn (x := x)).injective <| by
    rw [h.mfderiv_hamiltonianVectorField_comp hn, φ.mfderiv_apply_mpullback hn]

/-- *Poisson brackets through a symplectomorphism.* For a symplectomorphism of nonzero order,
$`\{g \circ \varphi, k \circ \varphi\} = \{g, k\} \circ \varphi` for all functions {lean}`g` and
{lean}`k`. -/
theorem poissonBracket_comp (h : σ.IsSymplectomorphism σ' φ) (hn : n ≠ 0) (g k : M' → ℝ)
    (x : M) : σ.poissonBracket (g ∘ φ) (k ∘ φ) x = σ'.poissonBracket g k (φ x) := by
  rw [poissonBracket_def, poissonBracket_def, ← h.isSymplecticMap.apply x,
    h.mfderiv_hamiltonianVectorField_comp hn, h.mfderiv_hamiltonianVectorField_comp hn]

/-- *Hamiltonian integral curves on a set of times through a symplectomorphism.* A symplectomorphism
of nonzero order carries integral curves on a set {lean}`s` of times of the Hamiltonian vector field
of $`g \circ \varphi` to integral curves on {lean}`s` of the Hamiltonian vector field of {lean}`g`,
for every function {lean}`g`. -/
theorem isMIntegralCurveOn_comp_hamiltonianVectorField (h : σ.IsSymplectomorphism σ' φ)
    (hn : n ≠ 0) {g : M' → ℝ} {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ (σ.hamiltonianVectorField (g ∘ φ)) s) :
    IsMIntegralCurveOn (φ ∘ γ) (σ'.hamiltonianVectorField g) s :=
  hγ.map_of_mfderiv_eq (fun t _ ↦ φ.mdifferentiable hn (γ t))
    fun t _ ↦ h.mfderiv_hamiltonianVectorField_comp hn g (γ t)

/-- *Local Hamiltonian integral curves through a symplectomorphism.* A symplectomorphism of nonzero
order carries local integral curves at {lean}`t₀` of the Hamiltonian vector field of
$`g \circ \varphi` to local integral curves at {lean}`t₀` of the Hamiltonian vector field of
{lean}`g`, for every function {lean}`g`. -/
theorem isMIntegralCurveAt_comp_hamiltonianVectorField (h : σ.IsSymplectomorphism σ' φ)
    (hn : n ≠ 0) {g : M' → ℝ} {γ : ℝ → M} {t₀ : ℝ}
    (hγ : IsMIntegralCurveAt γ (σ.hamiltonianVectorField (g ∘ φ)) t₀) :
    IsMIntegralCurveAt (φ ∘ γ) (σ'.hamiltonianVectorField g) t₀ :=
  hγ.map_of_mfderiv_eq (.of_forall fun t ↦ φ.mdifferentiable hn (γ t))
    (.of_forall fun t ↦ h.mfderiv_hamiltonianVectorField_comp hn g (γ t))

/-- *Hamiltonian integral curves through a symplectomorphism.* A symplectomorphism of nonzero order
carries integral curves of the Hamiltonian vector field of $`g \circ \varphi` to integral curves of
the Hamiltonian vector field of {lean}`g`, for every function {lean}`g`. -/
theorem isMIntegralCurve_comp_hamiltonianVectorField (h : σ.IsSymplectomorphism σ' φ)
    (hn : n ≠ 0) {g : M' → ℝ} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (σ.hamiltonianVectorField (g ∘ φ))) :
    IsMIntegralCurve (φ ∘ γ) (σ'.hamiltonianVectorField g) := by
  rw [isMIntegralCurve_iff_isMIntegralCurveOn] at hγ ⊢
  exact h.isMIntegralCurveOn_comp_hamiltonianVectorField hn hγ

/-- *Hamiltonian vector fields through a symplectomorphism.* For a symplectomorphism {lean}`φ` of
nonzero order, the pullback along {lean}`φ` of a vector field {lean}`V` is a Hamiltonian vector
field of $`g \circ \varphi` exactly when {lean}`V` is a Hamiltonian vector field of {lean}`g`, for
every function {lean}`g`. -/
theorem isHamiltonianVectorField_mpullback_iff (h : σ.IsSymplectomorphism σ' φ) (hn : n ≠ 0)
    {g : M' → ℝ} {V : (y : M') → TangentSpace I' y} :
    σ.IsHamiltonianVectorField (g ∘ φ) (VectorField.mpullback I I' φ V) ↔
      σ'.IsHamiltonianVectorField g V := by
  -- Both conditions say `σ'(V (φ x), dφ w) = dg (dφ w)`, and the differentials `dφ` are onto.
  have key : ∀ x (w : TangentSpace I x),
      σ.eval₂ x (VectorField.mpullback I I' φ V x) w =
        σ'.eval₂ (φ x) (V (φ x)) (mfderiv I I' φ x w) := fun x w ↦ by
    rw [← h.isSymplecticMap.apply x, φ.mfderiv_apply_mpullback hn]
  simp only [isHamiltonianVectorField_iff, key,
    fun x ↦ (φ.isLocalDiffeomorph x).mvfderiv_comp hn g, ContinuousLinearMap.comp_apply]
  refine ⟨fun H y u ↦ ?_, fun H x w ↦ H (φ x) _⟩
  obtain ⟨x, rfl⟩ : ∃ x, φ x = y := ⟨φ.symm y, φ.apply_symm_apply y⟩
  obtain ⟨w, rfl⟩ := (φ.isInvertible_mfderiv hn (x := x)).surjective u
  exact H x w

end IsSymplectomorphism

end SmoothTwoForm

end TauCeti
