/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Contact.Jacobi
public import TauCeti.Geometry.Manifold.Distribution.Preserving
import scripts.DocRoles

set_option doc.verso true

/-!
# Contact vector fields of a contact structure

A *contact vector field* of a contact structure $`\xi` is a vector field preserving $`\xi`
($`\operatorname{PreservesDistribution}(I, \xi, X)`): its Lie bracket with every smooth vector field
tangent to $`\xi` is tangent to $`\xi`. This notion involves only the hyperplane field, so it
applies to contact structures that are not cooriented, and are therefore not the kernel of any
global contact form. The contact Hamiltonian vector fields $`X_f` of a chosen contact form are
recovered as the contact vector fields of its kernel, and the Jacobi bracket of functions as the Lie
bracket of contact vector fields, read in the trivialization of the contact line $`TM / \xi` given
by that form.

*A contact vector field is determined by its section of the contact line.* A contact vector field
that is differentiable at $`x` and tangent to $`\xi` near $`x` vanishes at $`x`
({forward}`TauCeti.PreservesDistribution.apply_eq_zero`), since the Levi form
$`L_\xi(u, v) = -[U, V] \bmod \xi` then pairs its value trivially with all of $`\xi x` and is
nondegenerate. Consequently two differentiable contact vector fields with the same class
$`[X x] \in T_x M / \xi x` at every point are equal
({forward}`TauCeti.PreservesDistribution.eq_of_forall_mkQ_eq`); locally, two vector fields
preserving $`\xi` at $`x` whose classes agree near $`x` agree at $`x`
({forward}`TauCeti.PreservesDistributionAt.eq_of_eventually_mkQ_eq`). Together with the closure of
smooth contact vector fields under the Lie bracket
({name}`TauCeti.PreservesDistribution.mlieBracket`), the class of $`[X, Y]` modulo $`\xi` is
therefore a bracket of the sections $`[X]`, $`[Y]` of the contact line that come from smooth contact
vector fields, defined without choosing a contact form or a coorientation.

*Contact forms.* Let $`\alpha` be a one-form vanishing nowhere, with kernel $`\xi = \ker \alpha`. A
vector field $`X` preserves $`\ker \alpha` exactly when $`L_X \alpha` vanishes on $`\ker \alpha` at
every point ({forward}`TauCeti.SmoothForm.preservesDistribution_kerDistribution_iff_mlieDerivForm`),
that is, when $`L_X \alpha` is a multiple of $`\alpha`. When $`\alpha` is a contact form, the
differentiable contact vector fields of $`\ker \alpha` are therefore exactly the contact Hamiltonian
vector fields of their Hamiltonians $`\alpha(X)`:

$`X` preserves $`\ker \alpha` ↔ $`X = X_{\alpha(X)}`

({forward}`TauCeti.SmoothForm.IsContactForm.preservesDistribution_kerDistribution_iff`,
{forward}`TauCeti.SmoothForm.IsContactForm.preservesDistribution_kerDistribution_iff_eq`). In this
trivialization the contact-line bracket is the Jacobi bracket of the Hamiltonians,

$`\alpha([X, Y]) = \{\alpha(X), \alpha(Y)\}_\alpha`

({forward}`TauCeti.SmoothForm.IsContactForm.apply_mlieBracket_eq_jacobiBracket`). Since the left
side is defined by $`\xi` alone, the Jacobi brackets of two contact forms with the same kernel are
related by the multiplier between the forms, as in
{name (scope := "TauCeti.Geometry.Contact.Rescale")}`TauCeti.SmoothForm.IsContactForm.jacobiBracket_of_eq_smul`.

*Local contact forms.* The same identities hold pointwise for a one-form $`\alpha` that defines
$`\xi` only near a point $`x`, as every contact structure has near each point, coorientable or not.
Such an $`\alpha` is a contact form at $`x`
({name}`TauCeti.IsContactDistribution.isContactFormAt_of_eventually_kerDistribution_eq`). If a
vector field $`X`, differentiable at $`x`, preserves $`\xi` at $`x`, then $`L_X \alpha` vanishes on
$`\xi_x` ({forward}`TauCeti.PreservesDistributionAt.mlieDerivForm_apply_eq_zero`), so $`X` satisfies
at $`x` the contact Hamiltonian equation $`\iota_X d\alpha = (R_\alpha f) \alpha - df` of
$`f = \alpha(X)` ({forward}`TauCeti.PreservesDistributionAt.mextDeriv_apply_eq`) and $`X x = X_f(x)`
({forward}`TauCeti.PreservesDistributionAt.apply_eq_contactHamiltonianVectorField`). For two such
vector fields, $`\alpha([X, Y]) = \{\alpha(X), \alpha(Y)\}_\alpha` at $`x`
({forward}`TauCeti.PreservesDistributionAt.apply_mlieBracket_eq_jacobiBracket`).

## Main results

* {forward}`TauCeti.PreservesDistribution.apply_eq_zero`: a contact vector field tangent to a
  contact structure near a point vanishes there;
  {forward}`TauCeti.PreservesDistributionAt.apply_eq_zero` only assumes that the field preserves the
  contact structure at that point.
* {forward}`TauCeti.PreservesDistribution.eq_of_forall_mkQ_eq`: a contact vector field is determined
  by its section of the contact line;
  {forward}`TauCeti.PreservesDistributionAt.eq_of_eventually_mkQ_eq` is the local version at a
  point.
* {forward}`TauCeti.SmoothForm.preservesDistribution_kerDistribution_iff_mlieDerivForm`: $`X`
  preserves $`\ker \alpha` exactly when $`L_X \alpha` vanishes on $`\ker \alpha`.
* {forward}`TauCeti.SmoothForm.IsContactHamiltonianVectorField.preservesDistribution`: contact
  Hamiltonian vector fields are contact vector fields.
* {forward}`TauCeti.SmoothForm.IsContactForm.preservesDistribution_kerDistribution_iff`: for a
  contact form, the contact vector fields of $`\ker \alpha` are the contact Hamiltonian vector
  fields.
* {forward}`TauCeti.SmoothForm.IsContactForm.apply_mlieBracket_eq_jacobiBracket`: the bracket of
  contact vector fields is the Jacobi bracket of their Hamiltonians.
* {forward}`TauCeti.PreservesDistributionAt.apply_eq_contactHamiltonianVectorField`,
  {forward}`TauCeti.PreservesDistributionAt.apply_mlieBracket_eq_jacobiBracket`: at a point, for a
  one-form defining the contact structure near that point, a contact vector field equals the contact
  Hamiltonian vector field of its Hamiltonian, and its bracket with another is the Jacobi bracket of
  their Hamiltonians.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.3 (contact vector fields and contact Hamiltonians).
* P. Libermann, C.-M. Marle, _Symplectic Geometry and Analytical Mechanics_, D. Reidel, 1987,
  Chapter V, Sections 13–14 (infinitesimal automorphisms of a contact structure and the Lie
  algebra of sections of the contact line).
-/

public section

open Filter VectorField
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X Y : Π x : M, TangentSpace I x}

/-! ### Contact vector fields of a contact structure -/

section ContactDistribution

variable [IsManifold I 2 M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}

/-- *A vector field preserving a contact structure at a point and tangent to it there vanishes.* If
a vector field {lean}`X` preserves a smooth contact structure {lean}`D` at {lean}`x`, is
differentiable at {lean}`x` and is tangent to {lean}`D` near {lean}`x`, then {lean}`X x = 0`: the
Levi form of {lean}`D` pairs {lean}`X x` trivially with all of {lean}`D x`. -/
theorem PreservesDistributionAt.apply_eq_zero (hD : IsContactDistribution I ∞ D) {x : M}
    (hX : PreservesDistributionAt I D X x) (hXd : MDiffAt (T% X) x)
    (hXD : ∀ᶠ y in 𝓝 x, X y ∈ D y) : X x = 0 := by
  have hDs := hD.isContMDiffDistribution
  -- The Levi form vanishes on `X x`: test it against a smooth extension of each `v ∈ D x`.
  have hL : distributionLeviForm D x ⟨X x, hXD.self_of_nhds⟩ = 0 := by
    ext v
    obtain ⟨U, hU, hxU, W, hW, hWD, hWx⟩ := hDs.exists_contMDiffOn_apply_eq v
    have hWd : MDiffAt (T% W) x := (hW.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
    rw [show v = ⟨W x, hWD x hxU⟩ from Subtype.ext hWx.symm, LinearMap.zero_apply]
    exact (distributionLeviForm_apply_eq_zero_iff hDs (by simp) hXd hWd hXD
      (eventually_of_mem (hU.mem_nhds hxU) hWD)).2 (preservesDistributionAt_iff.1 hX hU hxU hW hWD)
  have h := (hD.bijective_distributionLeviForm x).injective (hL.trans (map_zero _).symm)
  exact congrArg Subtype.val h

/-- *A vector field preserving a contact structure at a point is determined there by its classes
nearby.* If two vector fields preserve a smooth contact structure {lean}`D` at {lean}`x`, are
differentiable at {lean}`x` and have the same class in the contact line $`T_y M / D y` at every
point $`y` near {lean}`x`, then they agree at {lean}`x`. -/
theorem PreservesDistributionAt.eq_of_eventually_mkQ_eq (hD : IsContactDistribution I ∞ D)
    {x : M} (hX : PreservesDistributionAt I D X x) (hY : PreservesDistributionAt I D Y x)
    (hXd : MDiffAt (T% X) x) (hYd : MDiffAt (T% Y) x)
    (h : ∀ᶠ y in 𝓝 x, (D y).mkQ (X y) = (D y).mkQ (Y y)) : X x = Y x := by
  rw [← sub_eq_zero, ← Pi.sub_apply X]
  exact (hX.sub hY hXd hYd).apply_eq_zero hD (mdifferentiableAt_sub_section hXd hYd)
    (h.mono fun y hy ↦ (Submodule.Quotient.eq _).1 hy)

namespace PreservesDistribution

/-- *A contact vector field tangent to the contact structure vanishes.* If a vector field {lean}`X`
preserves a smooth contact structure {lean}`D`, is differentiable at {lean}`x` and is tangent to
{lean}`D` near {lean}`x`, then {lean}`X x = 0`: the Levi form of {lean}`D` pairs {lean}`X x`
trivially with all of {lean}`D x`. -/
theorem apply_eq_zero (hD : IsContactDistribution I ∞ D) (hX : PreservesDistribution I D X)
    {x : M} (hXd : MDiffAt (T% X) x) (hXD : ∀ᶠ y in 𝓝 x, X y ∈ D y) : X x = 0 :=
  (hX.preservesDistributionAt x).apply_eq_zero hD hXd hXD

/-- *A contact vector field is determined by its section of the contact line.* Two
differentiable vector fields preserving a smooth contact structure {lean}`D`, whose classes in the
contact line $`T_y M / D y` agree at every point $`y`, are equal. -/
theorem eq_of_forall_mkQ_eq (hD : IsContactDistribution I ∞ D) (hX : PreservesDistribution I D X)
    (hY : PreservesDistribution I D Y) (hXd : MDiff (T% X)) (hYd : MDiff (T% Y))
    (h : ∀ y, (D y).mkQ (X y) = (D y).mkQ (Y y)) : X = Y :=
  funext fun y ↦ (hX.preservesDistributionAt y).eq_of_eventually_mkQ_eq hD
    (hY.preservesDistributionAt y) (hXd y) (hYd y) (.of_forall h)

end PreservesDistribution

end ContactDistribution

/-! ### Contact vector fields in a local contact form -/

section LocalForm

variable [IsManifold I ∞ M] {D : Π x : M, Submodule ℝ (TangentSpace I x)}
  {α : SmoothForm I M ℝ 1} {x : M}

open SmoothForm

namespace PreservesDistributionAt

omit [FiniteDimensional ℝ E] in
/-- *The Lie derivative of a local defining form vanishes on the distribution.* If the kernel of
{lean}`α` is the smooth distribution {lean}`D` near {lean}`x` and {lean}`X` preserves {lean}`D` at
{lean}`x`, then $`L_X \alpha` vanishes on {lean}`D x`. -/
theorem mlieDerivForm_apply_eq_zero {k : ℕ} (hD : IsContMDiffDistribution I ∞ k D)
    (hX : PreservesDistributionAt I D X x) (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y)
    {v : TangentSpace I x} (hv : v ∈ D x) : mlieDerivForm X α.val x ![v] = 0 := by
  obtain ⟨U, hU, hxU, W, hW, hWD, hWx⟩ := hD.exists_contMDiffOn_apply_eq (⟨v, hv⟩ : D x)
  have hWx' : W x = v := hWx
  have hWd : MDiffAt (T% W) x := (hW.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  -- `W` is tangent to `ker α` near `x`, so `L_X α (W) = -α([X, W])`, and `[X, W]` lies in
  -- `D x = ker α_x`.
  have hWα : ∀ᶠ y in 𝓝 x, W y ∈ α.kerDistribution y := by
    filter_upwards [hαD, hU.mem_nhds hxU] with y hy hyU
    exact hy ▸ hWD y hyU
  have hbr : mlieBracket I X W x ∈ α.kerDistribution x := by
    rw [hαD.self_of_nhds]
    exact preservesDistributionAt_iff.1 hX hU hxU hW hWD
  rw [← hWx', mlieDerivForm_apply_eq_neg_apply_mlieBracket hWd hWα, mem_kerDistribution.1 hbr,
    neg_zero]

/-- *A contact vector field satisfies the contact Hamiltonian equation of a local contact form.* If
the kernel of {lean}`α` is the smooth contact structure {lean}`D` near {lean}`x` and a vector field
{lean}`X`, differentiable at {lean}`x`, preserves {lean}`D` at {lean}`x`, then
$`\iota_X d\alpha = (R_\alpha f) \alpha - df` at {lean}`x`, where $`f = \alpha(X)`. -/
theorem mextDeriv_apply_eq (hD : IsContactDistribution I ∞ D)
    (hX : PreservesDistributionAt I D X x) (hXd : MDiffAt (T% X) x)
    (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) (w : TangentSpace I x) :
    mextDeriv α.val x ![X x, w] =
      mvfderiv I (fun y ↦ α.val y ![X y]) x (α.reebVectorField x) * α.val x ![w] -
        mvfderiv I (fun y ↦ α.val y ![X y]) x w := by
  have hc := hD.isContactFormAt_of_eventually_kerDistribution_eq (by simp) hαD
  -- Test Cartan's formula `L_X α = ι_X dα + d(α(X))` on the component of `w` in `ker α_x`, where
  -- `L_X α` vanishes; the Reeb component lies in the kernel of `dα_x`.
  set v := w - α.val x ![w] • α.reebVectorField x
  have hv : v ∈ D x := by
    rw [← hαD.self_of_nhds]
    exact sub_smul_reebVectorField_mem_kerDistribution_of_isContactFormAt hc w
  have h := mlieDerivForm_apply_eq_mextDeriv_add (fun _ ↦ rfl) (α.mdifferentiableAt x) hXd v
  rw [hX.mlieDerivForm_apply_eq_zero hD.isContMDiffDistribution hαD hv] at h
  have hR := mextDeriv_reebVectorField_right_of_isContactFormAt hc (X x)
  rw [mextDeriv_eq_bilinFormAt] at hR
  simp only [v, mextDeriv_eq_bilinFormAt, map_sub, map_smul, hR, smul_eq_mul] at h ⊢
  linarith

/-- *A contact vector field is the contact Hamiltonian vector field of its Hamiltonian in a local
contact form.* If the kernel of {lean}`α` is the smooth contact structure {lean}`D` near {lean}`x`
and a vector field {lean}`X`, differentiable at {lean}`x`, preserves {lean}`D` at {lean}`x`, then
$`X x = X_f(x)` for $`f = \alpha(X)`. -/
theorem apply_eq_contactHamiltonianVectorField (hD : IsContactDistribution I ∞ D)
    (hX : PreservesDistributionAt I D X x) (hXd : MDiffAt (T% X) x)
    (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) :
    X x = α.contactHamiltonianVectorField (fun y ↦ α.val y ![X y]) x := by
  have hc := hD.isContactFormAt_of_eventually_kerDistribution_eq (by simp) hαD
  refine (isInvertible_contactFlat_of_isContactFormAt hc).injective ?_
  rw [contactFlat_contactHamiltonianVectorField_of_isContactFormAt hc]
  exact (contactFlat_apply_eq_smul_sub_mvfderiv_iff_of_isContactFormAt hc _ _).2
    ⟨rfl, hX.mextDeriv_apply_eq hD hXd hαD⟩

/-- *The bracket of contact vector fields in a local contact form is the Jacobi bracket.* If the
kernel of {lean}`α` is the smooth contact structure {lean}`D` near {lean}`x` and the vector fields
{lean}`X` and {lean}`Y`, differentiable at {lean}`x`, preserve {lean}`D` at {lean}`x`, then
$`\alpha([X, Y]) = \{\alpha(X), \alpha(Y)\}_\alpha` at {lean}`x`. -/
theorem apply_mlieBracket_eq_jacobiBracket (hD : IsContactDistribution I ∞ D)
    (hX : PreservesDistributionAt I D X x) (hY : PreservesDistributionAt I D Y x)
    (hXd : MDiffAt (T% X) x) (hYd : MDiffAt (T% Y) x)
    (hαD : ∀ᶠ y in 𝓝 x, α.kerDistribution y = D y) :
    α.val x ![mlieBracket I X Y x] =
      α.jacobiBracket (fun y ↦ α.val y ![X y]) (fun y ↦ α.val y ![Y y]) x := by
  -- The invariant formula `dα(X, Y) = X(α(Y)) - Y(α(X)) - α([X, Y])`, with the derivatives of the
  -- Hamiltonians along `X` and `Y` given by the contact Hamiltonian equations at `x`.
  have h := SmoothForm.mextDeriv_apply_one (φ := α) hXd hYd
  have hXY := hX.mextDeriv_apply_eq hD hXd hαD (Y x)
  have hYX := hY.mextDeriv_apply_eq hD hYd hαD (X x)
  rw [jacobiBracket_def, ← hX.apply_eq_contactHamiltonianVectorField hD hXd hαD,
    ← hY.apply_eq_contactHamiltonianVectorField hD hYd hαD]
  rw [mextDeriv_apply_swap α.val x (Y x)] at hYX
  linarith

end PreservesDistributionAt

end LocalForm

/-! ### Kernels of one-forms -/

namespace SmoothForm

variable [IsManifold I ∞ M] {α : SmoothForm I M ℝ 1} {f : M → ℝ}

/-- *A vector field preserves $`\ker \alpha` exactly when $`L_X \alpha` vanishes on $`\ker \alpha`*,
that is, when $`L_X \alpha` is a multiple of {lean}`α`. The one-form {lean}`α` is required to vanish
nowhere, so that $`\ker \alpha` is a smooth hyperplane field; it need not be a contact form. -/
theorem preservesDistribution_kerDistribution_iff_mlieDerivForm (hα : ∀ x, α.val x ≠ 0) :
    PreservesDistribution I α.kerDistribution X ↔
      ∀ x, ∀ v ∈ α.kerDistribution x, mlieDerivForm X α.val x ![v] = 0 := by
  constructor
  · intro hX x v hv
    let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
    exact (hX.preservesDistributionAt x).mlieDerivForm_apply_eq_zero
      (isContMDiffDistribution_kerDistribution (n := ∞) hα) (.of_forall fun _ ↦ rfl) hv
  · refine fun h ↦ preservesDistribution_iff.2 fun U hU V hV hVD x hx ↦ ?_
    have hVd : MDiffAt (T% V) x := (hV.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have hx' := h x (V x) (hVD x hx)
    rw [mlieDerivForm_apply_eq_neg_apply_mlieBracket hVd (eventually_of_mem (hU.mem_nhds hx) hVD),
      neg_eq_zero] at hx'
    exact mem_kerDistribution.2 hx'

omit [FiniteDimensional ℝ E] in
/-- *Contact Hamiltonian vector fields are contact vector fields*: a differentiable contact
Hamiltonian vector field of a one-form {lean}`α` preserves $`\ker \alpha`. -/
theorem IsContactHamiltonianVectorField.preservesDistribution
    (hX : α.IsContactHamiltonianVectorField f X) (hXd : MDiff (T% X)) :
    PreservesDistribution I α.kerDistribution X :=
  preservesDistribution_iff.2 fun _ hU _ hV hVD x hx ↦ hX.mlieBracket_mem_kerDistribution (hXd x)
    ((hV.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    (eventually_of_mem (hU.mem_nhds hx) hVD)

namespace IsContactForm

variable (hα : α.IsContactForm)
include hα

/-- *The contact vector fields of a contact form are its contact Hamiltonian vector fields.* A
differentiable vector field {lean}`X` preserves the contact structure $`\ker \alpha` exactly when it
is a contact Hamiltonian vector field of its Hamiltonian $`\alpha(X)`. -/
theorem preservesDistribution_kerDistribution_iff (hXd : MDiff (T% X)) :
    PreservesDistribution I α.kerDistribution X ↔
      α.IsContactHamiltonianVectorField (fun y ↦ α.val y ![X y]) X := by
  refine ⟨fun hX ↦ hα.isContactHamiltonianVectorField_iff_eq.2 (funext fun x ↦ ?_),
    fun hX ↦ hX.preservesDistribution hXd⟩
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact (hX.preservesDistributionAt x).apply_eq_contactHamiltonianVectorField
    (hα.isContactDistribution_kerDistribution (n := ∞)) (hXd x) (.of_forall fun _ ↦ rfl)

/-- *A contact vector field of a contact form is the contact Hamiltonian vector field of its
Hamiltonian*: a differentiable vector field {lean}`X` preserves $`\ker \alpha` exactly when
$`X = X_{\alpha(X)}`. -/
theorem preservesDistribution_kerDistribution_iff_eq (hXd : MDiff (T% X)) :
    PreservesDistribution I α.kerDistribution X ↔
      X = α.contactHamiltonianVectorField fun y ↦ α.val y ![X y] :=
  (hα.preservesDistribution_kerDistribution_iff hXd).trans hα.isContactHamiltonianVectorField_iff_eq

/-- *The Jacobi bracket is the Lie bracket of contact vector fields.* For differentiable vector
fields {lean}`X` and {lean}`Y` preserving the contact structure $`\ker \alpha`, the bracket
$`[X, Y]` has Hamiltonian the Jacobi bracket of their Hamiltonians:
$`\alpha([X, Y]) = \{\alpha(X), \alpha(Y)\}_\alpha`. -/
theorem apply_mlieBracket_eq_jacobiBracket (hX : PreservesDistribution I α.kerDistribution X)
    (hY : PreservesDistribution I α.kerDistribution Y) (hXd : MDiff (T% X)) (hYd : MDiff (T% Y))
    (x : M) : α.val x ![mlieBracket I X Y x] =
      α.jacobiBracket (fun y ↦ α.val y ![X y]) (fun y ↦ α.val y ![Y y]) x := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  exact (hX.preservesDistributionAt x).apply_mlieBracket_eq_jacobiBracket
    (hα.isContactDistribution_kerDistribution (n := ∞)) (hY.preservesDistributionAt x) (hXd x)
    (hYd x) (.of_forall fun _ ↦ rfl)

end IsContactForm

end SmoothForm

end TauCeti
