/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.Symplectic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Symplectic.Manifold.Opens
import scripts.DocRoles

set_option doc.verso true

/-!
# Nearly symmetric almost complex structures on the symmetric power

Let $`\alpha` be a Hausdorff complex curve, such as a Riemann surface $`\Sigma`, and let $`\sigma`
be a two-form on $`\alpha` taming its complex structure $`j`, such as an area form of $`\Sigma`
compatible with its orientation. Away from the diagonals the product form
$`\sigma \oplus \cdots \oplus \sigma` on $`\alpha^n` descends to a two-form
$`\operatorname{symPowerForm}(\sigma, n)` on the unordered tuples without repeated points,
$`\operatorname{nodupSymOpens}(\alpha, n)` ({name}`TauCeti.SmoothTwoForm.symPowerForm`, in
{module}`TauCeti.Geometry.Manifold.SymmetricPower.Symplectic`). The symmetric power
$`\operatorname{Sym} \alpha n` is a complex manifold, whose complex structure is written
$`\operatorname{Sym}^n(j)` below.

*Taming.* $`\operatorname{symPowerForm}(\sigma, n)` tames $`\operatorname{Sym}^n(j)` on
$`\operatorname{nodupSymOpens}(\alpha, n)` ({forward}`TauCeti.SmoothTwoForm.Tames.symPowerForm`).
The quotient map {name}`TauCeti.ofFnNodup` from the tuples of distinct points is a local
diffeomorphism and holomorphic, so its real differential is bijective and complex linear
({name}`TauCeti.mfderiv_ofFnNodup_smul`). A nonzero tangent vector $`v` of the reduced symmetric
power therefore lifts to a nonzero tangent vector $`w = (w_1, \ldots, w_n)` of $`\alpha^n`, with
$`i v` lifting to $`i w`, and the form pairs $`v` with $`i v` to the pairing of $`w` with $`i w` by
the product form, $`\sum_k \sigma(w_k, i w_k) > 0`.

*Near symmetry.* Ozsváth and Szabó count holomorphic discs in $`\operatorname{Sym}^g(\Sigma)` for
almost complex structures $`J` that agree with $`\operatorname{Sym}^g(j)` on an open neighbourhood
$`V` of the diagonal and of the divisors $`\{z\} \times \operatorname{Sym}^{g-1}(\Sigma)` of the
basepoints, and that are tamed by the form induced by the product form on the complement of $`V`,
where that form is defined. Such a $`J` is $`(j, \sigma, V)`-nearly symmetric.
Here {forward_lean}`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric J σ V` records
the two conditions on $`J` for an arbitrary set $`V`. The conditions on $`V` itself (open,
containing the diagonal
$`\operatorname{nodupSymOpens}(\alpha, n)^c` and the basepoint divisors
{forward_lean}`Sym.basepointDivisor z`) are separate hypotheses, for the results that use them.

* $`\operatorname{Sym}^n(j)` is nearly symmetric for every $`V`
  ({forward}`TauCeti.SmoothAlmostComplexStructure.isNearlySymmetric_ofComplexManifold`), by the
  taming above. So nearly symmetric structures exist.
* A nearly symmetric structure is tamed by $`\operatorname{symPowerForm}(\sigma, n)` on all of
  $`\operatorname{nodupSymOpens}(\alpha, n)`, inside $`V` as well
  ({forward}`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric.tames_symPowerForm`), and this
  together with the agreement on $`V` characterizes it
  ({forward}`TauCeti.SmoothAlmostComplexStructure.isNearlySymmetric_iff`). Hence shrinking $`V`
  keeps a structure nearly symmetric
  ({forward}`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric.mono`).
* At a point of a complex manifold sent into $`V`, a map to $`\operatorname{Sym} \alpha n` is
  pseudoholomorphic for a nearly symmetric structure exactly when it is holomorphic there
  ({forward}`TauCeti.SmoothAlmostComplexStructure.IsNearlySymmetric.isPseudoholomorphicAt_iff`).
  When $`V` is an open neighbourhood of the basepoint divisors, curves for a nearly symmetric
  structure are therefore holomorphic near the points where they meet these divisors.

## References

* P. Ozsváth and Z. Szabó, *Holomorphic disks and topological invariants for closed
  three-manifolds*, Ann. of Math. *159* (2004),
  [arXiv:math/0101206](https://arxiv.org/abs/math/0101206), §3 (nearly symmetric almost complex
  structures on $`\operatorname{Sym}^g(\Sigma)`).
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {α : Type*} [TopologicalSpace α] [T2Space α] {n : ℕ}
  [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]

attribute [local instance] symChartedSpace isManifold_symChartedSpace_real

local instance : IsManifold 𝓘(ℝ, ℂ) ∞ α := IsManifold.restrictScalars_of_ne_zero ∞ one_ne_zero ‹_›

local instance : IsManifold 𝓘(ℂ) ∞ α := IsManifold.of_ne_zero ∞ one_ne_zero ‹_›

local instance : IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ (Sym α n) :=
  IsManifold.of_ne_zero ∞ (by simp) isManifold_symChartedSpace

/-- *The complex structure of the symmetric power is tamed by the induced product form.* If a
two-form {lean}`σ` on the complex curve {lean}`α` tames its complex structure, then on the unordered
tuples without repeated points the form {lean}`σ.symPowerForm n` induced by the product form
$`\sigma \oplus \cdots \oplus \sigma` tames the complex structure of {lean}`Sym α n`. -/
theorem SmoothTwoForm.Tames.symPowerForm {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α}
    (hσ : σ.Tames (ofComplexManifold ℂ α)) (n : ℕ) :
    (σ.symPowerForm n).Tames
      ((ofComplexManifold (Fin n → ℂ) (Sym α n)).restrictOpen (nodupSymOpens α n)) := by
  refine SmoothTwoForm.tames_iff.2 fun x v hv ↦ ?_
  -- Lift the point and the tangent vector along the quotient map, a local diffeomorphism.
  obtain ⟨p, rfl⟩ := surjective_ofFnNodup x
  obtain ⟨w, rfl⟩ : ∃ w : Fin n → ℂ, mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin n → ℂ) ofFnNodup p w = v :=
    (isLocalDiffeomorph_ofFnNodup.isInvertible_mfderiv (by simp) p).surjective v
  have hw : w ≠ 0 := by
    rintro rfl
    exact hv (map_zero _)
  have hJ : (ofComplexManifold (Fin n → ℂ) (Sym α n)).restrictOpen (nodupSymOpens α n)
      (ofFnNodup p)
        (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p w) =
      mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p
        (Complex.I • w) := by
    rw [restrictOpen_apply, Manifold.tangentSpaceOpenEquiv_apply,
      Manifold.tangentSpaceOpenEquiv_symm_apply]
    exact (ofComplexManifold_apply (E := Fin n → ℂ) (M := Sym α n) _ _).trans
      (mfderiv_ofFnNodup_smul p Complex.I w).symm
  -- Upstairs the form is the product form, which pairs `w` and `i w` to `∑ k, σ(wₖ, i wₖ)`.
  have hsum : (σ.symPowerForm n).eval₂ (ofFnNodup p)
      (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p w)
      (mfderiv (ModelWithCorners.pi fun _ : Fin n => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin n → ℂ) ofFnNodup p
        (Complex.I • w)) =
        ∑ k, σ.eval₂ ((p : Fin n → α) k) (w k) (Complex.I • w k) := by
    have e := SmoothForm.eval₂_mpullback ofFnNodup contMDiff_ofFnNodup (σ.symPowerForm n) p w
      (Complex.I • w)
    rw [mpullback_ofFnNodup_symPowerForm] at e
    -- On the open set of injective tuples, the restricted product form is the product form.
    exact e.symm.trans <| (SmoothTwoForm.eval₂_mpullback_subtype_val p w (Complex.I • w)).trans
      (SmoothTwoForm.eval₂_pi (fun _ : Fin n ↦ σ) (p : Fin n → α) w (Complex.I • w))
  rw [hJ, hsum]
  -- Every summand is nonnegative, and the one at a nonzero component of `w` is positive.
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ _, ?_⟩
  · simpa using hσ.eval₂_nonneg (p.val j) (w j)
  · simpa using SmoothTwoForm.tames_iff.1 hσ (p.val i) (w i) hi

namespace SmoothAlmostComplexStructure

/-- An almost complex structure {lean}`J` on the symmetric power {lean}`Sym α n` is _nearly
symmetric_ for a two-form {lean}`σ` on {lean}`α` and a set
$`V \subseteq \operatorname{Sym} \alpha n` when it is the complex structure of {lean}`Sym α n` on
{lean}`V` and, at the points without repeated entries outside {lean}`V`, the form
{lean}`σ.symPowerForm n` induced by the product form is positive on every complex line $`(v, J v)`.
-/
structure IsNearlySymmetric (J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ) (Sym α n))
    (σ : SmoothTwoForm 𝓘(ℝ, ℂ) α) (V : Set (Sym α n)) : Prop where
  /-- On {lean}`V`, the structure is the complex structure of the symmetric power. -/
  toEndomorphism_eq : ∀ x ∈ V,
    J.toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x
  /-- Off {lean}`V`, the induced product form tames the structure. -/
  eval₂_symPowerForm_pos : ∀ x : nodupSymOpens α n, (x : Sym α n) ∉ V →
    ∀ v : TangentSpace 𝓘(ℝ, Fin n → ℂ) x, v ≠ 0 →
      0 < (σ.symPowerForm n).eval₂ x v (J.restrictOpen (nodupSymOpens α n) x v)

variable {J : SmoothAlmostComplexStructure 𝓘(ℝ, Fin n → ℂ) (Sym α n)}
  {σ : SmoothTwoForm 𝓘(ℝ, ℂ) α} {V W : Set (Sym α n)}

/-- On {lean}`V`, a nearly symmetric structure is multiplication by $`i`. -/
theorem IsNearlySymmetric.apply_eq (hJ : J.IsNearlySymmetric σ V) {x : Sym α n} (hx : x ∈ V)
    (v : Fin n → ℂ) : J x v = Complex.I • v :=
  (congrArg (fun A ↦ A v) (hJ.toEndomorphism_eq x hx)).trans
    (ofComplexManifold_apply (E := Fin n → ℂ) (M := Sym α n) x v)

/-- *Pseudoholomorphic maps are holomorphic in {lean}`V`.* At a point of a complex manifold sent
into {lean}`V`, a map to the symmetric power is pseudoholomorphic for a nearly symmetric structure
exactly when it is holomorphic there. -/
theorem IsNearlySymmetric.isPseudoholomorphicAt_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ, E) ∞ M] (hJ : J.IsNearlySymmetric σ V) {u : M → Sym α n} {x : M}
    (hx : u x ∈ V) :
    IsPseudoholomorphicAt (ofComplexManifold E M) J u x ↔
      MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) u x := by
  rw [← isPseudoholomorphicAt_ofComplexManifold_iff, isPseudoholomorphicAt_iff_mfderiv,
    isPseudoholomorphicAt_iff_mfderiv]
  simp only [hJ.toEndomorphism_eq (u x) hx]

variable (hσ : σ.Tames (ofComplexManifold ℂ α))
include hσ

/-- *A nearly symmetric structure is tamed by the induced product form.* If {lean}`σ` tames the
complex structure of {lean}`α`, then every structure nearly symmetric for {lean}`σ` is tamed by
{lean}`σ.symPowerForm n` on the whole set of points without repeated entries, inside {lean}`V` as
well. -/
theorem IsNearlySymmetric.tames_symPowerForm (hJ : J.IsNearlySymmetric σ V) :
    (σ.symPowerForm n).Tames (J.restrictOpen (nodupSymOpens α n)) := by
  refine SmoothTwoForm.tames_iff.2 fun x v hv ↦ ?_
  by_cases hx : (x : Sym α n) ∈ V
  · have h : J.restrictOpen (nodupSymOpens α n) x v =
        (ofComplexManifold (Fin n → ℂ) (Sym α n)).restrictOpen (nodupSymOpens α n) x v := by
      simp only [restrictOpen_apply, hJ.toEndomorphism_eq x hx]
    rw [h]
    exact SmoothTwoForm.tames_iff.1 (hσ.symPowerForm n) x v hv
  · exact hJ.eval₂_symPowerForm_pos x hx v hv

/-- *The complex structure of the symmetric power is nearly symmetric.* If {lean}`σ` tames the
complex structure of {lean}`α`, then the complex structure of {lean}`Sym α n` is nearly symmetric
for {lean}`σ` and every set {lean}`V`. -/
theorem isNearlySymmetric_ofComplexManifold (V : Set (Sym α n)) :
    (ofComplexManifold (Fin n → ℂ) (Sym α n)).IsNearlySymmetric σ V where
  toEndomorphism_eq _ _ := rfl
  eval₂_symPowerForm_pos x _ v hv := SmoothTwoForm.tames_iff.1 (hσ.symPowerForm n) x v hv

/-- Given that {lean}`σ` tames the complex structure of {lean}`α`, a structure is nearly symmetric
for {lean}`σ` and {lean}`V` exactly when it is the complex structure of {lean}`Sym α n` on {lean}`V`
and is tamed by {lean}`σ.symPowerForm n` on the points without repeated entries. -/
theorem isNearlySymmetric_iff :
    J.IsNearlySymmetric σ V ↔
      (∀ x ∈ V, J.toEndomorphism x = (ofComplexManifold (Fin n → ℂ) (Sym α n)).toEndomorphism x) ∧
        (σ.symPowerForm n).Tames (J.restrictOpen (nodupSymOpens α n)) :=
  ⟨fun hJ ↦ ⟨hJ.toEndomorphism_eq, hJ.tames_symPowerForm hσ⟩,
    fun h ↦ ⟨h.1, fun x _ v hv ↦ SmoothTwoForm.tames_iff.1 h.2 x v hv⟩⟩

/-- Shrinking {lean}`V` preserves near symmetry, when {lean}`σ` tames the complex structure of
{lean}`α`. -/
theorem IsNearlySymmetric.mono (hJ : J.IsNearlySymmetric σ V) (hWV : W ⊆ V) :
    J.IsNearlySymmetric σ W :=
  (isNearlySymmetric_iff hσ).2
    ⟨fun x hx ↦ hJ.toEndomorphism_eq x (hWV hx), hJ.tames_symPowerForm hσ⟩

end SmoothAlmostComplexStructure

end TauCeti
