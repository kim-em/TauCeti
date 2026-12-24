/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.SingularPoint
public import TauCeti.Geometry.Symplectic.Hamiltonian.Williamson.Classification
import TauCeti.Analysis.Calculus.FDeriv.Comp
import scripts.DocRoles

set_option doc.verso true

/-!
# The Williamson type of a nondegenerate singular point

Let $`F : E \to G` be a $`C^2` map on a finite-dimensional symplectic vector space $`(E, \omega)`,
the local model of an integrable system near a point $`x`, and write $`U = \ker dF_x`. The point
$`x` is nondegenerate ({name}`TauCeti.SymplecticForm.IsNondegeneratePoint`) when the Hessians at
$`x` of the critical functions $`\mathcal{l} \circ F` descend to the transversal space
$`U / (U \cap U^{\omega})` and form a nondegenerate family there. By Williamson's classification,
this family has a *Williamson type* $`(k_e, k_h, k_f)`
({name}`TauCeti.SymplecticForm.HasWilliamsonType`): in suitable linear symplectic coordinates on the
transversal space its span is spanned by $`k_e` elliptic blocks $`(x_k^2 + y_k^2) / 2`, $`k_h`
hyperbolic blocks $`x_k y_k` and $`k_f` focus-focus pairs. This file defines the type of the point
as the type of this family ({forward}`TauCeti.SymplecticForm.HasWilliamsonTypeAt`, applied to
$`\omega`, $`F`, $`x`, $`k_e`, $`k_h` and $`k_f`), and proves:

* every nondegenerate point has a Williamson type
  ({forward}`TauCeti.SymplecticForm.IsNondegeneratePoint.exists_hasWilliamsonTypeAt`), and a point
  with a type is nondegenerate
  ({forward}`TauCeti.SymplecticForm.HasWilliamsonTypeAt.isNondegeneratePoint`);
* the type is unique ({forward}`TauCeti.SymplecticForm.HasWilliamsonTypeAt.unique`), and depends
  only on the germ of $`F` at $`x`
  ({forward}`TauCeti.SymplecticForm.HasWilliamsonTypeAt.congr_of_eventuallyEq`);
* if the functions $`\mathcal{l} \circ F` Poisson-commute at $`x`, $`\dim E = 2n` and $`dF_x` has
  rank $`r`, then $`k_e + k_h + 2 k_f = n - r`
  ({forward}`TauCeti.SymplecticForm.HasWilliamsonTypeAt.two_mul_add_add_add_finrank_range_eq_finrank`);
* the type does not depend on the choice of coordinates on the target: it is unchanged when $`F` is
  composed with a $`C^2` map $`g` whose differential at $`F(x)` has a continuous linear left inverse
  ({forward}`TauCeti.SymplecticForm.hasWilliamsonTypeAt_comp_iff`), and in particular with a
  continuous linear equivalence $`A`
  ({forward}`TauCeti.SymplecticForm.hasWilliamsonTypeAt_continuousLinearEquiv_comp_iff`), for
  instance the matrix $`A \in \operatorname{GL}(n, \mathbb{R})` that makes the first $`r` components
  of $`A \circ F` independent at $`x` and the others critical;
* at a critical point the transversal space is $`E` itself, and the type of the point is the type of
  the family of Hessians of the functions $`\mathcal{l} \circ F` on $`E`
  ({forward}`TauCeti.SymplecticForm.hasWilliamsonTypeAt_iff_of_fderiv_eq_zero`), with
  $`k_e + k_h + 2 k_f = n`
  ({forward}`TauCeti.SymplecticForm.HasWilliamsonTypeAt.two_mul_add_add_eq_finrank_of_fderiv_eq_zero`);
  for a quadratic form $`Q`, it is the type of the line of $`Q`
  ({forward}`TauCeti.SymplecticForm.hasWilliamsonTypeAt_quadraticForm_iff`);
* the type does not depend on the choice of symplectic coordinates on the source either: if
  $`\varphi : E' \to E` is $`C^2` at $`y` and its differential there is a linear symplectomorphism,
  for instance a canonical transformation, then $`y` has type $`(k_e, k_h, k_f)` for
  $`F \circ \varphi` exactly when $`\varphi y` has this type for $`F`
  ({forward}`TauCeti.SymplecticForm.hasWilliamsonTypeAt_comp_right_iff_of_isSymplectomorphism`).

The type is a property of the differential $`dF_x` and of the Hessians of the functions
$`\mathcal{l} \circ F` alone. This unbundled content
({forward}`TauCeti.SymplecticForm.HasTransversalWilliamsonType`, applied to $`\omega`, a linear map
$`T`, a family $`Q` of quadratic forms and $`k_e`, $`k_h`, $`k_f`) is shared with the Williamson
type of a point of a map on a symplectic manifold
({name (scope := "TauCeti.Geometry.Symplectic.Hamiltonian.SingularPoint.Manifold")}`TauCeti.SmoothTwoForm.IsNondegenerate.HasWilliamsonTypeAt`),
and it is transported along linear symplectomorphisms
({forward}`TauCeti.SymplecticForm.hasTransversalWilliamsonType_comp_iff`): a linear
symplectomorphism $`e` carries $`\ker (T \circ e)` onto $`\ker T` and induces a symplectomorphism of
the reduced spaces through which the reduced forms correspond, and the Williamson type of a family
is invariant under symplectomorphisms ({name}`TauCeti.SymplecticForm.hasWilliamsonType_comp_iff`).

## Main definitions

* {forward}`TauCeti.SymplecticForm.HasTransversalWilliamsonType` (applied to
  $`\omega`, $`T`, $`Q`, $`k_e`, $`k_h` and $`k_f`): the forms
  $`Q \mathcal{l}` with $`\mathcal{l} \circ T = 0` descend to the reduced space of $`\ker T` and
  have Williamson type $`(k_e, k_h, k_f)` there.
* {forward}`TauCeti.SymplecticForm.HasWilliamsonTypeAt` (applied to $`\omega`, $`F`, $`x`,
  $`k_e`, $`k_h` and $`k_f`): $`x` is a nondegenerate point of
  $`F` with $`k_e` elliptic, $`k_h` hyperbolic and $`k_f` focus-focus components.

## References

* E. Miranda and N. T. Zung, *Equivariant normal form for nondegenerate singular orbits of
  integrable Hamiltonian systems*, Annales scientifiques de l'École Normale Supérieure 37 (2004),
  819–839, Sections 2.1–2.3.
* A. V. Bolsinov and A. T. Fomenko, *Integrable Hamiltonian Systems: Geometry, Topology,
  Classification*, Chapman & Hall/CRC, 2004, Chapter 1.
-/

public section

noncomputable section

open Module
open scoped Topology

namespace TauCeti.SymplecticForm

/-! ### The Williamson type of transversal data -/

section Transversal

variable {V V' G : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [FiniteDimensional ℝ V] [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V']
  [FiniteDimensional ℝ V'] [NormedAddCommGroup G] [NormedSpace ℝ G] {kₑ kₕ k_f : ℕ}

/-- The common content of the linear and the manifold notion of the Williamson type of a point, for
the differential {lean}`T` of the map and the Hessians $`Q \mathcal{l}` of the functions
$`\mathcal{l} \circ F`: $`(T, Q)` is transversally nondegenerate, and the forms $`Q \mathcal{l}`
with $`\mathcal{l} \circ T = 0`, descended to the reduced space of $`\ker T`, have Williamson type
$`(k_e, k_h, k_f)`. -/
def HasTransversalWilliamsonType (ω₁ : SymplecticForm V) (T : V →L[ℝ] G)
    (Q : (G →L[ℝ] ℝ) → QuadraticForm ℝ V) (kₑ kₕ k_f : ℕ) : Prop :=
  ∃ h : IsTransversallyNondegenerate ω₁ T Q,
    (ω₁.reduction T.ker).HasWilliamsonType
      (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp T = 0} ↦
        ω₁.reducedQuadraticForm _ (Q ℓ.val) (h.polar_eq_zero ℓ.val ℓ.property)) kₑ kₕ k_f

/-- Unfolding {name}`HasTransversalWilliamsonType`. -/
theorem hasTransversalWilliamsonType_iff {ω₁ : SymplecticForm V} {T : V →L[ℝ] G}
    {Q : (G →L[ℝ] ℝ) → QuadraticForm ℝ V} :
    HasTransversalWilliamsonType ω₁ T Q kₑ kₕ k_f ↔ ∃ h : IsTransversallyNondegenerate ω₁ T Q,
      (ω₁.reduction T.ker).HasWilliamsonType
        (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp T = 0} ↦
          ω₁.reducedQuadraticForm _ (Q ℓ.val) (h.polar_eq_zero ℓ.val ℓ.property)) kₑ kₕ k_f :=
  Iff.rfl

/-- Transversal data with a Williamson type are transversally nondegenerate. -/
theorem HasTransversalWilliamsonType.isTransversallyNondegenerate {ω₁ : SymplecticForm V}
    {T : V →L[ℝ] G} {Q : (G →L[ℝ] ℝ) → QuadraticForm ℝ V}
    (h : HasTransversalWilliamsonType ω₁ T Q kₑ kₕ k_f) : IsTransversallyNondegenerate ω₁ T Q :=
  h.1

/-- *Transport of the transversal Williamson type along a linear symplectomorphism.* Let
$`e : V \simeq V'` carry {lean}`ω₁` to {lean}`ω₂` and let $`T : V' \to G` be linear. If the forms
$`Q' \mathcal{l}` on {lean}`V` are the pullbacks along {lean}`e` of the forms $`Q \mathcal{l}` on
{lean}`V'` whenever $`\mathcal{l} \circ T = 0`, then $`(T \circ e, Q')` has Williamson type
$`(k_e, k_h, k_f)` for {lean}`ω₁` exactly when $`(T, Q)` has this type for {lean}`ω₂`: {lean}`e`
induces a symplectomorphism of the reduced spaces of $`\ker (T \circ e)` and $`\ker T` through which
the reduced forms correspond. -/
theorem hasTransversalWilliamsonType_comp_iff {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm V'}
    (e : V ≃L[ℝ] V') (he : IsSymplectomorphism ω₁ ω₂ e.toLinearEquiv) (T : V' →L[ℝ] G)
    {Q : (G →L[ℝ] ℝ) → QuadraticForm ℝ V'} {Q' : (G →L[ℝ] ℝ) → QuadraticForm ℝ V}
    (hQ : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp T = 0 → Q' ℓ = (Q ℓ).comp (e.toLinearEquiv : V →ₗ[ℝ] V')) :
    HasTransversalWilliamsonType ω₁ (T.comp (e : V →L[ℝ] V')) Q' kₑ kₕ k_f ↔
      HasTransversalWilliamsonType ω₂ T Q kₑ kₕ k_f := by
  have hnd := isTransversallyNondegenerate_comp_iff e he T hQ
  -- Once both families descend, they agree up to a symplectomorphism of the reduced spaces.
  have key (h' : IsTransversallyNondegenerate ω₁ (T.comp (e : V →L[ℝ] V')) Q')
      (h : IsTransversallyNondegenerate ω₂ T Q) :
      (ω₁.reduction (T.comp (e : V →L[ℝ] V')).ker).HasWilliamsonType
          (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (T.comp (e : V →L[ℝ] V')) = 0} ↦
            ω₁.reducedQuadraticForm _ (Q' ℓ.val) (h'.polar_eq_zero ℓ.val ℓ.property))
          kₑ kₕ k_f ↔
        (ω₂.reduction T.ker).HasWilliamsonType
          (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp T = 0} ↦
            ω₂.reducedQuadraticForm _ (Q ℓ.val) (h.polar_eq_zero ℓ.val ℓ.property)) kₑ kₕ k_f := by
    obtain ⟨c, hc, hr⟩ := exists_isSymplectomorphism_range_reducedQuadraticForm_eq e he T hQ
      h.polar_eq_zero h'.polar_eq_zero
    rw [← hasWilliamsonType_comp_iff hc]
    exact hasWilliamsonType_iff_of_span_eq (congrArg _ hr)
  exact ⟨fun ⟨h', ht⟩ ↦ ⟨hnd.1 h', (key h' (hnd.1 h')).1 ht⟩,
    fun ⟨h, ht⟩ ↦ ⟨hnd.2 h, (key (hnd.2 h) h).2 ht⟩⟩

end Transversal

/-! ### The Williamson type of a point -/

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {kₑ kₕ k_f : ℕ}

variable (ω : SymplecticForm E) in
/-- A point {lean}`x` has *Williamson type* $`(k_e, k_h, k_f)` for a $`C^2` map $`F : E \to G` on a
symplectic vector space $`(E, \omega)` when it is a nondegenerate point of {lean}`F` and the family
of transversal Hessians, the Hessians at {lean}`x` of the critical functions $`\mathcal{l} \circ F`
descended to the transversal space $`U / (U \cap U^{\omega})`, $`U = \ker dF_x`, has Williamson type
$`(k_e, k_h, k_f)`: in suitable Darboux coordinates of the transversal space it spans the same space
as {lean}`kₑ` elliptic blocks, {lean}`kₕ` hyperbolic blocks and {lean}`k_f` focus-focus pairs. -/
def HasWilliamsonTypeAt (F : E → G) (x : E) (kₑ kₕ k_f : ℕ) : Prop :=
  ∃ h : ω.IsNondegeneratePoint F x,
    (ω.reduction (fderiv ℝ F x).ker).HasWilliamsonType
      (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
        ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ.val ∘ F) x)
          (h.polar_hessianQuadraticForm_eq_zero ℓ.val ℓ.property)) kₑ kₕ k_f

variable {ω : SymplecticForm E} {F : E → G} {x : E}

/-- Unfolding {name}`HasWilliamsonTypeAt`. -/
theorem hasWilliamsonTypeAt_iff :
    ω.HasWilliamsonTypeAt F x kₑ kₕ k_f ↔ ∃ h : ω.IsNondegeneratePoint F x,
      (ω.reduction (fderiv ℝ F x).ker).HasWilliamsonType
        (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
          ω.reducedQuadraticForm _ (hessianQuadraticForm (ℓ.val ∘ F) x)
            (h.polar_hessianQuadraticForm_eq_zero ℓ.val ℓ.property)) kₑ kₕ k_f :=
  Iff.rfl

/-- A point with a Williamson type is a nondegenerate point. -/
theorem HasWilliamsonTypeAt.isNondegeneratePoint (h : ω.HasWilliamsonTypeAt F x kₑ kₕ k_f) :
    ω.IsNondegeneratePoint F x :=
  h.1

/-- *Existence of the Williamson type of a nondegenerate point.* Every nondegenerate point of
{lean}`F` has a Williamson type: by Williamson's classification on the transversal space, its
transversal Hessians span the same space as elliptic, hyperbolic and focus-focus blocks. -/
theorem IsNondegeneratePoint.exists_hasWilliamsonTypeAt (h : ω.IsNondegeneratePoint F x) :
    ∃ kₑ kₕ k_f, ω.HasWilliamsonTypeAt F x kₑ kₕ k_f :=
  let ⟨kₑ, kₕ, k_f, ht⟩ := h.isNondegenerateQuadraticFamily.exists_hasWilliamsonType
  ⟨kₑ, kₕ, k_f, h, ht⟩

/-- A point is nondegenerate exactly when it has a Williamson type. -/
theorem isNondegeneratePoint_iff_exists_hasWilliamsonTypeAt :
    ω.IsNondegeneratePoint F x ↔ ∃ kₑ kₕ k_f, ω.HasWilliamsonTypeAt F x kₑ kₕ k_f :=
  ⟨IsNondegeneratePoint.exists_hasWilliamsonTypeAt,
    fun ⟨_, _, _, h⟩ ↦ h.isNondegeneratePoint⟩

/-- *Uniqueness of the Williamson type of a point.* The numbers of elliptic, hyperbolic and
focus-focus components of a nondegenerate point are well defined. -/
theorem HasWilliamsonTypeAt.unique {kₑ' kₕ' k_f' : ℕ} (h : ω.HasWilliamsonTypeAt F x kₑ kₕ k_f)
    (h' : ω.HasWilliamsonTypeAt F x kₑ' kₕ' k_f') : kₑ = kₑ' ∧ kₕ = kₕ' ∧ k_f = k_f' :=
  h.2.unique h'.2

/-- *The Williamson type and the rank.* If the functions $`\mathcal{l} \circ F` Poisson-commute at
{lean}`x`, a point of Williamson type $`(k_e, k_h, k_f)` at which $`dF_x` has rank $`r` on a space
of dimension $`2n` satisfies $`k_e + k_h + 2 k_f = n - r`: the transversal space has dimension
$`2(n - r)`. -/
theorem HasWilliamsonTypeAt.two_mul_add_add_add_finrank_range_eq_finrank
    (h : ω.HasWilliamsonTypeAt F x kₑ kₕ k_f)
    (hcomm : ∀ ℓ ℓ' : G →L[ℝ] ℝ, ω.poissonBracket (ℓ ∘ F) (ℓ' ∘ F) x = 0) :
    2 * (kₑ + kₕ + 2 * k_f + finrank ℝ (fderiv ℝ F x).range) = finrank ℝ E := by
  have hd := ω.finrank_reducedSpace_ker_fderiv
    (h.isNondegeneratePoint.contDiffAt.differentiableAt two_ne_zero) hcomm
  have ht := h.2.two_mul_add_add_eq_finrank
  omega

/-- *Williamson types of critical points.* At a critical point of {lean}`F`, {lean}`x` has
Williamson type $`(k_e, k_h, k_f)` exactly when it is a nondegenerate rank-zero point and the
Hessians of the functions $`\mathcal{l} \circ F`, on the whole space {lean}`E`, form a family of
Williamson type $`(k_e, k_h, k_f)`. -/
theorem hasWilliamsonTypeAt_iff_of_fderiv_eq_zero (h0 : fderiv ℝ F x = 0) :
    ω.HasWilliamsonTypeAt F x kₑ kₕ k_f ↔ ω.IsNondegenerateRankZeroPoint F x ∧
      ω.HasWilliamsonType (fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ F) x) kₑ kₕ k_f := by
  have hker : (fderiv ℝ F x).ker = ⊤ := by
    rw [h0]
    exact LinearMap.ker_zero
  have key (hx : ω.IsNondegeneratePoint F x) :=
    (hasWilliamsonType_reduction_iff_of_eq_top (kₑ := kₑ) (kₕ := kₕ) (k_f := k_f) hker _
      fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
        hx.polar_hessianQuadraticForm_eq_zero ℓ.val ℓ.property).trans
      (hasWilliamsonType_iff_of_span_eq (span_range_hessianQuadraticForm_of_fderiv_eq_zero h0))
  have hnd := isNondegeneratePoint_iff_isNondegenerateRankZeroPoint (ω := ω) h0
  exact ⟨fun ⟨hx, ht⟩ ↦ ⟨hnd.1 hx, (key hx).1 ht⟩,
    fun ⟨hx, ht⟩ ↦ ⟨hnd.2 hx, (key (hnd.2 hx)).2 ht⟩⟩

/-- *Quadratic forms.* A critical point {lean}`x` of a quadratic form {lean}`Q` has Williamson type
$`(k_e, k_h, k_f)` for {lean}`Q` exactly when the line of {lean}`Q` is a nondegenerate family of
this type. -/
theorem hasWilliamsonTypeAt_quadraticForm_iff {Q : QuadraticForm ℝ E} (h : fderiv ℝ Q x = 0) :
    ω.HasWilliamsonTypeAt Q x kₑ kₕ k_f ↔ ω.IsNondegenerateQuadraticFamily (fun _ : Unit ↦ Q) ∧
      ω.HasWilliamsonType (fun _ : Unit ↦ Q) kₑ kₕ k_f := by
  rw [hasWilliamsonTypeAt_iff_of_fderiv_eq_zero h,
    ← isNondegeneratePoint_iff_isNondegenerateRankZeroPoint h,
    isNondegeneratePoint_quadraticForm_iff h,
    hasWilliamsonType_iff_of_span_eq (span_range_hessianQuadraticForm_comp_quadraticForm Q x)]

/-- *The Williamson type of a critical point fills the dimension.* At a critical point of
Williamson type $`(k_e, k_h, k_f)` on a space of dimension $`2n`, $`k_e + k_h + 2 k_f = n`. -/
theorem HasWilliamsonTypeAt.two_mul_add_add_eq_finrank_of_fderiv_eq_zero
    (h : ω.HasWilliamsonTypeAt F x kₑ kₕ k_f) (h0 : fderiv ℝ F x = 0) :
    2 * (kₑ + kₕ + 2 * k_f) = finrank ℝ E :=
  ((hasWilliamsonTypeAt_iff_of_fderiv_eq_zero h0).1 h).2.two_mul_add_add_eq_finrank

/-- Unbundled form of {name}`HasWilliamsonTypeAt`, with the kernel of $`dF_x` replaced by any
{lean}`U` equal to it. -/
private theorem hasWilliamsonTypeAt_iff_of_ker_eq {U : Submodule ℝ E}
    (hU : (fderiv ℝ F x).ker = U) :
    ω.HasWilliamsonTypeAt F x kₑ kₕ k_f ↔ ω.IsNondegeneratePoint F x ∧
      ∃ hQ : ∀ ℓ : G →L[ℝ] ℝ, ℓ.comp (fderiv ℝ F x) = 0 → ∀ w ∈ U ⊓ ω.orthogonal U, ∀ u ∈ U,
          QuadraticMap.polar (hessianQuadraticForm (ℓ ∘ F) x) w u = 0,
        (ω.reduction U).HasWilliamsonType
          (fun ℓ : {ℓ : G →L[ℝ] ℝ // ℓ.comp (fderiv ℝ F x) = 0} ↦
            ω.reducedQuadraticForm U _ (hQ ℓ.val ℓ.property)) kₑ kₕ k_f := by
  subst hU
  exact ⟨fun ⟨h, ht⟩ ↦ ⟨h, h.polar_hessianQuadraticForm_eq_zero, ht⟩, fun ⟨h, _, ht⟩ ↦ ⟨h, ht⟩⟩

/-- Unbundled form of {name}`HasWilliamsonTypeAt`, with the derivative $`dF_x` replaced by any
{lean}`T` equal to it: {lean}`F` is $`C^2` at {lean}`x` and $`(T, Q)` has Williamson type
$`(k_e, k_h, k_f)` for the Hessians $`Q \mathcal{l}` of the functions $`\mathcal{l} \circ F`. -/
theorem hasWilliamsonTypeAt_iff_of_fderiv_eq {T : E →L[ℝ] G} (hT : fderiv ℝ F x = T) :
    ω.HasWilliamsonTypeAt F x kₑ kₕ k_f ↔ ContDiffAt ℝ 2 F x ∧
      HasTransversalWilliamsonType ω T (fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ F) x)
        kₑ kₕ k_f := by
  subst hT
  exact ⟨fun ⟨h, ht⟩ ↦ ⟨h.contDiffAt,
      ⟨h.polar_hessianQuadraticForm_eq_zero, h.isNondegenerateQuadraticFamily⟩, ht⟩,
    fun ⟨h₁, ⟨h₂, h₃⟩, ht⟩ ↦ ⟨⟨h₁, h₂, h₃⟩, ht⟩⟩

/-- The Williamson type of a point depends only on the germ of the map at the point. -/
theorem HasWilliamsonTypeAt.congr_of_eventuallyEq {F' : E → G}
    (h : ω.HasWilliamsonTypeAt F x kₑ kₕ k_f) (hF : F =ᶠ[𝓝 x] F') :
    ω.HasWilliamsonTypeAt F' x kₑ kₕ k_f := by
  have hH : (fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ F) x) =
      fun ℓ : G →L[ℝ] ℝ ↦ hessianQuadraticForm (ℓ ∘ F') x :=
    funext fun ℓ ↦ hessianQuadraticForm_congr_of_eventuallyEq (hF.fun_comp ℓ)
  obtain ⟨h₁, h₂⟩ := (hasWilliamsonTypeAt_iff_of_fderiv_eq rfl).1 h
  rw [hH] at h₂
  exact (hasWilliamsonTypeAt_iff_of_fderiv_eq hF.fderiv_eq.symm).2
    ⟨h₁.congr_of_eventuallyEq hF.symm, h₂⟩

/-- *Invariance of the Williamson type under reparametrization of the values.* Composing {lean}`F`
with a $`C^2` map {lean}`g` whose differential $`Dg` at {lean}`F x` has a continuous linear left
inverse does not change the Williamson type of a point: the kernel of the differential, and hence
the transversal space, is the same, and the transversal Hessians of $`g \circ F` span the same space
as those of {lean}`F`
({name}`TauCeti.SymplecticForm.span_range_reducedQuadraticForm_hessianQuadraticForm_comp_eq`). -/
theorem hasWilliamsonTypeAt_comp_iff {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {g : G → G'} (hg : ContDiffAt ℝ 2 g (F x)) (hD : (fderiv ℝ g (F x)).HasLeftInverse)
    (hF : ContDiffAt ℝ 2 F x) :
    ω.HasWilliamsonTypeAt (g ∘ F) x kₑ kₕ k_f ↔ ω.HasWilliamsonTypeAt F x kₑ kₕ k_f := by
  rw [hasWilliamsonTypeAt_iff_of_ker_eq (ker_fderiv_comp_of_injective
      (hg.differentiableAt two_ne_zero) hD.injective (hF.differentiableAt two_ne_zero)),
    hasWilliamsonTypeAt_iff_of_ker_eq rfl]
  exact and_congr (isNondegeneratePoint_comp_iff hg hD hF)
    ((Equiv.ofIff (forall_polar_hessianQuadraticForm_comp_eq_zero_iff hg hD hF)).exists_congr
      fun hQ' ↦ hasWilliamsonType_iff_of_span_eq
        (span_range_reducedQuadraticForm_hessianQuadraticForm_comp_eq hg hD hF hQ' _))

/-- *Invariance of the Williamson type under linear changes of the values.* Composing {lean}`F` with
a continuous linear equivalence $`A : G \simeq G'` does not change the Williamson type of a point.
Unlike {name}`hasWilliamsonTypeAt_comp_iff`, no regularity of {lean}`F` is assumed: {lean}`F` is
$`C^2` at {lean}`x` exactly when $`A \circ F` is. -/
@[simp]
theorem hasWilliamsonTypeAt_continuousLinearEquiv_comp_iff {G' : Type*} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] (A : G ≃L[ℝ] G') :
    ω.HasWilliamsonTypeAt (A ∘ F) x kₑ kₕ k_f ↔ ω.HasWilliamsonTypeAt F x kₑ kₕ k_f := by
  by_cases hF : ContDiffAt ℝ 2 F x
  · exact hasWilliamsonTypeAt_comp_iff (A : G →L[ℝ] G').contDiff.contDiffAt
      (A.hasLeftInverse.congr A.fderiv) hF
  exact iff_of_false (fun h ↦ hF (A.comp_contDiffAt_iff.1 h.isNondegeneratePoint.contDiffAt))
    fun h ↦ hF h.isNondegeneratePoint.contDiffAt

/-- *Invariance of the Williamson type under canonical transformations.* Let $`\varphi : E' \to E`
be $`C^2` at {lean}`y`, with differential at {lean}`y` a linear symplectomorphism {lean}`e` from
$`(E', \omega')` to $`(E, \omega)`. Then {lean}`y` has Williamson type $`(k_e, k_h, k_f)` for
$`F \circ \varphi` and {lean}`ω'` exactly when {lean}`φ y` has this type for {lean}`F` and
{lean}`ω`: {lean}`e` carries the kernel of the differential of $`F \circ \varphi` onto that of
{lean}`F`, and the induced symplectomorphism of transversal spaces carries the transversal Hessians
of {lean}`F` to those of $`F \circ \varphi`. Only the differential of {lean}`φ` at {lean}`y` enters,
so this applies in particular to a $`C^2` canonical transformation {lean}`φ`, and to a linear change
of symplectic coordinates. -/
theorem hasWilliamsonTypeAt_comp_right_iff_of_isSymplectomorphism {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {ω' : SymplecticForm E'}
    {φ : E' → E} {y : E'} {e : E' ≃ₗ[ℝ] E} (he : IsSymplectomorphism ω' ω e)
    (hφ : ContDiffAt ℝ 2 φ y) (hφe : ∀ v, fderiv ℝ φ y v = e v) :
    ω'.HasWilliamsonTypeAt (F ∘ φ) y kₑ kₕ k_f ↔ ω.HasWilliamsonTypeAt F (φ y) kₑ kₕ k_f := by
  by_cases hF : ContDiffAt ℝ 2 F (φ y)
  swap
  · exact iff_of_false (fun h ↦ hF ((isNondegeneratePoint_comp_right_iff_of_isSymplectomorphism
      he hφ hφe).1 h.isNondegeneratePoint).contDiffAt) fun h ↦ hF h.isNondegeneratePoint.contDiffAt
  obtain ⟨e', he', hT, hQ⟩ := exists_isSymplectomorphism_of_comp_right he hφ hφe hF
  rw [hasWilliamsonTypeAt_iff_of_fderiv_eq hT, hasWilliamsonTypeAt_iff_of_fderiv_eq rfl,
    hasTransversalWilliamsonType_comp_iff e' he' _ hQ]
  exact and_congr_left' (iff_of_true (hF.comp y hφ) hF)

end TauCeti.SymplecticForm
