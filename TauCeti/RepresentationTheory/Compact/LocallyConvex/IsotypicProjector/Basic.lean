/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.Character.Isotypic.Basic
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.GFiniteDensity
public import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Basic
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RepresentationTheory.Compact.Character.Isotypic.Skeleton
import TauCeti.RepresentationTheory.Compact.LocallyConvex.Integrated.Banach
import TauCeti.RepresentationTheory.Continuous.GFinite.Model
import TauCeti.RepresentationTheory.Continuous.Intertwining
import scripts.DocRoles

set_option doc.verso true

/-!
# Isotypic projectors on locally convex representations of compact groups

Let $`\pi` be a representation of a compact group $`G` on a complete Hausdorff locally convex space
$`E` over $`\mathbb{R}` or $`\mathbb{C}` whose action $`(g, v) \mapsto \pi g v` is jointly
continuous, and let $`\pi(f) v = \int f(g) \cdot \pi(g) v \, dg` be its integrated operator
{name}`ContRepresentation.locallyConvexIntegratedOperator`.

For a finite-dimensional continuous irreducible $`\sigma` over an algebraically closed field, the
kernel $`\dim(\sigma) \cdot \operatorname{conj}(\chi_{\sigma})` gives the *isotypic projector*
$`e_{\sigma} = \pi(\dim(\sigma) \cdot \operatorname{conj}(\chi_{\sigma}))`, a continuous
self-intertwiner of $`\pi`. Its compatibility with intertwiners is what controls it: if $`T` is a
continuous linear map from a finite-dimensional continuous representation $`\rho` intertwining
$`\rho` with $`\pi`, then $`e_{\sigma} \circ T = T \circ e^{\rho}_{\sigma}`, where
$`e^{\rho}_{\sigma}` is the finite-dimensional isotypic projector
{name}`ContRepresentation.isotypicProjector`. Every $`G`-finite vector is the image of a vector of a
normed model {forward_lean}`Fin n → k` along such a $`T`
({name}`ContRepresentation.exists_model_of_isGFinite`), so on $`G`-finite vectors $`e_{\sigma}`
inherits idempotence and the orthogonality $`e_{\sigma} \circ e_{\tau} = 0` for inequivalent
$`\sigma`, $`\tau` from the finite-dimensional projectors; the $`G`-finite vectors are dense
({name}`ContRepresentation.dense_gFiniteSubmodule_of_locallyConvexSpace`), so these identities hold
on all of $`E`. The outputs of $`e_{\sigma}` are $`G`-finite, and the ranges of the $`e_{\sigma}`
are independent. Conversely a $`G`-finite vector is the image of a vector of a finite-dimensional
continuous representation, which is semisimple, so it is a sum of vectors of the isotypic parts.

## Main definitions

* {forward}`ContRepresentation.locallyConvexIsotypicProjector` π hπ σ hσ: the isotypic projector
  $`e_{\sigma}`.
* {forward}`ContRepresentation.locallyConvexIsotypicRange` π hπ σ hσ: its range, the isotypic part
  $`E(\sigma)`.

## Main results

* {forward}`ContRepresentation.locallyConvexIsotypicProjector_apply_eq_apply_isotypicProjector`:
  $`e_{\sigma}` restricts to the finite-dimensional isotypic projector along an intertwiner from a
  finite-dimensional representation.
* {forward}`ContRepresentation.locallyConvexIsotypicProjector_idempotent` and
  {forward}`ContRepresentation.locallyConvexIsotypicProjector_comp_of_not_equiv`: $`e_{\sigma}` is
  idempotent, and $`e_{\sigma} \circ e_{\tau} = 0` for inequivalent irreducibles.
* {forward}`ContRepresentation.locallyConvexIsotypicRange_le_gFiniteSubmodule` and
  {forward}`ContRepresentation.iSupIndep_locallyConvexIsotypicRange`: the isotypic parts consist of
  $`G`-finite vectors and are independent.
* {forward}`ContRepresentation.iSup_locallyConvexIsotypicRange_eq_gFiniteSubmodule` and
  {forward}`ContRepresentation.isInternal_locallyConvexIsotypicRange`: for a skeleton of the unitary
  dual, the $`G`-finite vectors are the algebraic direct sum $`\bigoplus_{\sigma} E(\sigma)` of the
  isotypic parts.

## References

* J. Bernstein and B. Krötz, _Smooth Fréchet globalizations of Harish-Chandra modules_, Israel J.
  Math. 199 (2014), §4.1, pp. 20–22.
* R. Beuzart-Plessis, P.-H. Chaudouard, M. Zydor, *The global Gan–Gross–Prasad conjecture for
  unitary groups: the endoscopic case*, Publ. Math. IHÉS 135 (2022), Appendix A.
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped MonoidAlgebra

namespace ContRepresentation

variable {k G E : Type*} [RCLike k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [AddCommGroup E] [Module k E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul k E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] [T2Space E]

/-! ### The isotypic projector -/

section Projector

variable (π : ContRepresentation k G E) (hπ : Continuous fun p : G × E ↦ π p.1 p.2)
  {W W' : Type*} [NormedAddCommGroup W] [NormedSpace k W] [FiniteDimensional k W]
  [NormedAddCommGroup W'] [NormedSpace k W'] [FiniteDimensional k W']

/-- The *isotypic projector*
$`e_{\sigma} = \int \dim(\sigma) \, \overline{\chi_{\sigma}(g)} \cdot \pi(g) \, dg` of a
representation of a compact group with jointly continuous action on a complete Hausdorff locally
convex space, for a finite-dimensional continuous representation {lean}`σ`, as a continuous
self-intertwiner. For {lean}`σ` irreducible over an algebraically closed field it is idempotent
({forward}`locallyConvexIsotypicProjector_idempotent`). -/
def locallyConvexIsotypicProjector (σ : ContRepresentation k G W) (hσ : Continuous σ) :
    ContIntertwiningMap π π where
  __ := locallyConvexIntegratedOperator π hπ (isotypicKernel σ hσ)
  isIntertwining' := locallyConvexIntegratedOperator_comp π hπ (isotypicKernel_conj σ hσ)

/-- The continuous linear map underlying $`e_{\sigma}` is the integrated operator of the isotypic
kernel. -/
@[simp]
theorem toContinuousLinearMap_locallyConvexIsotypicProjector (σ : ContRepresentation k G W)
    (hσ : Continuous σ) :
    (locallyConvexIsotypicProjector π hπ σ hσ).toContinuousLinearMap =
      locallyConvexIntegratedOperator π hπ (isotypicKernel σ hσ) :=
  (rfl)

/-- The defining integral formula for $`e_{\sigma}`. -/
theorem locallyConvexIsotypicProjector_apply (σ : ContRepresentation k G W) (hσ : Continuous σ)
    (v : E) :
    locallyConvexIsotypicProjector π hπ σ hσ v =
      locallyConvexIntegratedOperator π hπ (isotypicKernel σ hσ) v :=
  (rfl)

/-- *Compatibility with finite-dimensional projectors.* If {lean}`T` is a continuous linear map from
a finite-dimensional continuous representation {lean}`ρ` intertwining {lean}`ρ` with {lean}`π`, then
$`e_{\sigma}` carries {lean}`T x` to {lean}`T` of the finite-dimensional isotypic projection of
{lean}`x`. -/
theorem locallyConvexIsotypicProjector_apply_eq_apply_isotypicProjector {V : Type*}
    [NormedAddCommGroup V] [NormedSpace k V] [NormedSpace ℝ V] [FiniteDimensional k V]
    (ρ : ContRepresentation k G V) (hρ : Continuous ρ) (T : V →L[k] E)
    (hT : ∀ g x, T (ρ g x) = π g (T x)) (σ : ContRepresentation k G W) (hσ : Continuous σ)
    (x : V) :
    locallyConvexIsotypicProjector π hπ σ hσ (T x) = T (isotypicProjector ρ hρ σ hσ x) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace k V
  have hρ' := continuous_apply_prod_of_continuous hρ
  rw [locallyConvexIsotypicProjector_apply, ← apply_locallyConvexIntegratedOperator_apply π hπ ρ hρ'
    T hT, isotypicProjector_apply, locallyConvexIntegratedOperator_apply_eq_integral]

/-- A composite $`e_{\sigma} \circ e_{\tau}` is determined by the finite-dimensional projectors: it
equals a self-intertwiner {lean}`A` once $`A(T(x)) = T(e^{\rho}_{\sigma}(e^{\rho}_{\tau}(x)))` for
every intertwiner $`T` from a model {forward_lean}`Fin n → k`. These images $`T(x)` are the
{lean}`G`-finite vectors, which are dense. -/
private theorem locallyConvexIsotypicProjector_comp_eq_of_model (σ : ContRepresentation k G W)
    (hσ : Continuous σ) (τ : ContRepresentation k G W') (hτ : Continuous τ)
    (A : ContIntertwiningMap π π)
    (hA : ∀ (n : ℕ) (ρ : ContRepresentation k G (Fin n → k)) (hρ : Continuous ρ)
      (T : (Fin n → k) →L[k] E), (∀ g x, T (ρ g x) = π g (T x)) →
        ∀ x, A (T x) = T (isotypicProjector ρ hρ σ hσ (isotypicProjector ρ hρ τ hτ x))) :
    (locallyConvexIsotypicProjector π hπ σ hσ).comp (locallyConvexIsotypicProjector π hπ τ hτ) =
      A := by
  refine ContIntertwiningMap.toContinuousLinearMap_injective
    (continuousLinearMap_ext_of_isGFinite_of_locallyConvexSpace π
      (continuous_apply_of_continuous_apply_prod hπ) fun v hv ↦ ?_)
  obtain ⟨n, ρ, hρ, T, hT, x, rfl⟩ := exists_model_of_isGFinite π
    (continuous_apply_of_continuous_apply_prod hπ) hv
  rw [ContIntertwiningMap.toContinuousLinearMap_apply,
    ContIntertwiningMap.toContinuousLinearMap_apply, ContIntertwiningMap.comp_apply,
    hA n ρ hρ T hT x,
    locallyConvexIsotypicProjector_apply_eq_apply_isotypicProjector π hπ ρ hρ T hT,
    locallyConvexIsotypicProjector_apply_eq_apply_isotypicProjector π hπ ρ hρ T hT]

variable [IsAlgClosed k]

/-- *$`e_{\sigma}` is idempotent* for an irreducible {lean}`σ`. -/
@[simp]
theorem locallyConvexIsotypicProjector_idempotent (σ : ContRepresentation k G W)
    (hσ : Continuous σ) (hirr : Representation.IsIrreducible σ.toRepresentation) :
    (locallyConvexIsotypicProjector π hπ σ hσ).comp (locallyConvexIsotypicProjector π hπ σ hσ) =
      locallyConvexIsotypicProjector π hπ σ hσ :=
  locallyConvexIsotypicProjector_comp_eq_of_model π hπ σ hσ σ hσ _ fun _ ρ hρ T hT x ↦ by
    rw [locallyConvexIsotypicProjector_apply_eq_apply_isotypicProjector π hπ ρ hρ T hT]
    exact congrArg T (DFunLike.congr_fun (isotypicProjector_idempotent ρ hρ σ hσ hirr) x).symm

/-- Pointwise idempotence: $`e_{\sigma}(e_{\sigma}(v)) = e_{\sigma}(v)` for an irreducible
{lean}`σ`. -/
@[simp]
theorem locallyConvexIsotypicProjector_apply_apply (σ : ContRepresentation k G W)
    (hσ : Continuous σ) (hirr : Representation.IsIrreducible σ.toRepresentation) (v : E) :
    locallyConvexIsotypicProjector π hπ σ hσ (locallyConvexIsotypicProjector π hπ σ hσ v) =
      locallyConvexIsotypicProjector π hπ σ hσ v := by
  rw [← ContIntertwiningMap.comp_apply, locallyConvexIsotypicProjector_idempotent π hπ σ hσ hirr]

/-- *Orthogonality.* For inequivalent irreducibles {lean}`σ` and {lean}`τ`,
$`e_{\sigma} \circ e_{\tau} = 0`. -/
theorem locallyConvexIsotypicProjector_comp_of_not_equiv (σ : ContRepresentation k G W)
    (hσ : Continuous σ) (hσirr : Representation.IsIrreducible σ.toRepresentation)
    (τ : ContRepresentation k G W') (hτ : Continuous τ)
    (hτirr : Representation.IsIrreducible τ.toRepresentation)
    (hne : IsEmpty (τ.toRepresentation.asModule ≃ₗ[k[G]] σ.toRepresentation.asModule)) :
    (locallyConvexIsotypicProjector π hπ σ hσ).comp (locallyConvexIsotypicProjector π hπ τ hτ) =
      0 :=
  locallyConvexIsotypicProjector_comp_eq_of_model π hπ σ hσ τ hτ _ fun _ ρ hρ T _ x ↦ by
    rw [isotypicProjector_apply_of_mem_isotypicComponent_of_not_equiv ρ hρ σ hσ hσirr τ hτirr hne _
      (isotypicProjector_apply_mem_isotypicComponent ρ hρ τ hτ hτirr x), map_zero,
      zero_apply]

/-- Pointwise orthogonality: $`e_{\sigma}(e_{\tau}(v)) = 0` for inequivalent irreducibles {lean}`σ`
and {lean}`τ`. -/
theorem locallyConvexIsotypicProjector_apply_apply_of_not_equiv (σ : ContRepresentation k G W)
    (hσ : Continuous σ) (hσirr : Representation.IsIrreducible σ.toRepresentation)
    (τ : ContRepresentation k G W') (hτ : Continuous τ)
    (hτirr : Representation.IsIrreducible τ.toRepresentation)
    (hne : IsEmpty (τ.toRepresentation.asModule ≃ₗ[k[G]] σ.toRepresentation.asModule)) (v : E) :
    locallyConvexIsotypicProjector π hπ σ hσ (locallyConvexIsotypicProjector π hπ τ hτ v) = 0 := by
  rw [← ContIntertwiningMap.comp_apply,
    locallyConvexIsotypicProjector_comp_of_not_equiv π hπ σ hσ hσirr τ hτ hτirr hne,
    zero_apply]

end Projector

/-! ### The isotypic parts -/

section Range

variable (π : ContRepresentation k G E) (hπ : Continuous fun p : G × E ↦ π p.1 p.2)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace k W] [FiniteDimensional k W]

/-- *Isotypic projections are {lean}`G`-finite.* Every output $`e_{\sigma} v` is {lean}`G`-finite:
its translates $`\pi(h)(e_{\sigma} v) = \pi(f(h^{-1} \cdot)) v` are images of the left translates of
the isotypic kernel $`f`, which span a finite-dimensional space. -/
theorem isGFinite_locallyConvexIsotypicProjector_apply (σ : ContRepresentation k G W)
    (hσ : Continuous σ) (v : E) :
    π.toRepresentation.IsGFinite (locallyConvexIsotypicProjector π hπ σ hσ v) := by
  have := finiteDimensional_span_range_isotypicKernel_comp_mulLeft σ hσ
  refine Representation.IsGFinite.of_apply_eq
    ((ContinuousLinearMap.applyₗ E (RingHom.id k) v).toLinearMap ∘ₗ
      locallyConvexIntegratedOperatorₗ π hπ)
    (u := fun h : G ↦ (isotypicKernel σ hσ).comp (ContinuousMap.mulLeft h⁻¹)) fun h ↦ ?_
  rw [locallyConvexIsotypicProjector_apply]
  simp only [LinearMap.coe_comp, Function.comp_apply, locallyConvexIntegratedOperatorₗ_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.applyₗ_apply_apply]
  exact apply_locallyConvexIntegratedOperator π hπ _ h v

/-- The *isotypic part* $`E(\sigma)`: the range of the isotypic projector $`e_{\sigma}`. For
{lean}`σ` irreducible over an algebraically closed field it is the set of vectors fixed by
$`e_{\sigma}` ({forward}`mem_locallyConvexIsotypicRange_iff_apply_eq_self`). -/
def locallyConvexIsotypicRange (σ : ContRepresentation k G W) (hσ : Continuous σ) :
    Submodule k E :=
  LinearMap.range (locallyConvexIsotypicProjector π hπ σ hσ).toContinuousLinearMap.toLinearMap

/-- Membership in the isotypic part: being an output of $`e_{\sigma}`. -/
@[simp]
theorem mem_locallyConvexIsotypicRange (σ : ContRepresentation k G W) (hσ : Continuous σ)
    {v : E} :
    v ∈ locallyConvexIsotypicRange π hπ σ hσ ↔
      ∃ w, locallyConvexIsotypicProjector π hπ σ hσ w = v := by
  rw [locallyConvexIsotypicRange, LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe, ContIntertwiningMap.toContinuousLinearMap_apply]

/-- Every output of $`e_{\sigma}` lies in the isotypic part. -/
theorem locallyConvexIsotypicProjector_apply_mem_locallyConvexIsotypicRange
    (σ : ContRepresentation k G W) (hσ : Continuous σ) (v : E) :
    locallyConvexIsotypicProjector π hπ σ hσ v ∈ locallyConvexIsotypicRange π hπ σ hσ :=
  (mem_locallyConvexIsotypicRange π hπ σ hσ).2 ⟨v, rfl⟩

/-- The isotypic part $`E(\sigma)` consists of {lean}`G`-finite vectors. -/
theorem locallyConvexIsotypicRange_le_gFiniteSubmodule (σ : ContRepresentation k G W)
    (hσ : Continuous σ) :
    locallyConvexIsotypicRange π hπ σ hσ ≤ π.toRepresentation.gFiniteSubmodule := by
  intro _ hv
  obtain ⟨w, rfl⟩ := (mem_locallyConvexIsotypicRange π hπ σ hσ).1 hv
  exact (Representation.mem_gFiniteSubmodule _).2
    (isGFinite_locallyConvexIsotypicProjector_apply π hπ σ hσ w)

/-- For an irreducible {lean}`σ` over an algebraically closed field, the isotypic part $`E(\sigma)`
is the set of vectors fixed by $`e_{\sigma}`. -/
theorem mem_locallyConvexIsotypicRange_iff_apply_eq_self [IsAlgClosed k]
    (σ : ContRepresentation k G W) (hσ : Continuous σ)
    (hirr : Representation.IsIrreducible σ.toRepresentation) {v : E} :
    v ∈ locallyConvexIsotypicRange π hπ σ hσ ↔ locallyConvexIsotypicProjector π hπ σ hσ v = v := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ (mem_locallyConvexIsotypicRange π hπ σ hσ).2 ⟨v, hv⟩⟩
  obtain ⟨w, rfl⟩ := (mem_locallyConvexIsotypicRange π hπ σ hσ).1 hv
  exact locallyConvexIsotypicProjector_apply_apply π hπ σ hσ hirr w

/-- *The isotypic parts are independent.* For a family of irreducible models over an
algebraically closed field which are pairwise inequivalent as $`k[G]`-modules, the isotypic parts
are independent: $`e_i` fixes its own part and kills the part of every other $`e_j`. -/
theorem iSupIndep_locallyConvexIsotypicRange [IsAlgClosed k] {ι : Type*}
    (models : ι → IrrepModel k G)
    (hne : Pairwise fun i j ↦ IsEmpty ((models i).rep.toRepresentation.asModule ≃ₗ[k[G]]
      (models j).rep.toRepresentation.asModule)) :
    iSupIndep fun i ↦ locallyConvexIsotypicRange π hπ (models i).rep (models i).continuous_rep := by
  refine iSupIndep_def.2 fun i ↦ Submodule.disjoint_def.2 fun x hx hx' ↦ ?_
  have hle : ⨆ j, ⨆ (_ : j ≠ i), locallyConvexIsotypicRange π hπ (models j).rep
      (models j).continuous_rep ≤ LinearMap.ker (locallyConvexIsotypicProjector π hπ
        (models i).rep (models i).continuous_rep).toContinuousLinearMap.toLinearMap :=
    iSup₂_le fun j hji ↦ by
      intro _ hz
      obtain ⟨z, rfl⟩ := (mem_locallyConvexIsotypicRange π hπ _ _).1 hz
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ContIntertwiningMap.toContinuousLinearMap_apply]
      exact locallyConvexIsotypicProjector_apply_apply_of_not_equiv π hπ (models i).rep
        (models i).continuous_rep (models i).isIrreducible (models j).rep
        (models j).continuous_rep (models j).isIrreducible (hne hji) z
  rw [← (mem_locallyConvexIsotypicRange_iff_apply_eq_self π hπ _ _ (models i).isIrreducible).1 hx]
  exact hle hx'

/-- The isotypic parts of a skeleton of the unitary dual are independent. -/
theorem iSupIndep_locallyConvexIsotypicRange_of_isIrrepSkeleton [IsAlgClosed k] {ι : Type*}
    {models : ι → IrrepModel k G} (h : IsIrrepSkeleton models) :
    iSupIndep fun i ↦ locallyConvexIsotypicRange π hπ (models i).rep (models i).continuous_rep :=
  iSupIndep_locallyConvexIsotypicRange π hπ models fun _ _ hij ↦ ⟨fun e ↦
    (h.pairwise_isEmpty_equiv hij).false <| Classical.choice <|
      _root_.ContRepresentation.nonempty_equiv_iff.2 <|
        TauCeti.Representation.nonempty_equiv_iff.2 ⟨e⟩⟩

end Range

/-! ### The $`G`-finite vectors are the sum of the isotypic parts -/

section Decomposition

variable (π : ContRepresentation k G E) (hπ : Continuous fun p : G × E ↦ π p.1 p.2)
  [IsAlgClosed k]

/-- *Every {lean}`G`-finite vector lies in the sum of the isotypic parts* of a skeleton. -/
theorem gFiniteSubmodule_le_iSup_locallyConvexIsotypicRange {ι : Type*}
    {models : ι → IrrepModel k G} (h : IsIrrepSkeleton models) :
    π.toRepresentation.gFiniteSubmodule ≤
      ⨆ i, locallyConvexIsotypicRange π hπ (models i).rep (models i).continuous_rep := by
  intro v hv
  obtain ⟨n, ρ, hρ, T, hT, x, rfl⟩ := exists_model_of_isGFinite π
    (continuous_apply_of_continuous_apply_prod hπ) ((Representation.mem_gFiniteSubmodule _).1 hv)
  -- `T` carries the isotypic projectors of `ρ`, whose ranges span its carrier, to those of `π`.
  have hmem := (iSup_range_isotypicProjector_eq_top ρ hρ h).ge (Submodule.mem_top (x := x))
  refine Submodule.iSup_induction _ (motive := fun x ↦ T x ∈
      ⨆ i, locallyConvexIsotypicRange π hπ (models i).rep (models i).continuous_rep) hmem
    (fun i _ hx ↦ ?_) (by rw [map_zero]; exact zero_mem _)
    (fun _ _ hx hy ↦ by rw [map_add]; exact add_mem hx hy)
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.1 hx
  refine Submodule.mem_iSup_of_mem i ((mem_locallyConvexIsotypicRange π hπ _ _).2 ⟨T y, ?_⟩)
  rw [locallyConvexIsotypicProjector_apply_eq_apply_isotypicProjector π hπ ρ hρ T hT,
    ContinuousLinearMap.coe_coe, ContIntertwiningMap.toContinuousLinearMap_apply]

/-- *The sum of the isotypic parts of a skeleton is the space of {lean}`G`-finite vectors.* -/
theorem iSup_locallyConvexIsotypicRange_eq_gFiniteSubmodule {ι : Type*}
    {models : ι → IrrepModel k G} (h : IsIrrepSkeleton models) :
    ⨆ i, locallyConvexIsotypicRange π hπ (models i).rep (models i).continuous_rep =
      π.toRepresentation.gFiniteSubmodule :=
  le_antisymm (iSup_le fun _ ↦ locallyConvexIsotypicRange_le_gFiniteSubmodule π hπ _ _)
    (gFiniteSubmodule_le_iSup_locallyConvexIsotypicRange π hπ h)

/-- *The {lean}`G`-finite vectors are the algebraic direct sum $`\bigoplus_{\sigma} E(\sigma)`* of
the isotypic parts of a skeleton: the isotypic parts, viewed inside the {lean}`G`-finite vectors,
form an internal direct sum. -/
theorem isInternal_locallyConvexIsotypicRange {ι : Type*} [DecidableEq ι]
    {models : ι → IrrepModel k G} (h : IsIrrepSkeleton models) :
    DirectSum.IsInternal fun i ↦ (locallyConvexIsotypicRange π hπ (models i).rep
      (models i).continuous_rep).comap π.toRepresentation.gFiniteSubmodule.subtype :=
  DirectSum.isInternal_submodule_comap_subtype
    (iSupIndep_locallyConvexIsotypicRange_of_isIrrepSkeleton π hπ h)
    (iSup_locallyConvexIsotypicRange_eq_gFiniteSubmodule π hπ h)

end Decomposition

end ContRepresentation
