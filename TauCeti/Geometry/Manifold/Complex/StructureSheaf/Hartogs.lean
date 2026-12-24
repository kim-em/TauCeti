/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.DiscreteSubset
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.SmoothComparison
import TauCeti.Geometry.Manifold.Complex.Hartogs
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect
import TauCeti.Topology.Perfect
import scripts.DocRoles

set_option doc.verso true

/-!
# Hartogs' extension theorem for the holomorphic structure sheaf

On a boundaryless complex manifold $`X` of complex dimension at least two, restricting sections of
{name}`TauCeti.holomorphicStructureSheaf` applied to $`I` and $`X` via
{name}`TauCeti.holomorphicStructureSheaf.restrictAlgHom` along an inclusion $`V \le U` of open sets
whose set difference {forward_lean}`(U : Set X) \ (V : Set X)` is discrete is an isomorphism of
$`\mathbb{C}`-algebras. In particular, removing a finite set or a single point from an open set — or
removing a point globally from $`X` — does not change its $`\mathbb{C}`-algebra of holomorphic
sections, with no Hausdorffness or second-countability assumption on $`X`.

Composing with {name}`TauCeti.holomorphicStructureSheaf.smoothSectionsEquiv` yields the
corresponding ring isomorphism for Mathlib's complex-smooth structure sheaf
{name}`smoothSheafCommRing` applied to $`I`, $`\mathcal{I}(\mathbb{C})`, $`X` and $`\mathbb{C}`.

## Main declarations

* {forward}`TauCeti.holomorphicStructureSheaf.restrictAlgHom_bijective_of_isDiscrete`: restriction
  along $`V \le U` is bijective when $`2 \le \operatorname{finrank}_{\mathbb{C}}(E)` and
  {forward_lean}`(U : Set X) \ (V : Set X)` is discrete.
* {forward}`TauCeti.holomorphicStructureSheaf.restrictAlgEquivOfIsDiscrete`,
  {forward}`TauCeti.holomorphicStructureSheaf.restrictAlgEquivOfFinite`,
  {forward}`TauCeti.holomorphicStructureSheaf.restrictSdiffSingletonAlgEquiv`,
  {forward}`TauCeti.holomorphicStructureSheaf.restrictComplSingletonAlgEquiv`: the resulting
  $`\mathbb{C}`-algebra equivalences of holomorphic sections across closed discrete, finite, and
  singleton subsets.
* {forward}`TauCeti.holomorphicStructureSheaf.smoothRestrictRingEquivOfIsDiscrete`: the induced ring
  equivalence on sections of {name}`smoothSheafCommRing` applied to $`I`,
  $`\mathcal{I}(\mathbb{C})`, $`X` and $`\mathbb{C}`.

## References

* R. C. Gunning, H. Rossi, _Analytic Functions of Several Complex Variables_, Chapter I, §B,
  Theorem 5.
* J.-P. Demailly, _Complex Analytic and Differential Geometry_, Chapter II, §4.
-/

public noncomputable section

open CategoryTheory Opposite Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.holomorphicStructureSheaf

section Hartogs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℂ E H} [I.Boundaryless]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]

variable (I) in
/-- *Hartogs' theorem for sections of the holomorphic structure sheaf.* When
{lean}`2 ≤ Module.finrank ℂ E` and $`V \le U` are open subsets of {lean}`X` such that
{lean}`(U : Set X) \ (V : Set X)` is discrete, restricting holomorphic sections from {lean}`U` to
{lean}`V` is bijective. -/
theorem restrictAlgHom_bijective_of_isDiscrete (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X}
    (h : V ≤ U) (hUV : IsDiscrete ((U : Set X) \ (V : Set X))) :
    Function.Bijective (restrictAlgHom I h) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℂ E)
  have := I.perfectSpace X
  have hsub : (V : Set X) ⊆ (U : Set X) := SetLike.coe_subset_coe.2 h
  have hsdiff : (U : Set X) \ ((U : Set X) \ (V : Set X)) = (V : Set X) := by
    rw [sdiff_sdiff_right_self, inf_eq_right.2 hsub]
  have hinter : (U : Set X) ∩ ((U : Set X) \ (V : Set X)) = (U : Set X) \ (V : Set X) :=
    inter_eq_right.2 sdiff_subset
  constructor
  · intro s₁ s₂ hs
    set F₁ : X → ℂ := extend s₁
    set F₂ : X → ℂ := extend s₂
    have hF₁_eq : ∀ x : U, F₁ x = s₁ x := fun x ↦ extend_apply s₁ x
    have hF₂_eq : ∀ x : U, F₂ x = s₂ x := fun x ↦ extend_apply s₂ x
    have hF₁_cont : ContinuousOn F₁ U :=
      continuousOn_iff_continuous_domRestrict.2
        ((contMDiff s₁).continuous.congr fun x ↦ (hF₁_eq x).symm)
    have hF₂_cont : ContinuousOn F₂ U :=
      continuousOn_iff_continuous_domRestrict.2
        ((contMDiff s₂).continuous.congr fun x ↦ (hF₂_eq x).symm)
    have heq_V : EqOn F₁ F₂ (V : Set X) := fun y hy ↦ by
      have hyV := congrArg (fun t : (holomorphicStructureSheaf I X).obj.obj (op V) ↦ t ⟨y, hy⟩) hs
      rw [restrictAlgHom_apply, restrictAlgHom_apply] at hyV
      dsimp only [Opens.inclusion] at hyV
      rw [Set.inclusion_mk (h := hsub), ← hF₁_eq ⟨y, h hy⟩, ← hF₂_eq ⟨y, h hy⟩] at hyV
      exact hyV
    have heq_U : EqOn F₁ F₂ U :=
      U.isOpen.eqOn_of_continuousOn_of_eqOn_sdiff_of_isDiscrete (S := (U : Set X) \ (V : Set X))
        (hinter.symm ▸ hUV) hF₁_cont hF₂_cont (hsdiff.symm ▸ heq_V)
    exact ext fun x ↦ (hF₁_eq x).symm.trans ((heq_U x.property).trans (hF₂_eq x))
  · intro t
    set f : X → ℂ := extend t
    have hf : MDifferentiableOn I 𝓘(ℂ) f (V : Set X) := fun y hy ↦
      ((contMDiffAt_extend t ⟨y, hy⟩).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    obtain ⟨g, hg, hgf⟩ :=
      exists_mdifferentiableOn_eqOn_sdiff_of_isDiscrete hE U.isOpen
        (S := (U : Set X) \ (V : Set X)) (hsdiff.symm ▸ V.isOpen) (hinter.symm ▸ hUV)
        (hsdiff.symm ▸ hf)
    have hgfV : EqOn g f (V : Set X) := hsdiff ▸ hgf
    have hg_omega : ContMDiffOn I 𝓘(ℂ) ω g U := hg.contMDiffOn U.isOpen
    have hg_sub : ContMDiff I 𝓘(ℂ) ω (fun x : U ↦ g x) := fun x ↦
      (hg_omega.contMDiffAt (U.isOpen.mem_nhds x.property)).comp x contMDiff_subtypeVal.contMDiffAt
    refine ⟨ofContMDiff (fun x : U ↦ g x) hg_sub, ext fun y ↦ ?_⟩
    rw [restrictAlgHom_apply, ofContMDiff_apply]
    dsimp only [Opens.inclusion]
    rw [Set.coe_inclusion hsub, hgfV y.property]
    exact extend_apply t y

variable (I) in
/-- *Hartogs' algebra isomorphism of holomorphic sections across a discrete complement.* When
{lean}`2 ≤ Module.finrank ℂ E`, $`V \le U`, and {lean}`(U : Set X) \ (V : Set X)` is discrete,
restriction gives a $`\mathbb{C}`-algebra isomorphism
$`\mathcal{O}(U) \simeq_{\mathbb{C}\text{-alg}} \mathcal{O}(V)`. -/
def restrictAlgEquivOfIsDiscrete (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X} (h : V ≤ U)
    (hUV : IsDiscrete ((U : Set X) \ (V : Set X))) :
    (holomorphicStructureSheaf I X).obj.obj (op U) ≃ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op V) :=
  AlgEquiv.ofBijective (restrictAlgHom I h) (restrictAlgHom_bijective_of_isDiscrete I hE h hUV)

/-- The forward direction of {name}`restrictAlgEquivOfIsDiscrete` evaluates a section on {lean}`V`.
-/
@[simp]
theorem restrictAlgEquivOfIsDiscrete_apply (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X}
    (h : V ≤ U) (hUV : IsDiscrete ((U : Set X) \ (V : Set X)))
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) (x : V) :
    (no_index (restrictAlgEquivOfIsDiscrete I hE h hUV s)) x = s (Opens.inclusion h x) := by
  rw [restrictAlgEquivOfIsDiscrete, AlgEquiv.ofBijective_apply, restrictAlgHom_apply]

/-- The Hartogs extension {lean}`(restrictAlgEquivOfIsDiscrete I hE h hUV).symm t` agrees with
{lean}`t` on {lean}`V`.
-/
@[simp]
theorem restrictAlgEquivOfIsDiscrete_symm_apply_inclusion (hE : 2 ≤ Module.finrank ℂ E)
    {U V : Opens X} (h : V ≤ U) (hUV : IsDiscrete ((U : Set X) \ (V : Set X)))
    (t : (holomorphicStructureSheaf I X).obj.obj (op V)) (x : V) :
    (no_index ((restrictAlgEquivOfIsDiscrete I hE h hUV).symm t)) (Opens.inclusion h x) = t x := by
  have hx := congrArg (fun r : (holomorphicStructureSheaf I X).obj.obj (op V) ↦ r x)
    ((restrictAlgEquivOfIsDiscrete I hE h hUV).apply_symm_apply t)
  rwa [restrictAlgEquivOfIsDiscrete_apply] at hx

variable (I) in
/-- Forgetting the inverse of {name}`restrictAlgEquivOfIsDiscrete` recovers {name}`restrictAlgHom`.
-/
@[simp]
theorem restrictAlgEquivOfIsDiscrete_toAlgHom (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X}
    (h : V ≤ U) (hUV : IsDiscrete ((U : Set X) \ (V : Set X))) :
    AlgEquiv.toAlgHom (R := ℂ) (A₁ := no_index _) (A₂ := no_index _)
      (restrictAlgEquivOfIsDiscrete I hE h hUV) = restrictAlgHom I h := by
  rw [restrictAlgEquivOfIsDiscrete, AlgEquiv.toAlgHom_ofBijective]

variable (I) in
/-- *Hartogs' algebra isomorphism of holomorphic sections across a finite complement.* When
{lean}`2 ≤ Module.finrank ℂ E`, $`V \le U`, and {lean}`(U : Set X) \ (V : Set X)` is finite,
restriction gives a $`\mathbb{C}`-algebra isomorphism
$`\mathcal{O}(U) \simeq_{\mathbb{C}\text{-alg}} \mathcal{O}(V)`. -/
def restrictAlgEquivOfFinite (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X} (h : V ≤ U)
    (hUV : ((U : Set X) \ (V : Set X)).Finite) :
    (holomorphicStructureSheaf I X).obj.obj (op U) ≃ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj (op V) := by
  have := I.t1Space X
  exact restrictAlgEquivOfIsDiscrete I hE h hUV.isDiscrete

/-- The forward direction of {name}`restrictAlgEquivOfFinite` evaluates a section on {lean}`V`. -/
@[simp]
theorem restrictAlgEquivOfFinite_apply (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X} (h : V ≤ U)
    (hUV : ((U : Set X) \ (V : Set X)).Finite)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U)) (x : V) :
    (no_index (restrictAlgEquivOfFinite I hE h hUV s)) x = s (Opens.inclusion h x) := by
  rw [restrictAlgEquivOfFinite, restrictAlgEquivOfIsDiscrete_apply]

/-- The Hartogs extension {lean}`(restrictAlgEquivOfFinite I hE h hUV).symm t` agrees with {lean}`t`
on {lean}`V`. -/
@[simp]
theorem restrictAlgEquivOfFinite_symm_apply_inclusion (hE : 2 ≤ Module.finrank ℂ E)
    {U V : Opens X} (h : V ≤ U) (hUV : ((U : Set X) \ (V : Set X)).Finite)
    (t : (holomorphicStructureSheaf I X).obj.obj (op V)) (x : V) :
    (no_index ((restrictAlgEquivOfFinite I hE h hUV).symm t)) (Opens.inclusion h x) = t x := by
  rw [restrictAlgEquivOfFinite, restrictAlgEquivOfIsDiscrete_symm_apply_inclusion]

variable (I) in
/-- Forgetting the inverse of {name}`restrictAlgEquivOfFinite` recovers {name}`restrictAlgHom`. -/
@[simp]
theorem restrictAlgEquivOfFinite_toAlgHom (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X}
    (h : V ≤ U) (hUV : ((U : Set X) \ (V : Set X)).Finite) :
    AlgEquiv.toAlgHom (R := ℂ) (A₁ := no_index _) (A₂ := no_index _)
      (restrictAlgEquivOfFinite I hE h hUV) = restrictAlgHom I h := by
  rw [restrictAlgEquivOfFinite, restrictAlgEquivOfIsDiscrete_toAlgHom]

variable (I) in
/-- *Hartogs' algebra isomorphism of holomorphic sections across a point.* When
{lean}`2 ≤ Module.finrank ℂ E`, restriction gives a $`\mathbb{C}`-algebra isomorphism
$`\mathcal{O}(U) \simeq_{\mathbb{C}\text{-alg}} \mathcal{O}(U \setminus \{p\})` for every open set
{lean}`U` and point $`p : X`. -/
def restrictSdiffSingletonAlgEquiv (hE : 2 ≤ Module.finrank ℂ E) (U : Opens X) (p : X) :
    (holomorphicStructureSheaf I X).obj.obj (op U) ≃ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj
        (op (⟨(U : Set X) \ {p}, by have := I.t1Space X; exact U.isOpen.sdiff isClosed_singleton⟩ :
          Opens X)) :=
  restrictAlgEquivOfFinite I hE (SetLike.coe_subset_coe.1 sdiff_subset)
    ((finite_singleton p).subset fun _ hx ↦ by
      by_contra hyp
      exact hx.2 ⟨hx.1, hyp⟩)

/-- The forward direction of {name}`restrictSdiffSingletonAlgEquiv` evaluates a section on
{lean}`(U : Set X) \ {p}`. -/
@[simp]
theorem restrictSdiffSingletonAlgEquiv_apply (hE : 2 ≤ Module.finrank ℂ E) (U : Opens X) (p : X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op U))
    (x : (⟨(U : Set X) \ {p}, by have := I.t1Space X; exact U.isOpen.sdiff isClosed_singleton⟩ :
      Opens X)) :
    (no_index (restrictSdiffSingletonAlgEquiv I hE U p s)) x = s ⟨x.val, x.property.1⟩ := by
  rw [restrictSdiffSingletonAlgEquiv, restrictAlgEquivOfFinite_apply]

/-- The Hartogs extension {lean}`(restrictSdiffSingletonAlgEquiv I hE U p).symm t` agrees with
{lean}`t` away from {lean}`p`. -/
@[simp]
theorem restrictSdiffSingletonAlgEquiv_symm_apply_inclusion (hE : 2 ≤ Module.finrank ℂ E)
    (U : Opens X) (p : X)
    (t : (holomorphicStructureSheaf I X).obj.obj
      (op (⟨(U : Set X) \ {p}, by have := I.t1Space X; exact U.isOpen.sdiff isClosed_singleton⟩ :
        Opens X)))
    (x : (⟨(U : Set X) \ {p}, by have := I.t1Space X; exact U.isOpen.sdiff isClosed_singleton⟩ :
      Opens X)) :
    (no_index ((restrictSdiffSingletonAlgEquiv I hE U p).symm t))
      (Opens.inclusion (SetLike.coe_subset_coe.1 sdiff_subset) x) = t x := by
  rw [restrictSdiffSingletonAlgEquiv, restrictAlgEquivOfFinite_symm_apply_inclusion]

variable (I) in
/-- Forgetting the inverse of {name}`restrictSdiffSingletonAlgEquiv` recovers
{name}`restrictAlgHom`. -/
@[simp]
theorem restrictSdiffSingletonAlgEquiv_toAlgHom (hE : 2 ≤ Module.finrank ℂ E) (U : Opens X)
    (p : X) :
    AlgEquiv.toAlgHom (R := ℂ) (A₁ := no_index _) (A₂ := no_index _)
      (restrictSdiffSingletonAlgEquiv I hE U p) =
      restrictAlgHom I (SetLike.coe_subset_coe.1 sdiff_subset) := by
  rw [restrictSdiffSingletonAlgEquiv, restrictAlgEquivOfFinite_toAlgHom]

variable (I) in
/-- *Global Hartogs isomorphism of holomorphic sections across a point.* When
{lean}`2 ≤ Module.finrank ℂ E`, restriction identifies global holomorphic sections on {lean}`X` with
holomorphic sections on {lean}`({p}ᶜ : Set X)`. -/
def restrictComplSingletonAlgEquiv (hE : 2 ≤ Module.finrank ℂ E) (p : X) :
    (holomorphicStructureSheaf I X).obj.obj (op (⊤ : Opens X)) ≃ₐ[ℂ]
      (holomorphicStructureSheaf I X).obj.obj
        (op (⟨{p}ᶜ, by have := I.t1Space X; exact isOpen_compl_singleton⟩ : Opens X)) :=
  restrictAlgEquivOfFinite I hE le_top
    ((finite_singleton p).subset fun _ hx ↦ by
      by_contra hyp
      exact hx.2 hyp)

/-- The forward direction of {name}`restrictComplSingletonAlgEquiv` evaluates a global section on
{lean}`({p}ᶜ : Set X)`. -/
@[simp]
theorem restrictComplSingletonAlgEquiv_apply (hE : 2 ≤ Module.finrank ℂ E) (p : X)
    (s : (holomorphicStructureSheaf I X).obj.obj (op (⊤ : Opens X)))
    (x : (⟨{p}ᶜ, by have := I.t1Space X; exact isOpen_compl_singleton⟩ : Opens X)) :
    (no_index (restrictComplSingletonAlgEquiv I hE p s)) x = s ⟨x.val, trivial⟩ := by
  rw [restrictComplSingletonAlgEquiv, restrictAlgEquivOfFinite_apply]

/-- The global Hartogs extension {lean}`(restrictComplSingletonAlgEquiv I hE p).symm t` agrees with
{lean}`t` away from {lean}`p`. -/
@[simp]
theorem restrictComplSingletonAlgEquiv_symm_apply_inclusion (hE : 2 ≤ Module.finrank ℂ E) (p : X)
    (t : (holomorphicStructureSheaf I X).obj.obj
      (op (⟨{p}ᶜ, by have := I.t1Space X; exact isOpen_compl_singleton⟩ : Opens X)))
    (x : (⟨{p}ᶜ, by have := I.t1Space X; exact isOpen_compl_singleton⟩ : Opens X)) :
    (no_index ((restrictComplSingletonAlgEquiv I hE p).symm t))
      (Opens.inclusion le_top x) = t x := by
  rw [restrictComplSingletonAlgEquiv, restrictAlgEquivOfFinite_symm_apply_inclusion]

variable (I) in
/-- Forgetting the inverse of {name}`restrictComplSingletonAlgEquiv` recovers
{name}`restrictAlgHom`. -/
@[simp]
theorem restrictComplSingletonAlgEquiv_toAlgHom (hE : 2 ≤ Module.finrank ℂ E) (p : X) :
    AlgEquiv.toAlgHom (R := ℂ) (A₁ := no_index _) (A₂ := no_index _)
      (restrictComplSingletonAlgEquiv I hE p) = restrictAlgHom I le_top := by
  rw [restrictComplSingletonAlgEquiv, restrictAlgEquivOfFinite_toAlgHom]

variable (I) in
/-- *Hartogs' ring isomorphism for Mathlib's complex-smooth structure sheaf.* When
{lean}`2 ≤ Module.finrank ℂ E`, $`V \le U`, and {lean}`(U : Set X) \ (V : Set X)` is discrete,
restriction along $`V \le U` gives a ring isomorphism on sections of
{lean}`smoothSheafCommRing I 𝓘(ℂ) X ℂ`. -/
def smoothRestrictRingEquivOfIsDiscrete (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X} (h : V ≤ U)
    (hUV : IsDiscrete ((U : Set X) \ (V : Set X))) :
    (smoothSheafCommRing I 𝓘(ℂ) X ℂ).obj.obj (op U) ≃+*
      (smoothSheafCommRing I 𝓘(ℂ) X ℂ).obj.obj (op V) :=
  (smoothSectionsEquiv I X U).symm.trans
    ((restrictAlgEquivOfIsDiscrete I hE h hUV).toRingEquiv.trans (smoothSectionsEquiv I X V))

/-- The forward direction of {name}`smoothRestrictRingEquivOfIsDiscrete` evaluates a section on
{lean}`V`. -/
@[simp]
theorem smoothRestrictRingEquivOfIsDiscrete_apply (hE : 2 ≤ Module.finrank ℂ E) {U V : Opens X}
    (h : V ≤ U) (hUV : IsDiscrete ((U : Set X) \ (V : Set X)))
    (s : (smoothSheafCommRing I 𝓘(ℂ) X ℂ).obj.obj (op U)) (x : V) :
    (no_index (smoothRestrictRingEquivOfIsDiscrete I hE h hUV s)) x = s (Opens.inclusion h x) := by
  rw [smoothRestrictRingEquivOfIsDiscrete, RingEquiv.trans_apply, RingEquiv.trans_apply,
    smoothSectionsEquiv_apply, AlgEquiv.coe_toRingEquiv, restrictAlgEquivOfIsDiscrete_apply,
    smoothSectionsEquiv_symm_apply]

/-- The Hartogs extension {lean}`(smoothRestrictRingEquivOfIsDiscrete I hE h hUV).symm t` agrees
with {lean}`t` on {lean}`V`. -/
@[simp]
theorem smoothRestrictRingEquivOfIsDiscrete_symm_apply_inclusion (hE : 2 ≤ Module.finrank ℂ E)
    {U V : Opens X} (h : V ≤ U) (hUV : IsDiscrete ((U : Set X) \ (V : Set X)))
    (t : (smoothSheafCommRing I 𝓘(ℂ) X ℂ).obj.obj (op V)) (x : V) :
    (no_index ((smoothRestrictRingEquivOfIsDiscrete I hE h hUV).symm t))
      (Opens.inclusion h x) = t x := by
  have hx := congrArg (fun r : (smoothSheafCommRing I 𝓘(ℂ) X ℂ).obj.obj (op V) ↦ r x)
    ((smoothRestrictRingEquivOfIsDiscrete I hE h hUV).apply_symm_apply t)
  rwa [smoothRestrictRingEquivOfIsDiscrete_apply] at hx

end Hartogs

end TauCeti.holomorphicStructureSheaf
