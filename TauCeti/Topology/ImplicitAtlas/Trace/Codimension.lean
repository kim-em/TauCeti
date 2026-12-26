/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Trace.Reindex
public import TauCeti.Topology.ImplicitAtlas.Trace.Restrict
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Codimension
import scripts.DocRoles

set_option doc.verso true

/-!
# The traces along a cut of codimension $`n`

Let $`\mathcal{C}`, the restriction {name}`TauCeti.ImplicitAtlas.Core.restrictRegLocus` (along
$`h_R`) of {name}`TauCeti.ImplicitAtlas.Core.restrictThickening` of $`\mathcal{A}` (along $`h_C`,
$`Y`, $`h_Y`) be the restriction of an implicit atlas $`\mathcal{A}` on a compact space $`X` to a
subthickening $`C_I \subseteq X_I` over a compact $`Y \subseteq X`, with regular loci
$`R_I \subseteq C_I`, such as the fiber product $`Z = X_1 \times_M X_2` of two implicit atlases over
an $`n`-manifold $`M` inside their product, of virtual dimension $`d` while the product has virtual
dimension $`d' = d + n`. The inclusion of virtual cochain complexes along the cut,
$`\iota : C_{\mathrm{vir}}^{\mathcal{C}}(Y; B)[-n] \longrightarrow C_{\mathrm{vir}}^{\mathcal{A}}(X; B)`
({name}`TauCeti.ImplicitAtlas.Core.virtualComplexReindexInclusionTop`), compares the virtual complex
of $`\mathcal{C}` in its dimension $`d` with that of $`\mathcal{A}` in its own dimension $`d'`. This
file proves that it commutes with the global traces $`C_{\mathrm{vir}}(-; B) \longrightarrow T_B`,
which both land in the invariant chains of the same obstruction pair $`(E_B, E_B \setminus 0)`.

* *On chains.* $`\iota` followed by the global trace of $`\mathcal{A}` in the dimension $`d'` is the
  shifted global trace of $`\mathcal{C}` in the dimension $`d`, followed by the reindexing
  $`T_B^d[-n] \cong T_B^{d'}` of the invariant chains of the obstruction pair, up to the sign
  $`(-1)^{n d}`
  ({forward}`TauCeti.ImplicitAtlas.Core.virtualComplexReindexInclusionTop_comp_globalTrace`).
* *On cohomology in the virtual dimension.* The map
  $`H_{\mathrm{vir}}^d(Y; B) \cong H^{d'}(C_{\mathrm{vir}}^{\mathcal{C}}(Y; B)[-n]) \longrightarrow H_{\mathrm{vir}}^{d'}(X; B)`
  induced by $`\iota`, followed by the trace
  $`\tau_B : H_{\mathrm{vir}}^{d'}(X; B) \longrightarrow H^0(B_B)` of $`\mathcal{A}`, is the trace
  $`\tau_B` of $`\mathcal{C}`, with no sign
  ({forward (full := TauCeti.ImplicitAtlas.Core.homologyMap_virtualComplexReindexInclusionTop_comp_globalTraceHomology)}`homologyMap_virtualComplexReindexInclusionTop_comp_globalTraceHomology`,
  in the namespace {name}`TauCeti.ImplicitAtlas.Core`). This is the trace square behind the
  fiber-product property of virtual classes: the virtual class of the fiber product at a class $`a`
  is that of the product at the image of $`a`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, equation (4.2.12) (the global
  trace), Definition 5.1.1 (the virtual class) and the introduction to Section 5, which names the
  fiber-product property of virtual classes.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] [CompactSpace X]

namespace Core

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {C : ∀ I : Finset A, Set (T I)}
  {hC : 𝒜.IsSubthickening C} {Y : Set X} {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y} [CompactSpace Y]
  {R : ∀ I : Finset A, Set (C I)} (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R)
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- *The inclusion along a cut of codimension {lean}`n` commutes with the global traces.* For
$`d + n = d'`, the inclusion
$`C_{\mathrm{vir}}^{\mathcal{C}}(Y; B)[-n] \longrightarrow C_{\mathrm{vir}}^{\mathcal{A}}(X; B)` of
the virtual complexes of the whole spaces, followed by the global trace of {lean}`𝒜` in the
dimension {lean}`d'`, is the shifted global trace of the restriction in the dimension {lean}`d`,
followed by the reindexing $`T_B^d[-n] \cong T_B^{d'}` of the invariant chains of the obstruction
pair ({name}`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`), up to the sign $`(-1)^{n d}`.
-/
@[reassoc]
theorem virtualComplexReindexInclusionTop_comp_globalTrace (B : Finset A) {d d' : ℤ} (n : ℤ)
    (h : d + n = d') :
    virtualComplexReindexInclusionTop hR k hΓ B n h ≫ 𝒜.globalTrace k hΓ d' B =
      (n * d).negOnePow •
        ((shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
            (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).globalTrace k hΓ d B) ≫
          (invariantChainsFunctorReindexIso ρ k B n (by rw [← h]; ring)).inv.app
            (obstructionPair ρ B)) := by
  rw [virtualComplexReindexInclusionTop_def, Category.assoc,
    virtualComplexReindexIso_inv_app_comp_globalTrace, Linear.comp_units_smul,
    ← Functor.map_comp_assoc, virtualComplexInclusionTop_comp_globalTrace]

/-- *The inclusion along a cut of codimension {lean}`n` preserves the trace on cohomology in the
virtual dimension.* For $`d + n = d'`, the map
$`H^{d'}(C_{\mathrm{vir}}^{\mathcal{C}}(Y; B)[-n]) \longrightarrow H_{\mathrm{vir}}^{d'}(X; B)`
induced by the inclusion of the virtual complexes of the whole spaces, followed by the trace
$`\tau_B : H_{\mathrm{vir}}^{d'}(X; B) \longrightarrow H^0(B_B)` of {lean}`𝒜`, is the identification
$`H^{d'}(C_{\mathrm{vir}}^{\mathcal{C}}(Y; B)[-n]) \cong H_{\mathrm{vir}}^d(Y; B)` of the cohomology
of a shift followed by the trace $`\tau_B` of the restriction in its dimension {lean}`d`. No sign
remains. -/
@[reassoc]
theorem homologyMap_virtualComplexReindexInclusionTop_comp_globalTraceHomology (B : Finset A)
    {d d' : ℤ} (n : ℤ) (h : d + n = d') :
    HomologicalComplex.homologyMap (virtualComplexReindexInclusionTop hR k hΓ B n h) d' ≫
        𝒜.globalTraceHomology k hΓ d' B =
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso (-n) d' d
          (by lia)).hom.app _ ≫
        ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).globalTraceHomology k hΓ d B := by
  -- The identification of the cohomology of a shift is natural.
  have hN : HomologicalComplex.homologyMap
        ((shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-n)).map
          (virtualComplexInclusionTop hR k hΓ d B)) d' ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).shiftIso
          (-n) d' d (by lia)).hom.app ((𝒜.virtualComplex k hΓ d B).obj (op ⊤)) =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).shiftIso
          (-n) d' d (by lia)).hom.app
            ((((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).virtualComplex k hΓ d B).obj
              (op ⊤)) ≫
        HomologicalComplex.homologyMap (virtualComplexInclusionTop hR k hΓ d B) d :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).shiftIso
      (-n) d' d (by lia)).hom.naturality (virtualComplexInclusionTop hR k hΓ d B)
  rw [virtualComplexReindexInclusionTop_def, HomologicalComplex.homologyMap_comp, Category.assoc,
    homologyMap_virtualComplexReindexIso_inv_app_comp_globalTraceHomology, reassoc_of% hN,
    homologyMap_virtualComplexInclusionTop_comp_globalTraceHomology]

end Core

end TauCeti.ImplicitAtlas
