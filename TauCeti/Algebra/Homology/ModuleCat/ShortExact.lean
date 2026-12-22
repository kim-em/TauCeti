/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Connecting maps and boundary preimages in short exact sequences of complexes of modules

Let $`0 \to X_1 \to X_2 \to X_3 \to 0` be a short exact sequence of homological complexes of
modules, and let $`i` and $`j` be related in the complex shape $`c`. When $`X_3` is not exact in
degree $`i`, the image of the boundary map from $`\operatorname{range}(d^{X_1}_{i,j})` into
$`\operatorname{range}(d^{X_2}_{i,j})` can be smaller than the kernel of the boundary map onto
$`\operatorname{range}(d^{X_3}_{i,j})`, with the discrepancy measured by
$`\operatorname{range}(\delta_{i,j})`: an element of $`(X_1)_j` whose image in $`(X_2)_j` is a
boundary is a cycle of $`X_1`, and its homology class is the image under the connecting map
$`\delta_{i,j}` of a homology class in $`H_i(X_3)`. Consequently the preimage
$`\operatorname{comap}(f_j, \operatorname{range}(d^{X_2}_{i,j}))` sits in two short exact sequences
of $`R`-modules:

* $`0 \to \operatorname{range}(d^{X_1}_{i,j}) \to \operatorname{comap}(f_j, \operatorname{range}(d^{X_2}_{i,j})) \to \operatorname{range}(\delta_{i,j}) \to 0`
  ({forward}`CategoryTheory.ShortComplex.ShortExact.exact_inclusion_comapRangeHomologyClass`,
  {forward}`CategoryTheory.ShortComplex.ShortExact.comapRangeHomologyClass_surjective`);
* $`0 \to \operatorname{comap}(f_j, \operatorname{range}(d^{X_2}_{i,j})) \to \operatorname{range}(d^{X_2}_{i,j}) \to \operatorname{range}(d^{X_3}_{i,j}) \to 0`
  ({name}`HomologicalComplex.Hom.exact_comapBoundaryMap_boundaryMap`,
  {name}`HomologicalComplex.Hom.boundaryMap_surjective`).

These two short exact sequences decompose the boundaries of $`X_2` in Milnor's multiplicativity
formula for Reidemeister torsion with homology bases. From the long exact homology sequence,
surjectivity of $`H_i(g)`, vanishing of $`\delta_{i,j}`, and injectivity of $`H_j(f)` are all
equivalent
({forward}`CategoryTheory.ShortComplex.ShortExact.homologyMap_g_surjective_iff_δ_eq_zero`,
{forward}`CategoryTheory.ShortComplex.ShortExact.homologyMap_f_injective_iff_δ_eq_zero`,
{forward}`CategoryTheory.ShortComplex.ShortExact.homologyMap_f_injective_iff_homologyMap_g_surjective`).

For maps $`\varphi : X \longrightarrow Y` and $`\psi : Y \longrightarrow Z` of complexes of modules
with $`\psi` a monomorphism, the short exact sequence
$`\operatorname{cokernel}(\varphi) \longrightarrow \operatorname{cokernel}(\varphi \gg \psi) \longrightarrow \operatorname{cokernel}(\psi)`
({name}`TauCeti.cokernelCompSequence_shortExact`) also has a connecting map on homology, computed on
classes of elements in {forward}`TauCeti.exists_δ_cokernelCompSequence_eq`.

## Main declarations

* {forward}`CategoryTheory.ShortComplex.ShortExact.comapRangeHomologyClass`,
  {forward}`CategoryTheory.ShortComplex.ShortExact.exact_inclusion_comapRangeHomologyClass`,
  {forward}`CategoryTheory.ShortComplex.ShortExact.comapRangeHomologyClass_surjective`: the homology
  class map from the preimage of the boundaries of $`X_2` onto the image of the connecting map, with
  kernel the boundaries of $`X_1`.
* {forward}`CategoryTheory.ShortComplex.ShortExact.homologyMap_g_surjective_iff_δ_eq_zero`,
  {forward}`CategoryTheory.ShortComplex.ShortExact.homologyMap_f_injective_iff_δ_eq_zero`,
  {forward}`CategoryTheory.ShortComplex.ShortExact.homologyMap_f_injective_iff_homologyMap_g_surjective`:
  equivalences between surjectivity of $`H_i(g)`, vanishing of $`\delta_{i,j}`, and injectivity of
  $`H_j(f)`.
* {forward}`TauCeti.exists_δ_cokernelCompSequence_eq`: the connecting map of
  $`\operatorname{cokernel}(\varphi) \longrightarrow \operatorname{cokernel}(\varphi \gg \psi) \longrightarrow \operatorname{cokernel}(\psi)`
  on classes of elements.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.ShortComplex.ShortExact

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {S : ShortComplex (HomologicalComplex (ModuleCat R) c)} (hS : S.ShortExact)

include hS in
/-- Every element of {lean}`S.X₁.X j` whose image in {lean}`S.X₂.X j` lies in the image of
{lean}`S.X₂.d i j` is killed by every outgoing differential of {lean}`S.X₁`. -/
theorem d_apply_eq_zero_of_mem_comap_range_d {i j : ι}
    (z : (LinearMap.range (S.X₂.d i j).hom).comap (S.f.f j).hom) (k : ι) :
    S.X₁.d j k ((Submodule.subtype _) z) = 0 := by
  obtain ⟨x₂, hx₂⟩ := z.property
  exact hS.d_eq_zero_of_f_eq_d_apply i j x₂ z.val hx₂.symm k

include hS in
/-- The homology class in {lean}`S.X₁.homology j` of an element of {lean}`S.X₁.X j` whose image in
{lean}`S.X₂.X j` is a boundary from degree {lean}`i` lies in the image of the connecting map
{lean}`hS.δ i j hij`. -/
theorem moduleCatHomologyClass_mem_range_δ {i j : ι} (hij : c.Rel i j)
    (z : (LinearMap.range (S.X₂.d i j).hom).comap (S.f.f j).hom) :
    S.X₁.moduleCatHomologyClass rfl (Submodule.subtype _)
        (fun w ↦ hS.d_apply_eq_zero_of_mem_comap_range_d w (c.next j)) z ∈
      LinearMap.range (hS.δ i j hij).hom := by
  obtain ⟨x₂, hx₂⟩ := z.property
  have hd₃ : (S.X₃.d i j).hom ((S.g.f i).hom x₂) = 0 := by
    have hcomm : (S.X₃.d i j).hom ((S.g.f i).hom x₂) = (S.g.f j).hom ((S.X₂.d i j).hom x₂) :=
      HomologicalComplex.Hom.comm_apply S.g i j x₂
    rw [hcomm, hx₂, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, S.zero]
    simp
  let z₃ := S.X₃.moduleCatCyclesMk ((S.g.f i).hom x₂) j (c.next_eq' hij) hd₃
  refine ⟨(S.X₃.homologyπ i).hom z₃, ?_⟩
  rw [HomologicalComplex.moduleCatHomologyClass_apply]
  exact hS.moduleCat_δ_homologyπ i j hij z₃ x₂
    (S.X₃.iCycles_moduleCatCyclesMk i _ j (c.next_eq' hij) hd₃).symm _
    ((congrArg (S.f.f j).hom (S.X₁.iCycles_moduleCatCyclesMk j _ _ rfl _)).trans hx₂.symm)

/-- The linear map sending an element of {lean}`S.X₁.X j` whose image in {lean}`S.X₂.X j` is a
boundary from degree {lean}`i` to its homology class in {lean}`LinearMap.range (hS.δ i j hij).hom`.
-/
noncomputable def comapRangeHomologyClass {i j : ι} (hij : c.Rel i j) :
    (LinearMap.range (S.X₂.d i j).hom).comap (S.f.f j).hom →ₗ[R]
      LinearMap.range (hS.δ i j hij).hom :=
  (S.X₁.moduleCatHomologyClass rfl (Submodule.subtype _)
    fun w ↦ hS.d_apply_eq_zero_of_mem_comap_range_d w (c.next j)).codRestrict
    (LinearMap.range (hS.δ i j hij).hom) (hS.moduleCatHomologyClass_mem_range_δ hij)

/-- The underlying homology class of {lean}`hS.comapRangeHomologyClass hij z` is the class of
{lean}`z` as a cycle of {lean}`S.X₁`. -/
theorem coe_comapRangeHomologyClass {i j : ι} (hij : c.Rel i j)
    (z : (LinearMap.range (S.X₂.d i j).hom).comap (S.f.f j).hom) :
    (hS.comapRangeHomologyClass hij z : S.X₁.homology j) =
      (S.X₁.homologyπ j).hom (S.X₁.moduleCatCyclesMk z.val (c.next j) rfl
        (hS.d_apply_eq_zero_of_mem_comap_range_d z (c.next j))) :=
  S.X₁.moduleCatHomologyClass_apply rfl _ _ z

/-- Evaluating {lean}`hS.comapRangeHomologyClass hij` on the underlying element of a cycle
{lean}`z₁` of {lean}`S.X₁` gives {lean}`(S.X₁.homologyπ j).hom z₁`. -/
@[simp]
theorem coe_comapRangeHomologyClass_iCycles {i j : ι} (hij : c.Rel i j) (z₁ : S.X₁.cycles j)
    (hz₁ : (S.X₁.iCycles j).hom z₁ ∈ (LinearMap.range (S.X₂.d i j).hom).comap (S.f.f j).hom) :
    (hS.comapRangeHomologyClass hij ⟨(S.X₁.iCycles j).hom z₁, hz₁⟩ : S.X₁.homology j) =
      (S.X₁.homologyπ j).hom z₁ := by
  rw [coe_comapRangeHomologyClass]
  congr 1
  exact S.X₁.moduleCat_iCycles_injective j (S.X₁.iCycles_moduleCatCyclesMk j _ _ rfl _)

/-- The inclusion of the boundaries of {lean}`S.X₁` into the preimage of the boundaries of
{lean}`S.X₂` and the homology class map {lean}`hS.comapRangeHomologyClass hij` form an exact pair.
-/
theorem exact_inclusion_comapRangeHomologyClass {i j : ι} (hij : c.Rel i j) :
    Function.Exact (Submodule.inclusion (S.f.range_d_le_comap_range_d i j))
      (hS.comapRangeHomologyClass hij) := by
  intro z
  rw [Subtype.ext_iff, ZeroMemClass.coe_zero, comapRangeHomologyClass, LinearMap.codRestrict_apply,
    S.X₁.moduleCatHomologyClass_eq_zero_iff rfl _ _ (c.prev_eq' hij)]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨(S.X₁.d i j).hom y, y, rfl⟩, Subtype.ext hy⟩,
    fun ⟨⟨_, y, rfl⟩, hy⟩ ↦ ⟨y, congrArg Subtype.val hy⟩⟩

/-- Every element in the image of the connecting map {lean}`hS.δ i j hij` is the homology class of
an element of {lean}`S.X₁.X j` whose image in {lean}`S.X₂.X j` is a boundary from degree {lean}`i`.
-/
theorem comapRangeHomologyClass_surjective {i j : ι} (hij : c.Rel i j) :
    Function.Surjective (hS.comapRangeHomologyClass hij) := by
  rintro ⟨_, x₃, rfl⟩
  obtain ⟨z₁, hz₁⟩ := S.X₁.moduleCat_homologyπ_surjective j ((hS.δ i j hij).hom x₃)
  obtain ⟨x₂, -, hx₂, -, -⟩ := hS.moduleCat_exists_d_eq_of_δ_eq i j hij x₃ z₁ hz₁.symm
  exact ⟨⟨(S.X₁.iCycles j).hom z₁, x₂, hx₂⟩,
    Subtype.ext ((hS.coe_comapRangeHomologyClass_iCycles hij z₁ ⟨x₂, hx₂⟩).trans hz₁)⟩

/-- In a short exact sequence of complexes of modules, for {lean}`c.Rel i j`, the induced map
$`H_i(g)` on homology is surjective if and only if the connecting morphism {lean}`hS.δ i j hij`
vanishes. -/
theorem homologyMap_g_surjective_iff_δ_eq_zero {i j : ι} (hij : c.Rel i j) :
    Function.Surjective (HomologicalComplex.homologyMap S.g i).hom ↔ hS.δ i j hij = 0 := by
  rw [← ModuleCat.epi_iff_surjective]
  exact (hS.homology_exact₃ i j hij).epi_f_iff

/-- In a short exact sequence of complexes of modules, for {lean}`c.Rel i j`, the induced map
$`H_j(f)` on homology is injective if and only if the connecting morphism {lean}`hS.δ i j hij`
vanishes. -/
theorem homologyMap_f_injective_iff_δ_eq_zero {i j : ι} (hij : c.Rel i j) :
    Function.Injective (HomologicalComplex.homologyMap S.f j).hom ↔ hS.δ i j hij = 0 := by
  rw [← ModuleCat.mono_iff_injective]
  exact (hS.homology_exact₁ i j hij).mono_g_iff

include hS in
/-- In a short exact sequence of complexes of modules, for {lean}`c.Rel i j`, the induced map
$`H_j(f)` on homology is injective if and only if $`H_i(g)` is surjective. -/
theorem homologyMap_f_injective_iff_homologyMap_g_surjective {i j : ι} (hij : c.Rel i j) :
    Function.Injective (HomologicalComplex.homologyMap S.f j).hom ↔
      Function.Surjective (HomologicalComplex.homologyMap S.g i).hom :=
  (hS.homologyMap_f_injective_iff_δ_eq_zero hij).trans
    (hS.homologyMap_g_surjective_iff_δ_eq_zero hij).symm

end CategoryTheory.ShortComplex.ShortExact

namespace TauCeti

universe w

/-- *The connecting map of the cokernel sequence of a composite, on classes.* Let
$`\varphi : X \longrightarrow Y` and $`\psi : Y \longrightarrow Z` be maps of complexes of modules,
{lean}`ψ` a monomorphism, {lean}`s` an element of {lean}`Z` in degree {lean}`n` and {lean}`t` an
element of {lean}`Y` in degree $`n + 1` with $`\psi t = d s`, such that the image of {lean}`s` in
{lean}`cokernel ψ` is a cycle {lean}`x`. Then the image of {lean}`t` in {lean}`cokernel φ` is a
cycle, and it represents the image of the class of {lean}`x` under the connecting map of
$`\operatorname{cokernel}(\varphi) \longrightarrow \operatorname{cokernel}(\varphi \gg \psi) \longrightarrow \operatorname{cokernel}(\psi)`.
-/
theorem exists_δ_cokernelCompSequence_eq {R : Type*} [Ring R]
    {X Y Z : CochainComplex (ModuleCat.{w} R) ℤ} (φ : X ⟶ Y) (ψ : Y ⟶ Z) [Mono ψ] (n : ℤ)
    (s : Z.X n) (t : Y.X (n + 1)) (hst : (ψ.f (n + 1)).hom t = (Z.d n (n + 1)).hom s)
    (x : (cokernel ψ).X n) (hx : ((cokernel ψ).d n (n + 1)).hom x = 0)
    (hsx : ((cokernel.π ψ).f n).hom s = x) :
    ∃ hc : ((cokernel φ).d (n + 1) (n + 1 + 1)).hom (((cokernel.π φ).f (n + 1)).hom t) = 0,
      ((cokernelCompSequence_shortExact φ ψ).δ n (n + 1) rfl).hom
          (((cokernel ψ).homologyπ n).hom ((cokernel ψ).moduleCatCyclesMk x (n + 1) (by simp) hx)) =
        ((cokernel φ).homologyπ (n + 1)).hom ((cokernel φ).moduleCatCyclesMk
          (((cokernel.π φ).f (n + 1)).hom t) (n + 1 + 1) (by simp) hc) := by
  have hS := cokernelCompSequence_shortExact φ ψ
  have hLg : cokernel.π (φ ≫ ψ) ≫ (kernelCokernelCompSequence.snakeInput φ ψ).L₃.g =
      cokernel.π ψ := by
    simp [kernelCokernelCompSequence.snakeInput]
  have hLf : cokernel.π φ ≫ (kernelCokernelCompSequence.snakeInput φ ψ).L₃.f =
      ψ ≫ cokernel.π (φ ≫ ψ) := by
    simp [kernelCokernelCompSequence.snakeInput]
  have hx₂ : (((kernelCokernelCompSequence.snakeInput φ ψ).L₃.g.f n).hom
      (((cokernel.π (φ ≫ ψ)).f n).hom s)) = x :=
    (congrArg (fun ξ ↦ (ξ.f n).hom s) hLg).trans hsx
  have hz₁ : (((kernelCokernelCompSequence.snakeInput φ ψ).L₃.f.f (n + 1)).hom
      (((cokernel.π φ).f (n + 1)).hom t)) =
      ((cokernel (φ ≫ ψ)).d n (n + 1)).hom (((cokernel.π (φ ≫ ψ)).f n).hom s) := by
    refine (congrArg (fun ξ ↦ (ξ.f (n + 1)).hom t) hLf).trans ?_
    -- `ψ ≫ cokernel.π` applied to `t`, written as a composite of elements.
    change ((cokernel.π (φ ≫ ψ)).f (n + 1)).hom (((ψ).f (n + 1)).hom t) = _
    rw [hst]
    exact (HomologicalComplex.Hom.comm_apply _ _ _ _).symm
  have hcyc : ((cokernel φ).d (n + 1) (n + 1 + 1)).hom (((cokernel.π φ).f (n + 1)).hom t) = 0 :=
    hS.d_eq_zero_of_f_eq_d_apply n (n + 1) _ _ hz₁ _
  exact ⟨hcyc, hS.moduleCat_δ_homologyπ n (n + 1) rfl
    ((cokernel ψ).moduleCatCyclesMk x (n + 1) (by simp) hx)
    (((cokernel.π (φ ≫ ψ)).f n).hom s)
    (hx₂.trans (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _).symm)
    ((cokernel φ).moduleCatCyclesMk (((cokernel.π φ).f (n + 1)).hom t) (n + 1 + 1) (by simp) hcyc)
    ((congrArg _ (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)).trans hz₁)⟩

end TauCeti
