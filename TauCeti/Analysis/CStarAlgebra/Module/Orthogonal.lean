/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.Analysis.CStarAlgebra.Module.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.Submodule
public import TauCeti.Topology.Algebra.Module.Orthogonal

import TauCeti.Analysis.CStarAlgebra.Module.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal complements in Hilbert C⋆-modules

Given a C⋆-submodule $`F`, a {name}`TauCeti.CStarSubmodule` over $`A` in $`E` of a (pre-)Hilbert
C⋆-module $`E`, its orthogonal complement {forward}`TauCeti.CStarSubmodule.orthogonal` of $`F`
consists of all $`y : E` satisfying $`\langle x, y \rangle_A = 0` for all $`x \in F`.

We establish the algebraic and metric properties of $`\operatorname{orthogonal}(F)`:

* {forward}`TauCeti.CStarSubmodule.orthogonal` of $`F` is always a norm-closed C⋆-submodule forming
  a self-adjoint Galois connection on {name}`TauCeti.CStarSubmodule` (over $`A`, in $`E`),
  satisfying $`F \sqcap \operatorname{orthogonal}(F) = \bot`,
  $`F \le \operatorname{orthogonal}(\operatorname{orthogonal}(F))`, and
  $`\operatorname{orthogonal}(\operatorname{topologicalClosure}(F)) = \operatorname{orthogonal}(F)`.
* The canonical addition map {forward}`TauCeti.CStarSubmodule.addₗᵢ` of $`F` and $`G`, a
  $`\mathbb{C}`-linear isometry from the C⋆-module product $`F \times G` to $`E`, for orthogonal
  submodules $`G \le \operatorname{orthogonal}(F)` (and in particular
  {forward}`TauCeti.CStarSubmodule.orthogonalAddₗᵢ` of $`F`) preserves the $`A`-valued inner
  product, the $`A`-action, and the module norm; hence $`F \sqcup G` is norm-closed whenever $`F`
  and $`G` are complete (in particular, $`F \sqcup \operatorname{orthogonal}(F)` is closed when $`E`
  is complete and $`F` is closed).

For orthogonal complementability ($`F \sqcup \operatorname{orthogonal}(F) = \top`), canonical
projections, and characterizations via adjoints and self-adjoint idempotents, see
{module -checked}`TauCeti.Analysis.CStarAlgebra.Module.Complemented.Basic` (and
{module -checked}`TauCeti.Analysis.CStarAlgebra.Module.Complemented.Complex`,
{module -checked}`TauCeti.Analysis.CStarAlgebra.Module.Complemented.Counterexample`).

## Main declarations

* {forward}`TauCeti.CStarSubmodule.orthogonal`: the orthogonal complement of a C⋆-submodule, with
  its Galois connection ({forward (full := TauCeti.CStarSubmodule.orthogonal_gc)}`orthogonal_gc`),
  closedness ({forward (full := TauCeti.CStarSubmodule.isClosed_orthogonal)}`isClosed_orthogonal`),
  and invariance under closure
  ({forward (full := TauCeti.CStarSubmodule.orthogonal_topologicalClosure)}`orthogonal_topologicalClosure`).
* {forward}`TauCeti.CStarSubmodule.addₗᵢ`,
  {forward}`TauCeti.CStarSubmodule.isClosed_sup_of_le_orthogonal`,
  {forward}`TauCeti.CStarSubmodule.orthogonalAddₗᵢ`,
  {forward}`TauCeti.CStarSubmodule.isClosed_sup_orthogonal`,
  {forward}`TauCeti.CStarSubmodule.isClosed_sup_orthogonal_of_isClosed`: orthogonal direct-sum
  isometries and closedness of $`F \sqcup G` and $`F \sqcup \operatorname{orthogonal}(F)`.

## References

* E. Christopher Lance, _Hilbert C⋆-Modules: A Toolkit for Operator Algebraists_, Chapter 1 and
  Chapter 3.
* Iain Raeburn and Dana P. Williams, _Morita Equivalence and Continuous-Trace C⋆-Algebras_,
  Chapter 2.
-/

public section

open MulOpposite
open scoped WithCStarModule

namespace Submodule

section Algebraic

variable {A E : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- The orthogonal complement of any complex submodule with respect to {name}`CStarModule.innerₛₗ`
is stable under the coefficient action {lean}`SMul A E`. -/
theorem smul_mem_orthogonalBilin_innerₛₗ (S : Submodule ℂ E) (a : A) {y : E}
    (hy : y ∈ S.orthogonalBilin (CStarModule.innerₛₗ (A := A))) :
    a • y ∈ S.orthogonalBilin (CStarModule.innerₛₗ (A := A)) := by
  rw [Submodule.mem_orthogonalBilin] at hy ⊢
  intro x hx
  rw [CStarModule.innerₛₗ_apply, CStarModule.inner_smul_right,
    ← CStarModule.innerₛₗ_apply, hy x hx, mul_zero]

end Algebraic

section Analytic

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The orthogonal complement of any complex submodule with respect to {name}`CStarModule.innerₛₗ`
is closed in the module norm. -/
theorem isClosed_orthogonalBilin_innerₛₗ (S : Submodule ℂ E) :
    IsClosed (S.orthogonalBilin (CStarModule.innerₛₗ (A := A)) : Set E) :=
  S.isClosed_orthogonalBilin (CStarModule.innerₛₗ (A := A)) fun x _ ↦
    (TauCeti.PosSemidefCStarModule.continuous_inner (A := A) (E := E)).comp
      ((continuous_const (y := x)).prodMk continuous_id)

end Analytic

end Submodule

namespace TauCeti.CStarSubmodule

/-! ### Orthogonal complements -/

section OrthogonalAlgebraic

variable {A E : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [Norm A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- The orthogonal complement of a C⋆-submodule {lean}`F`, consisting of all $`y : E` such that
$`\langle x, y \rangle_A = 0` for all $`x \in F`. -/
def orthogonal (F : CStarSubmodule A E) : CStarSubmodule A E where
  toSubmodule := F.toSubmodule.orthogonalBilin (CStarModule.innerₛₗ (A := A))
  smul_mem_coeff' a _ hy := F.toSubmodule.smul_mem_orthogonalBilin_innerₛₗ a hy

theorem toSubmodule_orthogonal (F : CStarSubmodule A E) :
    F.orthogonal.toSubmodule = F.toSubmodule.orthogonalBilin (CStarModule.innerₛₗ (A := A)) :=
  (rfl)

@[simp]
theorem mem_orthogonal {F : CStarSubmodule A E} {y : E} :
    y ∈ F.orthogonal ↔ ∀ x ∈ F, inner A x y = 0 :=
  (Iff.rfl)

theorem mem_orthogonal' {F : CStarSubmodule A E} {y : E} :
    y ∈ F.orthogonal ↔ ∀ x ∈ F, inner A y x = 0 := by
  rw [mem_orthogonal]
  exact forall₂_congr fun _ _ ↦ CStarModule.inner_eq_zero_symm

theorem inner_right_of_mem_orthogonal {F : CStarSubmodule A E} {x y : E} (hx : x ∈ F)
    (hy : y ∈ F.orthogonal) : inner A x y = 0 :=
  mem_orthogonal.mp hy x hx

theorem inner_left_of_mem_orthogonal {F : CStarSubmodule A E} {x y : E} (hx : x ∈ F)
    (hy : y ∈ F.orthogonal) : inner A y x = 0 :=
  mem_orthogonal'.mp hy x hx

theorem sub_mem_orthogonal_of_inner_right {F : CStarSubmodule A E} {x y : E}
    (h : ∀ u ∈ F, inner A u x = inner A u y) : x - y ∈ F.orthogonal := by
  rw [mem_orthogonal]
  intro u hu
  rw [CStarModule.inner_sub_right, h u hu, sub_self]

theorem sub_mem_orthogonal_of_inner_left {F : CStarSubmodule A E} {x y : E}
    (h : ∀ u ∈ F, inner A x u = inner A y u) : x - y ∈ F.orthogonal := by
  rw [mem_orthogonal']
  intro u hu
  rw [CStarModule.inner_sub_left, h u hu, sub_self]

theorem le_orthogonal_iff {F G : CStarSubmodule A E} :
    F ≤ G.orthogonal ↔ G ≤ F.orthogonal :=
  ⟨fun h _ hy _ hx ↦ inner_left_of_mem_orthogonal hy (h hx),
    fun h _ hx _ hy ↦ inner_left_of_mem_orthogonal hx (h hy)⟩

/-- {name}`orthogonal` forms a self-adjoint Galois connection on {lean}`CStarSubmodule A E`. -/
theorem orthogonal_gc :
    @GaloisConnection (CStarSubmodule A E) (CStarSubmodule A E)ᵒᵈ _ _
      orthogonal (fun F ↦ (OrderDual.ofDual F).orthogonal) :=
  fun _ _ ↦ le_orthogonal_iff

theorem orthogonal_antitone : Antitone (orthogonal : CStarSubmodule A E → CStarSubmodule A E) :=
  orthogonal_gc.monotone_l

@[gcongr]
theorem orthogonal_le {F G : CStarSubmodule A E} (h : F ≤ G) : G.orthogonal ≤ F.orthogonal :=
  orthogonal_antitone h

theorem le_orthogonal_orthogonal (F : CStarSubmodule A E) : F ≤ F.orthogonal.orthogonal :=
  orthogonal_gc.le_u_l F

theorem orthogonal_orthogonal_monotone {F G : CStarSubmodule A E} (h : F ≤ G) :
    F.orthogonal.orthogonal ≤ G.orthogonal.orthogonal :=
  orthogonal_le (orthogonal_le h)

@[simp]
theorem orthogonal_orthogonal_orthogonal (F : CStarSubmodule A E) :
    F.orthogonal.orthogonal.orthogonal = F.orthogonal :=
  orthogonal_gc.l_u_l_eq_l F

@[simp]
theorem orthogonal_bot : (⊥ : CStarSubmodule A E).orthogonal = ⊤ :=
  orthogonal_gc.l_bot

@[simp]
theorem orthogonal_top : (⊤ : CStarSubmodule A E).orthogonal = ⊥ := by
  let _ := CStarModule.distribSMul A E
  rw [eq_bot_iff]
  intro x hx
  exact (CStarModule.inner_self (A := A)).mp (mem_orthogonal.mp hx x (mem_top x))

@[simp]
theorem orthogonal_eq_top_iff {F : CStarSubmodule A E} : F.orthogonal = ⊤ ↔ F = ⊥ := by
  let _ := CStarModule.distribSMul A E
  refine ⟨fun h ↦ eq_bot_iff.mpr fun x hx ↦ ?_, fun h ↦ by rw [h, orthogonal_bot]⟩
  exact (CStarModule.inner_self (A := A)).mp (mem_orthogonal.mp (h ▸ mem_top x) x hx)

@[simp]
theorem inf_orthogonal_eq_bot (F : CStarSubmodule A E) : F ⊓ F.orthogonal = ⊥ := by
  let _ := CStarModule.distribSMul A E
  rw [eq_bot_iff]
  intro x hx
  exact (CStarModule.inner_self (A := A)).mp (inner_right_of_mem_orthogonal hx.1 hx.2)

theorem orthogonal_disjoint (F : CStarSubmodule A E) : Disjoint F F.orthogonal := by
  rw [disjoint_iff_inf_le, inf_orthogonal_eq_bot]

theorem orthogonal_sup (F G : CStarSubmodule A E) :
    (F ⊔ G).orthogonal = F.orthogonal ⊓ G.orthogonal :=
  orthogonal_gc.l_sup

theorem orthogonal_sSup (S : Set (CStarSubmodule A E)) :
    (sSup S).orthogonal = ⨅ F ∈ S, F.orthogonal :=
  orthogonal_gc.l_sSup

theorem orthogonal_iSup {ι : Sort*} (f : ι → CStarSubmodule A E) :
    (⨆ i, f i).orthogonal = ⨅ i, (f i).orthogonal :=
  orthogonal_gc.l_iSup

end OrthogonalAlgebraic

section OrthogonalRight

variable {A E : Type*} [NonUnitalSeminormedRing A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
  [PartialOrder A] [AddCommGroup E] [Module ℂ E] [SMul Aᵐᵒᵖ E] [Norm E] [CStarModule Aᵐᵒᵖ E]

/-- In a right C⋆-module ({lean}`CStarModule Aᵐᵒᵖ E`), {lean}`y ∈ F.orthogonal` means
$`\langle x, y\rangle_A = 0` for all $`x \in F`. -/
theorem mem_orthogonal_unop_iff {F : CStarSubmodule Aᵐᵒᵖ E} {y : E} :
    y ∈ F.orthogonal ↔ ∀ x ∈ F, unop (inner Aᵐᵒᵖ x y) = 0 := by
  rw [mem_orthogonal]
  refine forall₂_congr fun x _ ↦ ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  exact unop_injective (by simpa using h)

end OrthogonalRight

section OrthogonalAnalytic

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The orthogonal complement of any C⋆-submodule is norm-closed. -/
theorem isClosed_orthogonal (F : CStarSubmodule A E) : IsClosed (F.orthogonal : Set E) :=
  F.toSubmodule.isClosed_orthogonalBilin_innerₛₗ

instance instOrthogonalCompleteSpace [CompleteSpace E] (F : CStarSubmodule A E) :
    CompleteSpace F.orthogonal :=
  (isClosed_orthogonal F).completeSpace_coe

/-- The norm closure of {lean}`F` is always contained in its double orthogonal complement
$`F\bot\bot`. -/
theorem topologicalClosure_le_orthogonal_orthogonal (F : CStarSubmodule A E) :
    F.topologicalClosure ≤ F.orthogonal.orthogonal :=
  topologicalClosure_minimal (le_orthogonal_orthogonal F) (isClosed_orthogonal F.orthogonal)

/-- Taking the topological closure does not change the orthogonal complement. -/
@[simp]
theorem orthogonal_topologicalClosure (F : CStarSubmodule A E) :
    F.topologicalClosure.orthogonal = F.orthogonal :=
  le_antisymm (orthogonal_le (le_topologicalClosure F))
    (le_orthogonal_iff.mp (topologicalClosure_le_orthogonal_orthogonal F))

end OrthogonalAnalytic

/-! ### Orthogonal direct-sum isometry and closedness of $`F \sqcup G` -/

section OrthogonalDirectSum

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- The canonical addition map {lean}`C⋆ᵐᵒᵈ(A, F × G) →ₗᵢ[ℂ] E` sending $`(x, y)` to $`x + y` for
orthogonal C⋆-submodules {lean}`G ≤ F.orthogonal`. It preserves both the {lean}`A`-valued inner
product and the {lean}`A`-action. -/
noncomputable def addₗᵢ (F G : CStarSubmodule A E) (hFG : G ≤ F.orthogonal) :
    C⋆ᵐᵒᵈ(A, F × G) →ₗᵢ[ℂ] E where
  toFun p := (p.1 : E) + (p.2 : E)
  map_add' p q := by
    rw [WithCStarModule.add_fst, WithCStarModule.add_snd]
    exact add_add_add_comm (p.1 : E) (q.1 : E) (p.2 : E) (q.2 : E)
  map_smul' c p := by
    simp only [WithCStarModule.smul_fst, WithCStarModule.smul_snd, SetLike.val_smul,
      RingHom.id_apply, smul_add]
  norm_map' p := by
    have horth : inner A (p.1 : E) (p.2 : E) = 0 :=
      inner_right_of_mem_orthogonal p.1.property (hFG p.2.property)
    have hnorm : ‖(p.1 : E) + (p.2 : E)‖ = ‖p‖ := by
      rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A),
        CStarModule.inner_add_self_of_inner_eq_zero horth, WithCStarModule.prod_norm,
        inner_coe, inner_coe]
    exact hnorm

@[simp]
theorem addₗᵢ_apply (F G : CStarSubmodule A E) (hFG : G ≤ F.orthogonal) (p : C⋆ᵐᵒᵈ(A, F × G)) :
    F.addₗᵢ G hFG p = (p.1 : E) + (p.2 : E) :=
  (rfl)

theorem inner_addₗᵢ (F G : CStarSubmodule A E) (hFG : G ≤ F.orthogonal)
    (p q : C⋆ᵐᵒᵈ(A, F × G)) :
    inner A (F.addₗᵢ G hFG p) (F.addₗᵢ G hFG q) = inner A p q := by
  have h12 : inner A (p.1 : E) (q.2 : E) = 0 :=
    inner_right_of_mem_orthogonal p.1.property (hFG q.2.property)
  have h21 : inner A (p.2 : E) (q.1 : E) = 0 :=
    inner_left_of_mem_orthogonal q.1.property (hFG p.2.property)
  simp [addₗᵢ_apply, CStarModule.inner_add_left, CStarModule.inner_add_right, h12, h21,
    WithCStarModule.prod_inner]

theorem addₗᵢ_smul_coeff (F G : CStarSubmodule A E) (hFG : G ≤ F.orthogonal) (a : A)
    (p : C⋆ᵐᵒᵈ(A, F × G)) :
    F.addₗᵢ G hFG (a • p) = a • F.addₗᵢ G hFG p := by
  let _ := CStarModule.distribSMul A E
  simp [addₗᵢ_apply, smul_add]

@[simp]
theorem range_addₗᵢ (F G : CStarSubmodule A E) (hFG : G ≤ F.orthogonal) :
    LinearMap.range (F.addₗᵢ G hFG).toLinearMap = (F ⊔ G).toSubmodule := by
  let _ := CStarModule.distribSMul A E
  ext z
  simp only [LinearMap.mem_range, LinearIsometry.coe_toLinearMap, addₗᵢ_apply,
    mem_toSubmodule, mem_sup]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, p.1.property, p.2, p.2.property, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨(WithCStarModule.equiv A (F × G)).symm (⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

/-- If {lean}`F` and {lean}`G` are complete orthogonal C⋆-submodules ({lean}`G ≤ F.orthogonal`),
then their algebraic sum $`F \sqcup G` is norm-closed in {lean}`E`. -/
theorem isClosed_sup_of_le_orthogonal {F G : CStarSubmodule A E} (hFG : G ≤ F.orthogonal)
    [CompleteSpace F] [CompleteSpace G] :
    IsClosed ((F ⊔ G : CStarSubmodule A E) : Set E) := by
  have hrange : ((F ⊔ G : CStarSubmodule A E) : Set E) = Set.range (F.addₗᵢ G hFG) := by
    rw [← coe_toSubmodule, ← range_addₗᵢ F G hFG, LinearMap.coe_range,
      LinearIsometry.coe_toLinearMap]
  rw [hrange]
  exact (F.addₗᵢ G hFG).isometry.isUniformInducing.isComplete_range.isClosed

/-- If {lean}`E` is complete and {lean}`F`, {lean}`G` are closed orthogonal C⋆-submodules
({lean}`G ≤ F.orthogonal`), then their algebraic sum $`F \sqcup G` is norm-closed in {lean}`E`. -/
theorem isClosed_sup_of_le_orthogonal_of_isClosed [CompleteSpace E] {F G : CStarSubmodule A E}
    (hFG : G ≤ F.orthogonal) (hF : IsClosed (F : Set E)) (hG : IsClosed (G : Set E)) :
    IsClosed ((F ⊔ G : CStarSubmodule A E) : Set E) := by
  have _ : CompleteSpace F := hF.completeSpace_coe
  have _ : CompleteSpace G := hG.completeSpace_coe
  exact isClosed_sup_of_le_orthogonal hFG

/-- The canonical addition map {lean}`C⋆ᵐᵒᵈ(A, F × F.orthogonal) →ₗᵢ[ℂ] E` sending $`(x, y)` to
$`x + y`. It preserves both the {lean}`A`-valued inner product and the {lean}`A`-action. -/
noncomputable def orthogonalAddₗᵢ (F : CStarSubmodule A E) :
    C⋆ᵐᵒᵈ(A, F × F.orthogonal) →ₗᵢ[ℂ] E :=
  F.addₗᵢ F.orthogonal le_rfl

@[simp]
theorem orthogonalAddₗᵢ_apply (F : CStarSubmodule A E) (p : C⋆ᵐᵒᵈ(A, F × F.orthogonal)) :
    F.orthogonalAddₗᵢ p = (p.1 : E) + (p.2 : E) :=
  F.addₗᵢ_apply F.orthogonal le_rfl p

theorem inner_orthogonalAddₗᵢ (F : CStarSubmodule A E) (p q : C⋆ᵐᵒᵈ(A, F × F.orthogonal)) :
    inner A (F.orthogonalAddₗᵢ p) (F.orthogonalAddₗᵢ q) = inner A p q :=
  F.inner_addₗᵢ F.orthogonal le_rfl p q

theorem orthogonalAddₗᵢ_smul_coeff (F : CStarSubmodule A E) (a : A)
    (p : C⋆ᵐᵒᵈ(A, F × F.orthogonal)) :
    F.orthogonalAddₗᵢ (a • p) = a • F.orthogonalAddₗᵢ p :=
  F.addₗᵢ_smul_coeff F.orthogonal le_rfl a p

@[simp]
theorem range_orthogonalAddₗᵢ (F : CStarSubmodule A E) :
    LinearMap.range F.orthogonalAddₗᵢ.toLinearMap = (F ⊔ F.orthogonal).toSubmodule :=
  F.range_addₗᵢ F.orthogonal le_rfl

/-- If {lean}`F` and {lean}`F.orthogonal` are complete (in particular, if {lean}`E` is complete and
{lean}`F` is closed), then the algebraic orthogonal sum {lean}`F ⊔ F.orthogonal` is norm-closed in
{lean}`E`. -/
theorem isClosed_sup_orthogonal (F : CStarSubmodule A E) [CompleteSpace F]
    [CompleteSpace F.orthogonal] :
    IsClosed ((F ⊔ F.orthogonal : CStarSubmodule A E) : Set E) :=
  isClosed_sup_of_le_orthogonal (F := F) (G := F.orthogonal) le_rfl

/-- If {lean}`E` is complete and {lean}`F` is closed, then the algebraic orthogonal sum
{lean}`F ⊔ F.orthogonal` is norm-closed in {lean}`E`. -/
theorem isClosed_sup_orthogonal_of_isClosed [CompleteSpace E] {F : CStarSubmodule A E}
    (hF : IsClosed (F : Set E)) :
    IsClosed ((F ⊔ F.orthogonal : CStarSubmodule A E) : Set E) :=
  isClosed_sup_of_le_orthogonal_of_isClosed le_rfl hF (isClosed_orthogonal F)

end OrthogonalDirectSum

end TauCeti.CStarSubmodule
