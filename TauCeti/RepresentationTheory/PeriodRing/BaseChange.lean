/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
public import TauCeti.RepresentationTheory.RestrictScalars
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Basic
import TauCeti.Data.Finsupp.MapRange
import scripts.DocRoles

set_option doc.verso true

/-!
# Scalar extension of period invariants and admissibility

For a representation $`\rho : \operatorname{Representation}(R, G, V)` over an $`F`-algebra $`R`, a
free $`R`-algebra $`S` (with no finiteness hypothesis, covering infinite coefficient-field
extensions such as $`E \subseteq \mathbb{Q}_p^{\mathrm{alg}}`), and a period ring $`B` over $`F`
with $`G`-invariant scalar subring $`E`, any $`R`-basis $`bS` of $`S` identifies
$`B \otimes_{F} (S \otimes_{R} V)` with $`\iota \to_0 (B \otimes_{F} V)` compatibly with the
diagonal period action.

Because finitely supported functions have finite support, membership in
{forward_lean (ns := Representation)}`periodInvariantsFilter` for any filter $`l` on $`G` is checked
coordinatewise, yielding an $`E`-linear equivalence
{forward (full := Representation.periodInvariantsFilterBaseChangeEquiv)}`periodInvariantsFilterBaseChangeEquiv`
between $`D_{B,l}(S \otimes_{R} V)` and $`\iota \to_0 D_{B,l}(V)`. Under this identification,
{forward_lean (ns := Representation)}`periodComparisonFilter` on $`S \otimes_{R} V` corresponds to
{name}`Finsupp.mapRange.linearMap` of {forward_lean (ns := Representation)}`periodComparisonFilter`
on $`V`. Consequently, for any nontrivial free $`R`-algebra $`S`, injectivity, surjectivity, and
bijectivity of {forward_lean (ns := Representation)}`periodComparisonFilter` (for arbitrary $`l`)
and of {forward_lean (ns := Representation)}`periodComparison` (globally or over any family of
subgroups) are preserved and reflected by scalar extension from $`R` to $`S`.

## Main definitions

* {forward}`Representation.periodBaseChangeEquiv`:
  $`B \otimes_{F} (S \otimes_{R} V) \simeq_{B} (\iota \to_0 (B \otimes_{F} V))`, a $`B`-linear
  equivalence induced by an $`R`-basis $`bS` of type {name}`Module.Basis` $`\iota` $`R` $`S` (with
  {forward (full := Representation.periodBaseChangeEquiv_tmul)}`periodBaseChangeEquiv_tmul` and
  {forward (full := Representation.periodBaseChangeEquiv_symm_single)}`periodBaseChangeEquiv_symm_single`).
* {forward}`Representation.periodInvariantsFilterBaseChangeEquiv`:
  $`D_{B,l}(S \otimes_{R} V) \simeq_{E} (\iota \to_0 D_{B,l}(V))`, an $`E`-linear equivalence for
  any filter $`l` on $`G` (with
  {forward (full := Representation.coe_periodInvariantsFilterBaseChangeEquiv_apply)}`coe_periodInvariantsFilterBaseChangeEquiv_apply`
  and
  {forward (full := Representation.coe_periodInvariantsFilterBaseChangeEquiv_symm_apply)}`coe_periodInvariantsFilterBaseChangeEquiv_symm_apply`).
* {forward}`Representation.periodInvariantsBaseChangeEquiv`:
  $`D_B(S \otimes_{R} V) \simeq_{E} (\iota \to_0 D_B(V))`, an $`E`-linear equivalence for global
  period invariants (with
  {forward (full := Representation.coe_periodInvariantsBaseChangeEquiv_apply)}`coe_periodInvariantsBaseChangeEquiv_apply`
  and
  {forward (full := Representation.coe_periodInvariantsBaseChangeEquiv_symm_apply)}`coe_periodInvariantsBaseChangeEquiv_symm_apply`).
* {forward}`Representation.periodComparisonFilterBaseChangeDomainEquiv`:
  $`B \otimes_{E} D_{B,l}(S \otimes_{R} V) \simeq_{B} (\iota \to_0 (B \otimes_{E} D_{B,l}(V)))`, a
  $`B`-linear equivalence (with
  {forward (full := Representation.periodComparisonFilterBaseChangeDomainEquiv_tmul)}`periodComparisonFilterBaseChangeDomainEquiv_tmul`).
* {forward}`Representation.periodInvariantsCancelBaseChange`: for a scalar tower $`R \to F \to B`,
  an $`E`-linear equivalence from {name}`Representation.periodInvariants` $`B` $`E` of
  {name}`Representation.baseChange` of $`\rho` to $`F`, to {name}`Representation.periodInvariants`
  $`B` $`E` of $`\rho` induced by
  {name (full := TensorProduct.AlgebraTensorModule.cancelBaseChange)}`AlgebraTensorModule.cancelBaseChange`
  applied to $`R`, $`F`, $`B`, $`B`, $`T` (with
  {forward (full := Representation.coe_periodInvariantsCancelBaseChange)}`coe_periodInvariantsCancelBaseChange`
  and
  {forward (full := Representation.coe_periodInvariantsCancelBaseChange_symm)}`coe_periodInvariantsCancelBaseChange_symm`).

## Main results

* {forward}`Representation.periodBaseChangeEquiv_periodAction`,
  {forward}`Representation.periodBaseChangeEquiv_tensorMap_baseChange`,
  {forward}`Representation.periodBaseChangeEquiv_lsmul_baseChange_algebraMap`,
  {forward}`Representation.tensorMap_baseChange_mem_periodInvariants`,
  {forward}`Representation.mem_periodInvariantsFilter_baseChange_iff`: equivariance, operator/scalar
  compatibility, and coordinatewise characterization of $`l`-invariant periods under scalar
  extension.
* {forward}`Representation.periodBaseChangeEquiv_periodComparisonFilter_apply`,
  {forward}`Representation.periodBaseChangeEquiv_comp_periodComparisonFilter`: compatibility of
  {forward_lean (ns := Representation)}`periodComparisonFilter` with
  {forward (full := Representation.periodBaseChangeEquiv)}`periodBaseChangeEquiv` and
  {name}`Finsupp.mapRange.linearMap`.
* {forward}`Representation.periodComparisonFilter_baseChange_injective_iff`,
  {forward}`Representation.periodComparisonFilter_baseChange_surjective_iff`,
  {forward}`Representation.periodComparisonFilter_baseChange_bijective_iff`: preservation and
  reflection of filter admissibility under free nontrivial scalar extension.
* {forward}`Representation.periodComparison_baseChange_injective_iff`,
  {forward}`Representation.periodComparison_baseChange_surjective_iff`,
  {forward}`Representation.periodComparison_baseChange_bijective_iff`,
  {forward}`Representation.exists_subgroup_periodComparison_baseChange_bijective_iff`: global and
  potential admissibility criteria under scalar extension.
* {forward}`Representation.cancelBaseChange_periodAction`,
  {forward}`Representation.cancelBaseChange_symm_periodAction`,
  {forward}`Representation.cancelBaseChange_periodComparison_apply`,
  {forward}`Representation.cancelBaseChange_comp_periodComparison`,
  {forward}`Representation.periodComparison_baseChange_injective_iff_of_isScalarTower`,
  {forward}`Representation.periodComparison_baseChange_surjective_iff_of_isScalarTower`,
  {forward}`Representation.periodComparison_baseChange_bijective_iff_of_isScalarTower`,
  {forward}`Representation.span_periodInvariants_baseChange_eq_top_iff`,
  {forward}`Representation.periodComparison_baseChange_surjective_iff_span_eq_top_of_isScalarTower`:
  scalar-tower cancellation ($`R \to F \to B`) for the diagonal action,
  {forward_lean (ns := Representation)}`periodComparison`, and the $`B`-spanning condition.

## Provenance

Original formalization with no external formal source; formalizes the coefficient-extension
invariance of period invariants and admissibility in the
{name}`Representation.periodInvariantsFilter` and {name}`Representation.periodComparison` framework.

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), Chapter 5.
* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque *223* (1994), Exp. III.
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

section BasisEquiv

variable {F R S V ι : Type*} [CommSemiring F] [CommSemiring R] [Algebra F R]
  [Semiring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommMonoid V] [Module R V] [Module F V] [IsScalarTower F R V]
  (B : Type*) [CommSemiring B] [Algebra F B]

/-- An {lean}`R`-basis {lean}`bS : Module.Basis ι R S` induces a {lean}`B`-linear coordinate
equivalence {lean}`B ⊗[F] (S ⊗[R] V) ≃ₗ[B] (ι →₀ (B ⊗[F] V))`. -/
noncomputable def periodBaseChangeEquiv (bS : Module.Basis ι R S) :
    B ⊗[F] (S ⊗[R] V) ≃ₗ[B] (ι →₀ (B ⊗[F] V)) := by
  classical
  let eV : S ⊗[R] V ≃ₗ[F] (ι →₀ V) :=
    ((TensorProduct.congr bS.repr (LinearEquiv.refl R V)).trans
      (TensorProduct.finsuppScalarLeft R V ι)).restrictScalars F
  exact (AlgebraTensorModule.congr (LinearEquiv.refl B B) eV).trans
    (TensorProduct.finsuppRight F B B V ι)

/-- Evaluation of {name}`periodBaseChangeEquiv` on pure tensors. -/
@[simp]
theorem periodBaseChangeEquiv_tmul (bS : Module.Basis ι R S) (b : B) (s : S) (v : V) (i : ι) :
    periodBaseChangeEquiv B bS (b ⊗ₜ[F] (s ⊗ₜ[R] v)) i = b ⊗ₜ[F] (bS.repr s i • v) := by
  classical
  simp [periodBaseChangeEquiv, TensorProduct.finsuppRight_apply_tmul_apply,
    TensorProduct.finsuppScalarLeft_apply_tmul_apply]

/-- Action of {lean}`(periodBaseChangeEquiv (F := F) (V := V) B bS).symm` on a single-coordinate
pure tensor. -/
@[simp]
theorem periodBaseChangeEquiv_symm_single (bS : Module.Basis ι R S) (i : ι) (b : B) (v : V) :
    (periodBaseChangeEquiv B bS).symm (Finsupp.single i (b ⊗ₜ[F] v)) =
      b ⊗ₜ[F] (bS i ⊗ₜ[R] v) := by
  classical
  simp [periodBaseChangeEquiv, TensorProduct.finsuppRight_symm_apply_single,
    TensorProduct.finsuppScalarLeft_symm_apply_single]

/-- {name}`periodBaseChangeEquiv` intertwines $`\varphi \otimes` {lean}`f.baseChange S` on
$`B \otimes_{F} (S \otimes_{R} V)` with the coordinatewise action of $`\varphi \otimes f` on
$`B \otimes_{F} V`. -/
@[simp]
theorem periodBaseChangeEquiv_tensorMap_baseChange (bS : Module.Basis ι R S)
    (φ : B →ₐ[F] B) (f : Module.End R V) (x : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        (TensorProduct.map φ.toLinearMap ((f.baseChange S).restrictScalars F) x) i =
      TensorProduct.map φ.toLinearMap (f.restrictScalars F) (periodBaseChangeEquiv B bS x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul b w =>
    induction w using TensorProduct.inductionOn with
    | tmul s v => simp
    | add _ _ hw₁ hw₂ => simp only [TensorProduct.tmul_add, map_add, add_apply, hw₁, hw₂]
  | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]

/-- {name}`periodBaseChangeEquiv` intertwines scalar multiplication by {lean}`algebraMap R S r` on
$`B \otimes_{F} (S \otimes_{R} V)` with coordinatewise scalar multiplication by {lean}`r` on
$`B \otimes_{F} V`. -/
@[simp]
theorem periodBaseChangeEquiv_lsmul_baseChange_algebraMap (bS : Module.Basis ι R S)
    (r : R) (x : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS
        ((Algebra.lsmul F F (S ⊗[R] V) (algebraMap R S r)).baseChange B x) i =
      (Algebra.lsmul F F V r).baseChange B (periodBaseChangeEquiv B bS x i) := by
  have hS : (Algebra.lsmul F F (S ⊗[R] V) (algebraMap R S r)).baseChange B x =
      TensorProduct.map (AlgHom.id F B).toLinearMap
        (((Algebra.lsmul R R V r).baseChange S).restrictScalars F) x :=
    LinearMap.congr_fun
      (TensorProduct.ext' fun b w ↦ TensorProduct.inductionOn w
        (fun s v ↦ by simp [TensorProduct.smul_tmul'])
        fun _ _ h₁ h₂ ↦ by simp only [TensorProduct.tmul_add, map_add, h₁, h₂]) x
  have hV : (Algebra.lsmul F F V r).baseChange B (periodBaseChangeEquiv B bS x i) =
      TensorProduct.map (AlgHom.id F B).toLinearMap
        ((Algebra.lsmul R R V r).restrictScalars F) (periodBaseChangeEquiv B bS x i) :=
    LinearMap.congr_fun (TensorProduct.ext' fun b v ↦ by simp) _
  rw [hS, hV]
  exact periodBaseChangeEquiv_tensorMap_baseChange B bS (AlgHom.id F B)
    (Algebra.lsmul R R V r) x i

end BasisEquiv

section InvariantsAndComparison

variable {F R S G V ι : Type*} [Field F] [CommSemiring R] [Algebra F R]
  [Ring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower F R V]
  [Monoid G] (B : Type*) [CommRing B] [Algebra F B] [MulSemiringAction G B]
  [SMulCommClass G F B]

/-- {name}`periodBaseChangeEquiv` intertwines the diagonal period action on $`S \otimes_{R} V` with
the coordinatewise diagonal period action on {lean}`V`. -/
@[simp]
theorem periodBaseChangeEquiv_periodAction (bS : Module.Basis ι R S) (ρ : Representation R G V)
    (g : G) (x : B ⊗[F] (S ⊗[R] V)) (i : ι) :
    periodBaseChangeEquiv B bS (((ρ.baseChange S).restrictScalars F).periodAction B g x) i =
      (ρ.restrictScalars F).periodAction B g (periodBaseChangeEquiv B bS x i) := by
  rw [periodAction_apply, periodAction_apply]
  have hS : ((ρ.baseChange S).restrictScalars F) g = ((ρ g).baseChange S).restrictScalars F :=
    LinearMap.ext fun _ ↦ by simp
  have hV : (ρ.restrictScalars F) g = (ρ g).restrictScalars F :=
    LinearMap.ext fun _ ↦ by simp
  rw [hS, hV]
  exact periodBaseChangeEquiv_tensorMap_baseChange B bS
    (MulSemiringAction.toAlgHom F B g) (ρ g) x i

variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- Membership in $`\operatorname{periodInvariantsFilter}(B, E, l)` for $`S \otimes_{R} V` is
checked coordinatewise along any {lean}`R`-basis of {lean}`S`. -/
theorem mem_periodInvariantsFilter_baseChange_iff (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) (x : B ⊗[F] (S ⊗[R] V)) :
    x ∈ ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l ↔
      ∀ i, periodBaseChangeEquiv B bS x i ∈ (ρ.restrictScalars F).periodInvariantsFilter B E l := by
  simp only [mem_periodInvariantsFilter_iff]
  refine ⟨fun hx i ↦ hx.mono fun g hg ↦ ?_, fun hx ↦ ?_⟩
  · rw [← periodBaseChangeEquiv_periodAction, hg]
  · have hfin : ∀ᶠ g in l, ∀ i ∈ (periodBaseChangeEquiv B bS x).support,
        (ρ.restrictScalars F).periodAction B g (periodBaseChangeEquiv B bS x i) =
          periodBaseChangeEquiv B bS x i :=
      Filter.eventually_all_finset _ |>.mpr fun i _ ↦ hx i
    refine hfin.mono fun g hg ↦ (periodBaseChangeEquiv B bS).injective (Finsupp.ext fun i ↦ ?_)
    rw [periodBaseChangeEquiv_periodAction]
    by_cases hi : i ∈ (periodBaseChangeEquiv B bS x).support
    · exact hg i hi
    · rw [Finsupp.notMem_support_iff.mp hi, map_zero]

/-- If $`\varphi \otimes f` preserves $`D_B(\rho)`, then $`\varphi \otimes` {lean}`f.baseChange S`
preserves $`D_B` of {lean}`ρ.baseChange S`. -/
theorem tensorMap_baseChange_mem_periodInvariants (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (φ : B →ₐ[F] B) (f : Module.End R V)
    (hmem : ∀ x ∈ (ρ.restrictScalars F).periodInvariants B E,
      TensorProduct.map φ.toLinearMap (f.restrictScalars F) x ∈
        (ρ.restrictScalars F).periodInvariants B E)
    {x : B ⊗[F] (S ⊗[R] V)}
    (hx : x ∈ ((ρ.baseChange S).restrictScalars F).periodInvariants B E) :
    TensorProduct.map φ.toLinearMap ((f.baseChange S).restrictScalars F) x ∈
      ((ρ.baseChange S).restrictScalars F).periodInvariants B E := by
  rw [← periodInvariantsFilter_top, mem_periodInvariantsFilter_baseChange_iff B E bS ρ] at hx ⊢
  intro i
  rw [periodInvariantsFilter_top (B := B) (E := E), periodBaseChangeEquiv_tensorMap_baseChange]
  exact hmem _ ((periodInvariantsFilter_top (B := B) (E := E) (ρ := ρ.restrictScalars F)) ▸ hx i)

/-- {name}`periodBaseChangeEquiv` restricts to an {lean}`E`-linear equivalence between
{lean}`l`-invariant periods of $`S \otimes_{R} V` and finitely supported families of
{lean}`l`-invariant periods of {lean}`V`. -/
noncomputable def periodInvariantsFilterBaseChangeEquiv (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) :
    ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l ≃ₗ[E]
      (ι →₀ (ρ.restrictScalars F).periodInvariantsFilter B E l) where
  toFun x :=
    { toFun := fun i ↦ ⟨periodBaseChangeEquiv B bS x.val i,
        (mem_periodInvariantsFilter_baseChange_iff B E bS ρ l x.val).mp x.prop i⟩
      support := (periodBaseChangeEquiv B bS x.val).support
      mem_support_toFun := fun i ↦ by simp [Subtype.ext_iff] }
  invFun y :=
    ⟨(periodBaseChangeEquiv B bS).symm (y.mapRange Subtype.val rfl),
      (mem_periodInvariantsFilter_baseChange_iff B E bS ρ l _).mpr fun i ↦ by
        simp⟩
  map_add' x y := by ext i; simp
  map_smul' e x := by
    ext i
    simp only [SetLike.val_smul, ← algebraMap_smul B e, LinearEquiv.map_smul,
      FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply, Finsupp.coe_mk]
  left_inv x := Subtype.ext <| (periodBaseChangeEquiv B bS).injective <| by ext i; simp
  right_inv y := by ext i; simp

/-- Evaluation of {name}`periodInvariantsFilterBaseChangeEquiv` at coordinate {lean}`i`. -/
@[simp]
theorem coe_periodInvariantsFilterBaseChangeEquiv_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G)
    (x : ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l) (i : ι) :
    (periodInvariantsFilterBaseChangeEquiv B E bS ρ l x i : B ⊗[F] V) =
      periodBaseChangeEquiv B bS x.val i := by
  rfl

/-- Evaluation of {lean}`(periodInvariantsFilterBaseChangeEquiv (F := F) B E bS ρ l).symm` as an
element of $`B \otimes_{F} (S \otimes_{R} V)`. -/
@[simp]
theorem coe_periodInvariantsFilterBaseChangeEquiv_symm_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G)
    (y : ι →₀ (ρ.restrictScalars F).periodInvariantsFilter B E l) :
    ((periodInvariantsFilterBaseChangeEquiv B E bS ρ l).symm y : B ⊗[F] (S ⊗[R] V)) =
      (periodBaseChangeEquiv B bS).symm (y.mapRange Subtype.val rfl) := by
  rfl

/-- {name}`periodBaseChangeEquiv` restricts to an {lean}`E`-linear equivalence between global period
invariants of $`S \otimes_{R} V` and finitely supported families of global period invariants of
{lean}`V`. -/
noncomputable def periodInvariantsBaseChangeEquiv (bS : Module.Basis ι R S)
    (ρ : Representation R G V) :
    ((ρ.baseChange S).restrictScalars F).periodInvariants B E ≃ₗ[E]
      (ι →₀ (ρ.restrictScalars F).periodInvariants B E) :=
  (LinearEquiv.ofEq _ _ (periodInvariantsFilter_top _).symm).trans
    ((periodInvariantsFilterBaseChangeEquiv B E bS ρ ⊤).trans
      (Finsupp.mapRange.linearEquiv (LinearEquiv.ofEq _ _ (periodInvariantsFilter_top _))))

/-- Evaluation of {name}`periodInvariantsBaseChangeEquiv` at coordinate {lean}`i`. -/
@[simp]
theorem coe_periodInvariantsBaseChangeEquiv_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (x : ((ρ.baseChange S).restrictScalars F).periodInvariants B E) (i : ι) :
    (periodInvariantsBaseChangeEquiv B E bS ρ x i : B ⊗[F] V) =
      periodBaseChangeEquiv B bS x.val i := by
  simp [periodInvariantsBaseChangeEquiv]

/-- Evaluation of {lean}`(periodInvariantsBaseChangeEquiv (F := F) B E bS ρ).symm` as an element of
$`B \otimes_{F} (S \otimes_{R} V)`. -/
@[simp]
theorem coe_periodInvariantsBaseChangeEquiv_symm_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V)
    (y : ι →₀ (ρ.restrictScalars F).periodInvariants B E) :
    ((periodInvariantsBaseChangeEquiv B E bS ρ).symm y : B ⊗[F] (S ⊗[R] V)) =
      (periodBaseChangeEquiv B bS).symm (y.mapRange Subtype.val rfl) := by
  refine (periodBaseChangeEquiv B bS).injective (Finsupp.ext fun i ↦ ?_)
  simp [← coe_periodInvariantsBaseChangeEquiv_apply B E bS ρ]

/-- The {lean}`B`-linear equivalence on the domain of {name}`periodComparisonFilter` induced by an
{lean}`R`-basis of {lean}`S`. -/
noncomputable def periodComparisonFilterBaseChangeDomainEquiv (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) :
    B ⊗[E] ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l ≃ₗ[B]
      (ι →₀ (B ⊗[E] (ρ.restrictScalars F).periodInvariantsFilter B E l)) := by
  classical
  exact (AlgebraTensorModule.congr (LinearEquiv.refl B B)
    (periodInvariantsFilterBaseChangeEquiv B E bS ρ l)).trans
    (TensorProduct.finsuppRight E B B _ ι)

/-- Evaluation of {name}`periodComparisonFilterBaseChangeDomainEquiv` on pure tensors. -/
@[simp]
theorem periodComparisonFilterBaseChangeDomainEquiv_tmul (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) (b : B)
    (x : ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l) (i : ι) :
    periodComparisonFilterBaseChangeDomainEquiv B E bS ρ l (b ⊗ₜ[E] x) i =
      b ⊗ₜ[E] periodInvariantsFilterBaseChangeEquiv B E bS ρ l x i := by
  classical
  simp [periodComparisonFilterBaseChangeDomainEquiv, TensorProduct.finsuppRight_apply_tmul_apply]

/-- {name}`periodComparisonFilter` on $`S \otimes_{R} V` corresponds under
{name}`periodBaseChangeEquiv` to the coordinatewise {name}`periodComparisonFilter` on {lean}`V`. -/
@[simp]
theorem periodBaseChangeEquiv_periodComparisonFilter_apply (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G)
    (a : B ⊗[E] ((ρ.baseChange S).restrictScalars F).periodInvariantsFilter B E l) :
    periodBaseChangeEquiv B bS
        (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l a) =
      Finsupp.mapRange.linearMap ((ρ.restrictScalars F).periodComparisonFilter B E l)
        (periodComparisonFilterBaseChangeDomainEquiv B E bS ρ l a) := by
  induction a using TensorProduct.inductionOn with
  | tmul b x =>
    ext i
    simp [periodComparisonFilter_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Function-level factorization of {name}`periodComparisonFilter` on $`S \otimes_{R} V` through
{name}`periodBaseChangeEquiv` and {name}`Finsupp.mapRange.linearMap`. -/
theorem periodBaseChangeEquiv_comp_periodComparisonFilter (bS : Module.Basis ι R S)
    (ρ : Representation R G V) (l : Filter G) :
    ⇑(periodBaseChangeEquiv B bS) ∘
        ⇑(((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) =
      ⇑(Finsupp.mapRange.linearMap (α := ι)
          ((ρ.restrictScalars F).periodComparisonFilter B E l)) ∘
        ⇑(periodComparisonFilterBaseChangeDomainEquiv (F := F) B E bS ρ l) :=
  funext (periodBaseChangeEquiv_periodComparisonFilter_apply B E bS ρ l)

end InvariantsAndComparison

section Admissibility

variable {F R S G V : Type*} [Field F] [CommSemiring R] [Algebra F R]
  [Ring S] [Algebra F S] [Algebra R S] [IsScalarTower F R S]
  [Module.Free R S] [Nontrivial S]
  [AddCommGroup V] [Module R V] [Module F V] [IsScalarTower F R V]
  [Monoid G] (B E : Type*) [CommRing B] [Algebra F B] [MulSemiringAction G B]
  [SMulCommClass G F B] [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- For a nontrivial free {lean}`R`-algebra {lean}`S`, injectivity of
$`\operatorname{periodComparisonFilter}(B, E, l)` is preserved and reflected by scalar extension
from {lean}`R` to {lean}`S`. -/
theorem periodComparisonFilter_baseChange_injective_iff (ρ : Representation R G V) (l : Filter G) :
    Function.Injective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) ↔
      Function.Injective ((ρ.restrictScalars F).periodComparisonFilter B E l) := by
  let bS := Module.Free.chooseBasis R S
  have : Nonempty (Module.Free.ChooseBasisIndex R S) := bS.index_nonempty
  rw [← EquivLike.comp_injective _ (periodBaseChangeEquiv B bS),
    periodBaseChangeEquiv_comp_periodComparisonFilter B E bS ρ l, EquivLike.injective_comp]
  exact Finsupp.mapRange_injective_iff (map_zero _)

/-- For a nontrivial free {lean}`R`-algebra {lean}`S`, surjectivity of
$`\operatorname{periodComparisonFilter}(B, E, l)` is preserved and reflected by scalar extension
from {lean}`R` to {lean}`S`. -/
theorem periodComparisonFilter_baseChange_surjective_iff (ρ : Representation R G V) (l : Filter G) :
    Function.Surjective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) ↔
      Function.Surjective ((ρ.restrictScalars F).periodComparisonFilter B E l) := by
  let bS := Module.Free.chooseBasis R S
  have : Nonempty (Module.Free.ChooseBasisIndex R S) := bS.index_nonempty
  rw [← EquivLike.comp_surjective _ (periodBaseChangeEquiv B bS),
    periodBaseChangeEquiv_comp_periodComparisonFilter B E bS ρ l, EquivLike.surjective_comp]
  exact Finsupp.mapRange_surjective_iff (map_zero _)

/-- For a nontrivial free {lean}`R`-algebra {lean}`S`, bijectivity of
$`\operatorname{periodComparisonFilter}(B, E, l)` is preserved and reflected by scalar extension
from {lean}`R` to {lean}`S`. -/
theorem periodComparisonFilter_baseChange_bijective_iff (ρ : Representation R G V) (l : Filter G) :
    Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparisonFilter B E l) ↔
      Function.Bijective ((ρ.restrictScalars F).periodComparisonFilter B E l) :=
  and_congr (periodComparisonFilter_baseChange_injective_iff B E ρ l)
    (periodComparisonFilter_baseChange_surjective_iff B E ρ l)

/-- For a nontrivial free {lean}`R`-algebra {lean}`S`, injectivity of
$`\operatorname{periodComparison}(B, E)` is preserved and reflected by scalar extension from
{lean}`R` to {lean}`S`. -/
theorem periodComparison_baseChange_injective_iff (ρ : Representation R G V) :
    Function.Injective (((ρ.baseChange S).restrictScalars F).periodComparison B E) ↔
      Function.Injective ((ρ.restrictScalars F).periodComparison B E) := by
  rw [← periodComparisonFilter_injective_top_iff, ← periodComparisonFilter_injective_top_iff,
    periodComparisonFilter_baseChange_injective_iff]

/-- For a nontrivial free {lean}`R`-algebra {lean}`S`, surjectivity of
$`\operatorname{periodComparison}(B, E)` is preserved and reflected by scalar extension from
{lean}`R` to {lean}`S`. -/
theorem periodComparison_baseChange_surjective_iff (ρ : Representation R G V) :
    Function.Surjective (((ρ.baseChange S).restrictScalars F).periodComparison B E) ↔
      Function.Surjective ((ρ.restrictScalars F).periodComparison B E) := by
  rw [← periodComparisonFilter_surjective_top_iff, ← periodComparisonFilter_surjective_top_iff,
    periodComparisonFilter_baseChange_surjective_iff]

/-- For a nontrivial free {lean}`R`-algebra {lean}`S`, bijectivity of
$`\operatorname{periodComparison}(B, E)` is preserved and reflected by scalar extension from
{lean}`R` to {lean}`S`. -/
theorem periodComparison_baseChange_bijective_iff (ρ : Representation R G V) :
    Function.Bijective (((ρ.baseChange S).restrictScalars F).periodComparison B E) ↔
      Function.Bijective ((ρ.restrictScalars F).periodComparison B E) :=
  and_congr (periodComparison_baseChange_injective_iff B E ρ)
    (periodComparison_baseChange_surjective_iff B E ρ)

/-- Potential admissibility (admissibility after restriction to some subgroup in a family {lean}`P`)
is preserved and reflected by nontrivial free scalar extension. -/
theorem exists_subgroup_periodComparison_baseChange_bijective_iff {G : Type*} [Group G]
    [MulSemiringAction G B] [SMulCommClass G F B] [SMulCommClass G E B]
    (ρ : Representation R G V) (P : Subgroup G → Prop) :
    (∃ H : Subgroup G, P H ∧ Function.Bijective
        (periodComparison B (((ρ.baseChange S).restrictScalars F).comp H.subtype) E)) ↔
      (∃ H : Subgroup G, P H ∧ Function.Bijective
        (periodComparison B ((ρ.restrictScalars F).comp H.subtype) E)) := by
  refine exists_congr fun H ↦ and_congr_right fun _ ↦ ?_
  let ρH : Representation R H V := ρ.comp H.subtype
  have h1 : ((ρ.baseChange S).restrictScalars F).comp H.subtype =
      (ρH.baseChange S).restrictScalars F := by
    ext g x; simp [ρH]
  have h2 : (ρ.restrictScalars F).comp H.subtype = ρH.restrictScalars F := by
    ext g x; simp [ρH]
  rw [h1, h2]
  exact periodComparison_baseChange_bijective_iff B E ρH

end Admissibility

section CancelBaseChange

variable {R G T : Type*} (F B : Type*) [CommSemiring R] [CommSemiring F] [Algebra R F]
  [CommSemiring B] [Algebra R B] [Algebra F B] [IsScalarTower R F B]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G R B] [SMulCommClass G F B]
  [AddCommMonoid T] [Module R T]

/-- {lean}`AlgebraTensorModule.cancelBaseChange R F B B T` intertwines the diagonal
{lean}`G`-actions on $`B \otimes_{F} (F \otimes_{R} T)` and $`B \otimes_{R} T`. -/
theorem cancelBaseChange_periodAction (ρ : Representation R G T) (g : G)
    (x : B ⊗[F] (F ⊗[R] T)) :
    AlgebraTensorModule.cancelBaseChange R F B B T ((ρ.baseChange F).periodAction B g x) =
      ρ.periodAction B g (AlgebraTensorModule.cancelBaseChange R F B B T x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
    induction y using TensorProduct.inductionOn with
    | tmul f t => simp [AlgebraTensorModule.cancelBaseChange_tmul, smul_comm g f b]
    | add y₁ y₂ hy₁ hy₂ => simp only [tmul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]

/-- {lean}`(AlgebraTensorModule.cancelBaseChange R F B B T).symm` intertwines the diagonal
{lean}`G`-actions on $`B \otimes_{R} T` and $`B \otimes_{F} (F \otimes_{R} T)`. -/
theorem cancelBaseChange_symm_periodAction (ρ : Representation R G T) (g : G) (x : B ⊗[R] T) :
    (AlgebraTensorModule.cancelBaseChange R F B B T).symm (ρ.periodAction B g x) =
      (ρ.baseChange F).periodAction B g
        ((AlgebraTensorModule.cancelBaseChange R F B B T).symm x) := by
  apply (AlgebraTensorModule.cancelBaseChange R F B B T).injective
  rw [LinearEquiv.apply_symm_apply, cancelBaseChange_periodAction, LinearEquiv.apply_symm_apply]

variable (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass R E B] [SMulCommClass F E B]
  [SMulCommClass G E B]

/-- Scalar-tower cancellation induces an {lean}`E`-linear equivalence between the period invariants
of {lean}`ρ.baseChange F` and those of {lean}`ρ`. -/
def periodInvariantsCancelBaseChange (ρ : Representation R G T) :
    (ρ.baseChange F).periodInvariants B E ≃ₗ[E] ρ.periodInvariants B E :=
  ((AlgebraTensorModule.cancelBaseChange R F B B T).restrictScalars E).ofSubmodules
    ((ρ.baseChange F).periodInvariants B E) (ρ.periodInvariants B E) <| by
    ext y
    simp only [Submodule.mem_map_equiv, LinearEquiv.restrictScalars_symm_apply,
      mem_periodInvariants_iff]
    refine ⟨fun h g ↦ ?_, fun h g ↦ ?_⟩
    · apply (AlgebraTensorModule.cancelBaseChange R F B B T).symm.injective
      rw [cancelBaseChange_symm_periodAction, h g]
    · rw [← cancelBaseChange_symm_periodAction, h g]

/-- Underlying value of {name}`periodInvariantsCancelBaseChange`. -/
@[simp]
theorem coe_periodInvariantsCancelBaseChange (ρ : Representation R G T)
    (x : (ρ.baseChange F).periodInvariants B E) :
    (periodInvariantsCancelBaseChange F B E ρ x : B ⊗[R] T) =
      AlgebraTensorModule.cancelBaseChange R F B B T x.val := by rfl

/-- Underlying value of {lean}`(periodInvariantsCancelBaseChange F B E ρ).symm`. -/
@[simp]
theorem coe_periodInvariantsCancelBaseChange_symm (ρ : Representation R G T)
    (y : ρ.periodInvariants B E) :
    ((periodInvariantsCancelBaseChange F B E ρ).symm y : B ⊗[F] (F ⊗[R] T)) =
      (AlgebraTensorModule.cancelBaseChange R F B B T).symm y.val := by rfl

/-- Scalar-tower cancellation intertwines the comparison maps of {lean}`ρ.baseChange F` and
{lean}`ρ`. -/
theorem cancelBaseChange_periodComparison_apply (ρ : Representation R G T)
    (z : B ⊗[E] (ρ.baseChange F).periodInvariants B E) :
    AlgebraTensorModule.cancelBaseChange R F B B T ((ρ.baseChange F).periodComparison B E z) =
      ρ.periodComparison B E (AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (periodInvariantsCancelBaseChange F B E ρ) z) := by
  have h : (AlgebraTensorModule.cancelBaseChange R F B B T).toLinearMap.comp
      ((ρ.baseChange F).periodComparison B E) =
      (ρ.periodComparison B E).comp (AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (periodInvariantsCancelBaseChange F B E ρ)).toLinearMap := by
    apply AlgebraTensorModule.ext
    intro b x
    simp
  exact LinearMap.congr_fun h z

/-- Function-level factorization of {name}`periodComparison` on $`F \otimes_{R} T` through
{name}`AlgebraTensorModule.cancelBaseChange` and {name}`periodInvariantsCancelBaseChange`. -/
theorem cancelBaseChange_comp_periodComparison (ρ : Representation R G T) :
    ⇑(AlgebraTensorModule.cancelBaseChange R F B B T) ∘
        ⇑((ρ.baseChange F).periodComparison B E) =
      ⇑(ρ.periodComparison B E) ∘ ⇑(AlgebraTensorModule.congr (LinearEquiv.refl B B)
        (periodInvariantsCancelBaseChange F B E ρ)) :=
  funext (cancelBaseChange_periodComparison_apply F B E ρ)

/-- Injectivity of {name}`periodComparison` is invariant under scalar-tower cancellation
$`R \to F \to B`. -/
theorem periodComparison_baseChange_injective_iff_of_isScalarTower (ρ : Representation R G T) :
    Function.Injective ((ρ.baseChange F).periodComparison B E) ↔
      Function.Injective (ρ.periodComparison B E) := by
  rw [← EquivLike.comp_injective _ (AlgebraTensorModule.cancelBaseChange R F B B T),
    cancelBaseChange_comp_periodComparison F B E ρ, EquivLike.injective_comp]

/-- Surjectivity of {name}`periodComparison` is invariant under scalar-tower cancellation
$`R \to F \to B`. -/
theorem periodComparison_baseChange_surjective_iff_of_isScalarTower (ρ : Representation R G T) :
    Function.Surjective ((ρ.baseChange F).periodComparison B E) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  rw [← EquivLike.comp_surjective _ (AlgebraTensorModule.cancelBaseChange R F B B T),
    cancelBaseChange_comp_periodComparison F B E ρ, EquivLike.surjective_comp]

/-- Bijectivity of {name}`periodComparison` is invariant under scalar-tower cancellation
$`R \to F \to B`. -/
theorem periodComparison_baseChange_bijective_iff_of_isScalarTower (ρ : Representation R G T) :
    Function.Bijective ((ρ.baseChange F).periodComparison B E) ↔
      Function.Bijective (ρ.periodComparison B E) :=
  (periodComparison_baseChange_injective_iff_of_isScalarTower F B E ρ).and
    (periodComparison_baseChange_surjective_iff_of_isScalarTower F B E ρ)

/-- The {lean}`B`-spanning condition for period invariants is invariant under $`R \to F \to B`. -/
theorem span_periodInvariants_baseChange_eq_top_iff (ρ : Representation R G T) :
    Submodule.span B ((ρ.baseChange F).periodInvariants B E : Set (B ⊗[F] (F ⊗[R] T))) = ⊤ ↔
      Submodule.span B (ρ.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  ((ρ.baseChange F).periodComparison_surjective_iff_span_eq_top B E).symm.trans <|
    (periodComparison_baseChange_surjective_iff_of_isScalarTower F B E ρ).trans
      (ρ.periodComparison_surjective_iff_span_eq_top B E)

/-- Surjectivity of {name}`periodComparison` on {lean}`ρ.baseChange F` is equivalent to
{lean}`ρ.periodInvariants B E` spanning $`B \otimes_{R} T` over {lean}`B`. -/
theorem periodComparison_baseChange_surjective_iff_span_eq_top_of_isScalarTower
    (ρ : Representation R G T) :
    Function.Surjective ((ρ.baseChange F).periodComparison B E) ↔
      Submodule.span B (ρ.periodInvariants B E : Set (B ⊗[R] T)) = ⊤ :=
  (periodComparison_baseChange_surjective_iff_of_isScalarTower F B E ρ).trans
    (ρ.periodComparison_surjective_iff_span_eq_top B E)

end CancelBaseChange

end Representation
