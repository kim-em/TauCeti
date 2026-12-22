/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.TateModule.Snake
import scripts.DocRoles

set_option doc.verso true

/-!
# The Tate module of a torus

Let $`f : \Lambda \to E` be an injective additive map and $`T = E / f(\Lambda)` the orbit space of
translation by its range, for instance a lattice $`\Lambda` in a real vector space $`E` and its
torus. This file specializes {module}`TauCeti.Algebra.Module.Torsion.TateModule.Snake` to the short
exact sequence $`0 \to \Lambda \to E \to T \to 0`. If multiplication by $`p` is bijective on $`E`,
the connecting isomorphisms $`T[p^n] \simeq \Lambda / p^n\Lambda` are compatible with the transition
maps: multiplication by $`p` on $`T[p^{n+1}] \to T[p^n]` corresponds to reduction
$`\Lambda / p^{n+1}\Lambda \to \Lambda / p^n\Lambda`
({forward}`LinearMap.orbitRelQuotientTateModuleLevelδ_transition`). Passing to the inverse limit
identifies the $`p`-adic Tate module {name}`TauCeti.TateModule` $`p` $`T` with the $`p`-adic
completion of $`\Lambda` ({forward}`LinearMap.orbitRelQuotientTateModuleδEquiv`), and for finitely
generated $`\Lambda` with $`\mathbb{Z}^{\wedge}_p \otimes \Lambda`, $`\mathbb{Z}^{\wedge}_p` the
$`p`-adic completion of $`\mathbb{Z}` ({forward}`LinearMap.orbitRelQuotientTateModuleδEquivTensor`).

Both identifications are additive equivalences, with targets Mathlib's {name}`AdicCompletion` for
the ideal $`(p)` of $`\mathbb{Z}`. For prime $`p` and finitely generated $`\Lambda`, the Tate module
is $`\mathbb{Z}_p \otimes \Lambda` as a $`\mathbb{Z}_p`-module
({forward}`LinearMap.orbitRelQuotientTateModuleδPadicEquiv`).

## Main definitions

* {forward}`LinearMap.orbitRelQuotientTateModuleLevelδ`: the connecting map
  $`T[p^n] \to \Lambda / (p)^n\Lambda`.
* {forward}`LinearMap.orbitRelQuotientTateModuleδEquiv`: $`T_p T \simeq \lim \Lambda / p^n\Lambda`,
  the $`p`-adic completion, when multiplication by $`p` is bijective on $`E`.
* {forward}`LinearMap.orbitRelQuotientTateModuleδEquivTensor`:
  $`T_p T \simeq \mathbb{Z}^{\wedge}_p \otimes \Lambda` for finitely generated $`\Lambda`, when
  multiplication by $`p` is bijective on $`E`.
* {forward}`LinearMap.orbitRelQuotientTateModuleδPadicEquiv`: a $`\mathbb{Z}_p`-linear equivalence
  $`T_p T \simeq \mathbb{Z}_p \otimes \Lambda` for prime $`p` and finitely generated $`\Lambda`,
  when multiplication by $`p` is bijective on $`E`.

## Main statements

* {forward}`LinearMap.orbitRelQuotientTateModuleLevelδ_eq`: the class of $`\beta` with
  $`p^n \beta = f l` goes to the class of $`l`.
* {forward}`LinearMap.orbitRelQuotientTateModuleLevelδ_transition`: multiplication by $`p` on
  torsion corresponds to reduction of lattice classes.
* {forward}`LinearMap.bijective_orbitRelQuotientTateModuleLevelδ`: each level map is bijective when
  multiplication by $`p` is bijective on $`E`.
-/

public noncomputable section

open Function Submodule TauCeti

open scoped TensorProduct

namespace LinearMap

section Level

variable {Λ E : Type*} [AddCommGroup Λ] [AddCommGroup E] (f : Λ →ₗ[ℤ] E) (hf : Injective f)
  (p : ℕ)

/-- The connecting map $`T[p^n] \to \Lambda / (p)^n\Lambda` of the orbit space
$`T = E / f(\Lambda)`, with the target written as the {lean}`n`-th level of the {lean}`p`-adic
completion of {lean}`Λ`: the level map {name}`TauCeti.tateModuleLevelδ` of the exact sequence
$`0 \to \Lambda \to E \to T \to 0`. -/
def orbitRelQuotientTateModuleLevelδ (n : ℕ) :
    TateModuleLevel p (AddAction.orbitRel.Quotient (range f) E) n →+
      Λ ⧸ (Ideal.span {(p : ℤ)} ^ n • ⊤ : Submodule ℤ Λ) :=
  tateModuleLevelδ p (g := (range f).orbitRelQuotientMkHom.toIntLinearMap)
    (exact_orbitRelQuotientMkHom_range f) hf
    (range f).orbitRelQuotientMkHom_surjective n

/-- The level map sends the class of {lean}`β` with $`p^n \beta = f l` to the class of {lean}`l`. -/
theorem orbitRelQuotientTateModuleLevelδ_eq {n : ℕ}
    (x : TateModuleLevel p (AddAction.orbitRel.Quotient (range f) E) n)
    {β : E} (hx : (x : AddAction.orbitRel.Quotient (range f) E) = Quotient.mk _ β) {l : Λ}
    (hl : f l = ((p ^ n : ℕ) : ℤ) • β) :
    f.orbitRelQuotientTateModuleLevelδ hf p n x = Submodule.Quotient.mk l :=
  tateModuleLevelδ_eq p _ hf _ x (by simpa using hx.symm) hl

/-- Every point of $`T[p^n]` is the class of some $`\beta` with $`p^n \beta = f l`. -/
theorem exists_orbitRelQuotient_mk_eq_and_eq_smul {n : ℕ}
    (x : TateModuleLevel p (AddAction.orbitRel.Quotient (range f) E) n) :
    ∃ β : E, ∃ l : Λ, (x : AddAction.orbitRel.Quotient (range f) E) = Quotient.mk _ β ∧
      f l = ((p ^ n : ℕ) : ℤ) • β := by
  obtain ⟨β, hβ⟩ := Quotient.exists_rep (x : AddAction.orbitRel.Quotient (range f) E)
  obtain ⟨l, hl⟩ := (f.mk_mem_torsionBy_orbitRelQuotient_iff _).1 (hβ ▸ x.property)
  exact ⟨β, l, hβ.symm, hl⟩

/-- *Compatibility with the transition maps.* Multiplication by {lean}`p` on
$`T[p^{n+1}] \to T[p^n]` corresponds to reduction
$`\Lambda / (p)^{n+1}\Lambda \to \Lambda / (p)^n\Lambda`. -/
theorem orbitRelQuotientTateModuleLevelδ_transition (n : ℕ)
    (x : TateModuleLevel p (AddAction.orbitRel.Quotient (range f) E) (n + 1)) :
    f.orbitRelQuotientTateModuleLevelδ hf p n
        (tateModuleTransition p (AddAction.orbitRel.Quotient (range f) E) n x) =
      factorPow (Ideal.span {(p : ℤ)}) Λ n.le_succ
        (f.orbitRelQuotientTateModuleLevelδ hf p (n + 1) x) :=
  tateModuleLevelδ_transition p _ hf _ n x

/-- When multiplication by {lean}`p` is bijective on {lean}`E`, each level map
$`T[p^n] \to \Lambda / (p)^n\Lambda` is bijective. -/
theorem bijective_orbitRelQuotientTateModuleLevelδ (hp : Bijective fun v : E ↦ (p : ℤ) • v)
    (n : ℕ) :
    Bijective (f.orbitRelQuotientTateModuleLevelδ hf p n) :=
  bijective_tateModuleLevelδ p _ hf _ hp n

/-- *The Tate module of a torus.* When multiplication by {lean}`p` is bijective on {lean}`E`, the
{lean}`p`-adic Tate module of $`T = E / f(\Lambda)` is the {lean}`p`-adic completion
$`\lim \Lambda / p^n\Lambda` of {lean}`Λ`: a compatible family of torsion points $`[\beta_n]` with
$`p^n \beta_n = f l_n` goes to the family of classes of the $`l_n`. It is
{name}`TauCeti.tateModuleδEquiv` for the exact sequence $`0 \to \Lambda \to E \to T \to 0`. -/
def orbitRelQuotientTateModuleδEquiv (hp : Bijective fun v : E ↦ (p : ℤ) • v) :
    TateModule p (AddAction.orbitRel.Quotient (range f) E) ≃+
      AdicCompletion (Ideal.span {(p : ℤ)}) Λ :=
  tateModuleδEquiv p (g := (range f).orbitRelQuotientMkHom.toIntLinearMap)
    (exact_orbitRelQuotientMkHom_range f) hf
    (range f).orbitRelQuotientMkHom_surjective hp

/-- The {lean}`n`-th component of the image of a Tate-module point is the image of its {lean}`n`-th
level. -/
@[simp]
theorem orbitRelQuotientTateModuleδEquiv_apply_val (hp : Bijective fun v : E ↦ (p : ℤ) • v)
    (x : TateModule p (AddAction.orbitRel.Quotient (range f) E)) (n : ℕ) :
    (f.orbitRelQuotientTateModuleδEquiv hf p hp x).val n =
      f.orbitRelQuotientTateModuleLevelδ hf p n (TateModule.proj n x) :=
  (congrArg (·.val n) (tateModuleδEquiv_apply p _ hf _ hp x)).trans
    (tateModuleδ_apply_val p _ hf _ x n)

/-- The inverse equivalence sends a compatible family of lattice classes to the Tate-module point
whose {lean}`n`-th level is sent to the {lean}`n`-th class. -/
@[simp]
theorem orbitRelQuotientTateModuleLevelδ_proj_orbitRelQuotientTateModuleδEquiv_symm
    (hp : Bijective fun v : E ↦ (p : ℤ) • v) (c : AdicCompletion (Ideal.span {(p : ℤ)}) Λ)
    (n : ℕ) :
    f.orbitRelQuotientTateModuleLevelδ hf p n
        (TateModule.proj n ((f.orbitRelQuotientTateModuleδEquiv hf p hp).symm c)) = c.val n :=
  tateModuleLevelδ_proj_tateModuleδEquiv_symm p _ hf _ hp c n

end Level

section Finite

variable {Λ : Type} {E : Type*} [AddCommGroup Λ] [Module.Finite ℤ Λ] [AddCommGroup E]
  (f : Λ →ₗ[ℤ] E) (hf : Injective f) (p : ℕ)

/-- *The Tate module of a torus as $`\mathbb{Z}^{\wedge}_p \otimes \Lambda`.* For finitely generated
{lean}`Λ` and injective {lean}`f`, when multiplication by {lean}`p` is bijective on {lean}`E`, the
{lean}`p`-adic Tate module of $`T = E / f(\Lambda)` is $`\mathbb{Z}^{\wedge}_p \otimes \Lambda`,
with $`\mathbb{Z}^{\wedge}_p` the {lean}`p`-adic completion of $`\mathbb{Z}`:
{name}`TauCeti.tateModuleδEquivTensor` for the exact sequence $`0 \to \Lambda \to E \to T \to 0`. -/
def orbitRelQuotientTateModuleδEquivTensor (hp : Bijective fun v : E ↦ (p : ℤ) • v) :
    TateModule p (AddAction.orbitRel.Quotient (range f) E) ≃+
      AdicCompletion (Ideal.span {(p : ℤ)}) ℤ ⊗[ℤ] Λ :=
  tateModuleδEquivTensor p (g := (range f).orbitRelQuotientMkHom.toIntLinearMap)
    (exact_orbitRelQuotientMkHom_range f) hf
    (range f).orbitRelQuotientMkHom_surjective hp

/-- Mathlib's {name}`AdicCompletion.ofTensorProduct` turns the tensor form back into the
{lean}`p`-adic completion form of the equivalence. -/
@[simp]
theorem ofTensorProduct_orbitRelQuotientTateModuleδEquivTensor
    (hp : Bijective fun v : E ↦ (p : ℤ) • v)
    (x : TateModule p (AddAction.orbitRel.Quotient (range f) E)) :
    AdicCompletion.ofTensorProduct (Ideal.span {(p : ℤ)}) Λ
        (f.orbitRelQuotientTateModuleδEquivTensor hf p hp x) =
      f.orbitRelQuotientTateModuleδEquiv hf p hp x :=
  ofTensorProduct_tateModuleδEquivTensor p _ hf _ hp x

variable [Fact p.Prime]

/-- *The Tate module of a torus as $`\mathbb{Z}_p \otimes \Lambda`, $`\mathbb{Z}_p`-linearly.* For
prime {lean}`p`, finitely generated {lean}`Λ` and injective {lean}`f`, when multiplication by
{lean}`p` is bijective on {lean}`E`, the {lean}`p`-adic Tate module of $`T = E / f(\Lambda)` is
$`\mathbb{Z}_p \otimes \Lambda` as a $`\mathbb{Z}_p`-module: {name}`TauCeti.tateModuleδPadicEquiv`
for the exact sequence $`0 \to \Lambda \to E \to T \to 0`. -/
def orbitRelQuotientTateModuleδPadicEquiv (hp : Bijective fun v : E ↦ (p : ℤ) • v) :
    TateModule p (AddAction.orbitRel.Quotient (range f) E) ≃ₗ[ℤ_[p]] ℤ_[p] ⊗[ℤ] Λ :=
  tateModuleδPadicEquiv p (g := (range f).orbitRelQuotientMkHom.toIntLinearMap)
    (exact_orbitRelQuotientMkHom_range f) hf
    (range f).orbitRelQuotientMkHom_surjective hp

/-- {name}`PadicInt.tensorAdicCompletionEquiv` turns the $`\mathbb{Z}_p \otimes \Lambda` form into
the {lean}`p`-adic completion form of the equivalence. -/
@[simp]
theorem tensorAdicCompletionEquiv_orbitRelQuotientTateModuleδPadicEquiv
    (hp : Bijective fun v : E ↦ (p : ℤ) • v)
    (x : TateModule p (AddAction.orbitRel.Quotient (range f) E)) :
    PadicInt.tensorAdicCompletionEquiv p Λ (f.orbitRelQuotientTateModuleδPadicEquiv hf p hp x) =
      f.orbitRelQuotientTateModuleδEquiv hf p hp x :=
  tensorAdicCompletionEquiv_tateModuleδPadicEquiv p _ hf _ hp x

/-- The inverse equivalence is {name}`PadicInt.tensorAdicCompletionEquiv` followed by the inverse of
{name}`LinearMap.orbitRelQuotientTateModuleδEquiv`. -/
theorem orbitRelQuotientTateModuleδPadicEquiv_symm_apply (hp : Bijective fun v : E ↦ (p : ℤ) • v)
    (t : ℤ_[p] ⊗[ℤ] Λ) :
    (f.orbitRelQuotientTateModuleδPadicEquiv hf p hp).symm t =
      (f.orbitRelQuotientTateModuleδEquiv hf p hp).symm
        (PadicInt.tensorAdicCompletionEquiv p Λ t) :=
  tateModuleδPadicEquiv_symm_apply p _ hf _ hp t

end Finite

end LinearMap
