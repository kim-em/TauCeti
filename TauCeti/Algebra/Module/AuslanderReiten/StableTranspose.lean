/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.AuslanderReiten.Transpose
public import TauCeti.Algebra.Module.Projective.Schanuel
import TauCeti.Algebra.Module.AuslanderReiten.DoubleTranspose.Basic
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import Mathlib.RingTheory.Finiteness.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# The transpose of an arbitrary projective presentation

The Auslander–Bridger transpose $`\operatorname{Tr} M` of a module $`M` is the cokernel of
$`\operatorname{Hom}_A(-, A)` applied to the first map $`P_1 \to P_0` of a projective presentation
$`P_1 \to P_0 \to M \to 0` ({name}`TauCeti.AuslanderReitenTranspose`). A _minimal_ presentation,
when one exists, is unique up to isomorphism, and so is its transpose. For an arbitrary projective
presentation — a presentation by free modules of some finite rank, say, which is what a finiteness
hypothesis on a module supplies — the transpose depends on the chosen presentation, but only through
summands of the form $`\operatorname{Hom}_A(P, A)` with $`P` projective. This file proves that
independence.

The transpose is additive in the presenting arrow: the transpose of $`u \oplus w` is the sum of the
transposes ({name}`TauCeti.AuslanderReitenTranspose.prodMapEquiv`), and enlarging the source of $`u`
by a summand $`C` on which the arrow vanishes adds $`\operatorname{Hom}_A(C, A)`
({name}`TauCeti.AuslanderReitenTranspose.compFstEquiv`). Since two projective presentations of the
same module become isomorphic arrows after enlarging each by the identity of the other's middle term
and a zero map out of the remaining projectives
({name}`TauCeti.exists_linearEquiv_comp_prodMap_comp_fst_eq`), their transposes agree after adding
the corresponding duals.

When the presentations are by finitely generated projectives, the duals
$`\operatorname{Hom}_A(P, A)` are finitely generated projective $`A^{mop}`-modules, so the transpose
of a finitely presented module is well defined up to adding finitely generated projectives. Combined
with the other half of the Auslander–Bridger duality, that transposing a dual presentation returns
the presented module ({name}`TauCeti.doubleTransposePresentationEquiv`), this shows that the
transpose determines a finitely presented module up to finitely generated projective summands:
modules with isomorphic transposes become isomorphic after adding finitely generated projectives.
This is how Neukirch–Schmidt–Wingberg compare modules of projective dimension one over the group
ring $`\mathbb{Z}_p[G]` of a finite group through their $`\operatorname{Ext}^1(-, \mathbb{Z}_p[G])`,
which is the transpose of such a module.

## Main definitions

* {name}`TauCeti.AuslanderReitenTranspose.prodMapEquiv`: the transpose of a direct sum of arrows is
  the direct sum of the transposes.
* {name}`TauCeti.AuslanderReitenTranspose.compFstEquiv`: the transpose of
  $`u \circ \operatorname{fst} : A_1 \times C \to E` is the transpose of $`u` plus
  $`\operatorname{Hom}_A(C, A)`.

## Main results

* {forward}`TauCeti.AuslanderReitenTranspose.nonempty_linearEquiv_prod_dual`: for two projective
  presentations $`P_1 \to P_0 \to M` and $`Q_1 \to Q_0 \to M` of the same module,
  $`\operatorname{Tr}(P_1 \to P_0) \oplus \operatorname{Hom}_A(P_0 \times Q_1, A) \simeq \operatorname{Tr}(Q_1 \to Q_0) \oplus \operatorname{Hom}_A(P_1 \times Q_0, A)`.
* {forward}`TauCeti.AuslanderReitenTranspose.nonempty_linearEquiv_prod_of_linearEquiv`: for finite
  projective presentations $`P_1 \to P_0 \to M` and $`Q_1 \to Q_0 \to N` with isomorphic transposes,
  $`M \oplus P_1 \oplus Q_0 \simeq N \oplus P_0 \oplus Q_1`.

## References

* M. Auslander, M. Bridger, _Stable module theory_, Mem. Amer. Math. Soc. 94 (1969), Section 2.1.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Grundlehren 323,
  Springer (2008), (5.4.11).
-/

public section

namespace TauCeti

namespace AuslanderReitenTranspose

open LinearMap

variable {A : Type*} [Ring A]

section Presentation

variable {M P₀ P₁ Q₀ Q₁ : Type*} [AddCommMonoid M] [Module A M]
  [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
  [AddCommGroup Q₀] [Module A Q₀] [AddCommGroup Q₁] [Module A Q₁]
  [Module.Projective A P₀] [Module.Projective A P₁]
  [Module.Projective A Q₀] [Module.Projective A Q₁]

/-- *The transpose is independent of the projective presentation up to projective duals.* For two
projective presentations $`P_1 \to P_0 \to M \to 0` and $`Q_1 \to Q_0 \to M \to 0` of the same
module, with first maps {lean}`f` and {lean}`g`, the transposes satisfy
$`\operatorname{Tr} f \oplus \operatorname{Hom}_A(P_0 \times Q_1, A) \simeq \operatorname{Tr} g \oplus \operatorname{Hom}_A(P_1 \times Q_0, A)`
as $`A^{mop}`-modules.

No finiteness is assumed, and the presented module is arbitrary. -/
theorem nonempty_linearEquiv_prod_dual {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] M}
    {g : Q₁ →ₗ[A] Q₀} {ρ : Q₀ →ₗ[A] M} (hf : Function.Exact f π) (hπ : Function.Surjective π)
    (hg : Function.Exact g ρ) (hρ : Function.Surjective ρ) :
    Nonempty ((AuslanderReitenTranspose f × Module.Dual A (P₀ × Q₁)) ≃ₗ[Aᵐᵒᵖ]
      (AuslanderReitenTranspose g × Module.Dual A (P₁ × Q₀))) := by
  obtain ⟨e₀, e₁, he⟩ := exists_linearEquiv_comp_prodMap_comp_fst_eq hf hπ hg hρ
  -- The enlarged first presentation `(f ⊕ id) ∘ fst` has transpose `Tr f ⊕ Hom(P₀ × Q₁, A)`.
  let eP : AuslanderReitenTranspose (f.prodMap (LinearMap.id : Q₀ →ₗ[A] Q₀) ∘ₗ
      fst A (P₁ × Q₀) (P₀ × Q₁)) ≃ₗ[Aᵐᵒᵖ] AuslanderReitenTranspose f × Module.Dual A (P₀ × Q₁) :=
    (compFstEquiv _ _).trans
      (((prodMapEquiv f _).trans LinearEquiv.prodUnique).prodCongr (.refl _ _))
  -- The enlarged second presentation `(id ⊕ g) ∘ snd`, after swapping its source, has transpose
  -- `Tr g ⊕ Hom(P₁ × Q₀, A)`.
  let eQ : AuslanderReitenTranspose ((LinearMap.id : P₀ →ₗ[A] P₀).prodMap g ∘ₗ
      snd A (P₁ × Q₀) (P₀ × Q₁)) ≃ₗ[Aᵐᵒᵖ] AuslanderReitenTranspose g × Module.Dual A (P₁ × Q₀) :=
    (linearEquiv (q₁ := (LinearMap.id : P₀ →ₗ[A] P₀).prodMap g ∘ₗ fst A (P₀ × Q₁) (P₁ × Q₀))
      (.refl A _) (LinearEquiv.prodComm A _ _) (by ext <;> simp)).trans <|
      (compFstEquiv _ _).trans
        (((prodMapEquiv _ g).trans LinearEquiv.uniqueProd).prodCongr (.refl _ _))
  exact ⟨eP.symm.trans ((linearEquiv e₀ e₁ he).trans eQ)⟩

end Presentation

section Recovery

variable {M N P₀ P₁ Q₀ Q₁ : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P₀] [Module A P₀] [AddCommGroup P₁] [Module A P₁]
  [AddCommGroup Q₀] [Module A Q₀] [AddCommGroup Q₁] [Module A Q₁]
  [Module.Finite A P₀] [Module.Projective A P₀] [Module.Finite A P₁] [Module.Projective A P₁]

/-- Transposing the dual of a finite projective presentation of {lean}`M`, and taking the opposite
double dual of finite projectives {lean}`C₁` and {lean}`C₂`, recovers $`M \oplus C_1 \oplus C_2`,
semilinearly along {lean}`Aᵐᵒᵖᵐᵒᵖ ≃+* A`. -/
private noncomputable def doubleTransposeProdEquiv {C₁ C₂ : Type*}
    [AddCommGroup C₁] [Module A C₁] [Module.Finite A C₁] [Module.Projective A C₁]
    [AddCommGroup C₂] [Module A C₂] [Module.Finite A C₂] [Module.Projective A C₂]
    {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] M} (hf : Function.Exact f π) (hπ : Function.Surjective π) :
    (AuslanderReitenTranspose (f.lcomp Aᵐᵒᵖ A) ×
      Module.Dual Aᵐᵒᵖ (Module.Dual A C₁ × Module.Dual A C₂))
        ≃ₛₗ[RingHomClass.toRingHom (RingEquiv.opOp A).symm] M × (C₁ × C₂) :=
  let eM := doubleTransposePresentationEquiv A f π hf hπ
  let eC := (LinearEquiv.congrLeft Aᵐᵒᵖ Aᵐᵒᵖᵐᵒᵖ (LinearMap.coprodEquiv Aᵐᵒᵖ)).trans
    ((opDualCodomainEquiv A _).symm.trans (opDualEvalEquiv A (C₁ × C₂)).symm)
  -- Mathlib's `LinearEquiv.prodCongr` is stated only for linear equivalences, so the product of
  -- these semilinear ones is assembled from `AddEquiv.prodCongr` in the same way.
  { eM.toAddEquiv.prodCongr eC.toAddEquiv with
    map_smul' := fun c x ↦ Prod.ext (eM.map_smulₛₗ c x.1) (eC.map_smulₛₗ c x.2) }

variable [Module.Finite A Q₀] [Module.Projective A Q₀] [Module.Finite A Q₁] [Module.Projective A Q₁]

/-- *The transpose determines a module up to projective summands.* For finite projective
presentations $`P_1 \to P_0 \to M \to 0` and $`Q_1 \to Q_0 \to N \to 0`, with first maps {lean}`f`
and {lean}`g`, an isomorphism of transposes $`\operatorname{Tr} f \simeq \operatorname{Tr} g` gives
$`M \oplus P_1 \oplus Q_0 \simeq N \oplus P_0 \oplus Q_1` as {lean}`A`-modules.

The ring {lean}`A` may be noncommutative, and no minimality of the presentations is needed. -/
theorem nonempty_linearEquiv_prod_of_linearEquiv {f : P₁ →ₗ[A] P₀} {π : P₀ →ₗ[A] M}
    {g : Q₁ →ₗ[A] Q₀} {ρ : Q₀ →ₗ[A] N} (hf : Function.Exact f π) (hπ : Function.Surjective π)
    (hg : Function.Exact g ρ) (hρ : Function.Surjective ρ)
    (e : AuslanderReitenTranspose f ≃ₗ[Aᵐᵒᵖ] AuslanderReitenTranspose g) :
    Nonempty ((M × (P₁ × Q₀)) ≃ₗ[A] (N × (P₀ × Q₁))) := by
  -- The dual arrows present `Tr f` twice over `Aᵐᵒᵖ`, the second time through `e`.
  have hf' : Function.Exact (f.lcomp Aᵐᵒᵖ A) (mk f) := by
    rw [LinearMap.exact_iff, ker_mk]
  have hg' : Function.Exact (g.lcomp Aᵐᵒᵖ A) (e.symm.toLinearMap ∘ₗ mk g) := by
    rw [LinearMap.exact_iff, LinearEquiv.ker_comp, ker_mk]
  obtain ⟨e'⟩ := nonempty_linearEquiv_prod_dual hf' (mk_surjective f) hg'
    (e.symm.surjective.comp (mk_surjective g))
  -- Transposing the two dual presentations returns `M` and `N`.
  exact ⟨(doubleTransposeProdEquiv hf hπ).symm.trans (e'.trans (doubleTransposeProdEquiv hg hρ))⟩

end Recovery

end AuslanderReitenTranspose

end TauCeti
