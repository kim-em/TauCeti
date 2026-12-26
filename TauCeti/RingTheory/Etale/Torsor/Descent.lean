/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.Torsor.Trivial
import Mathlib.RingTheory.Etale.Descent
import TauCeti.RingTheory.Flat.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite étale torsors are local for the fpqc topology

Being a finite étale $`G`-torsor can be checked after a faithfully flat extension of the base: if
$`A \to A'` is faithfully flat and $`A' \otimes_{A} B` is a finite étale $`G`-torsor over $`A'`,
then $`B` is a finite étale $`G`-torsor over $`A`
({forward}`TauCeti.Algebra.IsFiniteEtaleTorsor.of_baseChange`). Each condition in the definition
descends: finiteness, étaleness and faithful flatness by faithfully flat descent, and the
bijectivity of the Galois map because the Galois map of $`A' \otimes_{A} B` is the base change of
the Galois map of $`B` ({name}`TauCeti.MulSemiringAction.bijective_tensorToPi_baseChange_iff`).

Consequently a finite étale torsor is the same as a $`G`-algebra that is locally trivial for the
fpqc topology: $`B` is a finite étale $`G`-torsor over $`A` exactly when, for some faithfully flat
$`A`-algebra $`A'`, the base change $`A' \otimes_{A} B` is $`G`-equivariantly isomorphic to the
trivial torsor $`G \to A'` ({forward}`TauCeti.Algebra.isFiniteEtaleTorsor_iff_exists_algEquiv_pi`).
A torsor is trivialised by itself: its Galois map $`B \otimes_{A} B \simeq (G \to B)` is such an
equivariant isomorphism. This is the form in which torsors are recognised in practice, for instance
a torsor constructed from a finite étale algebra is shown to be one after base change to a
faithfully flat algebra over which the finite étale algebra splits.

Throughout, $`G` acts on $`A' \otimes_{A} B` through the right factor and on $`G \to A'` by right
translation $`(h \cdot f)(g) = f(g \cdot h)`, the actions of
{name}`TauCeti.Algebra.IsFiniteEtaleTorsor.baseChange` and
{name}`TauCeti.Algebra.IsFiniteEtaleTorsor.trivial`.

## Main results

* {forward}`TauCeti.Algebra.IsFiniteEtaleTorsor.of_baseChange`,
  {forward}`TauCeti.Algebra.isFiniteEtaleTorsor_baseChange_iff`: faithfully flat descent of torsors.
* {forward}`TauCeti.Algebra.isFiniteEtaleTorsor_iff_exists_algEquiv_pi`: torsors are the
  fpqc-locally trivial $`G`-algebras.
-/

public section

open TensorProduct

universe v

namespace TauCeti

namespace Algebra

variable {G A B : Type*} [Group G] [Finite G] [CommRing A] [CommRing B] [Algebra A B]
  [MulSemiringAction G B] [SMulCommClass G A B]

namespace IsFiniteEtaleTorsor

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

/-- *Faithfully flat descent of torsors.* If $`A \to A'` is faithfully flat and $`A' \otimes_{A} B`
is a finite étale {lean}`G`-torsor over {lean}`A'`, with {lean}`G` acting on the right factor, then
{lean}`B` is a finite étale {lean}`G`-torsor over {lean}`A`. -/
theorem of_baseChange (A' : Type*) [CommRing A'] [Algebra A A'] [Module.FaithfullyFlat A A']
    [h : IsFiniteEtaleTorsor G A' (A' ⊗[A] B)] : IsFiniteEtaleTorsor G A B := by
  have := h.etale
  have := h.finite
  have := h.faithfullyFlat
  exact ⟨.of_etale_tensorProduct_of_faithfullyFlat A',
    .of_finite_tensorProduct_of_faithfullyFlat A', .of_faithfullyFlat_tensorProduct A B A',
    (MulSemiringAction.bijective_tensorToPi_baseChange_iff A').mp h.bijective_tensorToPi⟩

/-- A {lean}`G`-algebra that becomes isomorphic to the trivial torsor $`G \to A'` after a faithfully
flat extension $`A \to A'` of the base, compatibly with the actions of {lean}`G`, is a finite étale
{lean}`G`-torsor over {lean}`A`. -/
theorem of_baseChange_algEquiv_pi (A' : Type*) [CommRing A'] [Algebra A A']
    [Module.FaithfullyFlat A A'] (e : A' ⊗[A] B ≃ₐ[A'] (G → A'))
    (he : ∀ (g : G) (x : A' ⊗[A] B) (k : G), e (g • x) k = e x (k * g)) :
    IsFiniteEtaleTorsor G A B := by
  let := rightRegularMulSemiringAction G A'
  have : IsFiniteEtaleTorsor G A' (A' ⊗[A] B) := of_algEquiv (h := .trivial G A') e.symm
    fun g f ↦ e.injective <| funext fun k ↦ by
      rw [he, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
        rightRegularMulSemiringAction_smul_apply]
  exact of_baseChange A'

end IsFiniteEtaleTorsor

attribute [local instance] Algebra.TensorProduct.rightMulSemiringAction

/-- Finite étale torsors descend and ascend along faithfully flat extensions of the base: for
$`A \to A'` faithfully flat, $`A' \otimes_{A} B` is a finite étale {lean}`G`-torsor over {lean}`A'`,
with {lean}`G` acting on the right factor, exactly when {lean}`B` is a finite étale {lean}`G`-torsor
over {lean}`A`. -/
theorem isFiniteEtaleTorsor_baseChange_iff (A' : Type*) [CommRing A'] [Algebra A A']
    [Module.FaithfullyFlat A A'] :
    IsFiniteEtaleTorsor G A' (A' ⊗[A] B) ↔ IsFiniteEtaleTorsor G A B :=
  ⟨fun _ ↦ .of_baseChange A', fun _ ↦ inferInstance⟩

/-- *Torsors are fpqc-locally trivial.* {lean}`B` is a finite étale {lean}`G`-torsor over {lean}`A`
exactly when, after some faithfully flat extension $`A \to A'`, the algebra $`A' \otimes_{A} B` is
{lean}`G`-equivariantly isomorphic to the trivial torsor $`G \to A'`, on which {lean}`G` acts by
right translation. A torsor is trivialised over $`A' = B` by its own Galois map. -/
theorem isFiniteEtaleTorsor_iff_exists_algEquiv_pi {B : Type v} [CommRing B] [Algebra A B]
    [MulSemiringAction G B] [SMulCommClass G A B] :
    IsFiniteEtaleTorsor G A B ↔
      ∃ (A' : Type v) (_ : CommRing A') (_ : Algebra A A') (_ : Module.FaithfullyFlat A A')
        (e : A' ⊗[A] B ≃ₐ[A'] (G → A')),
          ∀ (g : G) (x : A' ⊗[A] B) (k : G), e (g • x) k = e x (k * g) := by
  refine ⟨fun h ↦ ?_, fun ⟨A', _, _, _, e, he⟩ ↦ .of_baseChange_algEquiv_pi A' e he⟩
  have := h.faithfullyFlat
  -- The Galois map `B ⊗[A] B → (G → B)` intertwines the right-factor action with right
  -- translation: `b * k • (g • b') = b * (k * g) • b'`.
  refine ⟨B, inferInstance, inferInstance, inferInstance,
    AlgEquiv.ofBijective _ h.bijective_tensorToPi, fun g x k ↦ ?_⟩
  rw [AlgEquiv.ofBijective_apply, AlgEquiv.ofBijective_apply,
    Algebra.TensorProduct.rightMulSemiringAction_smul_def]
  exact MulSemiringAction.tensorToPi_map_toAlgHom g x k

end Algebra

end TauCeti
