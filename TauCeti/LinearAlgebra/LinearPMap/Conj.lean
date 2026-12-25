/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.ArrowCongr
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugating a partial linear map by a linear equivalence

For a partial linear map $`A` from $`E` to itself over $`R` and a linear equivalence $`e` from $`E`
to $`F` over $`R`, the conjugate {forward}`LinearPMap.conj` of $`A` by $`e` is the partial linear
map $`e A e^{-1}` on $`F`: its domain is the image $`e(\operatorname{dom}(A))` and it sends $`e(x)`
to $`e(A(x))`. This is the partial-map counterpart of Mathlib's {name}`LinearEquiv.conj` on
endomorphisms, and the case $`a = c = e` of the transport $`c A a^{-1}`
({name}`LinearPMap.arrowCongr`), from which its basic API is derived. Read in the other direction,
$`A` conjugated by $`e^{-1}` ({forward}`LinearPMap.conj` with {name}`LinearEquiv.symm`) is the
pullback $`e^{-1} A e` of a partial map $`A` on $`F` along $`e`.

Conjugation transports every structure defined through the graph, since the graph of
$`e A e^{-1}` is the image of the graph of $`A` under $`e \times e`. It is functorial in $`e`,
preserves the extension order and restrictions of the domain, and agrees with
{name}`LinearEquiv.conj` on everywhere-defined maps.

The topological consequences (closedness, closures, cores) are in
{module -checked}`TauCeti.Topology.Algebra.Module.LinearPMap.Conj`, resolvents and spectra in
{module -checked}`TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj`, and unitary
conjugation of adjoints and of self-adjoint operators in
{module -checked}`TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions`.

## Main definitions

* {forward}`LinearPMap.conj` $`A` $`e`: the conjugate $`e A e^{-1}` of a partial linear map by a
  linear equivalence.

## Main results

* {forward}`LinearPMap.arrowCongr_self`: conjugation is transport along $`e` on both sides.
* {forward}`LinearPMap.mem_conj_domain_iff` and {forward}`LinearPMap.conj_apply`: the domain and the
  action.
* {forward}`LinearPMap.graph_conj` and {forward}`LinearPMap.mem_graph_conj_iff`: the graph of a
  conjugate is the preimage of the graph of $`A` under $`e^{-1} \times e^{-1}`.
* {forward}`LinearPMap.conj_refl`, {forward}`LinearPMap.conj_trans`,
  {forward}`LinearPMap.conj_conj_symm`: functoriality.
* {forward}`LinearPMap.conj_le_conj_iff`: conjugation preserves and reflects extensions.
* {forward}`LinearPMap.ker_conj`: the kernel of a conjugate is the image of the kernel.
* {forward}`LinearPMap.conj_toPMap`: on everywhere-defined maps conjugation is
  {name}`LinearEquiv.conj`.

## References

K. Schmüdgen, _Unbounded Self-adjoint Operators on Hilbert Space_, Sections 1.1 and 1.2.
-/

public section

namespace LinearPMap

variable {R E F G : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

/-- The conjugate $`e A e^{-1}` of a partial linear map {lean}`A` on {lean}`E` by a linear
equivalence {lean}`e : E ≃ₗ[R] F`: the partial linear map on {lean}`F` with domain
$`e(\operatorname{dom}(A))` sending $`e(x)` to $`e(A(x))`. -/
def conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) : F →ₗ.[R] F :=
  A.arrowCongr e e

variable {A B : E →ₗ.[R] E} {e : E ≃ₗ[R] F}

/-- Conjugation is transport along the same equivalence on both sides. -/
theorem arrowCongr_self (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) : A.arrowCongr e e = A.conj e :=
  (rfl)

/-- The domain of the conjugate is the image of the domain. -/
theorem conj_domain (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) :
    (A.conj e).domain = A.domain.map (e : E →ₗ[R] F) :=
  arrowCongr_domain A e e

/-- A vector lies in the domain of $`e A e^{-1}` exactly when its preimage under {lean}`e` lies in
the domain of {lean}`A`. -/
@[simp]
theorem mem_conj_domain_iff {x : F} : x ∈ (A.conj e).domain ↔ e.symm x ∈ A.domain :=
  mem_arrowCongr_domain_iff

/-- {lean}`e` maps the domain of {lean}`A` into the domain of $`e A e^{-1}`. -/
theorem map_mem_conj_domain (x : A.domain) : e x ∈ (A.conj e).domain :=
  map_mem_arrowCongr_domain x

/-- The conjugate acts as $`x \mapsto e(A(e^{-1}(x)))`. -/
@[simp]
theorem conj_apply (x : (A.conj e).domain) :
    A.conj e x = e (A ⟨e.symm x, mem_conj_domain_iff.1 x.property⟩) :=
  arrowCongr_apply x

/-- The conjugate sends {lean}`e x` to {lean}`e (A x)`. -/
theorem conj_apply_map (x : A.domain) {h : e x ∈ (A.conj e).domain} :
    A.conj e ⟨e x, h⟩ = e (A x) :=
  arrowCongr_apply_map x

/-- A pair lies on the graph of $`e A e^{-1}` exactly when its image under $`e^{-1} \times e^{-1}`
lies on the graph of {lean}`A`. -/
theorem mem_graph_conj_iff {p : F × F} :
    p ∈ (A.conj e).graph ↔ (e.symm p.1, e.symm p.2) ∈ A.graph :=
  mem_graph_arrowCongr_iff

/-- The graph of $`e A e^{-1}` is the preimage of the graph of {lean}`A` under
$`e^{-1} \times e^{-1}`. -/
theorem graph_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) :
    (A.conj e).graph = A.graph.comap ((e.symm : F →ₗ[R] E).prodMap (e.symm : F →ₗ[R] E)) :=
  graph_arrowCongr A e e

/-- The kernel of $`e A e^{-1}` is the image of the kernel of {lean}`A` under {lean}`e`. -/
theorem ker_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) :
    (A.conj e).ker = A.ker.map (e : E →ₗ[R] F) :=
  ker_arrowCongr A e e

/-- A conjugate $`e A e^{-1}` is injective exactly when {lean}`A` is. -/
@[simp]
theorem ker_conj_eq_bot_iff : (A.conj e).ker = ⊥ ↔ A.ker = ⊥ :=
  ker_arrowCongr_eq_bot_iff

/-- Conjugating by the identity does nothing. -/
@[simp]
theorem conj_refl (A : E →ₗ.[R] E) : A.conj (LinearEquiv.refl R E) = A :=
  arrowCongr_refl A

/-- Conjugating by a composite is conjugating successively. -/
theorem conj_trans (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) (e' : F ≃ₗ[R] G) :
    A.conj (e.trans e') = (A.conj e).conj e' :=
  (arrowCongr_arrowCongr A e e e' e').symm

/-- Conjugating by {lean}`e` and then by $`e^{-1}` recovers the original partial map. -/
@[simp]
theorem conj_conj_symm (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) : (A.conj e).conj e.symm = A :=
  arrowCongr_arrowCongr_symm A e e

/-- Conjugating by $`e^{-1}` and then by {lean}`e` recovers the original partial map. -/
@[simp]
theorem conj_symm_conj (B : F →ₗ.[R] F) (e : E ≃ₗ[R] F) : (B.conj e.symm).conj e = B :=
  arrowCongr_symm_arrowCongr B e e

/-- Conjugation by {lean}`e` is injective. -/
theorem conj_injective (e : E ≃ₗ[R] F) : Function.Injective fun A : E →ₗ.[R] E ↦ A.conj e :=
  arrowCongr_injective e e

/-- Two partial maps have the same conjugate exactly when they are equal. -/
@[simp]
theorem conj_inj : A.conj e = B.conj e ↔ A = B :=
  arrowCongr_inj

/-- A conjugate of {lean}`A` equals {lean}`B` exactly when {lean}`A` is the conjugate of {lean}`B`
by the inverse. -/
theorem conj_eq_iff_eq_conj_symm {B : F →ₗ.[R] F} : A.conj e = B ↔ A = B.conj e.symm :=
  arrowCongr_eq_iff_eq_arrowCongr_symm

/-- Conjugation preserves and reflects extensions of partial maps. -/
@[simp]
theorem conj_le_conj_iff : A.conj e ≤ B.conj e ↔ A ≤ B :=
  arrowCongr_le_arrowCongr_iff

/-- Restricting the domain of a conjugate to the image of a submodule is conjugating the
restriction. -/
theorem domRestrict_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) (S : Submodule R E) :
    (A.conj e).domRestrict (S.map (e : E →ₗ[R] F)) = (A.domRestrict S).conj e :=
  domRestrict_arrowCongr A e e S

/-- On an everywhere-defined map conjugation is {name}`LinearEquiv.conjRingEquiv`, with the domain
transported along {lean}`e`. -/
theorem conj_toPMap (f : Module.End R E) (p : Submodule R E) (e : E ≃ₗ[R] F) :
    (f.toPMap p).conj e = (e.conjRingEquiv f).toPMap (p.map (e : E →ₗ[R] F)) :=
  ext (conj_domain _ _) fun _ _ _ ↦ by
    simp [conj_apply, LinearMap.toPMap_apply]

end LinearPMap
