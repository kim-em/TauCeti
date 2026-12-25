/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap
import TauCeti.LinearAlgebra.LinearPMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Transporting a partial linear map along linear equivalences

For a partial linear map $`T` from $`E` to $`F` and linear equivalences $`a`, an $`R`-linear
equivalence from $`E` to $`E'`, and $`c`, an $`R`-linear equivalence from $`F` to $`F'`, the
transport {forward}`LinearPMap.arrowCongr` applied to $`T`, $`a` and $`c` is the partial linear map
$`c T a^{-1}` from $`E'` to $`F'`: its domain is the image $`a(\operatorname{dom}(T))` and it sends
$`a(x)` to $`c(T(x))`. This is the partial-map counterpart of Mathlib's
{name}`LinearEquiv.arrowCongr`, and conjugation
{name (scope := "TauCeti.LinearAlgebra.LinearPMap.Conj")}`LinearPMap.conj` (in
{module -checked}`TauCeti.LinearAlgebra.LinearPMap.Conj`) is defined as the case $`a = c`. It is the
form in which an operator between two spaces is read in other models of its source and target, for
instance an operator on completed tensor products of $`L^2` spaces read on $`L^2` sections of
external tensor products.

Its graph is the image of the graph of $`T` under $`a \times c`, so the transport is functorial in
$`a` and $`c`, preserves the extension order and carries the kernel of $`T` to its image under $`a`.

## Main definitions

* {forward}`LinearPMap.arrowCongr` applied to $`T`, $`a` and $`c`: the transport $`c T a^{-1}` of a
  partial linear map.

## Main results

* {forward}`LinearPMap.mem_arrowCongr_domain_iff`, {forward}`LinearPMap.arrowCongr_apply` and
  {forward}`LinearPMap.arrowCongr_apply_map`: the domain and the action.
* {forward}`LinearPMap.mem_graph_arrowCongr_iff`: a pair lies on the graph of the transport exactly
  when its image under $`a^{-1} \times c^{-1}` lies on the graph of $`T`.
* {forward}`LinearPMap.arrowCongr_arrowCongr` and {forward}`LinearPMap.arrowCongr_arrowCongr_symm`:
  functoriality.
* {forward}`LinearPMap.arrowCongr_injective` and
  {forward}`LinearPMap.arrowCongr_eq_iff_eq_arrowCongr_symm`: transport is injective, with inverse
  the transport along $`a^{-1}` and $`c^{-1}`.
* {forward}`LinearPMap.arrowCongr_le_arrowCongr_iff`: the transport preserves and reflects
  extensions.
* {forward}`LinearPMap.ker_arrowCongr`: the kernel of the transport is the image of the kernel under
  $`a`.
* {forward}`LinearPMap.ker_arrowCongr_eq_bot_iff`: the transport is injective exactly when $`T` is.
* {forward}`LinearPMap.domRestrict_arrowCongr`: transport commutes with restricting the domain.
-/

public section

namespace LinearPMap

variable {R E F E' F' E'' F'' : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F]
  [Module R F] [AddCommGroup E'] [Module R E'] [AddCommGroup F'] [Module R F'] [AddCommGroup E'']
  [Module R E''] [AddCommGroup F''] [Module R F'']

/-- The transport $`c T a^{-1}` of a partial linear map {lean}`T : E →ₗ.[R] F` along linear
equivalences {lean}`a : E ≃ₗ[R] E'` and {lean}`c : F ≃ₗ[R] F'`: the partial linear map from
{lean}`E'` to {lean}`F'` with domain $`a(\operatorname{dom}(T))` sending $`a(x)` to $`c(T(x))`. -/
def arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') : E' →ₗ.[R] F' where
  domain := T.domain.map (a : E →ₗ[R] E')
  toFun := (c : F →ₗ[R] F') ∘ₗ T.toFun ∘ₗ ((a.submoduleMap T.domain).symm : _ →ₗ[R] T.domain)

variable {T T' : E →ₗ.[R] F} {a : E ≃ₗ[R] E'} {c : F ≃ₗ[R] F'}

/-- The domain of the transport is the image of the domain under {lean}`a`. -/
theorem arrowCongr_domain (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (T.arrowCongr a c).domain = T.domain.map (a : E →ₗ[R] E') :=
  (rfl)

/-- A vector lies in the domain of $`c T a^{-1}` exactly when its preimage under {lean}`a` lies in
the domain of {lean}`T`. -/
@[simp]
theorem mem_arrowCongr_domain_iff {x : E'} :
    x ∈ (T.arrowCongr a c).domain ↔ a.symm x ∈ T.domain := by
  rw [arrowCongr_domain, Submodule.mem_map_equiv]

/-- {lean}`a` maps the domain of {lean}`T` into the domain of $`c T a^{-1}`. -/
theorem map_mem_arrowCongr_domain (x : T.domain) : a x ∈ (T.arrowCongr a c).domain := by
  simp

/-- The transport acts as $`x \mapsto c(T(a^{-1}(x)))`. -/
@[simp]
theorem arrowCongr_apply (x : (T.arrowCongr a c).domain) :
    T.arrowCongr a c x = c (T ⟨a.symm x, mem_arrowCongr_domain_iff.1 x.property⟩) :=
  (rfl)

/-- The transport sends {lean}`a x` to {lean}`c (T x)`. -/
theorem arrowCongr_apply_map (x : T.domain) {h : a x ∈ (T.arrowCongr a c).domain} :
    T.arrowCongr a c ⟨a x, h⟩ = c (T x) := by
  rw [arrowCongr_apply]
  congr 2
  exact Subtype.ext (a.symm_apply_apply _)

/-- A pair lies on the graph of $`c T a^{-1}` exactly when its image under $`a^{-1} \times c^{-1}`
lies on the graph of {lean}`T`. -/
theorem mem_graph_arrowCongr_iff {p : E' × F'} :
    p ∈ (T.arrowCongr a c).graph ↔ (a.symm p.1, c.symm p.2) ∈ T.graph := by
  simp only [mem_graph_iff, Subtype.exists, mem_arrowCongr_domain_iff, arrowCongr_apply,
    exists_and_left, exists_eq_left]
  exact exists_congr fun _ ↦ c.eq_symm_apply.symm

/-- The graph of $`c T a^{-1}` is the preimage of the graph of {lean}`T` under
$`a^{-1} \times c^{-1}`. -/
theorem graph_arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (T.arrowCongr a c).graph =
      T.graph.comap ((a.symm : E' →ₗ[R] E).prodMap (c.symm : F' →ₗ[R] F)) := by
  ext p
  exact mem_graph_arrowCongr_iff

/-- Transporting along the identities does nothing. -/
@[simp]
theorem arrowCongr_refl (T : E →ₗ.[R] F) :
    T.arrowCongr (LinearEquiv.refl R E) (LinearEquiv.refl R F) = T :=
  eq_of_eq_graph <| by ext p; rw [mem_graph_arrowCongr_iff]; simp

/-- Transporting along composites is transporting successively. -/
theorem arrowCongr_arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')
    (a' : E' ≃ₗ[R] E'') (c' : F' ≃ₗ[R] F'') :
    (T.arrowCongr a c).arrowCongr a' c' = T.arrowCongr (a.trans a') (c.trans c') :=
  eq_of_eq_graph <| by
    ext p
    rw [mem_graph_arrowCongr_iff, mem_graph_arrowCongr_iff, mem_graph_arrowCongr_iff]
    simp

/-- Transporting along {lean}`a`, {lean}`c` and then along $`a^{-1}`, $`c^{-1}` recovers the
original partial map. -/
@[simp]
theorem arrowCongr_arrowCongr_symm (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (T.arrowCongr a c).arrowCongr a.symm c.symm = T := by
  rw [arrowCongr_arrowCongr, LinearEquiv.self_trans_symm, LinearEquiv.self_trans_symm,
    arrowCongr_refl]

/-- Transporting along $`a^{-1}`, $`c^{-1}` and then along {lean}`a`, {lean}`c` recovers the
original partial map. -/
@[simp]
theorem arrowCongr_symm_arrowCongr (S : E' →ₗ.[R] F') (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (S.arrowCongr a.symm c.symm).arrowCongr a c = S := by
  simpa using arrowCongr_arrowCongr_symm S a.symm c.symm

/-- Transport along {lean}`a` and {lean}`c` is injective. -/
theorem arrowCongr_injective (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    Function.Injective fun T : E →ₗ.[R] F ↦ T.arrowCongr a c :=
  Function.LeftInverse.injective (g := fun S ↦ S.arrowCongr a.symm c.symm)
    (arrowCongr_arrowCongr_symm · a c)

/-- Two partial maps have the same transport exactly when they are equal. -/
@[simp]
theorem arrowCongr_inj : T.arrowCongr a c = T'.arrowCongr a c ↔ T = T' :=
  (arrowCongr_injective a c).eq_iff

/-- A transport of {lean}`T` equals {lean}`S` exactly when {lean}`T` is the transport of {lean}`S`
along the inverses. -/
theorem arrowCongr_eq_iff_eq_arrowCongr_symm {S : E' →ₗ.[R] F'} :
    T.arrowCongr a c = S ↔ T = S.arrowCongr a.symm c.symm := by
  rw [← arrowCongr_inj (a := a) (c := c), arrowCongr_symm_arrowCongr]

/-- Transport preserves and reflects extensions of partial maps. -/
@[simp]
theorem arrowCongr_le_arrowCongr_iff : T.arrowCongr a c ≤ T'.arrowCongr a c ↔ T ≤ T' := by
  rw [← le_graph_iff, graph_arrowCongr, graph_arrowCongr,
    Submodule.comap_le_comap_iff_of_surjective, le_graph_iff]
  exact a.symm.surjective.prodMap c.symm.surjective

/-- The kernel of $`c T a^{-1}` is the image of the kernel of {lean}`T` under {lean}`a`. -/
theorem ker_arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (T.arrowCongr a c).ker = T.ker.map (a : E →ₗ[R] E') := by
  ext y
  rw [Submodule.mem_map_equiv, mem_ker_iff_mem_graph, mem_ker_iff_mem_graph,
    mem_graph_arrowCongr_iff]
  simp

/-- A transport $`c T a^{-1}` is injective exactly when {lean}`T` is. -/
@[simp]
theorem ker_arrowCongr_eq_bot_iff : (T.arrowCongr a c).ker = ⊥ ↔ T.ker = ⊥ := by
  rw [ker_arrowCongr, Submodule.map_eq_bot_iff]

/-- Restricting the domain of a transport to the image of a submodule is transporting the
restriction. -/
theorem domRestrict_arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')
    (S : Submodule R E) :
    (T.arrowCongr a c).domRestrict (S.map (a : E →ₗ[R] E')) =
      (T.domRestrict S).arrowCongr a c := by
  refine ext ?_ fun x hx hx' ↦ ?_
  · rw [domRestrict_domain, arrowCongr_domain, arrowCongr_domain, domRestrict_domain,
      Submodule.map_inf _ a.injective]
  · -- Both sides restrict `T.arrowCongr a c`, so they agree with it at `x`.
    let y : (T.arrowCongr a c).domain := ⟨x, domRestrict_le.1 hx⟩
    exact (domRestrict_le.2 (y := y) rfl).trans
      ((arrowCongr_le_arrowCongr_iff.2 domRestrict_le).2 rfl).symm

end LinearPMap
