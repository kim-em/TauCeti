/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.Analysis.Normed.Lp.Reindex
import scripts.DocRoles

set_option doc.verso true

/-!
# Reindexing Hilbert bases and basis-to-basis unitary equivalences

An equivalence $`e : \iota \simeq \kappa` between index types (possibly in different universes)
reindexes a Hilbert basis $`b : \operatorname{HilbertBasis}(\iota, \Bbbk, E)` to a Hilbert basis
$`\operatorname{reindexOfRepr}(b, e) : \operatorname{HilbertBasis}(\kappa, \Bbbk, E)`
({forward}`HilbertBasis.reindexOfRepr`) with
$`\operatorname{reindexOfRepr}(b, e)(j) = b(e^{-1}(j))`, obtained by composing
{name}`HilbertBasis.repr` of $`b` with {name}`LinearIsometryEquiv.lpCongrLeft` applied to 2, 𝕜, 𝕜
and $`e`. Unlike Mathlib's {name}`HilbertBasis.reindex`, this construction does not assume
{name}`CompleteSpace` for $`E`.

Given two Hilbert bases $`b : \operatorname{HilbertBasis}(\iota, \Bbbk, E)` and
$`c : \operatorname{HilbertBasis}(\kappa, \Bbbk, F)` and an equivalence $`e : \iota \simeq \kappa`,
composing {name}`HilbertBasis.repr` of $`b`, $`\operatorname{lpCongrLeft}(2, \Bbbk, \Bbbk, e)`, and
{name}`LinearIsometryEquiv.symm` of {name}`HilbertBasis.repr` of $`c` yields the unique linear
isometric equivalence $`\operatorname{equiv}(b, c, e)` from $`E` to $`F` sending $`b(i)` to
$`c(e(i))` for every $`i` ({forward}`HilbertBasis.equiv_apply_basis`,
{forward}`HilbertBasis.existsUnique_linearIsometryEquiv`).

Together, these constructions extend {name}`OrthonormalBasis.reindex` and
{name}`OrthonormalBasis.equiv` from finite bases to arbitrary Hilbert bases across universes,
enabling universe-lifting and $`\mathbb{N}`-reindexing of bases and supplying the basis-preserving
unitaries needed for Hilbert-dimension invariance and the unitary classification of Hilbert spaces.

## Main declarations

* {forward}`HilbertBasis.reindexOfRepr`: reindex a Hilbert basis along $`e : \iota \simeq \kappa`.
* {forward}`HilbertBasis.equiv`: the linear isometric equivalence from $`E` to $`F` carrying $`b(i)`
  to $`c(e(i))`.
* {forward}`HilbertBasis.existsUnique_linearIsometryEquiv`: existence and uniqueness of the unitary
  sending $`b(i)` to $`c(e(i))`.

## References

* J. B. Conway, _A Course in Functional Analysis_, 2nd ed., Chapter I, §§4–5.
* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, §II.3.
-/

public section

open scoped InnerProductSpace lp

namespace HilbertBasis

variable {ι : Type*} {κ : Type*} {μ : Type*} {𝕜 : Type*}
  {E : Type*} {F : Type*} {G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-! ### Reindexing a Hilbert basis -/

/-- Reindex a Hilbert basis along an equivalence $`e : \iota \simeq \kappa` of index types. This is
the {name}`HilbertBasis` counterpart of {name}`OrthonormalBasis.reindex`. -/
protected noncomputable def reindexOfRepr (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) :
    HilbertBasis κ 𝕜 E :=
  ofRepr (b.repr.trans (LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 e))

/-- The coordinate representation of {lean}`b.reindexOfRepr e` is {lean}`b.repr` followed by
{name}`LinearIsometryEquiv.lpCongrLeft`. -/
@[simp]
theorem repr_reindex (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) :
    (b.reindexOfRepr e).repr = b.repr.trans (LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 e) :=
  (rfl)

/-- Pointwise coordinate formula for {name}`HilbertBasis.reindexOfRepr`. -/
theorem repr_reindexOfRepr_apply (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) (x : E) (j : κ) :
    (b.reindexOfRepr e).repr x j = b.repr x (e.symm j) := by
  simp

/-- The {lean}`j`-th vector of {lean}`b.reindexOfRepr e` is {lean}`b (e.symm j)`. -/
@[simp]
protected theorem reindexOfRepr_apply (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) (j : κ) :
    b.reindexOfRepr e j = b (e.symm j) := by
  classical
  simp [← HilbertBasis.repr_symm_single]

/-- Function-level form of {name}`HilbertBasis.reindexOfRepr_apply`. -/
@[simp]
protected theorem coe_reindexOfRepr (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) :
    ⇑(b.reindexOfRepr e) = b ∘ e.symm :=
  funext (b.reindexOfRepr_apply e)

/-- Reindexing along the identity equivalence leaves a Hilbert basis unchanged. -/
@[simp]
theorem reindexOfRepr_refl (b : HilbertBasis ι 𝕜 E) :
    b.reindexOfRepr (Equiv.refl ι) = b :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Reindexing along two equivalences in succession is reindexing along their composition. -/
@[simp]
theorem reindex_trans (b : HilbertBasis ι 𝕜 E) (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) :
    (b.reindexOfRepr e₁).reindexOfRepr e₂ = b.reindexOfRepr (e₁.trans e₂) :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Reindexing along {lean}`e` and then along {lean}`e.symm` recovers the original Hilbert basis. -/
theorem reindex_symm (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) :
    (b.reindexOfRepr e).reindexOfRepr e.symm = b := by
  simp

/-- Transporting a Hilbert basis across a linear isometric equivalence commutes with reindexing. -/
theorem mapₗᵢ_reindex (b : HilbertBasis ι 𝕜 E) (e : ι ≃ κ) (U : E ≃ₗᵢ[𝕜] F) :
    (b.reindexOfRepr e).mapₗᵢ U = (b.mapₗᵢ U).reindexOfRepr e :=
  DFunLike.ext _ _ fun _ ↦ by simp

/-- Converting a finite Hilbert basis to an {name}`OrthonormalBasis` commutes with reindexing. -/
@[simp]
theorem toOrthonormalBasis_reindexOfRepr [Fintype ι] [Fintype κ] (b : HilbertBasis ι 𝕜 E)
    (e : ι ≃ κ) :
    (b.reindexOfRepr e).toOrthonormalBasis = b.toOrthonormalBasis.reindex e :=
  DFunLike.ext _ _ fun j ↦ by simp [OrthonormalBasis.reindex_apply]

/-! ### Basis-to-basis unitary equivalences -/

/-- The linear isometric equivalence {lean}`E ≃ₗᵢ[𝕜] F` carrying a Hilbert basis {lean}`b` of
{lean}`E` to a Hilbert basis {lean}`c` of {lean}`F` along an index equivalence
$`e : \iota \simeq \kappa`. This is the {name}`HilbertBasis` counterpart of
{name}`OrthonormalBasis.equiv`. -/
protected noncomputable def equiv (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (e : ι ≃ κ) : E ≃ₗᵢ[𝕜] F :=
  b.repr.trans ((LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 e).trans c.repr.symm)

/-- {name}`HilbertBasis.equiv` is the composition of {lean}`b.repr`,
{name}`LinearIsometryEquiv.lpCongrLeft`, and {lean}`c.repr.symm`. -/
theorem equiv_def (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ) :
    b.equiv c e = b.repr.trans ((LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 e).trans c.repr.symm) :=
  (rfl)

/-- {lean}`b.equiv c e` maps the {lean}`i`-th basis vector of {lean}`b` to the {lean}`e i`-th basis
vector of {lean}`c`. -/
@[simp]
theorem equiv_apply_basis (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ) (i : ι) :
    b.equiv c e (b i) = c (e i) := by
  classical
  simp [b.equiv_def, b.repr_self]

/-- The coordinate representation of {lean}`b.equiv c e x` in {lean}`c` is {lean}`b.repr x`
reindexed along {lean}`e`. -/
@[simp]
theorem repr_equiv (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ) (x : E) :
    c.repr (b.equiv c e x) = LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 e (b.repr x) := by
  simp [b.equiv_def]

/-- The {lean}`j`-th coordinate of {lean}`b.equiv c e x` in {lean}`c` is the {lean}`e.symm j`-th
coordinate of {lean}`x` in {lean}`b`.
-/
theorem repr_equiv_apply (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ)
    (x : E) (j : κ) :
    c.repr (b.equiv c e x) j = b.repr x (e.symm j) := by
  simp

/-- Applying {lean}`b.equiv c e` to {lean}`b.repr.symm v` reindexes {lean}`v` along {lean}`e` and
applies {lean}`c.repr.symm`. -/
@[simp]
theorem equiv_repr_symm (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ)
    (v : ℓ²(ι, 𝕜)) :
    b.equiv c e (b.repr.symm v) = c.repr.symm (LinearIsometryEquiv.lpCongrLeft 2 𝕜 𝕜 e v) := by
  simp [b.equiv_def]

/-- Pairing {lean}`c j` on the left against {lean}`b.equiv c e x` gives {lean}`⟪b (e.symm j), x⟫_𝕜`.
-/
theorem inner_equiv_right (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ)
    (x : E) (j : κ) :
    ⟪c j, b.equiv c e x⟫_𝕜 = ⟪b (e.symm j), x⟫_𝕜 := by
  rw [← c.repr_apply_apply, b.repr_equiv_apply c e, b.repr_apply_apply]

/-- Pairing {lean}`b.equiv c e x` on the left against {lean}`c j` gives {lean}`⟪x, b (e.symm j)⟫_𝕜`.
-/
theorem inner_equiv_left (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ)
    (x : E) (j : κ) :
    ⟪b.equiv c e x, c j⟫_𝕜 = ⟪x, b (e.symm j)⟫_𝕜 := by
  rw [← inner_conj_symm, b.inner_equiv_right c e, inner_conj_symm]

/-- Series expansion of {lean}`b.equiv c e x` in the target Hilbert basis {lean}`c`:
$`\operatorname{equiv}(b, c, e)(x) = \sum_i \langle b(i), x\rangle_{\Bbbk} \cdot c(e(i))`. -/
theorem hasSum_equiv_apply (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ) (x : E) :
    HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • c (e i)) (b.equiv c e x) := by
  simpa only [LinearIsometryEquiv.coe_coe'', b.equiv_apply_basis c e, RingHom.id_apply] using
    b.hasSum_inner_smul_apply (b.equiv c e : E →L[𝕜] F) x

/-- The inverse of {lean}`b.equiv c e` is {lean}`c.equiv b e.symm`. -/
@[simp]
theorem equiv_symm (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ) :
    (b.equiv c e).symm = c.equiv b e.symm := by
  refine c.ext_linearIsometryEquiv fun j ↦ (b.equiv c e).injective ?_
  simp

/-- {lean}`b.equiv b (Equiv.refl ι)` is the identity linear isometric equivalence on {lean}`E`. -/
@[simp]
theorem equiv_refl (b : HilbertBasis ι 𝕜 E) :
    b.equiv b (Equiv.refl ι) = LinearIsometryEquiv.refl 𝕜 E :=
  b.ext_linearIsometryEquiv fun i ↦ by simp

/-- Composing {lean}`b.equiv c e₁` and {lean}`c.equiv d e₂` gives {lean}`b.equiv d (e₁.trans e₂)`.
-/
@[simp]
theorem equiv_trans (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (d : HilbertBasis μ 𝕜 G)
    (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) :
    (b.equiv c e₁).trans (c.equiv d e₂) = b.equiv d (e₁.trans e₂) :=
  b.ext_linearIsometryEquiv fun i ↦ by simp

/-- Applying {lean}`b.equiv c e₁` followed by {lean}`c.equiv d e₂` equals applying
{lean}`b.equiv d (e₁.trans e₂)`. -/
@[simp]
theorem equiv_trans_apply (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (d : HilbertBasis μ 𝕜 G) (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) (x : E) :
    c.equiv d e₂ (b.equiv c e₁ x) = b.equiv d (e₁.trans e₂) x := by
  rw [← LinearIsometryEquiv.trans_apply, equiv_trans]

/-- Transporting {lean}`b` along {lean}`b.equiv c e` produces {lean}`c.reindexOfRepr e.symm`. -/
@[simp]
theorem mapₗᵢ_equiv (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ) :
    b.mapₗᵢ (b.equiv c e) = c.reindexOfRepr e.symm :=
  DFunLike.ext _ _ fun i ↦ by simp

/-- Reindexing the source basis of {name}`HilbertBasis.equiv` composes on the left with {lean}`e₁`.
-/
@[simp]
theorem reindex_equiv (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis μ 𝕜 F) (e₁ : ι ≃ κ) (e₂ : κ ≃ μ) :
    (b.reindexOfRepr e₁).equiv c e₂ = b.equiv c (e₁.trans e₂) :=
  b.ext_linearIsometryEquiv fun i ↦ by
    simpa using (b.reindexOfRepr e₁).equiv_apply_basis c e₂ (e₁ i)

/-- Reindexing the target basis of {name}`HilbertBasis.equiv` composes on the right with
{lean}`e₂.symm`. -/
@[simp]
theorem equiv_reindex (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (e₁ : ι ≃ μ) (e₂ : κ ≃ μ) :
    b.equiv (c.reindexOfRepr e₂) e₁ = b.equiv c (e₁.trans e₂.symm) :=
  b.ext_linearIsometryEquiv fun i ↦ by simp

/-- On finite index types, {name}`HilbertBasis.equiv` agrees with {name}`OrthonormalBasis.equiv`. -/
@[simp]
theorem toOrthonormalBasis_equiv [Fintype ι] [Fintype κ] (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) (e : ι ≃ κ) :
    b.toOrthonormalBasis.equiv c.toOrthonormalBasis e = b.equiv c e :=
  b.ext_linearIsometryEquiv fun i ↦ by
    simpa using b.toOrthonormalBasis.equiv_apply_basis c.toOrthonormalBasis e i

/-- Any linear isometric equivalence sending $`b(i)` to $`c(e(i))` for all $`i` equals
{lean}`b.equiv c e`. -/
theorem eq_equiv_of_forall_apply_eq (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (e : ι ≃ κ) {U : E ≃ₗᵢ[𝕜] F} (h : ∀ i, U (b i) = c (e i)) :
    U = b.equiv c e :=
  b.ext_linearIsometryEquiv fun i ↦ (h i).trans (b.equiv_apply_basis c e i).symm

/-- Given Hilbert bases {lean}`b` of {lean}`E` and {lean}`c` of {lean}`F` and an equivalence
$`e : \iota \simeq \kappa`, there exists a unique linear isometric equivalence $`U` from $`E` to
$`F` satisfying $`U(b(i)) = c(e(i))` for every $`i`.
-/
theorem existsUnique_linearIsometryEquiv (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F)
    (e : ι ≃ κ) : ∃! U : E ≃ₗᵢ[𝕜] F, ∀ i, U (b i) = c (e i) :=
  ⟨b.equiv c e, b.equiv_apply_basis c e, fun _ hU ↦ b.eq_equiv_of_forall_apply_eq c e hU⟩

end HilbertBasis
