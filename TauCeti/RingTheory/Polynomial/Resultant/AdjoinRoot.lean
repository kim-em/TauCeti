/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Norm.Basic
public import TauCeti.Algebra.Polynomial.LinearFactor.Basic
public import TauCeti.RingTheory.Polynomial.DegreeLT
public import TauCeti.RingTheory.Polynomial.DegreeLT.MulMod
public import TauCeti.RingTheory.Polynomial.Resultant.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The norm on $`\operatorname{AdjoinRoot}(g)` is a resultant

For a monic $`g : R[X]` and any $`p : R[X]`, the norm of $`\operatorname{mk}(g, p)` (the image
of $`p` under {name}`AdjoinRoot.mk`) over $`R` is the resultant of $`g` and $`p`
({name}`Algebra.norm` and {name}`Polynomial.resultant`):

$$`\operatorname{norm}_R(\operatorname{mk}(g, p)) = \operatorname{resultant}(g, p, m, k)`,

with $`m` and $`k` the natural degrees of $`g` and $`p`, as below.

Write $`m = \operatorname{natDegree}(g)` and $`k = \operatorname{natDegree}(p)`. Mathlib's Sylvester
map, the linear map $`S : R[X]_m \times R[X]_k \to_l R[X]_{m + k}`,
$`(u, v) \mapsto g \cdot v + p \cdot u`, has the Sylvester matrix as its matrix, so $`\det S` is
the resultant ({name}`Polynomial.toMatrix_sylvesterMap'`). Taking $`p = 1` gives
$`\Psi : (u, v) \mapsto g \cdot v + u`, which for monic $`g` is a linear _equivalence_ — its inverse
is division with remainder, $`q \mapsto (q \mathbin{\%_m} g, q \mathbin{/_m} g)` — and
$`\det \Psi = \operatorname{resultant}(g, 1, m, k) = 1`.

Then $`S = \Psi \circ_l B` for the endomorphism $`B = \Psi^{-1} \circ_l S` of
$`R[X]_m \times R[X]_k`, which is
$`(u, v) \mapsto ((p \cdot u) \mathbin{\%_m} g, v + (p \cdot u) \mathbin{/_m} g)`. In the block
decomposition $`B` is lower triangular with diagonal blocks
$`\operatorname{mulModByMonic}(\mathit{hg}, p)` and $`1`, so
$`\det B = \det(\operatorname{mulModByMonic}(\mathit{hg}, p))`. Finally the linear
equivalence $`R[X]_m \simeq_l \operatorname{AdjoinRoot}(g)` given by
{forward}`AdjoinRoot.degreeLTEquiv` applied to $`\mathit{hg}` conjugates
{forward}`Polynomial.mulModByMonic` applied to $`\mathit{hg}` and $`p` into multiplication by
$`\operatorname{mk}(g, p)`, whose determinant is the norm by definition.

No signs appear anywhere: $`B` is an endomorphism, so the two blocks are never reordered.

## Main results

* {forward}`Polynomial.mulModByMonic` — multiplication by $`p` on
  $`R[X]_{\operatorname{natDegree}(g)}`, the map that {forward}`AdjoinRoot.degreeLTEquiv` turns into
  multiplication by $`\operatorname{mk}(g, p)`. Over a field it is {name}`Polynomial.mulMod`
  ({forward}`Polynomial.mulModByMonic_eq_mulMod`).
* {forward}`Polynomial.sylvesterEquivOne` — the Sylvester map of $`g` and $`1` is a linear
  equivalence, inverted by division with remainder.
* {forward}`Polynomial.det_sylvesterBlock` — the block-triangular $`B` has the determinant of its
  upper-left block.
* {forward}`AdjoinRoot.degreeLTEquiv` — $`\operatorname{mk}(g)` restricted to
  $`R[X]_{\operatorname{natDegree}(g)}` is a linear equivalence onto
  $`\operatorname{AdjoinRoot}(g)`, with
  {forward (full := AdjoinRoot.coe_degreeLTEquiv_symm_apply)}`coe_degreeLTEquiv_symm_apply` and
  {forward (full := AdjoinRoot.coe_degreeLTEquiv_symm_mk)}`coe_degreeLTEquiv_symm_mk`
  characterising its inverse.
* {forward}`AdjoinRoot.norm_mk_eq_det_mulModByMonic`, {forward}`AdjoinRoot.norm_mk_eq_resultant` —
  the norm as a determinant, and then as a resultant.
* {forward}`AdjoinRoot.norm_mk_eq_resultant_of_natDegree_le` — the same resultant read at any degree
  bound for $`p`, which $`g` being monic makes independent of the bound.
* {forward}`Polynomial.Monic.resultant_dvd_resultant_of_mem_span` — for monic $`g`, if
  $`p \in (g, q)` then the resultant of $`g` and $`q` divides that of $`g` and $`p`.
* {forward}`AdjoinRoot.norm_mk_eq_prod_eval` — when $`g = \prod_i (X - C(r_i))` splits into linear
  factors, the norm of $`\operatorname{mk}(g, p)` is the product $`\prod_i p(r_i)` of the values of
  $`p` at the roots.
* {forward}`AdjoinRoot.norm_algebraMap_sub_root`, {forward}`AdjoinRoot.norm_mk_C_sub_X_add` — the
  two values that resultant algebra reads off it: the norm of $`x - \theta`, and, when $`g` has $`x`
  as a root, the norm of the corrected representative $`x - \theta + q \theta` that replaces it. The
  first is stated in simp-normal form and is {attr}`@[simp]`; the second carries side conditions
  {tactic}`simp` cannot discharge and is used by explicit {tactic}`rw`.

## Provenance

Adapted from Michael Stoll's EllipticCurves
([github.com/MichaelStollBayreuth/EllipticCurves][EllipticCurves], Apache-2.0) at commit
[66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e][EllipticCurves-66889ea], file
[EllipticCurves/Mathlib/Basic.lean][Basic] lines 694-919, where the result is a Mathlib-bound
prerequisite of the explicit $`2`-descent. The source targets Lean v4.32.0 and predates parts of
Mathlib's current API, so this is a forward port rather than a copy:
{forward (full := AdjoinRoot.degreeLTEquiv)}`degreeLTEquiv` is built from Mathlib's
{name}`AdjoinRoot.modByMonicHom` instead of from a bijectivity argument, and the source's
[`Monic.resultant_one_right`][Basic-623] is replaced by Mathlib's
{name}`Polynomial.resultant_one_right`.

{forward (full := AdjoinRoot.norm_algebraMap_sub_root)}`norm_algebraMap_sub_root` and
{forward (full := AdjoinRoot.norm_mk_C_sub_X_add)}`norm_mk_C_sub_X_add` come from the same
repository at the same commit, [EllipticCurves/WeakMordellWeil.lean][WeakMordellWeil] lines 277-313,
where they are stated for the polynomial of an elliptic curve. Their proofs use no curve input
beyond monicity and the factorization, so they are stated here at that level instead.

[EllipticCurves]: https://github.com/MichaelStollBayreuth/EllipticCurves
[EllipticCurves-66889ea]: https://github.com/MichaelStollBayreuth/EllipticCurves/tree/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e
[Basic]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/Basic.lean
[Basic-623]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/Mathlib/Basic.lean#L623
[WeakMordellWeil]: https://github.com/MichaelStollBayreuth/EllipticCurves/blob/66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e/EllipticCurves/WeakMordellWeil.lean
-/

public section

noncomputable section

open Module LinearMap LinearEquiv

namespace Polynomial

variable {R : Type*} [CommRing R] {g : R[X]} {n : ℕ}

/-- Multiplication by {lean}`p` on {lean}`R[X]_(g.natDegree)`, that is,
{lean}`fun q => (p * q) %ₘ g`. This is the map that {lean}`AdjoinRoot.degreeLTEquiv hg` turns into
multiplication by {lean}`AdjoinRoot.mk g p`. -/
def mulModByMonic (hg : g.Monic) (p : R[X]) :
    degreeLT R g.natDegree →ₗ[R] degreeLT R g.natDegree where
  toFun q := ⟨p * (q : R[X]) %ₘ g, modByMonic_mem_degreeLT hg _⟩
  map_add' q₁ q₂ := by ext1; simp [mul_add, add_modByMonic]
  map_smul' c q := by ext1; simp [smul_modByMonic]

@[simp]
theorem mulModByMonic_apply_coe (hg : g.Monic) (p : R[X]) (q : degreeLT R g.natDegree) :
    (mulModByMonic hg p q : R[X]) = p * (q : R[X]) %ₘ g :=
  (rfl)

/-- Over a field, {name}`Polynomial.mulModByMonic` is the multiplication modulo {lean}`g` of
{name}`Polynomial.mulMod`, which does not need {lean}`g` monic. -/
theorem mulModByMonic_eq_mulMod {K : Type*} [Field K] {g : K[X]} (hg : g.Monic) (p : K[X]) :
    mulModByMonic hg p = mulMod hg.ne_zero p := by
  ext1 q
  rw [Subtype.ext_iff, mulModByMonic_apply_coe, mulMod_apply_coe, modByMonic_eq_mod _ hg, mul_comm]

/-- For monic {lean}`g`, the Sylvester map of {lean}`g` and $`1`, namely
$`(u, v) \mapsto g \cdot v + u`, is a linear equivalence
{lean}`R[X]_(g.natDegree) × R[X]_n ≃ₗ[R] R[X]_(g.natDegree + n)`. Its inverse is division with
remainder, $`q \mapsto (q \mathbin{\%_m} g, q \mathbin{/_m} g)`. This is the general-monic analogue
of Mathlib's {name}`Polynomial.degreeLT.addLinearEquiv`, which is the case $`g = X^m`. -/
def sylvesterEquivOne (hg : g.Monic) (n : ℕ) :
    (degreeLT R g.natDegree × degreeLT R n) ≃ₗ[R] degreeLT R (g.natDegree + n) :=
  ofBijective (sylvesterMap g 1 le_rfl (by simp)) <| by
    rcases subsingleton_or_nontrivial R with _ | _
    · exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    constructor
    · intro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩ h
      replace h : g * v + u = g * v' + u' := by simpa using congrArg Subtype.val h
      rw [mem_degreeLT_natDegree_iff hg.ne_zero] at hu hu'
      have hmod {w : R[X]} (hw : w.degree < g.degree) : w %ₘ g = w :=
        (modByMonic_eq_self_iff hg).mpr hw
      have hdiv {w : R[X]} (hw : w.degree < g.degree) : w /ₘ g = 0 :=
        (divByMonic_eq_zero_iff hg).mpr hw
      have h₁ : u = u' := by
        rw [← hmod hu, ← hmod hu', ← hg.modByMonic_mul_add v u, ← hg.modByMonic_mul_add v' u', h]
      have h₂ : v = v' := by
        have := congrArg (· /ₘ g) h
        simpa [hg.divByMonic_mul_add, hdiv hu, hdiv hu'] using this
      simp only [Prod.mk.injEq, Subtype.mk.injEq]
      exact ⟨h₁, h₂⟩
    · intro ⟨q, hq⟩
      refine ⟨(⟨q %ₘ g, modByMonic_mem_degreeLT hg q⟩,
        ⟨q /ₘ g, divByMonic_mem_degreeLT hq⟩), ?_⟩
      ext1
      simpa [add_comm] using modByMonic_add_div q g

@[simp]
theorem coe_sylvesterEquivOne (hg : g.Monic) (n : ℕ) :
    (sylvesterEquivOne hg n).toLinearMap = sylvesterMap g 1 le_rfl (by simp) :=
  (rfl)

theorem coe_sylvesterEquivOne_apply (hg : g.Monic) (n : ℕ)
    (w : degreeLT R g.natDegree × degreeLT R n) :
    ((sylvesterEquivOne hg n w : degreeLT R (g.natDegree + n)) : R[X])
      = g * (w.2 : R[X]) + (w.1 : R[X]) := by
  rw [← LinearEquiv.coe_toLinearMap, coe_sylvesterEquivOne, sylvesterMap_apply_coe, one_mul]

/-- The first coordinate of the inverse of {name}`sylvesterEquivOne` is {lean}`(· %ₘ g)`. -/
@[simp]
theorem coe_sylvesterEquivOne_symm_fst (hg : g.Monic) (n : ℕ)
    (q : degreeLT R (g.natDegree + n)) :
    ((((sylvesterEquivOne hg n).symm q).1 : R[X])) = (q : R[X]) %ₘ g := by
  nontriviality R
  obtain ⟨w, rfl⟩ : ∃ w, q = sylvesterEquivOne hg n w :=
    ⟨_, ((sylvesterEquivOne hg n).apply_symm_apply q).symm⟩
  have h : (w.1 : R[X]).degree < g.degree := (mem_degreeLT_natDegree_iff hg.ne_zero).mp w.1.property
  rw [symm_apply_apply, coe_sylvesterEquivOne_apply, hg.modByMonic_mul_add,
    (modByMonic_eq_self_iff hg).mpr h]

/-- The second coordinate of the inverse of {name}`sylvesterEquivOne` is {lean}`(· /ₘ g)`. -/
@[simp]
theorem coe_sylvesterEquivOne_symm_snd (hg : g.Monic) (n : ℕ)
    (q : degreeLT R (g.natDegree + n)) :
    ((((sylvesterEquivOne hg n).symm q).2 : R[X])) = (q : R[X]) /ₘ g := by
  nontriviality R
  obtain ⟨w, rfl⟩ : ∃ w, q = sylvesterEquivOne hg n w :=
    ⟨_, ((sylvesterEquivOne hg n).apply_symm_apply q).symm⟩
  have h : (w.1 : R[X]).degree < g.degree := (mem_degreeLT_natDegree_iff hg.ne_zero).mp w.1.property
  rw [symm_apply_apply, coe_sylvesterEquivOne_apply, hg.divByMonic_mul_add,
    (divByMonic_eq_zero_iff hg).mpr h, add_zero]

/-- The block-triangular endomorphism $`B = \Psi^{-1} \circ_l S` of
{lean}`R[X]_(g.natDegree) × R[X]_n`. -/
def sylvesterBlock (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n) :
    degreeLT R g.natDegree × degreeLT R n →ₗ[R] degreeLT R g.natDegree × degreeLT R n :=
  (sylvesterEquivOne hg n).symm.toLinearMap ∘ₗ sylvesterMap g p le_rfl hp

theorem sylvesterBlock_eq (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n) :
    sylvesterBlock hg p hp
      = (sylvesterEquivOne hg n).symm.toLinearMap ∘ₗ sylvesterMap g p le_rfl hp :=
  (rfl)

/-- The first coordinate of $`B(u, v)` is {lean}`(p * (u : R[X])) %ₘ g`. -/
@[simp]
theorem coe_sylvesterBlock_apply_fst (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n)
    (u : degreeLT R g.natDegree) (v : degreeLT R n) :
    ((sylvesterBlock hg p hp (u, v)).1 : R[X]) = p * (u : R[X]) %ₘ g := by
  rw [sylvesterBlock_eq, comp_apply, LinearEquiv.coe_toLinearMap, coe_sylvesterEquivOne_symm_fst,
    sylvesterMap_apply_coe, hg.modByMonic_mul_add]

/-- The second coordinate of $`B(u, v)` is {lean}`(v : R[X]) + (p * (u : R[X])) /ₘ g`. -/
@[simp]
theorem coe_sylvesterBlock_apply_snd (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n)
    (u : degreeLT R g.natDegree) (v : degreeLT R n) :
    ((sylvesterBlock hg p hp (u, v)).2 : R[X]) = (v : R[X]) + p * (u : R[X]) /ₘ g := by
  rw [sylvesterBlock_eq, comp_apply, LinearEquiv.coe_toLinearMap, coe_sylvesterEquivOne_symm_snd,
    sylvesterMap_apply_coe, hg.divByMonic_mul_add]

open Matrix in
/-- The determinant of the block-triangular map $`B` is the determinant of its upper-left block. -/
theorem det_sylvesterBlock (hg : g.Monic) (p : R[X]) (hp : p.natDegree ≤ n) :
    LinearMap.det (sylvesterBlock hg p hp) = LinearMap.det (mulModByMonic hg p) := by
  set bm := degreeLT.basis R g.natDegree
  set bn := degreeLT.basis R n
  have hinl j : (bm.prod bn) (Sum.inl j) = (bm j, 0) :=
    Prod.ext (Basis.prod_apply_inl_fst ..) (Basis.prod_apply_inl_snd ..)
  have hinr j : (bm.prod bn) (Sum.inr j) = (0, bn j) :=
    Prod.ext (Basis.prod_apply_inr_fst ..) (Basis.prod_apply_inr_snd ..)
  -- the upper-left block is `mulModByMonic hg p`, and `B` fixes `{0} × R[X]_n` pointwise
  have hfst u : (sylvesterBlock hg p hp (u, 0)).1 = mulModByMonic hg p u :=
    Subtype.ext <| by rw [coe_sylvesterBlock_apply_fst, mulModByMonic_apply_coe]
  have hz (v : degreeLT R n) :
      sylvesterBlock hg p hp ((0 : degreeLT R g.natDegree), v) = (0, v) :=
    Prod.ext (Subtype.ext <| by simp) (Subtype.ext <| by simp)
  rw [← det_toMatrix (bm.prod bn), ← det_toMatrix bm]
  have hmat : toMatrix (bm.prod bn) (bm.prod bn) (sylvesterBlock hg p hp) =
      fromBlocks (toMatrix bm bm (mulModByMonic hg p)) 0
        (.of fun i j ↦ bn.repr (sylvesterBlock hg p hp (bm j, 0)).2 i) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · rw [toMatrix_apply, hinl, Basis.prod_repr_inl, fromBlocks_apply₁₁, toMatrix_apply, hfst]
    · rw [toMatrix_apply, hinr, hz, Basis.prod_repr_inl, fromBlocks_apply₁₂]
      simp
    · rw [toMatrix_apply, hinl, Basis.prod_repr_inr, fromBlocks_apply₂₁, of_apply]
    · rw [toMatrix_apply, hinr, hz, Basis.prod_repr_inr, fromBlocks_apply₂₂,
        Basis.repr_self, Matrix.one_apply, Finsupp.single_apply]
  rw [hmat, det_fromBlocks_zero₁₂, det_one, mul_one]

end Polynomial

open Polynomial

namespace AdjoinRoot

variable {R : Type*} [CommRing R] {g : R[X]}

/-- For monic {lean}`g`, {lean}`AdjoinRoot.mk g` restricted to the polynomials of degree less than
{lean}`g.natDegree` is a linear equivalence onto {lean}`AdjoinRoot g`. Its inverse is Mathlib's
{name}`AdjoinRoot.modByMonicHom`, corestricted to {lean}`R[X]_(g.natDegree)`.

Not to be confused with {name}`Polynomial.degreeLTEquiv`, which reads the same submodule off as its
coefficient vector {forward_lean}`Fin n → R`; the namespace says which target is meant. -/
def degreeLTEquiv (hg : g.Monic) : degreeLT R g.natDegree ≃ₗ[R] AdjoinRoot g :=
  LinearEquiv.ofLinearMap ((mkₐ g).toLinearMap ∘ₗ (degreeLT R g.natDegree).subtype)
    ((modByMonicHom hg).codRestrict _ fun a ↦ by
      obtain ⟨q, rfl⟩ := mk_surjective a
      rw [modByMonicHom_mk hg]
      exact modByMonic_mem_degreeLT hg q)
    (LinearMap.ext fun a ↦ mk_leftInverse hg a)
    (LinearMap.ext fun q ↦ Subtype.ext <| by
      nontriviality R
      rw [LinearMap.comp_apply]
      -- unwrap the corestriction: the underlying polynomial is `modByMonicHom hg (mk g q)`
      change modByMonicHom hg (mk g (q : R[X])) = (q : R[X])
      rw [modByMonicHom_mk hg]
      exact (modByMonic_eq_self_iff hg).mpr ((mem_degreeLT_natDegree_iff hg.ne_zero).mp q.property))

@[simp]
theorem degreeLTEquiv_apply (hg : g.Monic) (q : degreeLT R g.natDegree) :
    degreeLTEquiv hg q = mk g (q : R[X]) :=
  (rfl)

/-- The inverse of {name}`degreeLTEquiv` is Mathlib's {name}`AdjoinRoot.modByMonicHom`: it picks the
representative of degree less than {lean}`g.natDegree`. -/
@[simp]
theorem coe_degreeLTEquiv_symm_apply (hg : g.Monic) (a : AdjoinRoot g) :
    (((degreeLTEquiv hg).symm a : degreeLT R g.natDegree) : R[X]) = modByMonicHom hg a :=
  (rfl)

/-- The inverse of {name}`degreeLTEquiv` sends the class of {lean}`q` to {lean}`q %ₘ g`.
Deliberately not {attr}`@[simp]`: {name}`coe_degreeLTEquiv_symm_apply` and Mathlib's
{name}`AdjoinRoot.modByMonicHom_mk` are both simp lemmas, so the simp set already normalises this
left-hand side and tagging it too would put it out of simp-normal form. -/
theorem coe_degreeLTEquiv_symm_mk (hg : g.Monic) (q : R[X]) :
    (((degreeLTEquiv hg).symm (mk g q) : degreeLT R g.natDegree) : R[X]) = q %ₘ g := by
  rw [coe_degreeLTEquiv_symm_apply, modByMonicHom_mk hg]

/-- The norm of {lean}`mk g p` is the determinant of multiplication by {lean}`p` on
{lean}`R[X]_(g.natDegree)`, because {lean}`degreeLTEquiv hg` conjugates the latter into
multiplication by {lean}`mk g p`. -/
theorem norm_mk_eq_det_mulModByMonic (hg : g.Monic) (p : R[X]) :
    Algebra.norm R (mk g p) = LinearMap.det (mulModByMonic hg p) := by
  nontriviality R
  rw [Algebra.norm_apply, ← LinearMap.det_conj (mulModByMonic hg p) (degreeLTEquiv hg)]
  congr 1
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨q, rfl⟩ := (degreeLTEquiv hg).surjective a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  simp only [degreeLTEquiv_apply, mulModByMonic_apply_coe, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  rw [← modByMonicHom_mk hg, mk_leftInverse hg, map_mul]

/-- *The norm on {lean}`AdjoinRoot g` is a resultant.* For monic {lean}`g`, the norm of
{lean}`AdjoinRoot.mk g p` over the base ring is the resultant of {lean}`g` and {lean}`p`.
Equivalently, it is the product of the values of {lean}`p` at the roots of {lean}`g`. -/
theorem norm_mk_eq_resultant (hg : g.Monic) (p : R[X]) :
    Algebra.norm R (mk g p) = g.resultant p g.natDegree p.natDegree := by
  nontriviality R
  set m := g.natDegree
  set k := p.natDegree
  set b₁ := ((degreeLT.basis R m).prod (degreeLT.basis R k)).reindex finSumFinEquiv
  set b₂ := degreeLT.basis R (m + k)
  have hΨ : (sylvesterMap g 1 le_rfl (by simp)) ∘ₗ sylvesterBlock hg p le_rfl =
      sylvesterMap g p le_rfl le_rfl := by
    rw [sylvesterBlock_eq, ← LinearMap.comp_assoc, ← coe_sylvesterEquivOne hg k,
      LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
      LinearMap.id_comp]
  have key : (sylvesterMap g p le_rfl le_rfl).toMatrix b₁ b₂ =
      (sylvesterMap g 1 le_rfl (by simp)).toMatrix b₁ b₂ *
        (sylvesterBlock hg p le_rfl).toMatrix b₁ b₁ := by
    rw [← LinearMap.toMatrix_comp b₁ b₁ b₂, hΨ]
  rw [norm_mk_eq_det_mulModByMonic hg, ← det_sylvesterBlock hg p le_rfl,
    ← LinearMap.det_toMatrix b₁, resultant, ← toMatrix_sylvesterMap' g p le_rfl le_rfl, key,
    Matrix.det_mul, toMatrix_sylvesterMap' g 1 le_rfl (by simp), ← resultant,
    resultant_one_right, hg.coeff_natDegree, one_pow, one_mul]

/-- *The norm on {lean}`AdjoinRoot g` is a resultant at any degree bound.* For monic {lean}`g`, the
norm of {lean}`AdjoinRoot.mk g p` is the resultant of {lean}`g` and {lean}`p` read at any degree
bound {lean}`n ≥ p.natDegree`: raising the bound multiplies the resultant by a power of the leading
coefficient of {lean}`g`, which is $`1`. -/
theorem norm_mk_eq_resultant_of_natDegree_le (hg : g.Monic) {p : R[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) : Algebra.norm R (mk g p) = g.resultant p g.natDegree n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hg.coeff_natDegree, one_pow, one_mul,
    norm_mk_eq_resultant hg]

/-- For a monic {lean}`g`, if {lean}`p` lies in the ideal $`(g, q)`, the resultant of {lean}`g` and
{lean}`q` divides the resultant of {lean}`g` and {lean}`p`. -/
theorem _root_.Polynomial.Monic.resultant_dvd_resultant_of_mem_span (hg : g.Monic) {p q : R[X]}
    (h : p ∈ Ideal.span {g, q}) : g.resultant q ∣ g.resultant p := by
  -- Modulo `g`, `p` is a multiple of `q`, and the norm is multiplicative.
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 h
  rw [← norm_mk_eq_resultant hg, ← norm_mk_eq_resultant hg]
  simp only [map_add, map_mul, mk_self, mul_zero, zero_add]
  exact dvd_mul_left _ _

/-- *The norm on {lean}`AdjoinRoot g` for a split {lean}`g`.* If {lean}`g = ∏ i, (X - C (r i))` is a
product of linear factors, then the norm of {lean}`AdjoinRoot.mk g p` is the product of the values
of {lean}`p` at the roots $`r(i)`. No hypothesis on the base ring is needed: the roots may repeat,
and the ring may have zero divisors. -/
theorem norm_mk_eq_prod_eval {ι : Type*} [Fintype ι] {r : ι → R} (hg : g = ∏ i, (X - C (r i)))
    (p : R[X]) : Algebra.norm R (mk g p) = ∏ i, p.eval (r i) := by
  nontriviality R
  rw [norm_mk_eq_resultant (hg ▸ monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i))]
  subst hg
  rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]

/-- *The norm of $`x - \theta` is $`g(x)`.* Here $`\theta` is {lean}`root g`, the image of {name}`X`
in {lean}`AdjoinRoot g`, and {lean}`of g x` is the image of {lean}`x`, so the left-hand side is the
norm of $`x - \theta`.

Stated in this form rather than as {lean}`Algebra.norm R (mk g (C x - X))` because that is what
{tactic}`simp` normalises to: {name}`mk` is a ring hom and {name}`mk_C`, {name}`mk_X` are
{name}`rfl`, so the {name}`mk` spelling rewrites away before any lemma stated in it can match. -/
@[simp]
theorem norm_algebraMap_sub_root (hg : g.Monic) (x : R) :
    Algebra.norm R (of g x - root g) = g.eval x := by
  nontriviality R
  have h : of g x - root g = mk g (C x - X) := by simp
  rw [h, norm_mk_eq_resultant hg, natDegree_C_sub_X, resultant_C_sub_X_right _ _ _ le_rfl]

/-- *At a root the corrected representative has square norm.* If {lean}`g = q * (X - C x)` with
{lean}`q` monic, then $`x - \theta` is a zero divisor in {lean}`AdjoinRoot g`, and the corrected
representative $`x - \theta + q \theta` that replaces it has norm {lean}`(q.eval x) ^ 2`.

Deliberately *not* {attr}`@[simp]`, unlike {name}`norm_algebraMap_sub_root`: {lean}`g`, {lean}`q`
and {lean}`x` are all fixed by the left-hand side, so {lean}`hgq : g = q * (X - C x)` and
{lean}`hq : q.Monic` become rigid side goals that the default discharger would have to prove. At the
shape this targets they are the factorisation of the curve's polynomial at a root, obtained from a
root hypothesis — which needs a hypothesis not visible to {tactic}`simp` — and the untagged
{name (scope := "TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT")}`WeierstrassCurve.monic_fCofactor`.
Use it by explicit {tactic}`rw`.

For {lean}`2 ≤ q.natDegree` the factorization splits the resultant into two factors, each equal to
{lean}`q.eval x`: against {lean}`X - C x` the corrected representative is evaluated at {lean}`x`,
and against {lean}`q` the added multiple of {lean}`q` drops out, leaving a resultant with
{lean}`C x - X`. Below that degree the resultant bookkeeping does not apply and the representative
is a scalar instead: at {lean}`q.natDegree = 1` the {name}`X` terms cancel and it is
{lean}`C (q.eval x)` in an algebra of rank $`2`, and at {lean}`q.natDegree = 0` it is $`1`, as is
{lean}`q.eval x`. -/
theorem norm_mk_C_sub_X_add {q : R[X]} {x : R} (hq : q.Monic) (hgq : g = q * (X - C x)) :
    Algebra.norm R (mk g (C x - X + q)) = q.eval x ^ 2 := by
  nontriviality R
  have hg : g.Monic := by rw [hgq]; exact hq.mul (monic_X_sub_C x)
  have hgd : g.natDegree = q.natDegree + 1 := by
    rw [hgq, hq.natDegree_mul (monic_X_sub_C x), natDegree_X_sub_C]
  rcases lt_or_ge q.natDegree 2 with hsmall | hd
  · -- below degree `2` the representative is a scalar, and the resultant argument does not run
    have hqd : q.natDegree = 0 ∨ q.natDegree = 1 := by lia
    rcases hqd with hqd | hqd
    · -- `q = 1`, so `C x - X + q` is `1` modulo `g`
      have hq1 : q = 1 := eq_one_of_monic_natDegree_zero hq hqd
      have hrep : C x - X + q = -g + 1 := by rw [hgq, hq1]; ring
      rw [hrep, hq1]
      simp
    · -- `q = X + C (q.coeff 0)`, so the `X` terms cancel and the representative is a constant
      have hconst : C x - X + q = C (q.eval x) := by
        rw [hq.eq_X_add_C hqd, eval_add, eval_X, eval_C, C_add]
        ring
      rw [hconst, mk_C, ← algebraMap_eq,
        Algebra.norm_algebraMap_of_basis (powerBasis' hg).basis, Fintype.card_fin]
      congr 1
      simp [powerBasis', hgd, hqd]
  have hp : (C x - X + q).natDegree = q.natDegree :=
    natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_C_sub_X]; lia)
  have hpx : (C x - X + q).eval x = q.eval x := by simp
  have hmul : C x - X + q = (C x - X) + q * 1 := by ring
  have hres : q.resultant (C x - X) q.natDegree q.natDegree = q.eval x := by
    have hk : 1 + (q.natDegree - 1) = q.natDegree := by lia
    have h := resultant_add_right_deg q (C x - X) q.natDegree 1 (q.natDegree - 1)
      (natDegree_C_sub_X x).le
    rw [hk] at h
    rw [h, hq.coeff_natDegree, one_pow, one_mul, resultant_C_sub_X_right _ _ _ le_rfl]
  rw [norm_mk_eq_resultant hg, hp, hgq, hq.natDegree_mul (monic_X_sub_C x),
    resultant_mul_left _ _ _ _ hp.le, natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hp.le, hpx,
    hmul, resultant_add_mul_right q (C x - X) 1 q.natDegree q.natDegree (by simp) le_rfl, hres]
  ring

end AdjoinRoot
