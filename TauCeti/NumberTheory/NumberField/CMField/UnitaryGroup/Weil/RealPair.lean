/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The real Weil action of a pair of archimedean unitary groups

Let $`E` be a CM field with a CM type $`\Phi` and $`s`, $`s'` sign vectors on $`n`, $`n'`. A pair
$`(g, h)` of the archimedean adelic unitary groups $`G_{\infty}(s) \times G_{\infty}(s')`
({name}`TauCeti.infiniteAdelicUnitaryGroup`) acts on the Fock space of the signs
$`(w, i, j) \mapsto s'_i s_j` over the infinite places $`w` of $`E` by
$`\prod_w \det(h_w)^{\gamma_w} \det(g_w)^{-\gamma'_w}` times the Weil operator of
$`z \mapsto h z g^{-1}`.

It is {name}`TauCeti.Fock.piPairWeil` over the finite type of infinite places, read through the
components of $`G_{\infty}(s)` at the places $`w` taken through the embeddings $`\Phi_w`
({name}`TauCeti.CMType.unitaryAt`), as elements of the unitary groups
{name}`TauCeti.Fock.unitaryGroup` $`s` of the Fock model ({name}`TauCeti.fockUnitaryAt`).

The order $`(g, h) \in G_{\infty}(s) \times G_{\infty}(s')` and the signs
$`\operatorname{pairSigns}(s', s)` follow
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom")}`TauCeti.adelicUnitaryGroup.onHom`,
so $`h` acts on the rows and $`g` on the columns of an $`n' \times n` matrix. In terms of
{name}`TauCeti.Fock.piPairWeil` the action of $`(g, h)` is the one of the components of $`(h, g)`
with weights $`(\gamma, -\gamma')`.

## Main definitions

* {forward}`TauCeti.realPairWeil`: the real Weil action of $`G_{\infty}(s) \times G_{\infty}(s')`.

## Main results

* {forward}`TauCeti.continuous_realPairWeil`: the action is jointly continuous.
* {forward}`TauCeti.realPairWeil_piTensor`: it acts on external products place by place.
* {forward}`TauCeti.realPairWeil_polyVector_of_signBlocks`: if every component of $`g` and $`h` is
  block diagonal for the signs, the pair sends the polynomial vector $`v_P` to a multiple of
  $`v_{P'}`, for an explicit linear substitution $`P'` of $`P`.
* {forward}`TauCeti.realPairWeil_vacuum_of_signBlocks`: such a pair multiplies the vacuum by the
  same scalar.

## Attribution

Adapted from the source's real pair Weil action and the source's continuity lemma for it in
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), commit
72fead102f663d5c7a407964a13dc0cf9d977207, file
[grh/src/Lib/Weil/DualPair/WeilAction.lean][WeilAction]:
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
The source action receives families of complex unitary matrices, one for each place, directly; here
$`G_{\infty}(s)` is a subgroup of $`\operatorname{GL}_n(E_{\infty})`, and Tau Ceti uses the CM type
$`\Phi` to obtain those complex unitary matrices from the archimedean adelic inputs, through the
embeddings $`\Phi_w`. The order and the weights are those of the source.

{forward}`TauCeti.realPairWeil_polyVector_of_signBlocks` and
{forward}`TauCeti.realPairWeil_vacuum_of_signBlocks` are adapted from the source's lemma on
polynomial vectors in [src/Lib/Weil/DualPair/WeilAction.lean][WeilAction-2] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) above) and from the source's lemma on the
vacuum vector in the same [lsernau/grh-lean](https://github.com/lsernau/grh-lean) file. The source
states block diagonality of the complex components directly; here it is stated for the components
read through $`\Phi_w`.

[WeilAction]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/WeilAction.lean
[WeilAction-2]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/DualPair/WeilAction.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public noncomputable section

open NumberField Matrix TauCeti.Fock

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  (Φ : CMType E) (s : n → ℤˣ) (s' : n' → ℤˣ) (γ γ' : InfinitePlace E → ℤ)

/-- The real Weil action of $`G_{\infty}(s) \times G_{\infty}(s')` with weights {lean}`γ`,
$`\gamma'`, the components being read through the CM type {lean}`Φ`: the pair $`(g, h)` acts by
$`\prod_w \det(h_w)^{\gamma_w} \det(g_w)^{-\gamma'_w}` times the Weil operator of
$`z \mapsto h z g^{-1}`. -/
def realPairWeil : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s' →*
    FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) →L[ℂ]
      FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) :=
  (piPairWeil s' s (InfinitePlace E) γ (-γ')).comp
    (((MonoidHom.pi fun w ↦ fockUnitaryAt Φ w s').comp (MonoidHom.snd _ _)).prod
      ((MonoidHom.pi fun w ↦ fockUnitaryAt Φ w s).comp (MonoidHom.fst _ _)))

/-- The real Weil action of $`(g, h)` is the action {name}`TauCeti.Fock.piPairWeil` of the families
of components of $`(h, g)` read through {lean}`Φ`, with weights $`(\gamma, -\gamma')`. -/
theorem realPairWeil_apply (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') :
    realPairWeil Φ s s' γ γ' p = piPairWeil s' s (InfinitePlace E) γ (-γ')
      (fun w ↦ fockUnitaryAt Φ w s' p.2, fun w ↦ fockUnitaryAt Φ w s p.1) :=
  (rfl)

/-- The real Weil action is jointly continuous in the pair and the Fock vector. -/
@[fun_prop]
theorem continuous_realPairWeil :
    Continuous fun q : (infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s') ×
        FockSpace (blockSign (InfinitePlace E) (pairSigns s' s)) ↦
      realPairWeil Φ s s' γ γ' q.1 q.2 := by
  simp only [realPairWeil_apply]
  fun_prop

/-- On an external product of Fock vectors at the infinite places, the real Weil action of
$`(g, h)` is the external product of the actions {name}`TauCeti.Fock.pairWeil` of the components
$`(h_w, g_w)` read through $`\Phi_w`, with weights $`(\gamma_w, -\gamma'_w)`. -/
@[simp]
theorem realPairWeil_piTensor
    (p : infiniteAdelicUnitaryGroup E s × infiniteAdelicUnitaryGroup E s')
    (v : InfinitePlace E → FockSpace (pairSigns s' s)) :
    realPairWeil Φ s s' γ γ' p (piTensor _ _ v) = piTensor _ _ fun w ↦
      pairWeil s' s (γ w) (-γ' w) (fockUnitaryAt Φ w s' p.2, fockUnitaryAt Φ w s p.1) (v w) := by
  simp only [realPairWeil_apply, piPairWeil_piTensor, Pi.neg_apply]

/-- *Block diagonal real points on polynomial vectors.* Let every component $`x_w` of
$`x \in G_{\infty}(s)` and $`y_w` of $`y \in G_{\infty}(s')`, read through $`\Phi_w`, be block
diagonal for the signs. Then the real Weil action of $`(x, y)` sends the Fock vector $`v_P` of a
polynomial {lean}`P` in the variables $`X_{w,a,b}` to $`c(x, y) \cdot v_{P'}`. Here $`c(x, y)` is
the product over $`w` and the signs $`\sigma` of
$`\det(y_w|_{\sigma})^{\gamma_w - \#\{i : s_i = -\sigma\}} \cdot \det(x_w|_{\sigma})^{\#\{i : s'_i = -\sigma\} - \gamma'_w}`,
where $`|_{\sigma}` is the block of sign $`\sigma`, and $`P'` is {lean}`P` after the substitution
$`X_{w,a,b} \mapsto \sum_{i,j} m_{w,a,b,i,j} X_{w,i,j}` with $`m = (y_w)_{ia} (x_w^{-1})_{bj}` if
$`s'_a = s_b` and $`m = (y_w^{-1})_{ai} (x_w)_{jb}` otherwise. -/
theorem realPairWeil_polyVector_of_signBlocks (x : infiniteAdelicUnitaryGroup E s)
    (y : infiniteAdelicUnitaryGroup E s')
    (hx : ∀ w i j, s i ≠ s j → ((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ) i j = 0)
    (hy : ∀ w i j, s' i ≠ s' j → ((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ) i j = 0)
    (P : MvPolynomial (InfinitePlace E × n' × n) ℂ) :
    realPairWeil Φ s s' γ γ' (x, y) (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P) =
      (∏ w, ∏ σ : ℤˣ,
        (((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ).toSquareBlock s' σ).det ^
            (γ w - Fintype.card {i // s i = -σ}) *
          (((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).toSquareBlock s σ).det ^
            (Fintype.card {i // s' i = -σ} - γ' w)) •
        polyVector (blockSign (InfinitePlace E) (pairSigns s' s))
          (MvPolynomial.linearSubst (Matrix.of fun c d : InfinitePlace E × n' × n ↦
            if c.1 = d.1 then
              if s' c.2.1 = s c.2.2 then
                ((fockUnitaryAt Φ c.1 s' y : GL n' ℂ) : Matrix n' n' ℂ) d.2.1 c.2.1 *
                  (((fockUnitaryAt Φ c.1 s x : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) c.2.2 d.2.2
              else (((fockUnitaryAt Φ c.1 s' y : GL n' ℂ)⁻¹ : GL n' ℂ) : Matrix n' n' ℂ)
                  c.2.1 d.2.1 *
                ((fockUnitaryAt Φ c.1 s x : GL n ℂ) : Matrix n n ℂ) d.2.2 c.2.2
            else 0) P) := by
  rw [realPairWeil_apply, piPairWeil_polyVector_of_signBlocks _ _ _ _ hy hx]
  simp only [Pi.neg_apply, neg_add_eq_sub]

/-- *Block diagonal real points on the vacuum.* If every component of $`x \in G_{\infty}(s)` and
$`y \in G_{\infty}(s')`, read through $`\Phi_w`, is block diagonal for the signs, the real Weil
action of $`(x, y)` multiplies the vacuum by the scalar $`c(x, y)` of
{name}`TauCeti.realPairWeil_polyVector_of_signBlocks`. -/
theorem realPairWeil_vacuum_of_signBlocks (x : infiniteAdelicUnitaryGroup E s)
    (y : infiniteAdelicUnitaryGroup E s')
    (hx : ∀ w i j, s i ≠ s j → ((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ) i j = 0)
    (hy : ∀ w i j, s' i ≠ s' j → ((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ) i j = 0) :
    realPairWeil Φ s s' γ γ' (x, y) ReproducingModel.vacuum =
      (∏ w, ∏ σ : ℤˣ,
        (((fockUnitaryAt Φ w s' y : GL n' ℂ) : Matrix n' n' ℂ).toSquareBlock s' σ).det ^
            (γ w - Fintype.card {i // s i = -σ}) *
          (((fockUnitaryAt Φ w s x : GL n ℂ) : Matrix n n ℂ).toSquareBlock s σ).det ^
            (Fintype.card {i // s' i = -σ} - γ' w)) • ReproducingModel.vacuum := by
  rw [← polyVector_one, realPairWeil_polyVector_of_signBlocks Φ s s' γ γ' x y hx hy,
    map_one (MvPolynomial.linearSubst _)]

end TauCeti
