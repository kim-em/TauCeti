/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteMultiplier
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary
import scripts.DocRoles

set_option doc.verso true

/-!
# The adelic multiplier of Weil data

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`(j, \alpha, \upsilon)`, and let $`s`
be signs on a finite set $`n`. The adelic unitary group $`G(s) = G_{\infty}(s) \times G_f`
({name}`TauCeti.adelicUnitaryGroup`) acts on $`\mathbb{A}^n`. At an infinite place $`w`, the
embedding $`\Phi_w : E_w \to \mathbb{C}` of $`\Phi` above $`w` turns the component $`g_w` of
$`g \in G_{\infty}(s)` into an element of the unitary group $`U(s)` of the hermitian form
$`\operatorname{diag}(s)` on $`\mathbb{C}^n` ({name}`TauCeti.CMType.unitaryAt`), on which the Fock
model has the multiplier $`\Delta_{\infty}(u) = \operatorname{conj}(\det u_{--})`
({name}`TauCeti.Fock.multiplier`), $`u_{--}` the block of $`u` on the coordinates of sign $`-1`.

The *adelic multiplier* of $`g \in G(s)` is
$`\Delta(g) = \prod_w \Delta_{\infty}(g_w) \cdot \Delta_f(g_f)`
({forward}`TauCeti.WeilData.weilMultiplier`), where $`\Delta_f` is the finite multiplier
({name}`TauCeti.WeilData.finMultiplier`). It is $`1` at $`1`, satisfies
$`\Delta(g^{-1}) = \overline{\Delta(g)}`, and restricts to $`\Delta_f` on $`G_f` and to
$`\prod_w \Delta_{\infty}` on $`G_{\infty}(s)`.

The adelic multiplier is the scalar normalisation of the Weil representation of $`G(s)` on the space
of data: there $`g` acts by
$`\omega(g) = \Delta(g)^{-1} \prod_w \omega_{\infty}(g_w) \otimes \omega_f(g_f)`, the factors at the
infinite places being the Fock operators and the finite factor the operator moving the lattice
vacuum, so that $`\Delta` fixes the scalar ambiguity of the product of the local operators. As the
Fock multipliers and $`\Delta_f` do not vanish, neither does $`\Delta`
({forward}`TauCeti.WeilData.weilMultiplier_ne_zero`).

## Main definitions

* {forward}`TauCeti.WeilData.weilMultiplier`: the adelic multiplier $`\Delta`.

## Main results

* {forward}`TauCeti.WeilData.weilMultiplier_one`, {forward}`TauCeti.WeilData.weilMultiplier_inv`,
  {forward}`TauCeti.WeilData.weilMultiplier_ne_zero`,
  {forward}`TauCeti.WeilData.continuous_weilMultiplier`: $`\Delta(1) = 1`,
  $`\Delta(g^{-1}) = \overline{\Delta(g)}`, $`\Delta(g) \ne 0`, and $`\Delta` is continuous.
* {forward}`TauCeti.WeilData.norm_weilMultiplier_le`: the bound
  $`|\Delta(g)| \le \prod_w \|\Phi_w g_w\|^{|\iota|} \cdot [\hat{O}^{\iota} : \hat{O}^{\iota} \cap g_f^{-1} \hat{O}^{\iota}]^{1/2}`.
* {forward}`TauCeti.WeilData.weilMultiplier_ofFinite`,
  {forward}`TauCeti.WeilData.weilMultiplier_ofInfinite`: the restrictions of $`\Delta` to $`G_f` and
  to $`G_{\infty}(s)`.

## Attribution

Ported from the source's adelic multiplier in
[src/Lib/Weil/Construction/AdelicRepresentation.lean][AdelicRepresentation] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean). There the infinite component of an element of the adelic
unitary group is already a family of complex matrices; here it is read through the embeddings of the
CM type.

[AdelicRepresentation]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/AdelicRepresentation.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.IsCMField Matrix
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ}

/-- The *adelic multiplier* $`\Delta(g) = \prod_w \Delta_{\infty}(g_w) \cdot \Delta_f(g_f)` of
$`g \in G(s)`: the product over the infinite places $`w` of the Fock multipliers
$`\Delta_{\infty}(g_w) = \overline{\det((g_w)_{--})}` of the components of {lean}`g` read through
$`\Phi_w` ({name}`TauCeti.CMType.unitaryAt`, whose target $`U(\operatorname{diag}(s))(\mathbb{C})`
is the unitary group $`U(s)` of the Fock model), times the finite multiplier $`\Delta_f(g_f)`. -/
def weilMultiplier (g : adelicUnitaryGroup E s) : ℂ :=
  (∏ w : InfinitePlace E, Fock.multiplier s
    (fockUnitaryAt Φ w s (adelicUnitaryGroup.infinitePart E s g))) *
      W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E])

/-- The Fock multiplier of the component at {lean}`w` read through $`\Phi_w` is
$`\overline{\det((\Phi_w g)_{--})}`. -/
private theorem multiplier_fockUnitaryAt (w : InfinitePlace E)
    (g : infiniteAdelicUnitaryGroup E s) :
    Fock.multiplier s (fockUnitaryAt Φ w s g) =
      conj (Fock.negBlock s ((Φ.unitaryAt w s g : GL ι ℂ) : Matrix ι ι ℂ)).det := by
  rw [Fock.multiplier_apply, coe_fockUnitaryAt]

/-- The defining formula $`\Delta(g) = \prod_w \Delta_{\infty}(g_w) \cdot \Delta_f(g_f)`, where
$`\Delta_{\infty}(g_w) = \overline{\det((g_w)_{--})}` is the Fock multiplier
({name}`TauCeti.Fock.multiplier_apply`) of the component $`g_w` of {lean}`g` read through $`\Phi_w`.
-/
theorem weilMultiplier_def (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g = (∏ w : InfinitePlace E, conj (Fock.negBlock s
      ((Φ.unitaryAt w s (adelicUnitaryGroup.infinitePart E s g) : GL ι ℂ) : Matrix ι ι ℂ)).det) *
        W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E]) := by
  simp only [weilMultiplier, multiplier_fockUnitaryAt]

/-- $`\Delta(1) = 1`. -/
@[simp]
theorem weilMultiplier_one : W.weilMultiplier (1 : adelicUnitaryGroup E s) = 1 := by
  simp [weilMultiplier]

/-- $`\Delta(g^{-1}) = \overline{\Delta(g)}`. -/
@[simp]
theorem weilMultiplier_inv (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g⁻¹ = conj (W.weilMultiplier g) := by
  simp only [weilMultiplier, map_inv, map_mul, map_prod, HeisenbergDatum.Multiplier.map_inv,
    Subgroup.coe_inv]
  rw [W.finMultiplier_inv_of_mem (adelicUnitaryGroup.finitePart E s g).property]

/-- The adelic multiplier does not vanish. -/
theorem weilMultiplier_ne_zero (g : adelicUnitaryGroup E s) : W.weilMultiplier g ≠ 0 := by
  rw [weilMultiplier]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun w _ ↦ Fock.multiplier_ne_zero _)
    (W.finMultiplier_ne_zero _)

/-- The adelic multiplier is continuous: the Fock multipliers are continuous and the finite
multiplier is locally constant. -/
theorem continuous_weilMultiplier : Continuous (W.weilMultiplier (s := s)) := by
  have hf : Continuous fun g : adelicUnitaryGroup E s ↦
      W.finMultiplier (adelicUnitaryGroup.finitePart E s g : GL ι 𝔸ᶠ[E]) :=
    W.isLocallyConstant_finMultiplier.continuous.comp
      (continuous_subtypeVal.comp (adelicUnitaryGroup.continuous_finitePart s))
  have hw (w : InfinitePlace E) : Continuous fun g : adelicUnitaryGroup E s ↦
      Fock.multiplier s (fockUnitaryAt Φ w s (adelicUnitaryGroup.infinitePart E s g)) :=
    (Fock.multiplier s).continuous.comp ((continuous_fockUnitaryAt Φ w s).comp
      (adelicUnitaryGroup.continuous_infinitePart s))
  exact (continuous_finsetProd _ fun w _ ↦ hw w).mul hf

open scoped Matrix.Norms.L2Operator in
/-- *The bound on the adelic multiplier*:
$`|\Delta(g)| \le \prod_w \|\Phi_w g_w\|^{|\iota|} \cdot [\hat{O}^{\iota} : \hat{O}^{\iota} \cap g_f^{-1} \hat{O}^{\iota}]^{1/2}`,
with $`\|\Phi_w g_w\|` the operator norm for the standard hermitian norm on $`\mathbb{C}^{\iota}`.
-/
theorem norm_weilMultiplier_le (g : adelicUnitaryGroup E s) :
    ‖W.weilMultiplier g‖ ≤
      (∏ w : InfinitePlace E, ‖((Φ.unitaryAt w s (adelicUnitaryGroup.infinitePart E s g) :
        GL ι ℂ) : Matrix ι ι ℂ)‖ ^ Fintype.card ι) *
        √(finiteAdelicUnitaryGroup.relIndexLattice (adelicUnitaryGroup.finitePart E s g)) := by
  rw [weilMultiplier, norm_mul, norm_prod, ← Real.sqrt_sq (norm_nonneg (W.finMultiplier _)),
    norm_finMultiplier_sq_eq_relIndexLattice]
  gcongr with w
  simpa using
    Fock.norm_multiplier_le (fockUnitaryAt Φ w s (adelicUnitaryGroup.infinitePart E s g))

/-- On $`G_f`, the adelic multiplier is the finite multiplier: $`\Delta(1, g) = \Delta_f(g)`. -/
@[simp]
theorem weilMultiplier_ofFinite (g : finiteAdelicUnitaryGroup E ι) :
    W.weilMultiplier (adelicUnitaryGroup.ofFinite E s g) = W.finMultiplier (g : GL ι 𝔸ᶠ[E]) := by
  simp [weilMultiplier, adelicUnitaryGroup.infinitePart_ofFinite]

/-- On $`G_{\infty}(s)`, the adelic multiplier is the product of the Fock multipliers:
$`\Delta(g, 1) = \prod_w \Delta_{\infty}(g_w)`, where
$`\Delta_{\infty}(g_w) = \overline{\det((g_w)_{--})}`. -/
@[simp]
theorem weilMultiplier_ofInfinite (g : infiniteAdelicUnitaryGroup E s) :
    W.weilMultiplier (adelicUnitaryGroup.ofInfinite E s g) =
      ∏ w : InfinitePlace E,
        conj (Fock.negBlock s ((Φ.unitaryAt w s g : GL ι ℂ) : Matrix ι ι ℂ)).det := by
  simp [weilMultiplier_def, adelicUnitaryGroup.infinitePart_ofInfinite,
    adelicUnitaryGroup.finitePart_ofInfinite]

end WeilData

end TauCeti
