/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FiniteCocycle
import scripts.DocRoles

set_option doc.verso true

/-!
# The cocycle of the adelic multiplier

Let $`E` be a CM field with a CM type $`\Phi` and Weil data $`(j, \alpha, \upsilon)`, and let $`s`
be signs on a finite set $`\iota`. The adelic unitary group $`G(s) = G_{\infty}(s) \times G_f` acts
on $`\mathbb{A}^{\iota} = E_{\infty}^{\iota} \times \mathbb{A}_f^{\iota}` with the adelic multiplier
$`\Delta` ({name}`TauCeti.WeilData.adelicMultiplier`).

In the real and finite coordinates $`(y, z) \mapsto (\kappa y, \alpha z)` of $`\mathbb{A}^{\iota}`
({name}`TauCeti.WeilData.coordEquiv`), the adelic Heisenberg datum and vacuum are the orthogonal sum
of the Fock datum on $`\mathbb{C}^{\Phi \times \iota}`, for the signs $`(w, i) \mapsto s_i`, and of
the finite datum ({name}`TauCeti.WeilData.adelicOrthogonalSum`). The infinite component
$`g_{\infty}` of $`g \in G(s)` acts on the real coordinates by the block diagonal element
$`(\Phi_w g_w)_w` of the unitary group of the Fock model on $`\mathbb{C}^{\Phi \times \iota}`
({name}`TauCeti.fockBlockUnitary`), and $`g_f` acts on the finite coordinates by itself. The
multiplier splits accordingly: $`\Delta(g)` is the Fock multiplier of $`(\Phi_w g_w)_w`, which is
$`\prod_w \Delta_{\infty}(\Phi_w g_w)`, times the finite multiplier $`\Delta_f(g_f)`.

Hence the cocycle of $`\Delta` on the adelic vacuum is the product of the Fock cocycle of the block
diagonal elements and of the finite cocycle $`c_f`. The Fock cocycle is trivial
({name}`TauCeti.Fock.cocycle_multiplier`), so the cocycle of $`\Delta` is $`c_f(g_f, h_f)`.

## Main results

* {forward}`TauCeti.coe_fockBlockUnitary`: the matrix of $`(\Phi_w g_w)_w` is the real matrix
  $`\Phi(g)`.
* {forward}`TauCeti.WeilData.realCoord_fockBlockUnitary_smul`,
  {forward}`TauCeti.WeilData.smul_coordEquiv`: $`G_{\infty}(s)` acts on the real coordinates through
  {forward}`TauCeti.fockBlockUnitary`, and $`G(s)` acts on the coordinates componentwise.
* {forward}`TauCeti.WeilData.weilMultiplier_eq_mul`: $`\Delta(g)` is the Fock multiplier of
  $`\operatorname{fockBlockUnitary}(g_{\infty})` times $`\Delta_f(g_f)`.
* {forward}`TauCeti.WeilData.adelicMultiplier_cocycle_eq_mul`,
  {forward}`TauCeti.WeilData.adelicMultiplier_cocycle_eq`: the cocycle of $`\Delta` on the adelic
  vacuum is the product of the Fock cocycle and the finite cocycle, hence equals the finite cocycle.

## Attribution

Ported from the field cocycle of the source's adelic action structure (New.adelicAction) and from
the source's Weil multiplier (New.weilMultiplier) in
[src/Lib/Weil/Construction/AdelicRepresentation.lean][AdelicRepresentation] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, commit
[bc0e48a9c6][riemannhypothesis-bc0e48a], Apache 2.0; it descends from
https://github.com/lsernau/grh-lean), with the block diagonal element of the source's Fock block
unitary (New.Fock.blockU) in [src/Lib/Weil/Fock/Basic.lean][Basic]. There the infinite component is
already a family of complex matrices, and the cocycle identity is a field of a structure; here the
infinite component is read through the embeddings of the CM type, and the cocycle is computed
through the product lemma {name}`TauCeti.HeisenbergDatum.OrthogonalSum.cocycle_eq_mul`.

[AdelicRepresentation]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/AdelicRepresentation.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[Basic]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Fock/Basic.lean
-/

public section
noncomputable section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing ComplexConjugate

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the block diagonal Fock element of $`g \in G_{\infty}(s)` is the real matrix of
{lean}`g`: $`(\Phi_w g_w)_w = \Phi(g)`. -/
theorem coe_fockBlockUnitary (Φ : CMType E) {s : ι → ℤˣ} (g : infiniteAdelicUnitaryGroup E s) :
    (((fockBlockUnitary Φ s g : Fock.unitaryGroup (Fock.blockSign (InfinitePlace E) s)) :
        GL (InfinitePlace E × ι) ℂ) : Matrix (InfinitePlace E × ι) (InfinitePlace E × ι) ℂ) =
      Φ.realMatrix ((g : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E)) := by
  ext ⟨w, i⟩ ⟨v, j⟩
  simp [fockBlockUnitary_apply, Fock.val_blockDiagonalHom, CMType.realMatrix_apply,
    blockDiagonal_apply]

namespace WeilData

variable {Φ : CMType E} (W : WeilData Φ) {s : ι → ℤˣ}

/-- *$`G_{\infty}(s)` acts on the real coordinates block by block*: for $`g \in G_{\infty}(s)`,
$`\kappa ((\Phi_w g_w)_w y) = g (\kappa y)`. -/
theorem realCoord_fockBlockUnitary_smul (g : infiniteAdelicUnitaryGroup E s)
    (y : InfinitePlace E × ι → ℂ) :
    W.realCoord (fockBlockUnitary Φ s g • y) = g • W.realCoord y := by
  rw [Subgroup.smul_def, Units.smul_def, smul_eq_mulVec, coe_fockBlockUnitary,
    realCoord_realMatrix_mulVec, Subgroup.smul_def, Units.smul_def, smul_eq_mulVec]

/-- *$`G(s)` acts on the coordinates componentwise*:
$`g \cdot (\kappa(y), \alpha(z)) = (\kappa((\Phi_w g_w)_w \cdot y), \alpha(g_f \cdot z))`. -/
theorem smul_coordEquiv (g : adelicUnitaryGroup E s)
    (x : (InfinitePlace E × ι → ℂ) × (ι → 𝔸ᶠ[E])) :
    g • W.coordEquiv x = W.coordEquiv
      (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g) • x.1,
        adelicUnitaryGroup.finitePart E s g • x.2) := by
  rw [adelicUnitaryGroup.smul_def, coordEquiv_apply, coordEquiv_apply,
    realCoord_fockBlockUnitary_smul, finCoord_apply, finCoord_apply]
  congr 1
  simp only [Subgroup.smul_def, Units.smul_def, Matrix.smul_eq_mulVec, mulVec_smul]

/-- *The adelic multiplier splits*: $`\Delta(g)` is the Fock multiplier of the block diagonal Fock
element $`(\Phi_w g_w)_w` times the finite multiplier $`\Delta_f(g_f)`. -/
theorem weilMultiplier_eq_mul (g : adelicUnitaryGroup E s) :
    W.weilMultiplier g =
      Fock.multiplier (Fock.blockSign (InfinitePlace E) s)
          (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g)) *
        W.unitaryFinMultiplier ι (adelicUnitaryGroup.finitePart E s g) := by
  rw [multiplier_fockBlockUnitary, unitaryFinMultiplier_apply, weilMultiplier_def]
  simp only [Fock.multiplier_apply, coe_fockUnitaryAt]

/-- *The cocycle of the adelic multiplier is a product*: the cocycle of $`\Delta` on the adelic
vacuum is the Fock cocycle of the block diagonal Fock elements of $`g_{\infty}`, $`h_{\infty}` times
the finite cocycle $`c_f(g_f, h_f)`. -/
theorem adelicMultiplier_cocycle_eq_mul (g h : adelicUnitaryGroup E s) :
    (W.adelicMultiplier s).cocycle (W.adelicVacuum ι) g h =
      (Fock.multiplier (Fock.blockSign (InfinitePlace E) s)).cocycle
          (Fock.gaussian (InfinitePlace E × ι))
          (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s g))
          (fockBlockUnitary Φ s (adelicUnitaryGroup.infinitePart E s h)) *
        (W.unitaryFinMultiplier ι).cocycle (W.finiteVacuum ι)
          (adelicUnitaryGroup.finitePart E s g) (adelicUnitaryGroup.finitePart E s h) :=
  (W.adelicOrthogonalSum s).cocycle_eq_mul (W.adelicMultiplier s) (Fock.multiplier _)
    (W.unitaryFinMultiplier ι)
    ((fockBlockUnitary Φ s).comp (adelicUnitaryGroup.infinitePart E s))
    (adelicUnitaryGroup.finitePart E s)
    (fun g ↦ by
      rw [adelicMultiplier_apply, MonoidHom.comp_apply]; exact W.weilMultiplier_eq_mul g)
    (fun g x ↦ by
      rw [adelicOrthogonalSum_equiv, MonoidHom.comp_apply]; exact W.smul_coordEquiv g x) g h

omit [DecidableEq (InfinitePlace E)] in
/-- *The cocycle of the adelic multiplier is the finite cocycle*: the Fock cocycle is trivial,
so the cocycle of $`\Delta` on the adelic vacuum is $`c_f(g_f, h_f)`. -/
theorem adelicMultiplier_cocycle_eq (g h : adelicUnitaryGroup E s) :
    (W.adelicMultiplier s).cocycle (W.adelicVacuum ι) g h =
      (W.unitaryFinMultiplier ι).cocycle (W.finiteVacuum ι)
        (adelicUnitaryGroup.finitePart E s g) (adelicUnitaryGroup.finitePart E s h) := by
  classical
  rw [adelicMultiplier_cocycle_eq_mul, Fock.cocycle_multiplier, one_mul]

end WeilData

end TauCeti
