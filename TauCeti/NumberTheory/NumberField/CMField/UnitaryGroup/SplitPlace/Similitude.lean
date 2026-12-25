/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Similitude
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitPlace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary similitudes trivial at a split place

Let $`E` be a CM field, $`\mathbb{A}_f` its finite adeles,
$`\operatorname{GU} \subseteq \operatorname{GL}_n(\mathbb{A}_f)` the unitary similitudes with
rational multipliers ({name}`TauCeti.unitarySimilitudes`), and $`w` a split finite place of $`E`,
$`\operatorname{conj}(w) \ne w`. Let $`\iota_w : \operatorname{GL}_n(E_w) \to G_f`
({name}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) be the embedding into the finite adelic
unitary group with component $`g` at $`w`, and $`j_w(h) = \iota_w((h^T)^{-1})`
({name}`TauCeti.finiteAdelicUnitaryGroup.dualOfSplitPlace`).

An element $`g \in \operatorname{GU}` with $`c g^* g = \varepsilon 1` whose component at $`w` is
trivial has trivial $`g^*` at $`\operatorname{conj}(w)`, so its component at
$`\operatorname{conj}(w)` is a scalar. Hence it commutes with the image of $`\iota_w`, whose
components away from $`w` and $`\operatorname{conj}(w)` are trivial. Since
$`\kappa \mapsto (\kappa_w^T)^{-1}` retracts $`j_w`
({name}`TauCeti.finiteAdelicUnitaryGroup.inverseTranspose_map_proj_dualOfSplitPlace`), the elements
of $`\operatorname{GU}` in the kernel of this retraction commute with the image of $`j_w`.

## Main results

* {forward}`TauCeti.finiteAdelicUnitaryGroup.commute_ofSplitPlace_of_mem_unitarySimilitudes`: an
  element of $`\operatorname{GU}` trivial at $`w` commutes with the image of $`\iota_w`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.commute_dualOfSplitPlace_of_mem_ker_inf`: an element of
  $`\operatorname{GU}` in the kernel of the retraction $`\kappa \mapsto (\kappa_w^T)^{-1}` of $`j_w`
  commutes with the image of $`j_w`.

## Attribution

Adapted from the source's conjugation lemma at a split place and the source's commutation lemma at a
split place in [src/Lib/Shimura/HeckeTower/Model.lean][Model] of the Riemann Hypothesis project of
the Lean community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at
commit [bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean).

[Model]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/Model.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open scoped NumberField.AdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {w : HeightOneSpectrum (𝓞 E)}

namespace TauCeti.finiteAdelicUnitaryGroup

variable (hw : w.conjPlace ≠ w)

/-- *An element of $`\operatorname{GU}` trivial at {lean}`w` commutes with the image of $`\iota_w`*:
its component at $`\operatorname{conj}(w)` is a scalar, since $`c g^* g = \varepsilon 1` and $`g^*`
is trivial at $`\operatorname{conj}(w)`. -/
theorem commute_ofSplitPlace_of_mem_unitarySimilitudes {g : GL ι 𝔸ᶠ[E]}
    (hg : g ∈ unitarySimilitudes E ι)
    (hgw : GeneralLinearGroup.map (FiniteAdeleRing.proj E w : _ →+* w.adicCompletion E) g = 1)
    (m : GL ι (w.adicCompletion E)) : Commute g (ofSplitPlace E ι w hw m) := by
  set P := (FiniteAdeleRing.proj E w.conjPlace : 𝔸ᶠ[E] →+* w.conjPlace.adicCompletion E)
  obtain ⟨c, hc, ε, h⟩ := mem_unitarySimilitudes_iff.1 hg
  -- `star g` has component `1` at `conj w`
  have hstar : (star (g : Matrix ι ι 𝔸ᶠ[E])).map P = 1 := by
    have h₁ := congrArg Units.val (FiniteAdeleRing.map_proj_conjPlace_star_eq_one hgw)
    rwa [GeneralLinearGroup.val_map_apply, Units.coe_star, Units.val_one] at h₁
  have h' := congrArg (Matrix.map · P) h
  rw [Matrix.map_smul' _ _ _ (map_mul P), Matrix.map_mul, hstar, one_mul,
    Matrix.map_smul' _ _ _ (map_mul P), Matrix.map_one _ (map_zero P) (map_one P)] at h'
  have hP0 : P (algebraMap E 𝔸ᶠ[E] c) ≠ 0 :=
    ((isUnit_iff_ne_zero.2 (Rat.cast_ne_zero.2 hc.ne')).map (P.comp (algebraMap E 𝔸ᶠ[E]))).ne_zero
  have hG : (g : Matrix ι ι 𝔸ᶠ[E]).map P =
      ((P (algebraMap E 𝔸ᶠ[E] c))⁻¹ * P (zhatUnitsMap E ε)) • 1 := by
    rw [mul_smul, ← h', smul_smul, inv_mul_cancel₀ hP0, one_smul]
  -- the components commute: `g` is `1` at `w`, a scalar at `conj w`, and `ι_w(m)` is `1` elsewhere
  refine FiniteAdeleRing.commute_of_forall_commute_map_proj fun v ↦ ?_
  rcases eq_or_ne v w with rfl | hv
  · rw [hgw]
    exact Commute.one_left _
  rcases eq_or_ne v w.conjPlace with rfl | hv'
  · refine (commute_iff_eq _ _).2 (Units.ext ?_)
    rw [Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply, hG, smul_one_mul,
      mul_smul_one]
  · rw [← proj_eq_map, proj_ofSplitPlace_of_ne hw hv hv']
    exact Commute.one_right _

/-- *An element of $`\operatorname{GU}` trivial at {lean}`w` commutes with the image of $`j_w`*: if
$`\kappa \in \operatorname{GU}` lies in the kernel of $`\kappa \mapsto (\kappa_w^T)^{-1}`, then
{lean}`κ` commutes with $`j_w(h)` for every $`h \in \operatorname{GL}_n(E_w)`. -/
theorem commute_dualOfSplitPlace_of_mem_ker_inf {κ : GL ι 𝔸ᶠ[E]}
    (hκ : κ ∈ (GeneralLinearGroup.inverseTranspose.toMonoidHom.comp (GeneralLinearGroup.map
      (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E))).ker ⊓ unitarySimilitudes E ι)
    (h : GL ι (w.adicCompletion E)) :
    Commute (dualOfSplitPlace E ι w hw h : GL ι 𝔸ᶠ[E]) κ := by
  obtain ⟨hκw, hκ⟩ := Subgroup.mem_inf.1 hκ
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff] at hκw
  rw [dualOfSplitPlace_apply]
  exact (commute_ofSplitPlace_of_mem_unitarySimilitudes hw hκ hκw _).symm

end TauCeti.finiteAdelicUnitaryGroup
