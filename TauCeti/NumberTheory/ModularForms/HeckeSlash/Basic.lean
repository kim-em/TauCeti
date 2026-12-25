/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.Basic
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
import scripts.DocRoles

set_option doc.verso true

/-!
# The slash sum over a double-coset decomposition

A Hecke operator acts on a modular form by slashing it against representatives of the double coset
and summing. This file defines that sum. It is unconditionally _additive_ in $`f` and kills $`0`;
homogeneity — and so $`\mathbb{C}`-linearity — additionally needs the representatives to have
positive determinant, because the scalar passes through the slash only on that branch.

## Which cosets the representatives run over

Shimura decomposes $`\Gamma_1 \delta \Gamma_2 = \bigsqcup_v \Gamma_1 a_v` — the group on the *left*
— and sets $`f \mid[\Gamma_1 \delta \Gamma_2]_k = \sum_v f \mid[k] a_v` (§3.4, (3.4.1)). That
handedness is what a _right_ action needs: right multiplication by $`\gamma \in \Gamma_2` permutes
the right cosets $`\Gamma_1 a_v` among themselves, which is the proof of his Proposition 3.37, and
the invariance that makes the sum independent of the chosen representatives is invariance of $`f`
under $`\Gamma_1`.

Mathlib's $`\operatorname{DecompQuotient}(\Gamma_1, \Gamma_2, \delta)` indexes the _left_ cosets
$`\sigma_i \delta \Gamma_2` instead. The right cosets are indexed by the mirror quotient
$`\operatorname{DecompQuotient}(\Gamma_2, \Gamma_1, \delta^{-1}) = \Gamma_2 / (\Gamma_2 \cap \delta^{-1}\Gamma_1\delta)`:
$`\Gamma_1 \delta \tau = \Gamma_1 \delta \tau'` exactly when
$`\delta \tau' \tau^{-1} \delta^{-1} \in \Gamma_1`, that is when $`\tau` and $`\tau'` have the same
class there. The representative attached to a class $`v` is $`\delta \cdot (\tau_v)^{-1}`, the
inverse appearing because $`\Gamma_2 / (\Gamma_2 \cap \delta^{-1}\Gamma_1\delta)` is a quotient by
_left_ cosets while $`\Gamma_1 \delta \tau` is constant along right ones;
$`v \mapsto \gamma^{-1} \cdot v` is then the permutation right multiplication by $`\gamma` induces.
That these representatives do run over the right cosets, each exactly once, is
{name}`DoubleCoset.doubleCoset_eq_iUnion_rightCosets` together with
{name}`DoubleCoset.op_mul_out_inv_smul_injective` ({module}`TauCeti.NumberTheory.HeckeRing.Basic`).

⚠ *It is not yet an action, and on a general $`f : \mathbb{H} \to \mathbb{C}` it is not even well
defined.* {forward (full := HeckeRing.GL2.heckeSlashSum)}`heckeSlashSum` is a sum over _chosen_
representatives — {name}`Quotient.out` of $`D` for the double coset and {name}`Quotient.out` of $`v`
for each of its right cosets — and on an arbitrary function the choice changes the answer. A
different representative of the same right coset is $`\gamma_1 \cdot (\delta \tau_v^{-1})` for some
$`\gamma_1 \in \Gamma_1`, and $`f \mid[k] (\gamma_1 x) = (f \mid[k] \gamma_1) \mid[k] x`, so the
summand moves unless the slash by $`\gamma_1` is trivial on $`f`. Even the identity double coset can
therefore send a raw $`f` to $`f \mid[k] \gamma_1` rather than to $`f`. What repairs it is
slash-invariance of $`f` under $`\Gamma_1`, and that is
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Reindex`;
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Invariance` then turns it into
invariance of the sum under $`\Gamma_2`, and
{module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence` into independence of
the sum from every one of those choices.

⚠ Conventions: $`gH` is a left coset and $`Hg` a right one, as in Mathlib and in the left-coset
module's basic file. AINTLIB's [HeckeAction.lean][HeckeAction] uses the opposite labels for the same
objects; the mathematics is identical, the words are not.

## An arbitrary triple, and what each declaration actually needs

The declarations are stated over an arbitrary triple
$`\operatorname{HeckeCoset}(\Delta, \Gamma_1, \Gamma_2)` rather than the level-one pair
$`(\operatorname{posDetInt}(2), \operatorname{SLnZ}(2), \operatorname{SLnZ}(2))`, and each carries
only what it uses. Nothing is asked of $`\Delta` at all beyond containing the chosen $`\delta`. In
particular no group here has to be stable under transposition, which is what confines the
_left_-coset indexing to level one and is why this file does not use it:
$`\begin{pmatrix}1 & 1 \\ 0 & 1\end{pmatrix} \in \Gamma_1(N)` for every $`N` while its transpose
lies in $`\Gamma_1(N)` only when $`N = 1`.

* {name (full := DoubleCoset.rightCosetRep)}`rightCosetRep` and its characteristic equation need
  only the group law.
* The *sum* and its additivity and vanishing on $`0` need only that the index type is finite, so
  they take $`\operatorname{Finite}(\operatorname{DecompQuotient}(\Gamma_2, \Gamma_1, \delta^{-1}))`
  directly — the proposition, not the data-bearing {name}`Fintype`, since no chosen enumeration is
  used; the {name}`Fintype` that {name}`Finset.sum` needs is installed once as a local instance. A
  Hecke triple supplies that finiteness ({name}`IsHeckeTriple.commensurable_conjAct_inv_left`,
  {module}`TauCeti.NumberTheory.HeckeRing.Basic`) and is strictly stronger — it also demands
  commensurability and that $`\Delta` commensurate $`\Gamma_1`, none of which the sum uses.
* Positivity of the determinant enters exactly once, in *homogeneity*: on the positive branch the
  slash action's conjugation $`\sigma` is trivial and scalars commute past it
  ({name}`ModularForm.rat_smul_slash_of_det_pos`), whereas over a general
  $`\operatorname{GL}(2, \mathbb{Q})`-element the twist is complex conjugation and linearity would
  fail. So {forward (full := HeckeRing.GL2.det_rightCosetRep_pos)}`det_rightCosetRep_pos` and
  {forward (full := HeckeRing.GL2.heckeSlashSum_smul)}`heckeSlashSum_smul` — and only those —
  mention determinants, and each asks for the weakest form it can. (That the representatives lie in
  $`\operatorname{posDetInt}(2)` when $`\delta` and $`\Gamma_2` do is the general
  {name}`DoubleCoset.rightCosetRep_mem` at that submonoid.)
  {forward (full := HeckeRing.GL2.det_rightCosetRep_pos)}`det_rightCosetRep_pos` concludes a
  statement about determinants alone, so it asks only
  {forward_lean (ns := HeckeRing.GL2)}`Γ₂ ≤ Matrix.GLPos (Fin 2) ℚ` and
  {forward_lean (ns := HeckeRing.GL2)}`δ ∈ Matrix.GLPos (Fin 2) ℚ`.
  {forward (full := HeckeRing.GL2.heckeSlashSum_smul)}`heckeSlashSum_smul` asks less still: not a
  condition on the factors but $`\forall v,\ 0 < \det(\operatorname{rightCosetRep}(D, v))`, since a
  product can be positive with neither factor positive and a factorwise hypothesis would exclude
  those cases. {forward (full := HeckeRing.GL2.det_rightCosetRep_pos)}`det_rightCosetRep_pos` is how
  callers supply it. Neither $`\Gamma_1` nor the rest of $`\Delta` is constrained anywhere.

## Main definitions

* {name}`DoubleCoset.rightCosetRep` (in {module}`TauCeti.NumberTheory.HeckeRing.Basic`): the
  representative $`\delta \tau_v^{-1}` of the $`v`-th right coset. Pure group theory, so it lives
  with the decomposition API.
* {forward}`HeckeRing.GL2.heckeSlashSum`: the choice-dependent sum
  $`\sum_v f \mid[k] (\delta \tau_v^{-1})`.

## Main results

* {name}`DoubleCoset.rightCosetRep_def`, {forward}`HeckeRing.GL2.heckeSlashSum_def` and
  {forward}`HeckeRing.GL2.heckeSlashSum_apply`: the characteristic equations, which are the
  interface since neither definition is {attr}`@[expose]`. The last two are the function-level and
  pointwise forms of the same equation.
* {forward}`HeckeRing.GL2.det_rightCosetRep_pos`: the representatives have positive determinant,
  given {forward_lean (ns := HeckeRing.GL2)}`Γ₂ ≤ Matrix.GLPos (Fin 2) ℚ` and
  {forward_lean (ns := HeckeRing.GL2)}`δ ∈ Matrix.GLPos (Fin 2) ℚ`.
* {forward}`HeckeRing.GL2.heckeSlashSum_add` and
  {forward (full := HeckeRing.GL2.heckeSlashSum_zero)}`heckeSlashSum_zero`: additivity and vanishing
  on $`0`, with no hypothesis beyond finiteness of the index type.
* {forward}`HeckeRing.GL2.heckeSlashSum_smul`: homogeneity, which additionally needs each
  representative to have positive determinant — the hypothesis is that, not the factorwise
  condition, since a product can be positive with neither factor positive.
  {forward (full := HeckeRing.GL2.det_rightCosetRep_pos)}`det_rightCosetRep_pos` supplies it.
  Together with {forward (full := HeckeRing.GL2.heckeSlashSum_add)}`heckeSlashSum_add` this gives
  $`\mathbb{C}`-linearity.

## Provenance

The definition and its additivity, zero and scalar lemmas correspond to AINTLIB's Hecke slash
operator and its algebraic API in the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean][HeckeAction], commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck). No code is
transcribed: AINTLIB indexes the sum by Mathlib's left-coset
{name (full := DoubleCoset.DecompQuotient)}`DecompQuotient` and repairs the handedness with a
transpose, a device that works only where every group in sight is stable under transposition — level
one. The sum below runs over Shimura's own right-coset index instead, so it is stated over an
arbitrary triple, with no transpose anywhere.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4 _Action of double cosets on automorphic forms_: equation (3.4.1) defines the
  operator $`f \mid[\Gamma_1 \alpha \Gamma_2]_k` as the sum below, and Proposition 3.37 is the
  statement that it maps automorphic forms to automorphic forms — the invariance this file stops
  short of.

[HeckeAction]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/HeckeAction.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open Matrix TauCeti UpperHalfPlane DoubleCoset HeckeRing.GLn

open scoped MatrixGroups ModularForm Pointwise

namespace HeckeRing.GL2

variable (k : ℤ) {Δ : Submonoid (GL (Fin 2) ℚ)} {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℚ)}
  (D : HeckeCoset Δ Γ₁ Γ₂)

/-- The representatives have positive determinant, in the shape
{name}`ModularForm.rat_smul_slash_of_det_pos` consumes.

This asks only for positivity, not for the integrality {lean}`posDetInt 2` also carries: the
conclusion is about determinants alone, and
$`\det(\delta(\tau_v^{-1})) = \det \delta \cdot \det \tau_v^{-1}`. A {name}`posDetInt` hypothesis is
converted by {name}`posDetInt_le_glpos`.

Factorwise positivity is _sufficient_, not necessary — a product can be positive with neither factor
positive — so {forward}`heckeSlashSum_smul` takes the positivity of each representative directly and
this lemma is the convenient way to supply it. -/
lemma det_rightCosetRep_pos (hΓ₂ : Γ₂ ≤ Matrix.GLPos (Fin 2) ℚ)
    (hD : (D.out : GL (Fin 2) ℚ) ∈ Matrix.GLPos (Fin 2) ℚ)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹) :
    0 < (↑(rightCosetRep D v) : Matrix (Fin 2) (Fin 2) ℚ).det := by
  have hv : ((v.out : GL (Fin 2) ℚ))⁻¹ ∈ Γ₂ := inv_mem v.out.property
  have h := mul_mem hD (hΓ₂ hv)
  rw [rightCosetRep_def]
  simpa using h

-- From here on the sum needs its index type to be finite, and that is *all* it needs: a Hecke
-- triple supplies this finiteness (`HeckeRing/Basic.lean`) but is strictly stronger, so it is
-- assumed directly. It is introduced here rather than `omit`ted from the four declarations
-- above, which do without it.
--
-- The assumption is the *proposition* `Finite`, not the data-bearing `Fintype`: the sum needs no
-- chosen enumeration, only that one exists. The `Fintype` the `∑` notation requires is then
-- installed once, as a local instance, so every statement below is written against a single
-- instance and none has to carry a `letI`. Everything here is already `noncomputable`.
variable [Finite (DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹)]

/-- The enumeration {name}`Finset.sum` needs, obtained from the {name}`Finite` assumption by choice.
It is a local, noncomputable instance: the sum below does not depend on which enumeration is
chosen, so no declaration in this file should carry one as data. -/
noncomputable local instance fintypeDecompQuotient :
    Fintype (DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹) :=
  Fintype.ofFinite _

/-- *The slash sum over a chosen decomposition of a double coset*:
$`\sum_v f \mid[k] (\delta \tau_v^{-1})`, over the representatives of the decomposition of
$`\Gamma_1 \delta \Gamma_2` into right cosets $`\Gamma_1 a_v`. Up to the {name}`det` normalising
factor already built into the slash action, this is Shimura's $`f \mid[\Gamma_1 \delta \Gamma_2]_k`
(§3.4, (3.4.1)).

⚠ The _definition_ depends on the chosen representatives {lean}`D.out` and {name}`Quotient.out` of
$`v`, and on a general $`f : \mathbb{H} \to \mathbb{C}` the value changes with them — see the module
docstring. Invariance of {lean}`f` under {lean}`Γ₁` is _sufficient_ to make it independent of those
choices: for such an {lean}`f` the sum is the sum over any decomposition of
$`\Gamma_1 \delta \Gamma_2` into right cosets whatsoever
({name (scope := "TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence")}`HeckeRing.GL2.heckeSlashSum_eq_sum_of_rightCosets`,
{Lean.Doc.module -checked}`TauCeti.NumberTheory.ModularForms.HeckeSlash.Independence`), which is
what makes the operators built from it attached to the double coset. Whether invariance is also
_necessary_ is not claimed here, since a particular {lean}`f` and {lean}`D` could be
independent by cancellation.

⚠ Choice-independence is not the same as being an action, and this docstring does not claim the
latter. What right multiplication gives is invariance of the _output_ under {lean}`Γ₂`, which is the
same group as the input's only on a diagonal triple. -/
noncomputable def heckeSlashSum (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ v : DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹, f ∣[k] rightCosetRep D v

/-- Defining equation for {name}`heckeSlashSum` at the level of functions. Since
{name}`heckeSlashSum` is not {attr}`@[expose]`, a downstream module rewrites with this instead of
unfolding the body; the pointwise {forward}`heckeSlashSum_apply` below is the companion for
arguments that work at a point. -/
lemma heckeSlashSum_def (f : ℍ → ℂ) : heckeSlashSum k D f =
    ∑ v : DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹, f ∣[k] rightCosetRep D v := (rfl)

/-- The pointwise value of the slash sum: the sum of the slashed values. This is the equation
the reindexing proof of Prop 3.37 works from. -/
lemma heckeSlashSum_apply (f : ℍ → ℂ) (τ : ℍ) : heckeSlashSum k D f τ =
    ∑ v : DecompQuotient Γ₂ Γ₁ (D.out : GL (Fin 2) ℚ)⁻¹, (f ∣[k] rightCosetRep D v) τ :=
  Finset.sum_apply ..

/-- The slash sum is additive in {lean}`f`. -/
@[simp]
lemma heckeSlashSum_add (f g : ℍ → ℂ) : heckeSlashSum k D (f + g) =
    heckeSlashSum k D f + heckeSlashSum k D g := by
  simp [heckeSlashSum, Finset.sum_add_distrib]

/-- The slash sum kills the zero function. -/
@[simp]
lemma heckeSlashSum_zero : heckeSlashSum k D 0 = 0 := by
  rw [heckeSlashSum]
  exact Finset.sum_eq_zero fun v _ ↦ SlashAction.zero_slash k (rightCosetRep D v)

/-- *The slash sum is homogeneous in {lean}`f`*: a scalar acting on $`\mathbb{C}` through the scalar
tower passes out of the sum. With {name}`heckeSlashSum_add`, at $`\alpha := \mathbb{C}`, this gives
$`\mathbb{C}`-linearity.

Unlike additivity, this needs each representative to have positive determinant, because the scalar
passes through the slash only on that branch. That is asked for directly rather than factorwise:
$`\det(\delta(\tau_v^{-1})) > 0` is what the proof uses, and a product can be positive with neither
factor positive, so hypotheses on {lean}`Γ₂` and $`\delta` separately would exclude cases the
theorem covers. {name}`det_rightCosetRep_pos` is the convenient sufficient condition. -/
@[simp]
lemma heckeSlashSum_smul
    (hpos : ∀ v, 0 < (↑(rightCosetRep D v) : Matrix (Fin 2) (Fin 2) ℚ).det)
    {α : Type*} [DistribSMul α ℂ] [IsScalarTower α ℂ ℂ] (c : α) (f : ℍ → ℂ) :
    heckeSlashSum k D (c • f) = c • heckeSlashSum k D f := by
  rw [heckeSlashSum, heckeSlashSum]
  -- each representative has positive determinant, so the slash carries no `σ` twist: the
  -- scalar leaves the summands one at a time, and only then comes out of the sum as a whole
  exact (Finset.sum_congr rfl fun v _ ↦ ModularForm.rat_smul_slash_of_det_pos k
    (hpos v) f c).trans Finset.smul_sum.symm

end HeckeRing.GL2
