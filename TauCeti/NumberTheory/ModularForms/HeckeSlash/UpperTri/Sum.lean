/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
import scripts.DocRoles

set_option doc.verso true

/-!
# The upper-triangular part of the Hecke operator

The classical $`T_p` contains a sum of slashes by the representatives {forward_lean}`!![1, b; 0, p]`
for $`b < p`, together with one further, diamond-twisted term when $`p \nmid N`. This file defines
the triangular sum {forward (full := HeckeRing.GL2.heckeSlashUpperTri)}`heckeSlashUpperTri` and
records its $`\mathbb{C}`-linearity in $`f`: zero, addition and scalar multiplication are preserved.
(Linearity in $`f` only; it is not yet bundled as a {name}`LinearMap`.)

Why these representatives: mathlib's
{name (full := UpperHalfPlane.IsBoundedAtImInfty.slash)}`IsBoundedAtImInfty.slash` requires
{forward_lean}`(g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0`, so it applies when $`g` is upper triangular.
(Sufficient, not necessary — the zero function stays bounded after slashing by any matrix.) Having
that hypothesis to hand is why the classical arguments are organised around
{forward_lean}`!![1, b; 0, p]`. It is discharged by
{name (full := HeckeRing.GL2.upperTriRep_apply_one_zero)}`upperTriRep_apply_one_zero` in
{module}`TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition`, the $`(1, 0)` case of
{name (full := HeckeRing.GLn.upperTriGL_apply_eq_zero_of_lt)}`upperTriGL_apply_eq_zero_of_lt` — the
entrywise description of the representatives is not restated.

## Main definitions

* {forward}`HeckeRing.GL2.heckeSlashUpperTri`: the sum
  $`\sum_{b < p} f \mid_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`.
## Main results

* {forward}`HeckeRing.GL2.heckeSlashUpperTri_def` and
  {forward (full := HeckeRing.GL2.heckeSlashUpperTri_apply)}`heckeSlashUpperTri_apply`: the
  characteristic equation and its pointwise form, the convenient rewrites for turning the operator
  back into its sum.
* {forward}`HeckeRing.GL2.heckeSlashUpperTri_zero`,
  {forward (full := HeckeRing.GL2.heckeSlashUpperTri_add)}`heckeSlashUpperTri_add`,
  {forward (full := HeckeRing.GL2.heckeSlashUpperTri_smul)}`heckeSlashUpperTri_smul`: linearity in
  $`f`.
* {forward}`HeckeRing.GL2.heckeSlashUpperTri_heckeSlashUpperTri`: the sums compose, the $`p`-term
  sum of the $`n`-term sum being the $`(n \cdot p)`-term sum. The representatives themselves, and
  their upper-triangularity and positive determinant, live in
  {module}`TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition`; this file is only the slash sum
  built from them.

## Provenance

The shape is AINTLIB's upper-triangular Hecke sum
([source file][AINTLIB-HeckeT-p], commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0, Chris Birkbeck):
$`\sum_{b \in \operatorname{range}(p)} f \mid_k \operatorname{T\_p\_upper}(p, hp, b)`. Restated over
this repository's own representatives — $`\operatorname{T\_p\_upper}(p, \_, b)` is
{name (full := HeckeRing.GLn.upperTriGL)}`upperTriGL` at $`n = 2`, {forward_lean}`a = ![1, p]` — so
AINTLIB's $`\operatorname{T\_p\_upper}` is not reproduced.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4.
* \[DS\] Diamond–Shurman, _A first course in modular forms_, Proposition 5.2.1.

[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[AINTLIB-HeckeT-p]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/HeckeT_p.lean
-/

public section

open Matrix UpperHalfPlane HeckeRing.GLn

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable (k : ℤ) (p : ℕ)

/-- *The upper-triangular part of the Hecke operator*:
$`\sum_{b < p} f \mid_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}`. -/
noncomputable def heckeSlashUpperTri (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ b : Fin p, f ∣[k] upperTriRep p b

/-- The defining equation of {name}`heckeSlashUpperTri`: the convenient rewrite for turning the
operator back into its sum. -/
lemma heckeSlashUpperTri_def (f : ℍ → ℂ) :
    heckeSlashUpperTri k p f = ∑ b : Fin p, f ∣[k] upperTriRep p b := (rfl)

/-- The pointwise form of the defining equation: consumers working at a point of $`\mathbb{H}` —
cusp and $`q`-expansion arguments in particular — need the value, not the function. -/
lemma heckeSlashUpperTri_apply (f : ℍ → ℂ) (τ : ℍ) :
    heckeSlashUpperTri k p f τ = ∑ b : Fin p, (f ∣[k] upperTriRep p b) τ := by
  rw [heckeSlashUpperTri_def, Finset.sum_apply]

/-- At index one the upper-triangular sum is the identity: its unique representative is the
identity matrix. -/
@[simp] lemma heckeSlashUpperTri_one (f : ℍ → ℂ) : heckeSlashUpperTri k 1 f = f := by
  rw [heckeSlashUpperTri_def]
  simp

/-- The sum sends the zero function to zero. -/
@[simp] lemma heckeSlashUpperTri_zero : heckeSlashUpperTri k p 0 = 0 := by
  rw [heckeSlashUpperTri]
  exact Finset.sum_eq_zero fun b _ ↦ SlashAction.zero_slash k (upperTriRep p b)

/-- The sum is additive in {lean}`f`, since each slash is. -/
@[simp] lemma heckeSlashUpperTri_add (f g : ℍ → ℂ) :
    heckeSlashUpperTri k p (f + g) = heckeSlashUpperTri k p f + heckeSlashUpperTri k p g := by
  simp [heckeSlashUpperTri, Finset.sum_add_distrib]

/-- *Scalars pass through the sum.* With {name}`heckeSlashUpperTri_add` and
{name}`heckeSlashUpperTri_zero` this is the $`\mathbb{C}`-linearity of
{lean}`fun f ↦ heckeSlashUpperTri k p f`. The scalar generality matches
{name}`ModularForm.rat_smul_slash_of_det_pos`. -/
@[simp] lemma heckeSlashUpperTri_smul {α : Type*} [DistribSMul α ℂ] [IsScalarTower α ℂ ℂ] (c : α)
    (f : ℍ → ℂ) : heckeSlashUpperTri k p (c • f) = c • heckeSlashUpperTri k p f := by
  rw [heckeSlashUpperTri_def, heckeSlashUpperTri_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ ↦
    ModularForm.rat_smul_slash_of_det_pos k (det_upperTriRep_pos p b) f c

/-- *The upper-triangular sums compose*: the {lean}`p`-term sum of the {lean}`n`-term sum is the
$`(n \cdot p)`-term sum,

$`\sum_{b < p} \left(\sum_{b' < n} f \mid_k \begin{pmatrix} 1 & b' \\ 0 & n \end{pmatrix}\right) \mid_k \begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix} = \sum_{c < n \cdot p} f \mid_k \begin{pmatrix} 1 & c \\ 0 & n \cdot p \end{pmatrix}`.

Both sides are sums of slashes of {lean}`f` by representatives, and
{name}`upperTriRep_mul_upperTriRep` matches the index pair $`(b', b)` with the offset
{forward_lean}`finProdFinEquiv (b', b)` of the composite family; that map is a bijection, so each
composite representative occurs exactly once.

No divisibility, primality or level hypothesis enters: this is an identity of finite sums of
slashes, valid for every $`f : \mathbb{H} \to \mathbb{C}`. -/
@[simp] lemma heckeSlashUpperTri_heckeSlashUpperTri (n : ℕ) (f : ℍ → ℂ) :
    heckeSlashUpperTri k p (heckeSlashUpperTri k n f) = heckeSlashUpperTri k (n * p) f := by
  have hstep : ∀ b : Fin p, heckeSlashUpperTri k n f ∣[k] upperTriRep p b =
      ∑ b' : Fin n, f ∣[k] upperTriRep (n * p) (finProdFinEquiv (b', b)) := fun b ↦ by
    rw [heckeSlashUpperTri_def, SlashAction.sum_slash]
    exact Finset.sum_congr rfl fun b' _ ↦ by
      rw [← SlashAction.slash_mul, upperTriRep_mul_upperTriRep]
  calc heckeSlashUpperTri k p (heckeSlashUpperTri k n f)
      = ∑ b : Fin p, ∑ b' : Fin n, f ∣[k] upperTriRep (n * p) (finProdFinEquiv (b', b)) := by
        rw [heckeSlashUpperTri_def]
        exact Finset.sum_congr rfl fun b _ ↦ hstep b
    _ = ∑ x : Fin n × Fin p, f ∣[k] upperTriRep (n * p) (finProdFinEquiv x) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_comm
    _ = heckeSlashUpperTri k (n * p) f :=
        Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl

end HeckeRing.GL2
