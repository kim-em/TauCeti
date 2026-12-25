/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.Coset
public import TauCeti.NumberTheory.HeckeRing.GLn.CosetDecomposition
import scripts.DocRoles

set_option doc.verso true

/-!
# Upper-triangular coset representatives at level $`N`

{module}`TauCeti.NumberTheory.HeckeRing.GLn.CosetDecomposition` constructs, from the bounded entry
assignments $`\operatorname{UpperTriEntries}(n, a)`, a family
$`\operatorname{upperTriGL}(B) = \operatorname{diag}(a) \cdot U(B)` of upper-triangular elements of
the double coset
$`\operatorname{SL}_n(\mathbb{Z}) \cdot \operatorname{diag}(a) \cdot \operatorname{SL}_n(\mathbb{Z})`,
and shows that distinct assignments give distinct left cosets. It does *not* claim the family
exhausts the left cosets, and neither does anything here. This file supplies what is missing for
level $`N`: those elements lie in the semigroup $`\Delta_0(N)` where the Hecke pairs of
$`\Gamma_0(N)` and $`\Gamma_1(N)` take their elements.

The hypothesis is inherited from the diagonal case rather than invented.
$`\operatorname{upperTriGL}(B)` factors as $`\operatorname{diag}(a) \cdot U(B)`, and $`\Delta_0(N)`
is a submonoid, so it is enough that each factor lie in it. The unipotent factor always does —
everything below its diagonal vanishes, so it is in $`\Gamma_0(N)` — and the diagonal factor is
{name}`HeckeRing.GL2.natDiagGL_mem_Delta0_of_coprime`, which asks that $`a_0` be coprime to $`N`
when $`a` is positive. So $`B` contributes no condition at all, and that lemma is the case $`B = 0`
of the one proved here.

The $`T_p` application is {forward_lean}`a = ![1, p]`, where the single component of $`B` ranges
over {forward_lean}`Fin (a₁ / a₀) = Fin p`: the $`p` elements
$`\begin{pmatrix} 1 & b \\ 0 & p \end{pmatrix}` lie in $`\Delta_0(N)` for *every* level $`N`, since
$`a_0 = 1` is a unit modulo anything. $`T_p` also involves the diagonal
$`\begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}`, which is $`\operatorname{natDiagGL}(2, (p, 1))` and
whose membership is genuinely conditional on $`p`. That the bound $`b \in \operatorname{Fin}(p)` is
carried by the type is the point of reusing this construction: the count of upper-triangular
representatives is $`p`, not an unbounded family.

## Main results

* {forward}`HeckeRing.GL2.unitriSL_mem_Gamma0`: the unipotent factor $`U(B)` lies in $`\Gamma_0(N)`.
* {forward}`HeckeRing.GL2.upperTriGL_mem_Delta0_of_coprime`:
  $`\operatorname{diag}(a) \cdot U(B) \in \Delta_0(N)` when $`a_0` is coprime to $`N`.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.2.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], Chapter 3.
-/

public section

open Matrix CongruenceSubgroup

namespace HeckeRing.GL2

open HeckeRing.GLn

variable (N : ℕ)

/-- The unipotent factor $`U(B)` of an upper-triangular representative lies in $`\Gamma_0(N)`, for
every level: it is unitriangular, so its lower-left entry is $`0`, which is what $`\Gamma_0(N)` asks
for modulo {lean}`N`. The entry assignment {lean}`B` sits strictly above the diagonal and is
irrelevant. -/
-- Deliberately not `@[simp]`, and the attribute is not available: every step of the proof is
-- already a simp lemma (`Gamma0_mem`, `coe_unitriSL`, `unitriMat_apply_eq_zero_of_lt`,
-- `Int.cast_zero`), so `simp` closes the goal on its own and `simpNF` rejects the attribute as
-- redundant with `simp can prove this`. The lemma is kept as the named fact to `exact`.
lemma unitriSL_mem_Gamma0 {a : Fin 2 → ℕ} (B : UpperTriEntries 2 a) :
    unitriSL B ∈ Gamma0 N :=
  Gamma0_mem.mpr <| by simp

/-- An upper-triangular coset representative $`\operatorname{diag}(a) \cdot U(B)` lies in
$`\Delta_0(N)` as soon as its upper-left entry $`a_0` is coprime to the level.

The two factors of {name}`upperTriGL_def` land in $`\Delta_0(N)` separately. The unipotent factor
does so unconditionally, being in $`\Gamma_0(N)`; the diagonal factor is
{name}`natDiagGL_mem_Delta0_of_coprime`, whose hypothesis is inherited verbatim — including its
shape, since when positivity fails {name}`natDiagGL` is the identity and no coprimality is needed.
The diagonal case $`B = 0` of this lemma is that lemma. -/
lemma upperTriGL_mem_Delta0_of_coprime {a : Fin 2 → ℕ}
    (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) (B : UpperTriEntries 2 a) :
    upperTriGL B ∈ Delta0 N := by
  rw [upperTriGL_def]
  exact (Delta0 N).mul_mem (natDiagGL_mem_Delta0_of_coprime N a hgcd)
    (Gamma0Image_le_Delta0 N ((mem_Gamma0Image_iff N).mpr
      ⟨unitriSL B, unitriSL_mem_Gamma0 N B, rfl⟩))

end HeckeRing.GL2
