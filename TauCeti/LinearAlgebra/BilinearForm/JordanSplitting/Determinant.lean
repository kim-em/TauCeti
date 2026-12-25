/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Basic
import TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.Parity
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant of the lower constituents of a Jordan splitting

Let $`B` be a symmetric form on a finite free module over a local domain, with a Jordan splitting
$`N` with respect to $`\pi`, where $`2 \mid \pi`. The sum $`L_{(j)}` of the constituents of index at
most $`j` is not an isometry invariant of $`B` when $`\pi = 2`, and neither is its Gram determinant
up to squares. Over $`\mathbb{Z}_2`,
$`\langle1\rangle \bot \langle2\rangle \cong \langle3\rangle \bot \langle6\rangle`, as the vectors
$`(1, 1)` and $`(-2, 1)` show, while $`3` is not a square. But if one of the constituents $`N(j)`
and $`N(j + 1)` is even at its own scale (of type II, possibly zero), then the Gram determinant of
$`L_{(j)}` is an isometry invariant up to squares and a factor in $`1 + 2\pi R`
({forward}`LinearMap.BilinForm.IsJordanSplitting.exists_sq_mul_det_toMatrix_eq_of_equivalent`). Over
$`\mathbb{Z}_2` the unit part of the determinant of $`L_{(j)}` is then an invariant modulo $`4`.
Conditions on the determinants of the partial sums $`L_{(j)}` of this kind enter O'Meara's
classification of lattices over dyadic local fields (93:28). In the Conway–Sloane calculus of 2-adic
symbols, sign walking across such a $`j` multiplies the determinant of $`L_{(j)}` by $`5`, which is
$`1` modulo $`4`.

The factor $`1 + 2\pi R` cannot be dropped, even though, when $`R` is $`\pi`-adically complete, the
sum of the constituents of index at most $`j` is an isometry invariant when both $`N(j)` and
$`N(j + 1)` are of type II
({name (scope := "TauCeti.LinearAlgebra.BilinearForm.JordanSplitting.AdicComplete")}`LinearMap.BilinForm.IsJordanSplitting.equivalent_restrict_biSup_Iic_of_equivalent`).
Over $`\mathbb{Z}_2`,
$`\langle1\rangle \bot 2 \begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix} \cong \langle5\rangle \bot 2 \begin{pmatrix}2 & 1 \\ 1 & 2\end{pmatrix}`
({name (scope := "TauCeti.NumberTheory.Padics.BilinearForm.MixedSignWalking.Basic")}`TauCeti.equivalent_toBilin'_unary_two_hyperbolic`)
has its constituent of index $`1` of type II, and
$`\begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix} \bot \langle2\rangle \cong \begin{pmatrix}2 & 1 \\ 1 & 2\end{pmatrix} \bot \langle-6\rangle`
has its constituent of index $`0` of type II; in both, the determinants $`1, 5` and $`-1, 3` of the
constituents of index $`0` differ by the nonsquare $`5` modulo squares.

## Main results

* {forward}`LinearMap.BilinForm.IsJordanSplitting.exists_sq_mul_det_toMatrix_eq_of_equivalent`: if
  $`N(j)` or $`N(j + 1)` is even at its own scale, then the Gram determinants of the sums of the
  constituents of index at most $`j` of Jordan splittings of isometric forms agree up to a square
  and a factor in $`1 + 2\pi R`.

## Implementation notes

Let $`\varepsilon : B \cong B'`, let $`L_{(j)}` and $`K_{(j)}` be the sums of the constituents of
index at most $`j` of the two splittings, and let $`p` be the projection to $`L_{(j)}` along the
constituents of index above $`j`. Then $`\varphi = p \circ \varepsilon^{-1}` carries $`B'` on
$`K_{(j)}` to $`B` on $`L_{(j)}` modulo $`\pi^{j + 1}`, and the self-pairings modulo
$`2 \pi^{j + 1}` when $`N(j + 1)` is of type II
({name}`LinearMap.BilinForm.IsJordanSplitting.pow_succ_dvd_sub_apply_projectionOnto` and
{name}`LinearMap.BilinForm.IsJordanSplitting.two_mul_pow_succ_dvd_sub_apply_projectionOnto`). So
$`P^T G P = G' - \pi^{j + 1} \cdot E` for the Gram matrices $`G` and $`G'`, the matrix $`P` of
$`\varphi`, and a symmetric $`E`, with even diagonal when $`N(j + 1)` is of type II. The Gram matrix
$`G'` has a symmetric partner $`H` with $`G' \cdot H = \pi^j \cdot 1`, with even diagonal when
$`N(j)` is of type II
({name}`LinearMap.BilinForm.IsJordanSplitting.exists_basis_restrict_biSup_Iic`), and
{name}`LinearMap.BilinForm.IsSymm.exists_sq_mul_det_toMatrix_eq_of_dvd_sub`, with $`a = \pi^j` and
$`r = \pi`, compares the determinants.

## References

* O. T. O'Meara, _Introduction to Quadratic Forms_, §93, in particular 93:28.
* J. H. Conway and N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, Chapter 15, §7.
-/

public section

open Module
open LinearMap (BilinForm)

namespace LinearMap.BilinForm

variable {R M M' : Type*} [CommRing R] [IsDomain R] [IsLocalRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup M'] [Module R M'] {B : BilinForm R M} {N : ℕ → Submodule R M}
  {π : R}

/-- *The determinant of the lower constituents of a Jordan splitting.* Let {lean}`R` be a local
domain, $`\pi \ne 0` with $`2 \mid \pi`, for instance $`\mathbb{Z}_2` with $`\pi = 2`. Let {lean}`B`
be a symmetric form on a finite free module, isometric to a form {lean}`B'`, and let {lean}`N` and
{lean}`N'` be Jordan splittings of {lean}`B` and {lean}`B'` with respect to {lean}`π`. Suppose that
{lean}`N j` or {lean}`N (j + 1)` is even at its own scale (of type II, possibly zero). Then in any
bases of the sums of the constituents of index at most {lean}`j` of the two splittings, the Gram
determinant $`d` of the first and $`d'` of the second satisfy $`c^2 d = (1 + 2 \pi t) d'` for some
$`c` and $`t`. Over $`\mathbb{Z}_2` the two sums have constituents of the same ranks, so
$`d = 2^e u` and $`d' = 2^e u'` with units $`u` and $`u'`, and this says $`u \equiv u'` modulo $`4`,
since unit squares are $`1` modulo $`8`.

Neither the hypothesis nor the factor $`1 + 2 \pi t` can be dropped: over $`\mathbb{Z}_2`,
$`\langle1\rangle \bot \langle2\rangle \cong \langle3\rangle \bot \langle6\rangle`, both
constituents of index $`0` and $`1` being of type I, and
$`\langle1\rangle \bot 2 \begin{pmatrix}0 & 1 \\ 1 & 0\end{pmatrix} \cong \langle5\rangle \bot 2 \begin{pmatrix}2 & 1 \\ 1 & 2\end{pmatrix}`,
while $`3` and $`5` are not squares. -/
theorem IsJordanSplitting.exists_sq_mul_det_toMatrix_eq_of_equivalent [Module.Free R M]
    [Module.Finite R M] {B' : BilinForm R M'} {N' : ℕ → Submodule R M'}
    (h : B.IsJordanSplitting π N) (h' : B'.IsJordanSplitting π N') (hB : B.IsSymm)
    (hBB' : B.Equivalent B') (hπ : π ≠ 0) (h2 : 2 ∣ π) {j : ℕ}
    (htype : (∀ w ∈ N j, 2 * π ^ j ∣ B w w) ∨ ∀ w ∈ N (j + 1), 2 * π ^ (j + 1) ∣ B w w)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι R ↥(⨆ i ∈ Set.Iic j, N i))
    (b' : Basis ι R ↥(⨆ i ∈ Set.Iic j, N' i)) :
    ∃ c t : R, c ^ 2 * ((B.restrict (⨆ i ∈ Set.Iic j, N i)).toMatrix b).det =
      (1 + 2 * π * t) * ((B'.restrict (⨆ i ∈ Set.Iic j, N' i)).toMatrix b').det := by
  have hπ' : π ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hπ
  obtain ⟨ε⟩ := _root_.id hBB'
  have : Module.Free R M' := .of_equiv ε.toLinearEquiv
  have : Module.Finite R M' := .equiv ε.toLinearEquiv
  have hB' : B'.IsSymm := ⟨fun x y ↦ by rw [← ε.symm.map_app, ← ε.symm.map_app, hB.eq]⟩
  obtain ⟨ι₀, _, _, b₀, H, hGH, -, hHd⟩ := h'.exists_basis_restrict_biSup_Iic hB' hπ j
  -- Project along the constituents of index above `j`, after pulling back by the isometry.
  refine (hB.restrict _).exists_sq_mul_det_toMatrix_eq_of_dvd_sub (hB'.restrict _)
    h2 b₀ hGH ((⨆ i ∈ Set.Iic j, N i).projectionOnto _
      (h.isCompl_biSup_Iic_biSup_Ici j) ∘ₗ ε.symm.toLinearMap ∘ₗ Submodule.subtype _)
    (fun x y ↦ ?_) ?_ b b'
  · simpa [ε.symm.map_app, ← pow_succ] using
      h.pow_succ_dvd_sub_apply_projectionOnto j (ε.symm x) (ε.symm y)
  · rcases htype with heven | hnext
    · exact .inl (hHd h2 (h.forall_two_mul_pow_dvd_of_equivalent h' hBB' hπ' h2 heven))
    · refine .inr fun x ↦ ?_
      simpa [ε.symm.map_app, ← pow_succ] using
        h.two_mul_pow_succ_dvd_sub_apply_projectionOnto h2 hnext (ε.symm x)

end LinearMap.BilinForm
