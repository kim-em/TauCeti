/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.LabuteModule.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Character.KernelTwoGenerators
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Relation.Module
import scripts.DocRoles

set_option doc.verso true

/-!
# Labute's module of the even-rank dyadic normal form with image $`\{\pm 1\} \times U^{(f)}`

Let $`F` be the free pro-$`2` group on $`x_1, \ldots, x_n`, $`n \ge 4`, and let
$`\chi : F \to \mathbb{Z}_2^x` be the standard orientation of the normal form
$`x_1^{2+\alpha} (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots (x_{n-1}, x_n)`, read on $`F`:
$`\chi(x_2) = v = -(1 + \alpha)^{-1}`, $`\chi(x_4) = u = (1 - 2^f)^{-1}` and $`\chi(x_i) = 1`
otherwise. For $`4 \mid \alpha` and $`f \ge 2`, the marked value $`v` has sign $`-1` and $`u \ne 1`
lies in $`U^2`. In the branch $`2^f \mid \alpha` the image of $`\chi` is $`\{\pm 1\} \times U^{(f)}`
({name}`TauCeti.range_orientationTwoEven_eq_unitsPlusMinus_of_dvd`), which is not procyclic, and
$`u` topologically generates $`U^f`. Labute's module for this normal form is $`E = X / (X, X)` with
$`X = \ker \chi`, a module over $`\Lambda = \mathbb{Z}_2[[F / X]]` through conjugation.

This file describes $`X` by normal generators and hence $`E` by module generators. Suppose
$`v^2 = u^m` for a $`2`-adic exponent $`m`; in the branch $`2^f \mid \alpha` such an $`m` exists,
because $`v^2 = (-v)^2 \in U^f` ({name}`TauCeti.exists_padicPow_eq_sq_of_neg_mem_unitsPrincipal`).
Then the kernel $`X` is the closed normal closure of the unmarked generators $`x_i`, $`i \ne 2, 4`,
together with $`x_2^2 x_4^{-m}` and the commutator $`(x_2, x_4)`
({forward}`TauCeti.ker_orientationTwoEven_comp_mk_of_four_dvd`). In particular $`E` is spanned over
$`\Lambda` by the classes of these $`n` elements
({forward}`TauCeti.span_topologicalAbelianization_ker_orientationTwoEven_comp_mk_eq_top_of_four_dvd`).
For Labute's relator $`x_1^2 (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots`, that is $`\alpha = 0`, the
marked value is $`\chi(x_2) = -1`, $`m = 0`, and the extra generators are $`x_2^2` and $`(x_2, x_4)`
({forward}`TauCeti.ker_orientationTwoEven_comp_mk_of_eq_zero`).

Together with the expression
$`[\![ r ]\!] = (1 + \alpha + [x_2]^{-1}) \cdot [x_1] + (2^f - 1 + [x_4]^{-1}) \cdot [x_3]` of the
relator class in $`E`
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.Demushkin.NormalForm.RelatorClass")}`TauCeti.IsProP.ofMul_mk_demushkinWordTwoEven_ker`),
this is the input to Labute's argument on $`E` in the branch
$`\operatorname{Im} \chi = \{\pm 1\} \times U^{(f)}`, where
$`\Lambda \cong \mathbb{Z}_2[C_2] \otimes \mathbb{Z}_2[[T]]`.

## Main results

* {forward}`TauCeti.ker_orientationTwoEven_comp_mk_of_four_dvd`: for $`3 < n`, $`2 \le f`,
  $`4 \mid \alpha` and $`u^m = v^2`, the kernel of the standard orientation on $`F` is the closed
  normal closure of the $`x_i` with $`i \ne 2, 4`, of $`x_2^2 x_4^{-m}` and of $`(x_2, x_4)`.
* {forward}`TauCeti.ker_orientationTwoEven_comp_mk_of_eq_zero`: the case $`\alpha = 0`, with
  $`x_2^2` in place of $`x_2^2 x_4^{-m}`.
* {forward}`TauCeti.span_topologicalAbelianization_ker_orientationTwoEven_comp_mk_eq_top_of_four_dvd`:
  the classes of these elements span Labute's module $`E = X / (X, X)` over
  $`\mathbb{Z}_2[[F / X]]`.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), §4, Definition
  p. 121 and Theorem 6.
-/

public section

open scoped commutatorElement

namespace TauCeti

variable (a f n : ℕ) (v u : ℤ_[2]ˣ)

/-- *The kernel of the standard orientation of the even-rank dyadic normal form when
$`4 \mid \alpha`.* For $`3 < n` and $`f \ge 2`, let $`\chi` be the character of the free pro-$`2`
group on $`x_1, \ldots, x_n` with $`\chi(x_2) = v`, $`\chi(x_4) = u` and $`\chi(x_i) = 1` otherwise,
where $`v (1 + \alpha) = -1`, $`u (1 - 2^f) = 1` and $`4 \mid \alpha`, so that {lean}`v` has sign
$`-1` and $`u \ne 1` lies in $`U^2`. If $`u^m = v^2` for a $`2`-adic exponent {lean}`m`, then
$`\ker \chi` is the closed normal closure of the $`x_i` with $`i \ne 2, 4`, of $`x_2^2 x_4^{-m}` and
of the commutator $`(x_2, x_4)`. In the branch $`2^f \mid \alpha`, where the image of $`\chi` is
$`\{\pm 1\} \times U^{(f)}`, such an {lean}`m` exists by
{name}`TauCeti.exists_padicPow_eq_sq_of_neg_mem_unitsPrincipal`. -/
theorem ker_orientationTwoEven_comp_mk_of_four_dvd (hn : 3 < n) (hf : 2 ≤ f)
    (hv : (v : ℤ_[2]) * (1 + (a : ℤ_[2])) = -1) (hu : (u : ℤ_[2]) * (1 - (2 : ℤ_[2]) ^ f) = 1)
    (ha : 4 ∣ (a : ℤ_[2])) {m : ℤ_[2]}
    (hm : isProP_units_padicInt_two.padicPow u m = v ^ 2) :
    ((orientationTwoEven a f n v u).comp (presentedProP.mk 2 _)).toMonoidHom.ker =
      (Subgroup.normalClosure (insert (freeProPGen 2 n 1 ^ 2 *
          ((isProP_freeProP 2 (Fin n)).padicPow (freeProPGen 2 n 3) m)⁻¹)
        (insert ⁅freeProPGen 2 n 1, freeProPGen 2 n 3⁆
          (freeProPGen 2 n '' {i | i ≠ 1 ∧ i ≠ 3})))).topologicalClosure := by
  have hχ1 := orientationTwoEven_comp_mk_freeProPGen_one a f n v u (by omega)
  have hχ3 := orientationTwoEven_comp_mk_freeProPGen_three a f n v u hn
  have hu' : (u : ℤ_[2]) * (1 - ((2 : ℕ) : ℤ_[2]) ^ f) = 1 := by exact_mod_cast hu
  refine IsProP.ker_eq_topologicalClosure_normalClosure_of_neg_mem_unitsPrincipal
    (isProP_freeProP 2 (Fin n)) _
    (topologicalClosure_closure_insert_insert_image_freeProPGen_eq_top 2 1 3)
    (fun _ ⟨i, hi, hs⟩ ↦ hs ▸ orientationTwoEven_comp_mk_freeProPGen_of_ne a f n v u hi.1 hi.2)
    ?_ ?_ ?_ ?_
  · rw [hχ1, neg_mem_unitsPrincipal_iff_of_val_mul_one_add_eq_neg_one hv]
    norm_num
    exact ha
  · rw [hχ3]
    exact (mem_unitsPrincipal_iff_of_val_mul_one_sub_pow_eq_one hu').mpr hf
  · rw [hχ3]
    exact not_isOfFinOrder_of_val_mul_one_sub_pow_eq_one (fun _ ↦ hf) hu'
  · rw [hχ1, hχ3]
    exact hm

/-- *The kernel of the standard orientation of Labute's even-rank dyadic relator
$`x_1^2 (x_1, x_2) x_3^{2^f} (x_3, x_4) \cdots`.* For $`3 < n` and $`f \ge 2`, the character with
$`\chi(x_2) = -1`, $`\chi(x_4) = u = (1 - 2^f)^{-1}` and $`\chi(x_i) = 1` otherwise has kernel the
closed normal closure of the $`x_i` with $`i \ne 2, 4`, of $`x_2^2` and of the commutator
$`(x_2, x_4)`. -/
theorem ker_orientationTwoEven_comp_mk_of_eq_zero (hn : 3 < n) (hf : 2 ≤ f) (ha : a = 0)
    (hv : (v : ℤ_[2]) * (1 + (a : ℤ_[2])) = -1)
    (hu : (u : ℤ_[2]) * (1 - (2 : ℤ_[2]) ^ f) = 1) :
    ((orientationTwoEven a f n v u).comp (presentedProP.mk 2 _)).toMonoidHom.ker =
      (Subgroup.normalClosure (insert (freeProPGen 2 n 1 ^ 2)
        (insert ⁅freeProPGen 2 n 1, freeProPGen 2 n 3⁆
          (freeProPGen 2 n '' {i | i ≠ 1 ∧ i ≠ 3})))).topologicalClosure := by
  have hv1 : v = -1 := by
    ext
    rw [Units.val_neg, Units.val_one, ← hv, ha]
    simp
  have hm : isProP_units_padicInt_two.padicPow u 0 = v ^ 2 := by
    rw [IsProP.padicPow_zero, hv1, neg_one_sq]
  rw [ker_orientationTwoEven_comp_mk_of_four_dvd a f n v u hn hf hv hu (by rw [ha]; simp) hm,
    IsProP.padicPow_zero, inv_one, mul_one]

/-- *Labute's module of the even-rank dyadic normal form with $`4 \mid \alpha` is generated by the
classes of the unmarked generators, of $`x_2^2 x_4^{-m}` and of $`(x_2, x_4)`.* For $`3 < n`,
$`f \ge 2`, $`4 \mid \alpha` and $`u^m = v^2`, with $`X = \ker \chi` the kernel of the standard
orientation on the free pro-$`2` group $`F`, the classes of the $`x_i` with $`i \ne 2, 4`, of
$`x_2^2 x_4^{-m}` and of $`(x_2, x_4)` span $`E = X / (X, X)` over
$`\Lambda = \mathbb{Z}_2[[F / X]]`, for the module structure
{name}`TauCeti.IsProP.completedGroupAlgebraModule` through conjugation. In the branch
$`2^f \mid \alpha`, where the image of $`\chi` is $`\{\pm 1\} \times U^{(f)}`, the exponent
{lean}`m` exists by {name}`TauCeti.exists_padicPow_eq_sq_of_neg_mem_unitsPrincipal`. -/
theorem span_topologicalAbelianization_ker_orientationTwoEven_comp_mk_eq_top_of_four_dvd
    (hn : 3 < n) (hf : 2 ≤ f) (hv : (v : ℤ_[2]) * (1 + (a : ℤ_[2])) = -1)
    (hu : (u : ℤ_[2]) * (1 - (2 : ℤ_[2]) ^ f) = 1) (ha : 4 ∣ (a : ℤ_[2]))
    {m : ℤ_[2]} (hm : isProP_units_padicInt_two.padicPow u m = v ^ 2) :
    haveI := ((orientationTwoEven a f n v u).comp (presentedProP.mk 2 _)).isClosed_ker
    letI := ((isProP_freeProP 2 (Fin n)).topologicalAbelianization
      ((orientationTwoEven a f n v u).comp (presentedProP.mk 2 _)).toMonoidHom.ker
      ).completedGroupAlgebraModule (freeProP 2 (Fin n) ⧸
        ((orientationTwoEven a f n v u).comp (presentedProP.mk 2 _)).toMonoidHom.ker)
    Submodule.span (completedGroupAlgebra ℤ_[2] (freeProP 2 (Fin n) ⧸
        ((orientationTwoEven a f n v u).comp (presentedProP.mk 2 _)).toMonoidHom.ker))
      (Additive.ofMul '' ((QuotientGroup.mk :
        ((orientationTwoEven a f n v u).comp (presentedProP.mk 2 _)).toMonoidHom.ker →
          TopologicalAbelianization
            ((orientationTwoEven a f n v u).comp (presentedProP.mk 2 _)).toMonoidHom.ker) ''
        (Subtype.val ⁻¹' (insert (freeProPGen 2 n 1 ^ 2 *
            ((isProP_freeProP 2 (Fin n)).padicPow (freeProPGen 2 n 3) m)⁻¹)
          (insert ⁅freeProPGen 2 n 1, freeProPGen 2 n 3⁆
            (freeProPGen 2 n '' {i | i ≠ 1 ∧ i ≠ 3})))))) = ⊤ :=
  (isProP_freeProP 2 (Fin n)).span_completedGroupAlgebraModule_topologicalAbelianization_eq_top _
    ((((finite_range_freeProPGen 2 n).subset (Set.image_subset_range _ _)).insert _).insert _)
    (ker_orientationTwoEven_comp_mk_of_four_dvd a f n v u hn hf hv hu ha hm).symm

end TauCeti
