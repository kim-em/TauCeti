/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
public import TauCeti.LinearAlgebra.Determinant.Exact
import scripts.DocRoles

set_option doc.verso true

/-!
# The determinant line of the homology of a mapping torus

Let $`\varphi : F \simeq_{t} F` be a homeomorphism and $`T_{\varphi}` its mapping torus, and write
$`A = \mathbb{1} - \varphi_*` for the Wang endomorphism of the homology of the fibre with
coefficients in a field $`k`. For every monodromy the Wang sequence breaks into the short exact
sequences ({name}`TauCeti.MappingTorus.wangKernelShortComplex_shortExact`)

$`0 \longrightarrow H_{n+1}(F) / \operatorname{range} A \longrightarrow H_{n+1}(T_{\varphi}) \longrightarrow \ker A \longrightarrow 0`,

with $`A` acting on $`H_{n+1}(F)` in the first term and on $`H_n(F)` in the last; the first map is
induced by the fibre inclusion and the second is the Wang connecting morphism. When the homology
of the fibre is finite-dimensional in degrees $`n` and $`n + 1`, this identifies determinant lines
({forward}`TauCeti.MappingTorus.wangDetLineEquiv`):

$`\det(H_{n+1}(F) / \operatorname{range} A) \otimes \det(\ker A) \simeq \det H_{n+1}(T_{\varphi})`.

No complement of $`\ker A` or of $`\operatorname{range} A` is chosen, and $`A` need not be
invertible: when $`\varphi_*` has eigenvalue one, $`\ker A` is the $`1`-eigenspace of $`\varphi_*`
and the cokernel of $`A` has the same dimension, and both keep their full determinant lines. The
isomorphism sends
$`(\iota_1 \land \cdots \land \iota_a) \otimes (\delta y_1 \land \cdots \land \delta y_c)` to
$`i_* x_1 \land \cdots \land i_* x_a \land y_1 \land \cdots \land y_c`, where $`\iota_j` is the
class of $`x_j \in H_{n+1}(F)` modulo $`\operatorname{range} A`, $`i_*` is the map induced by the
fibre inclusion and $`\delta` the Wang connecting morphism
({forward}`TauCeti.MappingTorus.coe_wangDetLineEquiv_tmul`).

This is the determinant comparison through which an orientation of the homology of a mapping torus
is read off the monodromy: for a path-connected fibre with $`\det(\mathbb{1} - \varphi_*) \ne 0` on
$`H_1(F)`, such as a surface whose mapping torus has first Betti number one, the cokernel of $`A` on
$`H_1(F)` vanishes, $`A` is zero on $`H_0(F)`, and $`\det H_1(T_{\varphi})` is identified with
$`\det H_0(F)`.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2, Example 2.48 (the Wang sequence).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix A.2 (determinant lines of exact sequences).
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex Module TensorProduct

universe w

namespace TauCeti.MappingTorus

variable {k : Type w} [Field k] {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F) (n : ℕ)
  [FiniteDimensional k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
    (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1))]
  [FiniteDimensional k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
    (ModuleCat.of k k)).obj (TopCat.of F)).homology n)]

/-- *The Wang determinant line isomorphism.* If the homology of the fibre is finite-dimensional over
a field in degrees {lean}`n` and $`n + 1`, the Wang short exact sequence
$`0 \longrightarrow H_{n+1}(F) / \operatorname{range}(\mathbb{1} - \varphi_*) \longrightarrow H_{n+1}(T_{\varphi}) \longrightarrow \ker(\mathbb{1} - \varphi_*) \longrightarrow 0`
identifies
$`\det(H_{n+1}(F) / \operatorname{range}(\mathbb{1} - \varphi_*)) \otimes \det(\ker(\mathbb{1} - \varphi_*))`
with $`\det H_{n+1}(T_{\varphi})`, with $`\mathbb{1} - \varphi_*` acting on $`H_{n+1}(F)` and on
$`H_n(F)` respectively. -/
def wangDetLineEquiv :
    detLine k (((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1)) ⧸ LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom)) ⊗[k]
      detLine k (LinearMap.ker
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom)) ≃ₗ[k]
      detLine k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1)) :=
  detLineShortExactEquiv
    (U := ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1)) ⧸ LinearMap.range
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom))
    (V := (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1))
    (W := LinearMap.ker
      (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom))
    (wangKernelShortComplex_shortExact φ n).moduleCat_injective_f
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (wangKernelShortComplex_shortExact φ n).exact)
    (wangKernelShortComplex_shortExact φ n).moduleCat_surjective_g

/-- *The value of the Wang determinant line isomorphism.* For classes $`x_1, \ldots, x_a` of
$`H_{n+1}(F)` and $`y_1, \ldots, y_c` of $`H_{n+1}(T_{\varphi})`, with $`a` and $`c` the dimensions
of the cokernel and the kernel of $`\mathbb{1} - \varphi_*`,
{name}`TauCeti.MappingTorus.wangDetLineEquiv` sends
$`(\iota_1 \land \cdots \land \iota_a) \otimes (\delta y_1 \land \cdots \land \delta y_c)` to
$`i_* x_1 \land \cdots \land i_* x_a \land y_1 \land \cdots \land y_c` in the exterior algebra of
$`H_{n+1}(T_{\varphi})`. Here $`\iota_j` is the class of $`x_j` modulo the range of
$`\mathbb{1} - \varphi_*`, $`i_*` is induced by the fibre inclusion and $`\delta` is the Wang
connecting morphism, with values in the kernel of $`\mathbb{1} - \varphi_*` on $`H_n(F)`. -/
@[simp]
theorem coe_wangDetLineEquiv_tmul
    (x : Fin (finrank k (((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1)) ⧸ LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom))) →
      (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1))
    (y : Fin (finrank k (LinearMap.ker
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom))) →
      (((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1)) :
    (wangDetLineEquiv (k := k) φ n (exteriorPower.ιMulti k _ (Submodule.Quotient.mk ∘ x) ⊗ₜ
        exteriorPower.ιMulti k _ ((wangKernelShortComplex φ n).g.hom ∘ y)) :
          ExteriorAlgebra k _) =
      ExteriorAlgebra.ιMulti k _
        (Fin.append ((homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) (n + 1)).hom ∘ x)
          y) := by
  -- The objects of the Wang short complex carry the module structures of the explicit types
  -- only up to unfolding, and its first map sends the class of `x` to `i_* x` by definition
  -- (`TauCeti.MappingTorus.wangKernelShortComplex_f_mk`), so the general value applies by
  -- `exact` rather than by rewriting.
  rw [wangDetLineEquiv]
  exact coe_detLineShortExactEquiv_tmul _ _ _ (Submodule.Quotient.mk ∘ x) y

end TauCeti.MappingTorus
