/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Wang
public import TauCeti.AlgebraicTopology.Singular.Reduced
public import TauCeti.LinearAlgebra.FreeModule.CardQuotient
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.LinearAlgebra.FreeModule.SmithSubquotient
public import Mathlib.RingTheory.Ideal.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# The torsion of the homology of a mapping torus

Let $`\varphi \colon F \simeq_{t} F` be a homeomorphism and $`T_{\varphi}` its mapping torus, with
singular homology taken with coefficients in a commutative ring $`k`. The Wang sequence

  $`H_{n+1}(F) \longrightarrow H_{n+1}(F) \longrightarrow H_{n+1}(T_{\varphi}) \longrightarrow H_n(F) \longrightarrow H_n(F)`,

with maps $`\mathbb{1} - \varphi_*`, the fibre inclusion and the Wang connecting morphism,
identifies the image of the fibre in $`H_{n+1}(T_{\varphi})` with the cokernel of
$`\mathbb{1} - \varphi_*` on $`H_{n+1}(F)` ({name}`TauCeti.MappingTorus.wangCokernelEquiv`).

Suppose $`k` is a domain, $`H_{n+1}(F)` is free of finite rank,
$`\det(\mathbb{1} - \varphi_*) \ne 0` on it, and $`H_n(F)` is torsion-free. The cokernel of
$`\mathbb{1} - \varphi_*` is then killed by $`\det(\mathbb{1} - \varphi_*)`, while the quotient of
$`H_{n+1}(T_{\varphi})` by the image of the fibre embeds in $`H_n(F)`. Hence the image of the fibre
is exactly the torsion submodule of $`H_{n+1}(T_{\varphi})`. Over a principal ideal domain its
{name}`Nat.card` equals that of $`k / (\det(\mathbb{1} - \varphi_*))`, and over $`\mathbb{Z}` it is
finite of order $`|\det(\mathbb{1} - \varphi_*)|`.

*Every monodromy.* Only the torsion-freeness of $`H_n(F)` is needed to identify the torsion of
$`H_{n+1}(T_{\varphi})` with the torsion of the cokernel of $`\mathbb{1} - \varphi_*` on
$`H_{n+1}(F)` ({forward}`TauCeti.MappingTorus.torsionWangCokernelEquiv`): the quotient of
$`H_{n+1}(T_{\varphi})` by the image of the fibre embeds in $`H_n(F)`, so every torsion class comes
from the fibre. When $`\varphi_*` has eigenvalue one, as for a surface mapping torus with first
Betti number above one, the cokernel also has a free part, and the torsion keeps only its cyclic
factors. Over a principal ideal domain, with $`H_{n+1}(F)` free of finite rank, the torsion of
$`H_{n+1}(T_{\varphi})` is $`\prod_j k / (a(j))` for some nonzero $`a(j)`, as many as the rank of
$`\mathbb{1} - \varphi_*`. Over $`\mathbb{Z}`, if the image of $`\mathbb{1} - \varphi_*` has a Smith
normal form with diagonal coefficients $`a(j)`, the torsion has order $`\prod_j |a(j)|`. For
$`H_1(F; \mathbb{Z}) = \mathbb{Z}^2` and $`\varphi_* = \begin{pmatrix} 1 & m \\ 0 & 1 \end{pmatrix}`
with $`m \ne 0`, the image of $`\mathbb{1} - \varphi_*` is $`m\mathbb{Z} \times 0`, with Smith
coefficient $`m`, so the torsion of $`H_1(T_{\varphi}; \mathbb{Z})` is cyclic of order $`|m|`,
although $`\det(\mathbb{1} - \varphi_*) = 0`.

In degree one the torsion-freeness hypothesis always holds, since $`H_0(F)` is free on the path
components of $`F`. When $`H_1(F; \mathbb{Z})` is free of finite rank, as for a closed orientable
surface, and $`\varphi_*` has no eigenvalue one on it, this computes the torsion subgroup of
$`H_1(T_{\varphi}; \mathbb{Z})` as the cokernel of $`1 - \varphi_*`, and its order as
$`|\det(1 - \varphi_*)|`.

## Main results

* {forward}`TauCeti.MappingTorus.torsion_homology_eq_range_homologyMap_fibreInclusionChainMap`: the
  torsion submodule of $`H_{n+1}(T_{\varphi})` is the image of the fibre, under the hypotheses
  above.
* {forward}`TauCeti.MappingTorus.card_torsion_homology_eq_card_quotient_span_det`: over a principal
  ideal domain, this torsion submodule has the same {name}`Nat.card` as
  $`k / (\det(\mathbb{1} - \varphi_*))`.
* {forward}`TauCeti.MappingTorus.card_torsion_homology_one_eq_natAbs_det`: the integral Wang
  torsion order, $`\#(H_1(T_{\varphi}; \mathbb{Z}))_{\mathrm{tors}} = |\det(1 - \varphi_*)|`.
* {forward}`TauCeti.MappingTorus.torsionWangCokernelEquiv`: for every monodromy, the torsion of
  $`H_{n+1}(T_{\varphi})` is the torsion of the cokernel of $`\mathbb{1} - \varphi_*` on
  $`H_{n+1}(F)`.
* {forward}`TauCeti.MappingTorus.exists_torsion_homology_linearEquiv`: over a principal ideal domain
  it is $`\prod_j k / (a(j))` for some nonzero $`a(j)`, as many as the rank of
  $`\mathbb{1} - \varphi_*`.
* {forward}`TauCeti.MappingTorus.natCard_torsion_homology_eq_prod_natAbs`: over $`\mathbb{Z}` its
  order is $`\prod_j |a(j)|` for the diagonal coefficients $`a(j)` of a Smith normal form of the
  image of $`\mathbb{1} - \varphi_*`.

See A. Hatcher, _Algebraic Topology_, Section 2.2, for the Wang sequence of a mapping torus.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology HomologicalComplex

universe w

namespace TauCeti.MappingTorus

variable {k : Type w} [CommRing k] {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)

/-- If $`H_n(F)` is torsion-free, every torsion class of $`H_{n+1}(T_{\varphi})` comes from the
fibre: the Wang connecting morphism sends it to a torsion class of $`H_n(F)`, hence to zero. -/
theorem torsion_homology_le_range_homologyMap_fibreInclusionChainMap (n : ℕ)
    [Module.IsTorsionFree k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)] :
    Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1)) ≤
      LinearMap.range (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) (n + 1)).hom := by
  rw [range_homologyMap_fibreInclusionChainMap]
  exact LinearMap.torsion_le_ker _

/-- *The torsion of the homology of a mapping torus, for every monodromy.* If $`H_n(F)` is
torsion-free, the map induced by the fibre inclusion identifies the torsion of the cokernel of
$`\mathbb{1} - \varphi_*` on $`H_{n+1}(F)` with the torsion of $`H_{n+1}(T_{\varphi})`. No
hypothesis on $`\det(\mathbb{1} - \varphi_*)` is made: when $`\varphi_*` has eigenvalue one the
cokernel also has a free part, which the torsion discards. -/
noncomputable def torsionWangCokernelEquiv (n : ℕ)
    [Module.IsTorsionFree k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)] :
    Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1) ⧸ LinearMap.range
          (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom)) ≃ₗ[k]
      Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1)) :=
  ((LinearMap.range
      (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) (n + 1)).hom).subtype ∘ₗ
        (wangCokernelEquiv φ (n + 1)).toLinearMap).torsionEquivOfInjective
    (by
      rw [LinearMap.coe_comp]
      exact (Submodule.injective_subtype _).comp (wangCokernelEquiv φ (n + 1)).injective)
    (by
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.range_subtype]
      exact torsion_homology_le_range_homologyMap_fibreInclusionChainMap φ n)

/-- {name}`TauCeti.MappingTorus.torsionWangCokernelEquiv` sends the class of {lean}`x` to the image
of {lean}`x` under the fibre inclusion. -/
@[simp]
theorem coe_torsionWangCokernelEquiv_mk (n : ℕ)
    [Module.IsTorsionFree k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)]
    (x : (((singularChainComplexFunctor (ModuleCat.{w} k)).obj (ModuleCat.of k k)).obj
      (TopCat.of F)).homology (n + 1))
    (hx : Submodule.Quotient.mk (p := LinearMap.range
      (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom)) x ∈
        Submodule.torsion k _) :
    (torsionWangCokernelEquiv φ n ⟨_, hx⟩ : _) =
      (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) (n + 1)).hom x := by
  rw [torsionWangCokernelEquiv, LinearMap.coe_torsionEquivOfInjective_apply]
  exact coe_wangCokernelEquiv_mk φ (n + 1) x

variable [IsDomain k]

/-- If $`H_n(F)` is free of finite rank and $`\det(\mathbb{1} - \varphi_*) \ne 0` on it, the image
of the fibre in $`H_n(T_{\varphi})` is torsion: it is killed by $`\det(\mathbb{1} - \varphi_*)`. -/
theorem range_homologyMap_fibreInclusionChainMap_le_torsion_homology (n : ℕ)
    [Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)]
    [Module.Finite k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)]
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) n).hom).det ≠ 0) :
    LinearMap.range (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) n).hom ≤
      Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology n) := by
  rintro _ ⟨y, rfl⟩
  refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero hdet⟩, ?_⟩
  rw [Submonoid.smul_def, ← map_smul, ← LinearMap.mem_ker,
    ker_homologyMap_fibreInclusionChainMap]
  exact LinearMap.det_smul_mem_range _ y

/-- *The torsion of the homology of a mapping torus.* If $`H_{n+1}(F)` is free of finite rank,
$`\det(\mathbb{1} - \varphi_*) \ne 0` on it and $`H_n(F)` is torsion-free, the torsion submodule of
$`H_{n+1}(T_{\varphi})` is the image of the fibre, which {name}`wangCokernelEquiv` identifies with
the cokernel of $`\mathbb{1} - \varphi_*`. -/
theorem torsion_homology_eq_range_homologyMap_fibreInclusionChainMap (n : ℕ)
    [Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1))]
    [Module.Finite k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1))]
    [Module.IsTorsionFree k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)]
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom).det ≠ 0) :
    Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1)) =
      LinearMap.range (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) (n + 1)).hom :=
  (torsion_homology_le_range_homologyMap_fibreInclusionChainMap φ n).antisymm
    (range_homologyMap_fibreInclusionChainMap_le_torsion_homology φ (n + 1) hdet)

/-- *The order of the torsion of the homology of a mapping torus* over a principal ideal domain:
under the hypotheses of {name}`torsion_homology_eq_range_homologyMap_fibreInclusionChainMap`, the
torsion submodule of $`H_{n+1}(T_{\varphi})` has the same {name}`Nat.card` as
$`k / (\det(\mathbb{1} - \varphi_*))`. Both sides are $`0` when these modules are infinite. -/
theorem card_torsion_homology_eq_card_quotient_span_det [IsPrincipalIdealRing k] (n : ℕ)
    [Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1))]
    [Module.Finite k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1))]
    [Module.IsTorsionFree k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)]
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom).det ≠ 0) :
    Nat.card (Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1))) =
      Nat.card (k ⧸ Ideal.span {(LinearMap.id -
        (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom).det}) := by
  rw [torsion_homology_eq_range_homologyMap_fibreInclusionChainMap φ n hdet,
    ← Nat.card_congr (wangCokernelEquiv φ (n + 1)).toEquiv,
    LinearMap.card_quotient_range_eq_card_quotient_span_det hdet]

/-- In degree one, the torsion of $`H_1(T_{\varphi})` is the image of the fibre whenever $`H_1(F)`
is free of finite rank and $`\det(\mathbb{1} - \varphi_*) \ne 0` on it; no hypothesis on $`H_0(F)`
is needed, since it is free. -/
theorem torsion_homology_one_eq_range_homologyMap_fibreInclusionChainMap
    [Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 1)]
    [Module.Finite k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology 1)]
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) 1).hom).det ≠ 0) :
    Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology 1) =
      LinearMap.range (homologyMap (fibreInclusionChainMap φ (ModuleCat.of k k)) 1).hom :=
  torsion_homology_eq_range_homologyMap_fibreInclusionChainMap φ 0 hdet

/-- *The integral Wang torsion order.* If $`H_1(F; \mathbb{Z})` is free of finite rank and
$`\det(1 - \varphi_*) \ne 0` on it, the torsion subgroup of $`H_1(T_{\varphi}; \mathbb{Z})` has
order $`|\det(1 - \varphi_*)|`. -/
theorem card_torsion_homology_one_eq_natAbs_det {F : Type} [TopologicalSpace F]
    (φ : F ≃ₜ F)
    [Module.Free ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
    [Module.Finite ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology 1)]
    (hdet : (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det ≠ 0) :
    Nat.card (Submodule.torsion ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (MappingTorus φ))).homology 1)) =
      (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) 1).hom).det.natAbs := by
  rw [card_torsion_homology_eq_card_quotient_span_det φ 0 hdet, ← Int.span_natAbs,
    Int.card_ideal_quot]

/-- *The torsion of the homology of a mapping torus over a principal ideal domain, for every
monodromy.* If $`H_{n+1}(F)` is free of finite rank and $`H_n(F)` is torsion-free, the torsion of
$`H_{n+1}(T_{\varphi})` is a product $`\prod_j k / (a(j))` of cyclic modules for some nonzero
$`a(j)`, as many as the rank of $`\mathbb{1} - \varphi_*` on $`H_{n+1}(F)`. -/
theorem exists_torsion_homology_linearEquiv [IsPrincipalIdealRing k] (n : ℕ)
    [Module.Free k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1))]
    [Module.Finite k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology (n + 1))]
    [Module.IsTorsionFree k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
      (ModuleCat.of k k)).obj (TopCat.of F)).homology n)] :
    ∃ (r : ℕ) (a : Fin r → k), r = Module.finrank k (LinearMap.range
        (LinearMap.id - (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom)) ∧
      (∀ j, a j ≠ 0) ∧
      Nonempty (Submodule.torsion k ((((singularChainComplexFunctor (ModuleCat.{w} k)).obj
        (ModuleCat.of k k)).obj (TopCat.of (MappingTorus φ))).homology (n + 1)) ≃ₗ[k]
          ∀ j, k ⧸ Ideal.span ({a j} : Set k)) := by
  obtain ⟨r, snf⟩ := (LinearMap.range (LinearMap.id -
    (homologyMap (monodromyChainMap φ (ModuleCat.of k k)) (n + 1)).hom)).smithNormalForm
      (Module.Free.chooseBasis k _)
  exact ⟨r, snf.a, by rw [Module.finrank_eq_card_basis snf.bN, Fintype.card_fin],
    snf.a_ne_zero, ⟨(torsionWangCokernelEquiv φ n).symm.trans snf.torsionQuotientEquiv⟩⟩

/-- *The order of the torsion of the integral homology of a mapping torus, for every monodromy.* If
$`H_n(F; \mathbb{Z})` is torsion-free and the image of $`\mathbb{1} - \varphi_*` in
$`H_{n+1}(F; \mathbb{Z})` has a Smith normal form with diagonal coefficients $`a(j)`, the torsion
subgroup of $`H_{n+1}(T_{\varphi}; \mathbb{Z})` has $`\prod_j |a(j)|` elements. When
$`\det(\mathbb{1} - \varphi_*) \ne 0` this product is $`|\det(\mathbb{1} - \varphi_*)|`, as in
{name}`TauCeti.MappingTorus.card_torsion_homology_one_eq_natAbs_det`. -/
theorem natCard_torsion_homology_eq_prod_natAbs {F : Type} [TopologicalSpace F] (φ : F ≃ₜ F)
    (n : ℕ)
    [Module.IsTorsionFree ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of F)).homology n)]
    {ι : Type*} {r : ℕ} (snf : Module.Basis.SmithNormalForm (LinearMap.range (LinearMap.id -
      (homologyMap (monodromyChainMap φ (ModuleCat.of ℤ ℤ)) (n + 1)).hom)) ι r) :
    Nat.card (Submodule.torsion ℤ ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (MappingTorus φ))).homology (n + 1))) =
      ∏ j, (snf.a j).natAbs := by
  rw [← Nat.card_congr (torsionWangCokernelEquiv φ n).toEquiv, snf.natCard_torsion_quotient]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← Int.span_natAbs, Int.card_ideal_quot]

end TauCeti.MappingTorus
