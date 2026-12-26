/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Regular.IsSMulRegular
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.LinearAlgebra.TensorProduct.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# Reducing modules and linear maps modulo an ideal

An $`R`-linear map $`f : M \to N` carries $`I \cdot M` into $`I \cdot N` for every ideal $`I` of a
commutative ring $`R`, so it induces an $`R / I`-linear map $`M / I \cdot M \to N / I \cdot N`. This
is Mathlib's {name}`QuotSMulTop.map`, which treats the principal case $`M / x \cdot M` as an
$`R`-linear map, made linear over the quotient ring and extended to an arbitrary ideal.

Reduction modulo $`I` is right exact. When $`I = (x)` and $`x` is regular on the last term, it also
preserves injectivity on the left, so it carries a short exact sequence $`0 \to K \to P \to M \to 0`
to a short exact sequence $`0 \to K / x K \to P / x P \to M / x M \to 0`. More generally, bounded
$`x`-power torsion on the last term bounds the induced filtration on the first term by a fixed shift
of its $`(x)`-adic filtration. Conversely, if $`x` is regular on $`P` and the reduction of a map
$`f : K \to P` modulo $`x` is injective, then $`x` is regular on the cokernel of $`f`; if that
cokernel is moreover $`x`-power torsion, then $`f` is surjective.

Mathlib makes {name}`QuotSMulTop` of $`x` and $`M`, that is $`M / x M`, a module over $`R / (x)`;
this action is induced by the $`R`-action on $`M`, the analogue for $`x \cdot \top` of Mathlib's
{name}`Module.Quotient.mk_smul_mk` for $`I \cdot \top`.

Reductions of cyclic modules commute: $`(R / (s)) / r (R / (s))` and $`(R / (r)) / s (R / (r))` are
both $`R / (r, s)`. Multiplication by $`x^k` and the projection give a sequence
$`0 \to M / x M \to M / x^{k+1} M \to M / x^k M \to 0`, exact except possibly at $`M / x M`, where
it is exact when $`x` is $`M`-regular. For an $`R`-algebra $`A` and an $`A`-module $`N`, reducing
modulo the image of $`r : R` in $`A` is reducing the underlying $`R`-module modulo $`r`. A finite
free $`R`-module of rank $`d` reduces modulo $`r` to $`(R / (r))^d`, so it has $`\#(R / (r))^d`
elements. Finally, in a domain, an element $`r` not divisible by a prime $`\pi` is regular on
$`R / (\pi^m)`.

## Main definitions

* {forward}`Ideal.mapQSMulTop`: the $`R / I`-linear map $`M / I \cdot M \to N / I \cdot N` induced
  by an $`R`-linear map $`f` from $`M` to $`N`.
* {forward}`Ideal.quotSMulTopSelfEquiv`: the $`R / I`-linear equivalence
  $`(R / I \cdot \top) \simeq_{R / I} R / I`.
* {forward}`QuotSMulTop.quotSpanSingletonSMulTopEquiv`: the $`R / (x)`-linear equivalence
  $`(M / (x) \cdot \top) \simeq_{R / (x)} \operatorname{QuotSMulTop}(x, M)`.
* {forward}`QuotSMulTop.equivQuotSpanSingleton`: the $`R`-linear equivalence
  $`\operatorname{QuotSMulTop}(x, R) \simeq_{R} R / (x)`.
* {forward}`Module.IsTorsionBy.quotSMulTopEquiv`: $`M / x M \simeq M` when $`x` kills $`M`.
* {forward}`Module.IsTorsionBy.tensorQuotEquiv`: $`M \otimes_{R} R / (x) \simeq M` when $`x` kills
  $`M`.
* {forward}`QuotSMulTop.quotSpanSingletonComm`:
  $`(R / (s)) / r (R / (s)) \simeq (R / (r)) / s (R / (r))`.
* {forward}`QuotSMulTop.restrictScalarsEquiv`:
  $`N / \operatorname{algebraMap}(R, A, r) N \simeq N / r N` as $`R`-modules.
* {forward}`QuotSMulTop.mulPow`: multiplication by $`x^k`, as a map $`M / x M \to M / x^{k+1} M`.

## Main results

* {forward}`QuotSMulTop.mk_smul_mk`: $`[r] \cdot [m] = [r \cdot m]` in $`M / x M`.
* {forward}`QuotSMulTop.subsingleton_of_isUnit`: $`M / x M` is trivial for a unit $`x`.
* {forward}`QuotSMulTop.subsingleton_iff_smul_right_surjective`: $`M / x M` is trivial exactly when
  multiplication by $`x` on $`M` is surjective.
* {forward}`QuotSMulTop.exact_mulPow`: the sequence $`M / x M \to M / x^{k+1} M \to M / x^k M`,
  multiplication by $`x^k` followed by the projection, is exact in the middle. The projection is
  surjective ({name}`Submodule.factor_surjective`), and {forward}`QuotSMulTop.mulPow_injective`
  gives injectivity of multiplication by $`x^k` when $`x` is $`M`-regular.
* {forward}`Ideal.mapQSMulTop_id` and {forward}`Ideal.mapQSMulTop_comp`: reduction modulo $`I` is
  functorial.
* {forward}`Ideal.mapQSMulTop_surjective` and {forward}`Ideal.mapQSMulTop_exact`: reduction modulo
  $`I` preserves surjectivity and exactness at the middle of $`M \to N \to P \to 0`.
* {forward}`QuotSMulTop.map_comp_quotEquivOfEq`: for $`I = (x)`, the reduction is
  {name}`QuotSMulTop.map` applied to $`x` and $`f`, up to the identification of $`(x) \cdot \top`
  with $`x \cdot \top`.
* {forward}`QuotSMulTop.map_injective_iff_comap_smul_top_le` and
  {forward}`QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top`: the reduction of $`f` modulo
  $`r` is injective exactly when $`f x \in r N` forces $`x \in r M`, and surjective exactly when
  $`\operatorname{range} f + r N = N`.
* {forward}`IsSMulRegular.comap_pow_smul_top_le`,
  {forward}`IsSMulRegular.bijective_quotSMulTop_map_pow`: for $`r` regular on $`M`, a map
  $`f : N \to M` injective (bijective) modulo $`r` is injective (bijective) modulo every $`r^n`.
* {forward}`IsSMulRegular.comap_iInf_pow_smul_top_le`: for such $`f` injective modulo $`r`,
  $`f(x) \in \bigcap_n r^n M` forces $`x \in \bigcap_n r^n N`.
* {forward}`IsSMulRegular.bijective_smul_quotient_range_sup_iInf`: for such $`f` bijective modulo
  $`r`, multiplication by $`r` is bijective on $`M / (\operatorname{range} f + \bigcap_n r^n M)`.
* {forward}`Ideal.mapQSMulTop_span_singleton_injective`: reduction modulo $`(x)` preserves
  injectivity of the first map of a short exact sequence whose last term is $`x`-regular.
* {forward}`QuotSMulTop.mem_annihilator_range_map` and
  {forward}`QuotSMulTop.mem_annihilator_ker_map`: if $`b` kills the cokernel of $`f`, it kills the
  cokernel of its reduction modulo $`x`, and also the kernel when $`f` is injective. So an inclusion
  of lattices of index dividing $`p^B` induces maps on the reductions modulo $`p^n` whose kernel and
  cokernel are killed by $`p^B`.
* {forward}`TauCeti.isSMulRegular_quotient_range_iff_injective_quotSMulTop_map`: for injective $`f`
  and $`r` regular on $`N`, the reduction $`M / r M \to N / r N` of $`f` is injective exactly when
  $`r` is regular on the cokernel of $`f`; regularity of $`r` on $`N` alone gives the implication
  from injectivity.
* {forward}`TauCeti.surjective_iff_injective_quotSMulTop_map`: if moreover the cokernel of $`f` is
  $`r`-power torsion, $`f` is surjective exactly when its reduction modulo $`r` is injective.
* {forward}`QuotSMulTop.ker_mapQ_mkQ` and {forward}`QuotSMulTop.mapQ_mkQ_surjective`: for an ideal
  $`I` and $`y : R`, the map $`N / I N \to (N / y N) / I (N / y N)` is surjective with kernel
  $`y (N / I N)`, so that quotienting by $`I` and by $`y` may be done in either order.
* {forward}`QuotSMulTop.natCard_eq_pow_finrank`: a finite free $`R`-module $`M` has
  $`\#(M / r M) = \#(R / (r))^{\operatorname{finrank}(R, M)}`.
* {forward}`TauCeti.natCard_quotient_span_singleton_algebraMap`: an $`R`-algebra $`S` that is finite
  free as an $`R`-module has $`\#(S / (r)) = \#(R / (r))^{\operatorname{finrank}(R, S)}`.
* {forward}`Ideal.isSMulRegular_quotient_smul_top_congr` and
  {forward}`Ideal.isSMulRegular_quotient_smul_top_iff_of_mul_sub_mem`: regularity of a scalar on
  $`M / I \cdot M` depends only on its class modulo $`I`, up to multiplication by units.
* {forward}`Ideal.isSMulRegular_quotient_smul_top_of_isUnit_mk`: a scalar that is a unit modulo $`I`
  is regular on $`M / I \cdot M`.
* {forward}`Ideal.isSMulRegular_quotient_smul_top_of_mem_sup_span_singleton`: if
  $`a \in I \sqcup (b)` is regular on $`M / I \cdot M`, then so is $`b`.
* {forward}`Prime.isSMulRegular_quotient_span_pow`: in a domain, if the prime $`\pi` does not divide
  $`r`, then $`r` is regular on $`R / (\pi^m)`.
* {forward (full := Ideal.isSMulRegular_quotient_smul_top_congr)}`isSMulRegular_quotient_smul_top_congr`:
  elements congruent modulo a left ideal $`I` have the same regularity on $`M / I \cdot \top`.
* {forward}`Submodule.sup_smul_top_eq_top_iff`: quotienting by $`I \cdot \top` detects whether
  $`(I \sqcup J) \cdot \top = \top`.
-/

public section

open Function Pointwise

namespace Ideal

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The $`R / I`-linear map $`M / I \cdot M \to N / I \cdot N` induced by an {lean}`R`-linear map
$`M \to N`. -/
noncomputable def mapQSMulTop (I : Ideal R) (f : M →ₗ[R] N) :
    M ⧸ I • (⊤ : Submodule R M) →ₗ[R ⧸ I] N ⧸ I • (⊤ : Submodule R N) :=
  LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top I f))

@[simp]
theorem mapQSMulTop_mk (I : Ideal R) (f : M →ₗ[R] N) (m : M) :
    I.mapQSMulTop f (Submodule.Quotient.mk m) = Submodule.Quotient.mk (f m) :=
  (rfl)

@[simp]
theorem mapQSMulTop_id (I : Ideal R) :
    I.mapQSMulTop (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  LinearMap.ext fun m ↦ Submodule.Quotient.induction_on _ m fun _ ↦ rfl

@[simp]
theorem mapQSMulTop_comp (I : Ideal R) (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    I.mapQSMulTop (g ∘ₗ f) = I.mapQSMulTop g ∘ₗ I.mapQSMulTop f :=
  LinearMap.ext fun m ↦ Submodule.Quotient.induction_on _ m fun _ ↦ rfl

/-- Reduction modulo an ideal preserves surjectivity. -/
theorem mapQSMulTop_surjective (I : Ideal R) {g : N →ₗ[R] P} (hg : Surjective g) :
    Surjective (I.mapQSMulTop g) := by
  intro p
  obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ p
  obtain ⟨n, rfl⟩ := hg p
  exact ⟨Submodule.Quotient.mk n, rfl⟩

/-- Reduction modulo an ideal is right exact: it carries an exact sequence $`M \to N \to P \to 0` to
an exact sequence $`M / I \cdot M \to N / I \cdot N \to P / I \cdot P \to 0`. -/
theorem mapQSMulTop_exact (I : Ideal R) {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : Exact f g)
    (hg : Surjective g) : Exact (I.mapQSMulTop f) (I.mapQSMulTop g) :=
  (hfg.exact_mapQ_iff (Submodule.smul_top_le_comap_smul_top I f)
    (Submodule.smul_top_le_comap_smul_top I g)).mpr (by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
      exact inf_le_right)

/-- For an ideal {lean}`I` of {lean}`R`, $`R / I \cdot \top` is $`R / I` as an $`R / I`-module. -/
noncomputable def quotSMulTopSelfEquiv (I : Ideal R) :
    (R ⧸ I • (⊤ : Submodule R R)) ≃ₗ[R ⧸ I] R ⧸ I :=
  (Submodule.quotEquivOfEq _ _ (by rw [Ideal.smul_eq_mul, Ideal.mul_top])).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

/-- {name}`quotSMulTopSelfEquiv` sends the class of {lean}`r` to the class of {lean}`r` (not
{attr}`@[simp]` because {name}`Ideal.smul_eq_mul` rewrites {lean}`I • (⊤ : Submodule R R)` to
$`I \cdot \top` on the left-hand side, which fails the {lit}`simpNF` linter). -/
theorem quotSMulTopSelfEquiv_mk (I : Ideal R) (r : R) :
    I.quotSMulTopSelfEquiv (Submodule.Quotient.mk r) = Ideal.Quotient.mk I r :=
  (rfl)

/-- {lean}`I.quotSMulTopSelfEquiv.symm` sends the class of {lean}`r` to the class of {lean}`r`. -/
theorem quotSMulTopSelfEquiv_symm_mk (I : Ideal R) (r : R) :
    I.quotSMulTopSelfEquiv.symm (Ideal.Quotient.mk I r) = Submodule.Quotient.mk r :=
  (rfl)

end Ideal

namespace QuotSMulTop

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The $`R / (x)`-action on $`M / x M` is induced by the {lean}`R`-action on {lean}`M`. -/
@[simp]
theorem mk_smul_mk {x : R} (r : R) (m : M) :
    Ideal.Quotient.mk (Ideal.span {x}) r • (Submodule.Quotient.mk m : QuotSMulTop x M) =
      Submodule.Quotient.mk (r • m) :=
  rfl

/-- Identifying $`(x) \cdot \top` with $`x \cdot \top` gives an $`R / (x)`-linear equivalence
between $`M / (x) \cdot \top` and {lean}`QuotSMulTop x M`. -/
noncomputable def quotSpanSingletonSMulTopEquiv (x : R) (M : Type*) [AddCommGroup M]
    [Module R M] :
    (M ⧸ Ideal.span {x} • (⊤ : Submodule R M)) ≃ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x M :=
  (Submodule.quotEquivOfEq _ _
    (Submodule.ideal_span_singleton_smul x ⊤)).extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective

@[simp]
theorem quotSpanSingletonSMulTopEquiv_mk (x : R) (m : M) :
    quotSpanSingletonSMulTopEquiv x M (Submodule.Quotient.mk m) = Submodule.Quotient.mk m :=
  (rfl)

@[simp]
theorem quotSpanSingletonSMulTopEquiv_symm_mk (x : R) (m : M) :
    (quotSpanSingletonSMulTopEquiv x M).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk m :=
  (rfl)

/-- Reducing {lean}`R` modulo {lean}`x` gives $`R / (x)`:
{lean}`QuotSMulTop x R ≃ₗ[R] R ⧸ Ideal.span {x}`, the {lean}`R`-linear equivalence underlying
{name}`QuotSMulTop.quotSpanSingletonSMulTopEquiv` and {name}`Ideal.quotSMulTopSelfEquiv`. -/
noncomputable def equivQuotSpanSingleton (x : R) : QuotSMulTop x R ≃ₗ[R] R ⧸ Ideal.span {x} :=
  ((quotSpanSingletonSMulTopEquiv x R).symm.trans
    (Ideal.span {x}).quotSMulTopSelfEquiv).restrictScalars R

/-- {name}`equivQuotSpanSingleton` sends the class of {lean}`r` to the class of {lean}`r`. -/
@[simp]
theorem equivQuotSpanSingleton_mk (x r : R) :
    equivQuotSpanSingleton x (Ideal.Quotient.mk (x • ⊤) r) =
      Ideal.Quotient.mk (Ideal.span {x}) r :=
  (rfl)

/-- {lean}`(equivQuotSpanSingleton x).symm` sends the class of {lean}`r` to the class of {lean}`r`.
-/
@[simp]
theorem equivQuotSpanSingleton_symm_mk (x r : R) :
    (equivQuotSpanSingleton x).symm (Ideal.Quotient.mk (Ideal.span {x}) r) =
      Ideal.Quotient.mk (x • ⊤) r :=
  (rfl)

/-- Negation is the identity on a module modulo twice itself. -/
@[simp]
theorem neg_eq_self (x : QuotSMulTop (2 : R) M) : -x = x := by
  apply neg_eq_iff_add_eq_zero.mpr
  simpa only [two_smul] using
    (Module.mem_annihilator.mp (mem_annihilator (M := M) (2 : R)) x)

/-- Modulo a unit, every module is trivial: $`x \cdot \top = \top` for a unit {lean}`x`. -/
theorem subsingleton_of_isUnit {x : R} (hx : IsUnit x) : Subsingleton (QuotSMulTop x M) :=
  Submodule.Quotient.subsingleton_iff.2 (Submodule.smul_eq_self_of_isUnit hx)

/-- $`M / x M` is trivial exactly when multiplication by {lean}`x` on {lean}`M` is surjective. -/
theorem subsingleton_iff_smul_right_surjective {x : R} :
    Subsingleton (QuotSMulTop x M) ↔ Surjective (x • · : M → M) := by
  -- `x • ⊤` is the image of `⊤` under `DistribSMul.toLinearMap R M x`, i.e. the range of `x • ·`.
  rw [Submodule.Quotient.subsingleton_iff, Submodule.pointwise_smul_def, ← LinearMap.range_eq_map,
    LinearMap.range_eq_top]
  rfl

/-- {lean}`(Ideal.span {x}).mapQSMulTop f` is Mathlib's {lean}`QuotSMulTop.map x f`, up to the
identification of $`(x) \cdot \top` with $`x \cdot \top`. -/
theorem map_comp_quotEquivOfEq (x : R) (f : M →ₗ[R] N) :
    QuotSMulTop.map x f ∘ₗ
        (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x ⊤)).toLinearMap =
      (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul x ⊤)).toLinearMap ∘ₗ
        ((Ideal.span {x}).mapQSMulTop f).restrictScalars R :=
  Submodule.linearMap_qext _ rfl

/-- Bijectivity modulo a principal ideal can be tested on the quotient by the action of its
generator. -/
theorem map_bijective_iff_mapQSMulTop (r : R) (f : N →ₗ[R] M) :
    Bijective (QuotSMulTop.map r f) ↔ Bijective ((Ideal.span {r}).mapQSMulTop f) := by
  have h := congrArg DFunLike.coe (QuotSMulTop.map_comp_quotEquivOfEq r f)
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearMap.coe_restrictScalars] at h
  rw [← Bijective.of_comp_iff _ (LinearEquiv.bijective
    (Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul r ⊤))), h,
    Bijective.of_comp_iff' (LinearEquiv.bijective _)]

/-- The reduction of {lean}`f` modulo {lean}`r` is injective exactly when $`f x \in r N` forces
$`x \in r M`. -/
theorem map_injective_iff_comap_smul_top_le {r : R} {f : M →ₗ[R] N} :
    Injective (QuotSMulTop.map r f) ↔ (r • ⊤ : Submodule R N).comap f ≤ r • ⊤ := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_⟩
  · refine (Submodule.Quotient.mk_eq_zero _).mp (h ?_)
    rwa [map_apply_mk, map_zero, Submodule.Quotient.mk_eq_zero]
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [map_apply_mk, Submodule.Quotient.mk_eq_zero] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h hx)

/-- The reduction of {lean}`f` modulo {lean}`r` is surjective exactly when the range of {lean}`f`
and {lean}`r • (⊤ : Submodule R N)` span {lean}`N`. -/
theorem map_surjective_iff_range_sup_smul_top_eq_top {r : R} {f : M →ₗ[R] N} :
    Surjective (QuotSMulTop.map r f) ↔ LinearMap.range f ⊔ r • ⊤ = ⊤ := by
  rw [← (Submodule.mkQ_surjective _).of_comp_iff, ← LinearMap.coe_comp, map_comp_mkQ,
    ← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.map_mkQ_eq_top, sup_comm]

variable (M) in
/-- Multiplication by $`x^k`, as a map $`M / x M \to M / x^{k+1} M`. -/
noncomputable def mulPow (x : R) (k : ℕ) :
    QuotSMulTop x M →ₗ[R] QuotSMulTop (x ^ (k + 1)) M :=
  Submodule.mapQ _ _ (LinearMap.lsmul R M (x ^ k)) fun _ hm ↦ by
    obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hm
    simpa [smul_smul, ← pow_succ'] using
      Submodule.smul_mem_pointwise_smul m (x ^ (k + 1)) (⊤ : Submodule R M) Submodule.mem_top

@[simp]
theorem mulPow_mk (x : R) (k : ℕ) (m : M) :
    mulPow M x k (Submodule.Quotient.mk m) = Submodule.Quotient.mk (x ^ k • m) :=
  (rfl)

/-- If {lean}`x` is regular on {lean}`M`, multiplication by $`x^k` is injective from $`M / x M` to
$`M / x^{k+1} M`. -/
theorem mulPow_injective {x : R} (hx : IsSMulRegular M x) (k : ℕ) :
    Injective (mulPow M x k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  induction y using Submodule.Quotient.induction_on with | H m => ?_
  rw [mulPow_mk, Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨m', -, hm'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
  rw [pow_succ, mul_smul] at hm'
  rw [(hx.pow k).eq_iff.1 hm'.symm, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul _ _ ⊤ Submodule.mem_top

/-- The sequence $`M / x M \to M / x^{k+1} M \to M / x^k M`, whose first map is multiplication by
$`x^k` and whose second map is the projection, is exact at $`M / x^{k+1} M`. -/
theorem exact_mulPow (x : R) (k : ℕ) :
    Exact (mulPow M x k) (Submodule.factor
      (Submodule.smul_top_le_smul_top_of_dvd (M := M) (pow_dvd_pow x (k.le_add_right 1)))) := by
  intro y
  induction y using Submodule.Quotient.induction_on with | H m => ?_
  rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨fun hm ↦ ?_, ?_⟩
  · obtain ⟨m', -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hm
    exact ⟨Submodule.Quotient.mk m', mulPow_mk x k m'⟩
  · rintro ⟨y, hy⟩
    induction y using Submodule.Quotient.induction_on with | H m' => ?_
    rw [mulPow_mk, Submodule.mkQ_apply, Submodule.Quotient.eq] at hy
    have := sub_mem (Submodule.smul_mem_pointwise_smul m' (x ^ k) ⊤ Submodule.mem_top)
      (Submodule.smul_top_le_smul_top_of_dvd (pow_dvd_pow x (k.le_add_right 1)) hy)
    rwa [sub_sub_cancel] at this

/-- If {lean}`b` kills the cokernel of {lean}`f`, it kills the cokernel of the reduction of
{lean}`f` modulo {lean}`x`. -/
theorem mem_annihilator_range_map (x : R) {f : M →ₗ[R] N} {b : R}
    (hb : b ∈ Module.annihilator R (N ⧸ LinearMap.range f)) :
    b ∈ Module.annihilator R (QuotSMulTop x N ⧸ LinearMap.range (map x f)) := by
  rw [Submodule.annihilator_quotient, Submodule.mem_colon] at hb ⊢
  intro y _
  induction y using Submodule.Quotient.induction_on with | H y => ?_
  obtain ⟨m, hm⟩ := hb y trivial
  exact ⟨Submodule.Quotient.mk m, by rw [map_apply_mk, hm, Submodule.Quotient.mk_smul]⟩

/-- If {lean}`f` is injective and {lean}`b` kills its cokernel, then {lean}`b` kills the kernel of
the reduction of {lean}`f` modulo {lean}`x`. The kernel need not vanish: the inclusion
$`2\mathbb{Z} \to \mathbb{Z}` has cokernel killed by $`2`, while modulo $`2` it induces the zero map
$`\mathbb{Z}/2 \to \mathbb{Z}/2`. -/
theorem mem_annihilator_ker_map (x : R) {f : M →ₗ[R] N} {b : R} (hf : Injective f)
    (hb : b ∈ Module.annihilator R (N ⧸ LinearMap.range f)) :
    b ∈ Module.annihilator R (LinearMap.ker (map x f)) := by
  rw [Submodule.annihilator_quotient, Submodule.mem_colon] at hb
  refine Module.mem_annihilator.mpr fun ⟨z, hz⟩ ↦ Subtype.ext ?_
  induction z using Submodule.Quotient.induction_on with | H z => ?_
  rw [LinearMap.mem_ker, map_apply_mk, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨y, -, hy⟩ := hz
  obtain ⟨m, hm⟩ := hb y trivial
  -- `f (b • z) = b • x • y = x • f m = f (x • m)`, so `b • z = x • m` lies in `x • M`.
  have hbz : b • z = x • m := hf (by rw [map_smul, map_smul, ← hy, hm, smul_comm])
  simp only [SetLike.mk_smul_mk, ← Submodule.Quotient.mk_smul, Submodule.coe_zero]
  rw [hbz, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul m x ⊤ trivial

open scoped TensorProduct in
/-- The identification $`M / x M \simeq M \otimes_{R} R / (x)` sends the residue class of {lean}`m`
to $`m \otimes 1`. -/
@[simp]
theorem equivTensorQuot_mk (x : R) (m : M) :
    equivTensorQuot x M (Submodule.Quotient.mk m) = m ⊗ₜ 1 := by
  simp [equivTensorQuot]

end QuotSMulTop

namespace Module.IsTorsionBy

/-- If {lean}`x` kills {lean}`M`, then {lean}`x • (⊤ : Submodule R M) = ⊥`. -/
theorem smul_top_eq_bot {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {x : R}
    (hx : Module.IsTorsionBy R M x) : x • (⊤ : Submodule R M) = ⊥ :=
  eq_bot_iff.2 fun _ hy ↦ by
    obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
    exact (Submodule.mem_bot R).2 (hx (x := y))

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Modulo an element killing {lean}`M`, the module is unchanged: $`M / x M \simeq M` when
$`x \cdot M = 0`. -/
noncomputable def quotSMulTopEquiv {x : R} (hx : Module.IsTorsionBy R M x) :
    QuotSMulTop x M ≃ₗ[R] M :=
  Submodule.quotEquivOfEqBot _ hx.smul_top_eq_bot

/-- The identification $`M / x M \simeq M` sends the residue class of {lean}`m` to {lean}`m`. -/
@[simp]
theorem quotSMulTopEquiv_mk {x : R} (hx : Module.IsTorsionBy R M x) (m : M) :
    hx.quotSMulTopEquiv (Submodule.Quotient.mk m) = m := by
  rw [quotSMulTopEquiv, Submodule.quotEquivOfEqBot_apply_mk]

/-- The inverse of the identification $`M / x M \simeq M` sends {lean}`m` to its residue class. -/
@[simp]
theorem quotSMulTopEquiv_symm_apply {x : R} (hx : Module.IsTorsionBy R M x) (m : M) :
    hx.quotSMulTopEquiv.symm m = Submodule.Quotient.mk m :=
  (LinearEquiv.symm_apply_eq _).2 (quotSMulTopEquiv_mk hx m).symm

open scoped TensorProduct in
/-- Tensoring with $`R / (x)` leaves a module killed by {lean}`x` unchanged:
$`M \otimes_{R} R / (x) \simeq M` when $`x \cdot M = 0`. -/
noncomputable def tensorQuotEquiv {x : R} (hx : Module.IsTorsionBy R M x) :
    M ⊗[R] (R ⧸ Ideal.span {x}) ≃ₗ[R] M :=
  (QuotSMulTop.equivTensorQuot x M).symm ≪≫ₗ hx.quotSMulTopEquiv

open scoped TensorProduct in
/-- The identification $`M \otimes_{R} R / (x) \simeq M` sends $`m \otimes 1` to {lean}`m`. -/
@[simp]
theorem tensorQuotEquiv_tmul_one {x : R} (hx : Module.IsTorsionBy R M x) (m : M) :
    hx.tensorQuotEquiv (m ⊗ₜ 1) = m := by
  rw [tensorQuotEquiv, LinearEquiv.trans_apply, ← QuotSMulTop.equivTensorQuot_mk,
    LinearEquiv.symm_apply_apply, quotSMulTopEquiv_mk]

open scoped TensorProduct in
/-- The inverse of the identification $`M \otimes_{R} R / (x) \simeq M` sends {lean}`m` to
$`m \otimes 1`. -/
@[simp]
theorem tensorQuotEquiv_symm_apply {x : R} (hx : Module.IsTorsionBy R M x) (m : M) :
    hx.tensorQuotEquiv.symm m = m ⊗ₜ 1 :=
  (LinearEquiv.symm_apply_eq _).2 (tensorQuotEquiv_tmul_one hx m).symm

end Module.IsTorsionBy

namespace Ideal

variable {R : Type*} [CommRing R] {K N M : Type*} [AddCommGroup K] [Module R K]
  [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]

/-- Reducing a short exact sequence $`0 \to K \to N \to M \to 0` modulo an element {lean}`x` that is
regular on {lean}`M` keeps the first map injective: $`K / x K \to N / x N` is injective. -/
theorem mapQSMulTop_span_singleton_injective {x : R} {f : K →ₗ[R] N} {g : N →ₗ[R] M}
    (hfg : Exact f g) (hf : Injective f) (hM : IsSMulRegular M x) :
    Injective ((span {x}).mapQSMulTop f) := by
  -- Mathlib's four-term lemma, applied to `0 → K → N → M`.
  have := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
    ((LinearMap.exact_zero_iff_injective PUnit.{1} f).mpr hf) hfg hM
  rw [map_zero, LinearMap.exact_zero_iff_injective] at this
  have h := congrArg DFunLike.coe (QuotSMulTop.map_comp_quotEquivOfEq x f)
  rw [LinearMap.coe_comp, LinearMap.coe_comp] at h
  exact (h ▸ this.comp (LinearEquiv.injective _)).of_comp

end Ideal

namespace TauCeti

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {r : R} {f : M →ₗ[R] N}

open LinearMap Submodule

/-- *Saturation of the range.* If {lean}`r` is regular on {lean}`N` and $`f \bmod r` is injective,
then {lean}`r` is regular on the cokernel of {lean}`f`: $`r \cdot y \in \operatorname{range} f`
forces $`y \in \operatorname{range} f`. -/
theorem isSMulRegular_quotient_range_of_injective_quotSMulTop_map (hN : IsSMulRegular N r)
    (h : Injective (QuotSMulTop.map r f)) : IsSMulRegular (N ⧸ range f) r := by
  refine (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun y ⟨z, hz⟩ ↦ ?_
  -- The class of `z` maps to the class of `r • y = 0` in `N ⧸ rN`, so `z = r • w`.
  have hz0 : Submodule.Quotient.mk (p := r • (⊤ : Submodule R M)) z = 0 := h <| by
    rw [QuotSMulTop.map_apply_mk, map_zero, hz, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul y r ⊤ trivial
  obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hz0)
  exact ⟨w, hN (by simpa using hz)⟩

/-- *Regularity on the cokernel.* For injective {lean}`f` with {lean}`r` regular on {lean}`N`, the
reduction $`f \bmod r : M / rM \to N / rN` is injective exactly when {lean}`r` is regular on
{lean}`N ⧸ range f`. -/
theorem isSMulRegular_quotient_range_iff_injective_quotSMulTop_map (hf : Injective f)
    (hN : IsSMulRegular N r) :
    IsSMulRegular (N ⧸ range f) r ↔ Injective (QuotSMulTop.map r f) := by
  refine ⟨fun hC ↦ ?_, isSMulRegular_quotient_range_of_injective_quotSMulTop_map hN⟩
  -- Mathlib's four-term lemma, applied to `0 → M → N → N ⧸ range f`.
  have := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
    ((exact_zero_iff_injective PUnit.{1} f).mpr hf) (exact_map_mkQ_range f) hC
  rwa [map_zero, exact_zero_iff_injective] at this

/-- *Surjectivity from the reduction modulo {lean}`r`.* If {lean}`r` is regular on {lean}`N`, a
power of {lean}`r` carries every element of {lean}`N` into the range of {lean}`f`, and $`f \bmod r`
is injective, then {lean}`f` is surjective. -/
theorem surjective_of_injective_quotSMulTop_map (hN : IsSMulRegular N r)
    (hC : ∀ y : N, ∃ n : ℕ, r ^ n • y ∈ range f) (h : Injective (QuotSMulTop.map r f)) :
    Surjective f := by
  have hsat := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp
    (isSMulRegular_quotient_range_of_injective_quotSMulTop_map hN h)
  refine fun y ↦ mem_range.mp ?_
  obtain ⟨n, hn⟩ := hC y
  induction n generalizing y with
  | zero => simpa using hn
  | succ n ih => exact hsat y (ih (r • y) (by rwa [smul_smul, ← pow_succ]))

/-- *The isomorphism criterion modulo {lean}`r`.* Let {lean}`f` be injective, {lean}`r` regular on
{lean}`N`, and suppose a power of {lean}`r` carries every element of {lean}`N` into the range of
{lean}`f`. Then {lean}`f` is surjective exactly when its reduction $`f \bmod r : M / rM \to N / rN`
is injective. -/
theorem surjective_iff_injective_quotSMulTop_map (hf : Injective f) (hN : IsSMulRegular N r)
    (hC : ∀ y : N, ∃ n : ℕ, r ^ n • y ∈ range f) :
    Surjective f ↔ Injective (QuotSMulTop.map r f) :=
  ⟨fun hs ↦ (QuotSMulTop.congr r (LinearEquiv.ofBijective f ⟨hf, hs⟩)).injective,
    surjective_of_injective_quotSMulTop_map hN hC⟩

end TauCeti

namespace LinearMap

variable {R : Type*} [CommSemiring R]
variable {M N P : Type*} [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
variable {f : M →ₗ[R] N} {g : N →ₗ[R] P} {r : R} {k : ℕ}

/-- Bounded {lean}`r`-power torsion in the last term of an exact sequence gives a uniform comparison
between the induced filtration on the first term and its $`(r)`-adic filtration. -/
theorem comap_pow_smul_top_le_of_bounded_torsion (hf : Function.Injective f)
    (hfg : Function.Exact f g)
    (htors : ∀ (n : ℕ) (x : P), r ^ n • x = 0 → r ^ k • x = 0) (n : ℕ) :
    ((Ideal.span {r}) ^ (n + k) • (⊤ : Submodule R N)).comap f ≤
      (Ideal.span {r}) ^ n • (⊤ : Submodule R M) := by
  intro x hx
  simp only [Submodule.mem_comap, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  have hgy : r ^ (n + k) • g y = 0 := by
    rw [← g.map_smul, hy]
    exact (hfg (f x)).mpr ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := (hfg (r ^ k • y)).mp (by
    rw [g.map_smul]
    exact htors (n + k) (g y) hgy)
  refine ⟨z, hf ?_⟩
  rw [f.map_smul, hz, smul_smul, ← pow_add, hy]

end LinearMap

namespace IsSMulRegular

open Submodule

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {r : R} (hM : IsSMulRegular M r) {f : N →ₗ[R] M}
include hM

/-- *Injectivity modulo $`r^n`.* If {lean}`r` is regular on {lean}`M` and $`f x \in r M` forces
$`x \in r N`, then $`f x \in r^n M` forces $`x \in r^n N`, for every {lean}`n`. -/
theorem comap_pow_smul_top_le (hf : (r • ⊤ : Submodule R M).comap f ≤ r • ⊤) (n : ℕ) :
    (r ^ n • ⊤ : Submodule R M).comap f ≤ r ^ n • ⊤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    simp only [mem_comap, mem_smul_pointwise_iff_exists, mem_top, true_and] at hx ⊢
    obtain ⟨y, hy⟩ := hx
    -- `f x = r • (rⁿ • y)`, so `x = r • x'`; cancelling `r` puts `f x'` in `rⁿ M`.
    have hfx : f x ∈ (r • ⊤ : Submodule R M) := (mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨r ^ n • y, trivial, by rw [← hy, pow_succ', mul_smul]⟩
    obtain ⟨x', -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp (hf hfx)
    have hx' : f x' = r ^ n • y := hM <| by
      beta_reduce
      rw [← map_smul, ← hy, pow_succ', mul_smul]
    obtain ⟨z, -, hz⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp <| ih <|
      mem_comap.mpr <| (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, trivial, hx'.symm⟩
    exact ⟨z, by rw [← hz, pow_succ', mul_smul]⟩

/-- *Bijectivity modulo $`r^n`.* If {lean}`r` is regular on {lean}`M` and {lean}`f` is bijective
modulo {lean}`r`, then {lean}`f` is bijective modulo every power $`r^n`. -/
theorem bijective_quotSMulTop_map_pow (hf : Bijective (QuotSMulTop.map r f)) (n : ℕ) :
    Bijective (QuotSMulTop.map (r ^ n) f) := by
  refine ⟨QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr <|
    hM.comap_pow_smul_top_le (QuotSMulTop.map_injective_iff_comap_smul_top_le.mp hf.1) n,
    QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mpr ?_⟩
  have h := sup_pow_smul_top_eq_top (I := Ideal.span {r}) (P := LinearMap.range f) (by
    rw [ideal_span_singleton_smul]
    exact QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mp hf.2) n
  rwa [Ideal.span_singleton_pow, ideal_span_singleton_smul] at h

/-- If {lean}`r` is regular on {lean}`M` and {lean}`f` is injective modulo {lean}`r`, then
$`f(x) \in \bigcap_n r^n M` forces $`x \in \bigcap_n r^n N`. -/
theorem comap_iInf_pow_smul_top_le (hf : Injective (QuotSMulTop.map r f)) :
    (⨅ n : ℕ, (r ^ n • ⊤ : Submodule R M)).comap f ≤ ⨅ n : ℕ, r ^ n • ⊤ := by
  rw [comap_iInf]
  exact iInf_mono <|
    hM.comap_pow_smul_top_le (QuotSMulTop.map_injective_iff_comap_smul_top_le.mp hf)

/-- *What the lattice of lifts misses.* If {lean}`r` is regular on {lean}`M` and {lean}`f` is
bijective modulo {lean}`r`, then multiplication by {lean}`r` is bijective on
$`M / (\operatorname{range} f + \bigcap_n r^n M)`. -/
theorem bijective_smul_quotient_range_sup_iInf (hf : Bijective (QuotSMulTop.map r f)) :
    Bijective fun x : M ⧸ (LinearMap.range f ⊔ ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R M)) ↦ r • x := by
  refine ⟨(isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mpr fun x hx ↦ ?_, ?_⟩
  · -- Write `r • x = f a + d`; then `f a ∈ r M`, so `a = r • a'`, and `d = r • d'` with `d' ∈ D`.
    obtain ⟨_, ⟨a, rfl⟩, d, hd, had⟩ := mem_sup.mp hx
    have hfa : f a ∈ (r • ⊤ : Submodule R M) := by
      have hd1 : d ∈ (r • ⊤ : Submodule R M) := by
        simpa using (Submodule.mem_iInf _).mp hd 1
      rw [show f a = r • x - d by rw [← had, add_sub_cancel_right]]
      exact sub_mem (smul_mem_pointwise_smul _ _ _ trivial) hd1
    obtain ⟨a', -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp <|
      (QuotSMulTop.map_injective_iff_comap_smul_top_le.mp hf.1) hfa
    obtain ⟨d', hd', rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp
      (hM.smul_iInf_pow_smul_top.ge hd)
    have hx' : x = f a' + d' := hM (by beta_reduce; rw [smul_add, ← map_smul, had])
    exact hx' ▸ add_mem_sup (LinearMap.mem_range_self f a') hd'
  · -- Every class is `r` times a class, since `range f + r M = M`.
    exact surjective_smul_quotient_of_sup_smul_top_eq_top
      (QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mp hf.2) le_sup_left

end IsSMulRegular

namespace QuotSMulTop

variable {S N : Type*} [CommRing S] [AddCommGroup N] [Module S N]

/-- For an ideal {lean}`I` of {lean}`S`, the map $`N / I N \to (N / y N) / I (N / y N)` has kernel
$`y (N / I N)`: both are $`N / (I N + y N)`. -/
theorem ker_mapQ_mkQ (I : Ideal S) (y : S) :
    LinearMap.ker (Submodule.mapQ (I • ⊤ : Submodule S N) _ (y • ⊤ : Submodule S N).mkQ
      (Submodule.smul_top_le_comap_smul_top I _)) =
      (y • ⊤ : Submodule S (N ⧸ (I • ⊤ : Submodule S N))) := by
  rw [Submodule.ker_mapQ, Submodule.comap_smul_top_of_surjective _ _ (Submodule.mkQ_surjective _),
    Submodule.ker_mkQ, Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq,
    Submodule.map_pointwise_smul, Submodule.map_top, Submodule.range_mkQ]

/-- The map $`N / I N \to (N / y N) / I (N / y N)` is surjective. -/
theorem mapQ_mkQ_surjective (I : Ideal S) (y : S) :
    Surjective (Submodule.mapQ (I • ⊤ : Submodule S N) _ (y • ⊤ : Submodule S N).mkQ
      (Submodule.smul_top_le_comap_smul_top I _)) := by
  intro q
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk n, rfl⟩

end QuotSMulTop

namespace QuotSMulTop

variable {R : Type*} [CommRing R]

/-- Reducing $`R / (s)` modulo {lean}`r` is reducing $`R / (r)` modulo {lean}`s`: both are
$`R / (r, s)`. -/
noncomputable def quotSpanSingletonComm (r s : R) :
    QuotSMulTop r (R ⧸ Ideal.span {s}) ≃ₗ[R] QuotSMulTop s (R ⧸ Ideal.span {r}) :=
  equivQuotTensor r _ ≪≫ₗ TensorProduct.comm R _ _ ≪≫ₗ (equivQuotTensor s _).symm

/-- {name}`quotSpanSingletonComm` sends the class of {lean}`x` to the class of {lean}`x`. -/
@[simp]
theorem quotSpanSingletonComm_mk_mk (r s x : R) :
    quotSpanSingletonComm r s (Submodule.Quotient.mk (Ideal.Quotient.mk _ x)) =
      Submodule.Quotient.mk (Ideal.Quotient.mk _ x) := by
  simp [quotSpanSingletonComm, equivQuotTensor, LinearEquiv.symm_apply_eq, Algebra.smul_def]

variable {A N : Type*} [CommRing A] [Algebra R A] [AddCommGroup N] [Module A N] [Module R N]
  [IsScalarTower R A N]

/-- Reducing an {lean}`A`-module {lean}`N` modulo the image of $`r : R` in {lean}`A` is reducing the
underlying {lean}`R`-module modulo {lean}`r`. -/
noncomputable def restrictScalarsEquiv (r : R) :
    QuotSMulTop (algebraMap R A r) N ≃ₗ[R] QuotSMulTop r N :=
  (Submodule.Quotient.restrictScalarsEquiv R _).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _
      (by rw [element_smul_restrictScalars, Submodule.restrictScalars_top])

/-- {name}`restrictScalarsEquiv` sends the class of {lean}`x` to the class of {lean}`x`. -/
@[simp]
theorem restrictScalarsEquiv_mk (r : R) (x : N) :
    restrictScalarsEquiv (A := A) r (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by
  simp [restrictScalarsEquiv]

/-- *The reduction of a finite free module.* A finite free {lean}`R`-module {lean}`M` reduces modulo
{lean}`r` to $`(R / (r))^{\operatorname{finrank}(R, M)}`, so $`M / r M` has
{lean}`Nat.card (R ⧸ Ideal.span {r}) ^ Module.finrank R M` elements. -/
theorem natCard_eq_pow_finrank (r : R) (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] :
    Nat.card (QuotSMulTop r M) = Nat.card (R ⧸ Ideal.span {r}) ^ Module.finrank R M := by
  nontriviality R
  let b := Module.Free.chooseBasis R M
  let e := QuotSMulTop.congr r b.equivFun ≪≫ₗ equivQuotTensor r _ ≪≫ₗ
    TensorProduct.piScalarRight R R (R ⧸ Ideal.span {r}) _
  rw [Nat.card_congr e.toEquiv, Nat.card_fun, Module.finrank_eq_card_chooseBasisIndex,
    Nat.card_eq_fintype_card (α := Module.Free.ChooseBasisIndex R M)]

end QuotSMulTop

namespace TauCeti

/-- *The reduction of a finite free algebra.* If an {lean}`R`-algebra {lean}`S` is free of finite
rank as an {lean}`R`-module, then the quotient of {lean}`S` by the image of $`r : R` has
{lean}`Nat.card (R ⧸ Ideal.span {r}) ^ Module.finrank R S` elements. -/
theorem natCard_quotient_span_singleton_algebraMap {R : Type*} [CommRing R] (r : R) (S : Type*)
    [CommRing S] [Algebra R S] [Module.Free R S] [Module.Finite R S] :
    Nat.card (S ⧸ Ideal.span {algebraMap R S r}) =
      Nat.card (R ⧸ Ideal.span {r}) ^ Module.finrank R S := by
  have h : Ideal.span {algebraMap R S r} = (Ideal.span {r}).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [h, Ideal.card_quotient_map_algebraMap,
    Nat.card_congr (QuotSMulTop.quotSpanSingletonSMulTopEquiv r S).toEquiv,
    QuotSMulTop.natCard_eq_pow_finrank]

end TauCeti

/-- In a domain, if the prime {lean}`π` does not divide {lean}`r`, then {lean}`r` is regular on
$`R / (\pi^m)`: $`\pi^m \mid r x` forces $`\pi^m \mid x`. -/
theorem Prime.isSMulRegular_quotient_span_pow {R : Type*} [CommRing R] [IsDomain R] {π r : R}
    (hπ : Prime π) (hr : ¬π ∣ r) (m : ℕ) : IsSMulRegular (R ⧸ Ideal.span {π ^ m}) r :=
  (isSMulRegular_quotient_iff_mem_of_smul_mem _ r).2 fun x hx ↦ by
    rw [smul_eq_mul, Ideal.mem_span_singleton] at hx
    exact Ideal.mem_span_singleton.2 (hπ.pow_dvd_of_dvd_mul_left m hr hx)

namespace Ideal

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Regularity of a scalar on $`M / I \cdot M` depends only on its class modulo {lean}`I`. -/
theorem isSMulRegular_quotient_smul_top_congr (I : Ideal R) {a b : R} (hab : a - b ∈ I) :
    IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) a ↔
      IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) b := by
  simp only [isSMulRegular_quotient_iff_mem_of_smul_mem]
  refine forall_congr' fun x ↦ imp_congr_left ?_
  have hx : (a - b) • x ∈ I • (⊤ : Submodule R M) :=
    Submodule.smul_mem_smul hab (Submodule.mem_top (x := x))
  exact ⟨fun hax ↦ by simpa [sub_smul] using (I • (⊤ : Submodule R M)).sub_mem hax hx,
    fun hbx ↦ by simpa [sub_smul] using (I • (⊤ : Submodule R M)).add_mem hx hbx⟩

/-- Regularity of scalars on $`M / I \cdot M` is preserved when they agree modulo {lean}`I` up to
unit factors: if {lean}`u₁` and {lean}`u₂` are units in {lean}`R` and
$`u_1 \cdot a - u_2 \cdot b \in I`, then {lean}`a` is regular on $`M / I \cdot M` if and only if
{lean}`b` is. -/
theorem isSMulRegular_quotient_smul_top_iff_of_mul_sub_mem (I : Ideal R) {a b u₁ u₂ : R}
    (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂) (hab : u₁ * a - u₂ * b ∈ I) :
    IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) a ↔
      IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) b := by
  rw [← (hu₁.isSMulRegular (M ⧸ (I • ⊤ : Submodule R M))).mul_iff_right,
    I.isSMulRegular_quotient_smul_top_congr hab,
    (hu₂.isSMulRegular (M ⧸ (I • ⊤ : Submodule R M))).mul_iff_right]

/-- If $`a \in I \sqcup (b)` and {lean}`a` is regular on $`M / I \cdot M`, then so is {lean}`b`. -/
theorem isSMulRegular_quotient_smul_top_of_mem_sup_span_singleton (I : Ideal R) {a b : R}
    (hab : a ∈ I ⊔ Ideal.span {b}) (ha : IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) a) :
    IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) b := by
  obtain ⟨i, hi, c, hc, rfl⟩ := Submodule.mem_sup.mp hab
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hc
  -- `i + y b` acts on `M ⧸ I • M` as `y b`
  exact ((I.isSMulRegular_quotient_smul_top_congr (b := y * b) (by simpa using hi)).mp ha).of_mul

/-- A scalar that is a unit modulo {lean}`I` is regular on $`M / I \cdot M`. -/
theorem isSMulRegular_quotient_smul_top_of_isUnit_mk (I : Ideal R) [I.IsTwoSided] {a : R}
    (ha : IsUnit (Ideal.Quotient.mk I a)) : IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) a := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective ha.unit⁻¹.val
  have hmem : y * a - 1 ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul, hy, map_one, IsUnit.val_inv_mul]
  exact ((I.isSMulRegular_quotient_smul_top_congr hmem).mpr (IsSMulRegular.one _)).of_mul

end Ring

end Ideal

/-- Quotienting by $`I \cdot \top` detects whether $`(I \sqcup J) \cdot \top = \top`. -/
theorem Submodule.sup_smul_top_eq_top_iff {R : Type*} [Ring R] (M : Type*)
    [AddCommGroup M] [Module R M] (I J : Ideal R) :
    (I ⊔ J) • (⊤ : Submodule R M) = ⊤ ↔
      J • (⊤ : Submodule R (M ⧸ (I • ⊤ : Submodule R M))) = ⊤ := by
  simpa only [Submodule.sup_smul, Submodule.map_smul'', Submodule.map_top,
    Submodule.range_mkQ] using
    (Submodule.map_mkQ_eq_top (I • (⊤ : Submodule R M)) (J • ⊤)).symm
