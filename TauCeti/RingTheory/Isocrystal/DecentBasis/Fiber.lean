/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import TauCeti.LinearAlgebra.Basis.RangeSpan
public import TauCeti.RingTheory.Isocrystal.DecentBasis
public import TauCeti.RingTheory.Isocrystal.StandardBlock
import scripts.DocRoles

set_option doc.verso true

/-!
# The decent fibre of a semilinear map

Let $`L` be a field with a ring endomorphism $`\sigma`, let $`\pi \in L`, and let $`\Phi : N \to N`
be a $`\sigma`-semilinear map of $`L`-vector spaces. Let $`K` be a commutative ring with an algebra
map to $`L` and a compatible action on $`N`. For $`r : \mathbb{N}`, the _decent fibre_
$`\operatorname{decentFiber}_K(\Phi, \pi, r)` is the $`K`-span of the vectors $`x` with
$`\Phi^r x = \pi^c \cdot x` for some integer $`c`.

In the motivating case $`L` is the completion of the maximal unramified extension of
$`\mathbb{Q}_p`, $`\sigma` is its arithmetic Frobenius, $`\pi = p`, and $`K = \mathbb{Q}_{p^r}` is
the unramified extension of degree $`r`, the subfield of $`L` fixed by $`\sigma^r`. For an
isocrystal $`N` whose slopes have denominators dividing $`r`, a vector with
$`\Phi^r x = p^c \cdot x` lies in the part of $`N` of slope $`c / r`, and the decent fibre is the
$`\mathbb{Q}_{p^r}`-vector space
$`\omega_r(N) = \bigoplus_\lambda \{x \in N_\lambda \mid \Phi^r x = p^{r \lambda} \cdot x\}` of
Chen. Chen's invariant-line criterion describes the crystalline monodromy group of an admissible
pair $`(b, \mu)` with $`b` decent as the common stabilizer of certain lines in the decent fibres of
the representations of the group.

The normalization by $`\pi^c` matters: for the rank-one isocrystal $`\Phi = p \sigma` no nonzero
vector satisfies $`\Phi^r x = x`, while the decent fibre is the line $`\mathbb{Q}_{p^r}`.

The main result is the scalar extension isomorphism for a _decent basis_, an $`L`-basis $`e` of $`N`
with $`\Phi^r(e_i) = \pi^{a_i} \cdot e_i`. If $`\sigma` preserves a valuation $`v` with
$`v \pi \ne 1` and every element of $`L` fixed by $`\sigma^r` comes from $`K`, then $`e` is a
$`K`-basis of the decent fibre, so $`L \otimes_K \operatorname{decentFiber}_K(\Phi, \pi, r) \to N`
is an isomorphism. For $`N = V \otimes L` with Frobenius $`\rho(b) \sigma` and $`b` decent of period
$`r`, a basis of $`V \otimes \mathbb{Q}_{p^r}` of eigenvectors of the Newton cocharacter is such a
basis, and the result identifies the decent fibre with $`V \otimes \mathbb{Q}_{p^r}`.

## Main definitions

* $`\operatorname{decentFiber}_K(\Phi, \pi, r)`: the $`K`-span of the vectors $`x` with
  $`\Phi^r x = \pi^c \cdot x`.
* {forward}`LinearMap.decentFiberBasis`: for a decent basis $`e` of $`N`, the $`K`-basis of the
  decent fibre with the same vectors.

## Main results

* {forward}`LinearMap.mem_decentFiber_of_iterate_eq`, {forward}`LinearMap.decentFiber_le_iff`:
  introduction and elimination for the decent fibre.
* {forward}`LinearMap.map_decentFiber_le`: a Frobenius-equivariant linear map sends decent fibres
  into decent fibres.
* {forward}`LinearMap.mapsTo_decentFiber`: if $`\sigma` fixes $`\pi` and preserves the scalars from
  $`K`, the decent fibre is stable under $`\Phi`.
* {forward}`LinearMap.decentFiber_eq_span_range`: the decent fibre is the $`K`-span of a decent
  basis.
* {forward}`LinearMap.isBaseChange_decentFiber_subtype`: the inclusion of the decent fibre into $`N`
  is a base change from $`K` to $`L`, that is,
  $`L \otimes_K \operatorname{decentFiber}_K(\Phi, \pi, r) \simeq N`.
* {forward}`LinearMap.finrank_decentFiber`: the decent fibre has $`K`-dimension $`\dim_L N`.
* {forward}`TauCeti.finrank_decentFiber_standardBlockFrobenius`: for the standard block $`D(s, r)`
  and a multiple $`n` of $`r`, the decent fibre of period $`n` has dimension $`r`.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.1 and Définition 3.3.1.
* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig
  varieties*, arXiv:2208.07195v3, §5.1.
-/

public section

open Module

namespace LinearMap

variable {L N N' : Type*} [Field L] [AddCommGroup N] [Module L N] [AddCommGroup N'] [Module L N']
  {σ : L →+* L} (K : Type*) [CommRing K] [Module K N]

/-- The *decent fibre* of a {lean}`σ`-semilinear map {lean}`Φ` with respect to {lean}`π` and a
period {lean}`r`: the {lean}`K`-span of the vectors $`x` with $`\Phi^r x = \pi^c \cdot x` for some
integer $`c`. When {lean}`K` is the subfield of {lean}`L` fixed by $`\sigma^r` and {lean}`Φ` is the
Frobenius of an isocrystal whose slopes have denominators dividing {lean}`r`, it is the fibre
$`\omega_r` of Chen. -/
def decentFiber (Φ : N →ₛₗ[σ] N) (π : L) (r : ℕ) : Submodule K N :=
  Submodule.span K {x | ∃ c : ℤ, Φ^[r] x = π ^ c • x}

variable {K} {Φ : N →ₛₗ[σ] N} {Φ' : N' →ₛₗ[σ] N'} {π : L} {r : ℕ}

/-- Unfolds {name}`LinearMap.decentFiber`. -/
theorem decentFiber_def :
    Φ.decentFiber K π r = Submodule.span K {x | ∃ c : ℤ, Φ^[r] x = π ^ c • x} :=
  (rfl)

/-- A vector with $`\Phi^r x = \pi^c \cdot x` lies in the decent fibre. -/
theorem mem_decentFiber_of_iterate_eq {x : N} {c : ℤ} (hx : Φ^[r] x = π ^ c • x) :
    x ∈ Φ.decentFiber K π r :=
  Submodule.subset_span ⟨c, hx⟩

/-- The decent fibre is the smallest {lean}`K`-submodule containing every vector $`x` with
$`\Phi^r x = \pi^c \cdot x`. -/
theorem decentFiber_le_iff {W : Submodule K N} :
    Φ.decentFiber K π r ≤ W ↔ ∀ x (c : ℤ), Φ^[r] x = π ^ c • x → x ∈ W := by
  simp only [decentFiber, Submodule.span_le, Set.subset_def, Set.mem_ofPred_eq,
    SetLike.mem_coe, forall_exists_index]

variable [Algebra K L] [IsScalarTower K L N] [Module K N'] [IsScalarTower K L N']

/-- An {lean}`L`-linear map intertwining the semilinear maps {lean}`Φ` and {lean}`Φ'` sends the
decent fibre of {lean}`Φ` into the decent fibre of {lean}`Φ'`. -/
theorem map_decentFiber_le (f : N →ₗ[L] N') (hf : ∀ x, f (Φ x) = Φ' (f x)) :
    (Φ.decentFiber K π r).map (f.restrictScalars K) ≤ Φ'.decentFiber K π r := by
  rw [Submodule.map_le_iff_le_comap, decentFiber_le_iff]
  intro x c hx
  refine mem_decentFiber_of_iterate_eq (c := c) ?_
  rw [coe_restrictScalars, ← (Function.Semiconj.iterate_right hf r) x, hx, map_smul]

/-- If {lean}`σ` fixes {lean}`π` and sends the scalars coming from {lean}`K` to scalars coming from
{lean}`K`, then {lean}`Φ` maps the decent fibre into itself. For $`N = V \otimes L` with Frobenius
$`\rho(b) \sigma` and $`K = \mathbb{Q}_{p^r}`, this is the stability of
$`V \otimes \mathbb{Q}_{p^r}` under $`\rho(b) \sigma`. -/
theorem mapsTo_decentFiber (hσπ : σ π = π)
    (hσK : ∀ k : K, σ (algebraMap K L k) ∈ Set.range (algebraMap K L)) :
    Set.MapsTo Φ (Φ.decentFiber K π r) (Φ.decentFiber K π r) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, hc⟩ := hy
    refine mem_decentFiber_of_iterate_eq (c := c) ?_
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hc, map_smulₛₗ, map_zpow₀,
      hσπ]
  | zero => simp
  | add y z _ _ hy hz => simpa using add_mem hy hz
  | smul k y _ hy =>
    obtain ⟨k', hk'⟩ := hσK k
    rw [← algebraMap_smul L k y, map_smulₛₗ, ← hk', algebraMap_smul]
    exact Submodule.smul_mem _ k' hy

section DecentBasis

/-! ### The decent fibre of a decent basis -/

variable {ι : Type*} [Finite ι] {e : Basis ι L N} {a : ι → ℤ} {Γ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- If {lean}`σ` preserves a valuation {lean}`v` with {lean}`v π ≠ 1` and every element of {lean}`L`
fixed by $`\sigma^r` comes from {lean}`K`, then the decent fibre of {lean}`Φ` is the {lean}`K`-span
of any basis {lean}`e` with $`\Phi^r(e_i) = \pi^{a_i} \cdot e_i`. -/
theorem decentFiber_eq_span_range (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    Φ.decentFiber K π r = Submodule.span K (Set.range e) := by
  refine le_antisymm (decentFiber_le_iff.2 fun x c hx ↦ ?_)
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦ mem_decentFiber_of_iterate_eq (he i)))
  -- Each coordinate of `x` is either zero, at a basis vector of the wrong exponent, or fixed by
  -- `σ ^ r`, hence a scalar from `K`.
  refine (e.mem_span_range_iff_forall_repr_mem x).2 fun i ↦ ?_
  by_cases hi : a i = c
  · refine hK _ (mul_left_cancel₀ (zpow_ne_zero c hπ) ?_).symm
    have h := repr_iterate he x i
    rwa [hx, map_smul, smul_apply, smul_eq_mul, hi, mul_comm (σ^[r] _)] at h
  · exact ⟨0, by rw [map_zero, repr_eq_zero_of_iterate_eq hv hπ hvπ he hx hi]⟩

/-- *Scalar extension of the decent fibre.* If {lean}`N` has a basis {lean}`e` with
$`\Phi^r(e_i) = \pi^{a_i} \cdot e_i`, {lean}`σ` preserves a valuation {lean}`v` with {lean}`v π ≠ 1`
and every element of {lean}`L` fixed by $`\sigma^r` comes from {lean}`K`, then the inclusion of the
decent fibre into {lean}`N` is a base change from {lean}`K` to {lean}`L`: the natural map
$`L \otimes_K \operatorname{decentFiber}_K(\Phi, \pi, r) \to N` is an isomorphism. -/
theorem isBaseChange_decentFiber_subtype (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0)
    (hvπ : v π ≠ 1) (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    IsBaseChange L (Φ.decentFiber K π r).subtype := by
  rw [decentFiber_eq_span_range hv hπ hvπ hK he]
  exact e.isBaseChange_span

variable [FaithfulSMul K L]

/-- For a basis {lean}`e` of {lean}`N` with $`\Phi^r(e_i) = \pi^{a_i} \cdot e_i`, the
{lean}`K`-basis of the decent fibre with the same vectors, when {lean}`σ` preserves a valuation
{lean}`v` with {lean}`v π ≠ 1` and every element of {lean}`L` fixed by $`\sigma^r` comes from
{lean}`K`. -/
noncomputable def decentFiberBasis (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) : Basis ι K (Φ.decentFiber K π r) :=
  (Basis.span (e.linearIndependent.restrict_scalars' K)).map
    (LinearEquiv.ofEq _ _ (decentFiber_eq_span_range hv hπ hvπ hK he).symm)

@[simp]
theorem coe_decentFiberBasis (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (i : ι) :
    (decentFiberBasis hv hπ hvπ hK he i : N) = e i := by
  simp [decentFiberBasis]

/-- If {lean}`N` has a basis {lean}`e` with $`\Phi^r(e_i) = \pi^{a_i} \cdot e_i`, {lean}`σ`
preserves a valuation {lean}`v` with {lean}`v π ≠ 1` and every element of {lean}`L` fixed by
$`\sigma^r` comes from {lean}`K`, then the {lean}`K`-dimension of the decent fibre is the
{lean}`L`-dimension of {lean}`N`. -/
theorem finrank_decentFiber (hv : ∀ x, v (σ x) = v x) (hπ : π ≠ 0) (hvπ : v π ≠ 1)
    (hK : ∀ x, σ^[r] x = x → x ∈ Set.range (algebraMap K L))
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) :
    finrank K (Φ.decentFiber K π r) = finrank L N := by
  have := (algebraMap K L).domain_nontrivial
  rw [finrank_eq_nat_card_basis (decentFiberBasis hv hπ hvπ hK he), finrank_eq_nat_card_basis e]

end DecentBasis

end LinearMap

namespace TauCeti

variable {L : Type*} [Field L] {σ : L ≃+* L} {π : L} (K : Type*) [CommRing K] [Algebra K L]
  [FaithfulSMul K L] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- If {lean}`σ` fixes {lean}`π` and preserves a valuation {lean}`v` with {lean}`v π ≠ 1`, and every
element of {lean}`L` fixed by $`\sigma^n` comes from {lean}`K`, then for every multiple {lean}`n` of
{lean}`r` the decent fibre of period {lean}`n` of the standard block $`D(s, r)` has
{lean}`K`-dimension {lean}`r`. For instance the block $`D(1, 2)` of slope $`1 / 2` has a decent
fibre of dimension $`2` over $`\mathbb{Q}_{p^2}` at period $`2`. -/
theorem finrank_decentFiber_standardBlockFrobenius (hσπ : σ π = π) (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) {n : ℕ} (hK : ∀ x, σ^[n] x = x → x ∈ Set.range (algebraMap K L))
    (s : ℤ) {r : ℕ} (hrn : r ∣ n) :
    finrank K ((standardBlockFrobenius σ π s r).decentFiber K π n) = r := by
  rw [LinearMap.finrank_decentFiber (e := Pi.basisFun L (Fin r)) (a := fun _ ↦ s * (n / r : ℕ))
    hv hπ hvπ hK fun i ↦ by
      rw [Pi.basisFun_apply, standardBlockFrobenius_iterate_single_of_dvd hσπ hrn],
    finrank_fin_fun]

end TauCeti
