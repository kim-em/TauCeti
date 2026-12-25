/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Order.Filter.Basic
import Mathlib.Data.Finsupp.Indicator
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Filter.Finite
import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.LinearAlgebra.Finsupp.SupportMinimal
import scripts.DocRoles

set_option doc.verso true

/-!
# Closure of submodules spanned by vectors fixed by semilinear maps

Let $`\rho g` ($`g : G`) be ring endomorphisms of a commutative ring $`B` without zero divisors, and
fix a filter $`F` on $`G`. Assuming every $`F`-invariant fraction $`b / c` of $`B` satisfies
$`c \mid b`:

* {forward}`TauCeti.exists_smul_eq_of_eventually_mapRange_eq`: an $`F`-invariant ratio $`w / b` in
  $`\iota \to_0 B` factors as $`b \cdot a = w` with
  $`\operatorname{support}(a) \subseteq \operatorname{support}(w)`.
* {forward}`TauCeti.exists_smul_eq_and_eventually_mapRange_eq`: moreover $`a` is $`F`-fixed, when
  $`\rho g b \ne 0` for $`F`-almost all $`g`.
* {forward}`TauCeti.le_of_fixed_mem_of_saturated`: a saturated, $`F`-stable submodule of
  $`\iota \to_0 B` is contained in any submodule holding all its $`F`-fixed elements.
* {forward}`TauCeti.span_fixed_eq_top_of_retraction`: closure of "spanned by $`F`-fixed vectors"
  under retractions into finite products of torsion-free $`B`-modules.

## References

* O. Brinon and B. Conrad, _CMI Summer School notes on p-adic Hodge theory_ (2009), ch. 5.
* J.-M. Fontaine, _Représentations p-adiques semi-stables_, Astérisque 223 (1994), 113–184.
* Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache-2.0 license),
  [Lib/PadicHodge/Crystalline/Regularity.lean][Regularity]
  ([New.Period.fontaine\_regularity][Regularity-157], the
  source's version of {forward}`TauCeti.le_of_fixed_mem_of_saturated`, the source's lemma on
  admissibility under retractions).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Regularity]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Regularity.lean
[Regularity-157]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/Crystalline/Regularity.lean#L157
-/

public section

open Module Submodule

namespace TauCeti

section Divisible

variable {G B ι : Type*} [CommSemiring B] {ρ : G → B →+* B} {F : Filter G}

/-- Assuming every {lean}`F`-invariant fraction $`x / y` ($`y \ne 0`) of {lean}`B` satisfies
$`y \mid x` ({lean}`hfrac`), if {lean}`w : ι →₀ B` and $`b \ne 0` satisfy
$`b \cdot \operatorname{mapRange}(\rho(g), w) = \rho(g, b) \cdot w` for {lean}`F`-almost all $`g`,
then $`b \cdot a = w` for some $`a` in {lean}`ι →₀ B` with
$`\operatorname{support}(a) \subseteq \operatorname{support}(w)`. -/
theorem exists_smul_eq_of_eventually_mapRange_eq
    (hfrac : ∀ ⦃x y : B⦄, y ≠ 0 → (∀ᶠ g in F, ρ g x * y = x * ρ g y) → y ∣ x)
    {b : B} (w : ι →₀ B) (hb : b ≠ 0)
    (hratio : ∀ᶠ g in F, b • Finsupp.mapRange (ρ g) (map_zero _) w = ρ g b • w) :
    ∃ a : ι →₀ B, b • a = w ∧ a.support ⊆ w.support := by
  classical
  have hdvd (i : ι) : b ∣ w i := hfrac hb <| hratio.mono fun g hg ↦ by
    have hgi := DFunLike.congr_fun hg i
    simp only [smul_apply, Finsupp.mapRange_apply, smul_eq_mul] at hgi
    rw [mul_comm (ρ g (w i)), hgi, mul_comm]
  choose c hc using hdvd
  let a : ι →₀ B := Finsupp.indicator w.support fun i _ ↦ c i
  refine ⟨a, Finsupp.ext fun i ↦ ?_, Finsupp.support_indicator_subset _ _⟩
  by_cases hi : i ∈ w.support
  · simp only [a, smul_apply, Finsupp.indicator_of_mem hi, smul_eq_mul, ← hc i]
  · simp only [a, smul_apply, Finsupp.indicator_of_notMem hi, smul_eq_mul,
      mul_zero, Finsupp.notMem_support_iff.mp hi]

end Divisible

section Saturated

variable {G B ι : Type*} [CommRing B] [IsCancelMulZero B] {ρ : G → B →+* B} {F : Filter G}

/-- *Fixed fractions lie in {lean}`B`.* Assume that every {lean}`F`-invariant fraction $`x / y`
($`y \ne 0`) of {lean}`B` satisfies $`y \mid x` ({lean}`hfrac`), and that $`\rho g b \ne 0` for
{lean}`F`-almost all $`g` ({lean}`hρb`, which holds when the $`\rho g` are injective). If
{lean}`w : ι →₀ B` and $`b \ne 0` satisfy
$`b \cdot \operatorname{mapRange}(\rho(g), w) = \rho(g, b) \cdot w` for {lean}`F`-almost all $`g`,
then $`w = b \cdot a` for some $`a` in {lean}`ι →₀ B` with
$`\operatorname{support}(a) \subseteq \operatorname{support}(w)` that is fixed by
$`\operatorname{mapRange}(\rho(g))` for {lean}`F`-almost all $`g`. -/
theorem exists_smul_eq_and_eventually_mapRange_eq
    (hfrac : ∀ ⦃x y : B⦄, y ≠ 0 → (∀ᶠ g in F, ρ g x * y = x * ρ g y) → y ∣ x)
    {b : B} (w : ι →₀ B) (hb : b ≠ 0) (hρb : ∀ᶠ g in F, ρ g b ≠ 0)
    (hratio : ∀ᶠ g in F, b • Finsupp.mapRange (ρ g) (map_zero _) w = ρ g b • w) :
    ∃ a : ι →₀ B, b • a = w ∧ a.support ⊆ w.support ∧
      ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) a = a := by
  obtain ⟨a, rfl, hasupp⟩ := exists_smul_eq_of_eventually_mapRange_eq hfrac w hb hratio
  refine ⟨a, rfl, hasupp, (hratio.and hρb).mono fun g ⟨hg, hgb⟩ ↦ Finsupp.ext fun i ↦ ?_⟩
  -- Coordinatewise, `b * (ρ g b * ρ g (a i)) = b * (ρ g b * a i)`: cancel `b` and `ρ g b`.
  have hgi := DFunLike.congr_fun hg i
  simp only [smul_apply, Finsupp.mapRange_apply, smul_eq_mul, map_mul] at hgi
  rw [Finsupp.mapRange_apply]
  exact mul_left_cancel₀ hgb (mul_left_cancel₀ hb (hgi.trans (mul_left_comm _ _ _)))

/-- Assuming every {lean}`F`-invariant fraction $`b / c` ($`c \ne 0`) of {lean}`B` satisfies
$`c \mid b` ({lean}`hfrac`), if {lean}`W : Submodule B (ι →₀ B)` is saturated ($`b \cdot w \in W`
with $`b \ne 0` implies $`w \in W`) and {lean}`F`-stable under $`\operatorname{mapRange}(\rho(g))`,
then any submodule {lean}`W'` containing all {lean}`F`-fixed elements of {lean}`W` satisfies
$`W \le W'`. -/
theorem le_of_fixed_mem_of_saturated
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    {W W' : Submodule B (ι →₀ B)}
    (hsat : ∀ ⦃b : B⦄, b ≠ 0 → ∀ ⦃w : ι →₀ B⦄, b • w ∈ W → w ∈ W)
    (hstable : ∀ w ∈ W, ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) w ∈ W)
    (hfixed : ∀ w ∈ W, (∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) w = w) → w ∈ W') :
    W ≤ W' := by
  classical
  intro v hv
  -- Strong induction on the support size `#v.support`.
  induction hn : v.support.card using Nat.strong_induction_on generalizing v with
  | ind n ih =>
  by_cases hv0 : v = 0
  · exact hv0 ▸ W'.zero_mem
  -- Choose a support-minimal `u ∈ W` inside `v.support`.
  obtain ⟨u, hu, husupp⟩ := Submodule.exists_isSupportMinimal_support_subset hv hv0
  obtain ⟨k, hku⟩ := hu.support_nonempty
  have hk : u k ≠ 0 := Finsupp.mem_support_iff.mp hku
  -- By support minimality of `u`, any `w ∈ W` supported in `u.support` is proportional to `u`.
  have hprop : ∀ w ∈ W, w.support ⊆ u.support → u k • w = w k • u := fun w hw hwsupp ↦ by
    have hdsupp : (u k • w - w k • u).support ⊆ u.support.erase k :=
      Finset.subset_erase.mpr ⟨Finsupp.support_sub.trans <| Finset.union_subset
        (Finsupp.support_smul.trans hwsupp) Finsupp.support_smul, by simp [mul_comm]⟩
    exact sub_eq_zero.mp <| hu.eq_zero_of_support_ssubset
      (W.sub_mem (W.smul_mem _ hw) (W.smul_mem _ hu.mem))
      (hdsupp.trans_ssubset (Finset.erase_ssubset hku))
  -- Factor `u = u k • a` via `hfrac`; saturation gives `a ∈ W`, `a k = 1`, so `hprop` fixes `a`.
  have hratio : ∀ᶠ g in F, u k • Finsupp.mapRange (ρ g) (map_zero _) u = ρ g (u k) • u :=
    (hstable u hu.mem).mono fun g hg ↦ by
      simpa only [Finsupp.mapRange_apply] using hprop _ hg Finsupp.support_mapRange
  obtain ⟨a, hua, hasupp⟩ := exists_smul_eq_of_eventually_mapRange_eq hfrac u hk hratio
  have haW : a ∈ W := hsat hk (hua.symm ▸ hu.mem)
  have hak : a k = 1 := mul_left_cancel₀ hk (by
    simpa only [smul_apply, smul_eq_mul, mul_one] using DFunLike.congr_fun hua k)
  have hafix : ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) a = a :=
    (hstable a haW).mono fun g hg ↦ smul_right_injective (ι →₀ B) hk <| by
      have hga := hprop _ hg (Finsupp.support_mapRange.trans hasupp)
      simpa only [Finsupp.mapRange_apply, hak, map_one, one_smul, hua] using hga
  -- Subtracting `v k • a` cancels coordinate `k` inside `v.support`, so the IH applies.
  have hv'supp : (v - v k • a).support ⊆ v.support.erase k :=
    Finset.subset_erase.mpr ⟨Finsupp.support_sub.trans <| Finset.union_subset Finset.Subset.rfl
      (Finsupp.support_smul.trans (hasupp.trans husupp)), by simp [hak]⟩
  have hv'W' : v - v k • a ∈ W' :=
    ih _ ((Finset.card_le_card hv'supp).trans_lt (hn ▸ Finset.card_erase_lt_of_mem (husupp hku)))
      (W.sub_mem hv (W.smul_mem _ haW)) rfl
  simpa only [sub_add_cancel] using W'.add_mem hv'W' (W'.smul_mem (v k) (hfixed a haW hafix))

/-- *Closure under retractions into finite products.* Assuming every {lean}`F`-invariant fraction
$`b / c` ($`c \ne 0`) of {lean}`B` satisfies $`c \mid b` ({lean}`hfrac`), if finitely many
torsion-free {lean}`B`-modules $`M(i)` are spanned by their {lean}`F`-fixed vectors and
{lean}`(Φ : ∀ i, W →ₗ[B] M i)` are {lean}`F`-eventually equivariant maps whose product
{lean}`LinearMap.pi Φ` has a {lean}`B`-linear left inverse {lean}`Ψ`, then {lean}`W` is spanned by
its {lean}`F`-fixed vectors. -/
theorem span_fixed_eq_top_of_retraction {W κ : Type*} [Finite κ]
    [AddCommGroup W] [Module B W] {σ : (g : G) → W →ₛₗ[ρ g] W}
    {M : κ → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module B (M i)] [∀ i, IsTorsionFree B (M i)]
    {τ : ∀ i, (g : G) → M i →ₛₗ[ρ g] M i}
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in F, ρ g b * c = b * ρ g c) → c ∣ b)
    (hM : ∀ i, span B {x : M i | ∀ᶠ g in F, τ i g x = x} = ⊤)
    (Φ : ∀ i, W →ₗ[B] M i) (hΦ : ∀ i x, ∀ᶠ g in F, Φ i (σ g x) = τ i g (Φ i x))
    (Ψ : (∀ i, M i) →ₗ[B] W) (hΨ : Function.LeftInverse Ψ (LinearMap.pi Φ)) :
    span B {x : W | ∀ᶠ g in F, σ g x = x} = ⊤ := by
  cases nonempty_fintype κ
  -- Pick `F`-fixed bases for each `M i` and embed `W` into coordinate space `(Σ i, s i) →₀ B`.
  choose s b hb using fun i ↦ exists_basis_forall_eventually_apply_eq hfrac (hM i)
  let e : Basis (Σ i : κ, s i) B (∀ i, M i) := Pi.basis b
  let Θ : W →ₗ[B] (Σ i : κ, s i) →₀ B := e.repr.toLinearMap ∘ₗ LinearMap.pi Φ
  have hΘ_inj : Function.Injective Θ := e.repr.injective.comp hΨ.injective
  have hΘ_smul (x : W) : ∀ᶠ g in F, Θ (σ g x) = Finsupp.mapRange (ρ g) (map_zero _) (Θ x) := by
    have hrepr : ∀ᶠ g in F, ∀ i,
        (b i).repr (τ i g (Φ i x)) = Finsupp.mapRange (ρ g) (map_zero _) ((b i).repr (Φ i x)) :=
      Filter.eventually_all.mpr fun i ↦ (b i).eventually_repr_apply_eq_mapRange (hb i) (Φ i x)
    filter_upwards [Filter.eventually_all.mpr fun i ↦ hΦ i x, hrepr] with g hgΦ hgr
    ext ⟨i, j⟩
    simp only [Θ, e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.pi_apply,
      Pi.basis_repr, Finsupp.mapRange_apply, hgΦ i]
    exact DFunLike.congr_fun (hgr i) j
  -- Reduce to `le_of_fixed_mem_of_saturated` on `LinearMap.range Θ = Submodule.map Θ ⊤`.
  have hstable : ∀ y ∈ LinearMap.range Θ,
      ∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) y ∈ LinearMap.range Θ := by
    rintro _ ⟨w, rfl⟩
    exact (hΘ_smul w).mono fun g hg ↦ ⟨σ g w, hg⟩
  have hfixed : ∀ y ∈ LinearMap.range Θ,
      (∀ᶠ g in F, Finsupp.mapRange (ρ g) (map_zero _) y = y) →
        y ∈ Submodule.map Θ (span B {x : W | ∀ᶠ g in F, σ g x = x}) := by
    rintro _ ⟨w, rfl⟩ hwf
    refine ⟨w, subset_span ?_, rfl⟩
    exact ((hΘ_smul w).and hwf).mono fun g ⟨hg, hgf⟩ ↦ hΘ_inj (hg.trans hgf)
  -- Saturation of `LinearMap.range Θ` via the retraction `Ψ`.
  have hsat : ∀ ⦃r : B⦄, r ≠ 0 → ∀ ⦃y : (Σ i, s i) →₀ B⦄,
      r • y ∈ LinearMap.range Θ → y ∈ LinearMap.range Θ := by
    rintro r hr y ⟨w, hw⟩
    let u : ∀ i, M i := e.repr.symm y
    have hbu : r • u = LinearMap.pi Φ w := e.repr.injective (by simpa [u, Θ] using hw.symm)
    have hΨu : r • LinearMap.pi Φ (Ψ u) = r • u := by
      calc r • LinearMap.pi Φ (Ψ u) = LinearMap.pi Φ (Ψ (r • u)) := by simp [map_smul]
        _ = LinearMap.pi Φ w := by rw [hbu, hΨ w]
        _ = r • u := hbu.symm
    exact ⟨Ψ u, e.repr.symm.injective (by simpa [Θ, u] using smul_right_injective _ hr hΨu)⟩
  refine top_unique ((Submodule.map_le_map_iff_of_injective hΘ_inj ⊤ _).mp ?_)
  rw [Submodule.map_top]
  exact le_of_fixed_mem_of_saturated hfrac hsat hstable hfixed

end Saturated

end TauCeti
