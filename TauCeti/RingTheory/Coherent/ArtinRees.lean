/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.Ideal.ArtinRees

import TauCeti.Algebra.Module.LocalizedModule.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Coherence from the Artin–Rees property and two charts

An ideal $`I` of a commutative ring $`R` has the _Artin–Rees property_ ({name}`Ideal.IsArtinRees`)
if for every inclusion $`M \subseteq N` of finitely generated $`R`-modules the $`I`-adic topology of
$`N` induces the $`I`-adic topology of $`M`. The property is weaker than noetherianity, and it
replaces noetherianity in coherence arguments for non-noetherian rings.

The main result is a criterion for coherence (Bhatt–Morrow–Scholze, Lemma 3.27): if $`f \in R` is a
nonzerodivisor such that $`(f)` has the Artin–Rees property, and both "charts" $`R[1/f]` and
$`R / (f)` are coherent, then $`R` is coherent ({forward}`TauCeti.IsCoherentRing.of_isArtinRees`).

## Main results

* {forward}`TauCeti.IsCoherentRing.of_isArtinRees`: a ring is coherent if, for a nonzerodivisor $`f`
  with the Artin–Rees property, $`R[1/f]` and $`R / (f)` are coherent.

## Implementation notes

To show that the kernel $`K` of $`g : R^m \to R` is finitely generated, coherence of $`R[1/f]` gives
a finitely generated $`K_0 \le K` such that $`K / K_0` is $`f`-power torsion, and coherence of the
$`R`-modules $`R / (f^c)` ({name}`Module.IsCoherent.quotient_span_singleton_pow`), with the
Artin–Rees property for $`\operatorname{range}(g) \subseteq R`, gives a finitely generated
$`K_1 \le K` with $`K \subseteq K_1 + f \cdot K`. The Artin–Rees property for
$`K_0 + K_1 \subseteq R^m` bounds the $`f`-power torsion of $`R^m / (K_0 + K_1)`, which forces
$`K = K_0 + K_1`.

## References

* B. Bhatt, M. Morrow and P. Scholze, _Integral $`p`-adic Hodge theory_,
  Publ. Math. IHÉS 128 (2018), §3.4, Lemma 3.27.
-/

public section

open Submodule

open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R]

namespace TauCeti

/-- If {lean}`f` is a nonzerodivisor of {lean}`R`, {lean}`K₂` is a finitely generated submodule of
$`R^m` such that every element of a submodule {lean}`K` has a multiple $`f^k \cdot x` in {lean}`K₂`
and is congruent modulo $`f \cdot K` to an element of {lean}`K₂`, and $`(f)` has the Artin–Rees
property, then $`K \le K_2`. -/
private theorem le_of_isArtinRees {m : ℕ} {f : R} (hf : f ∈ nonZeroDivisors R)
    (hAR : (Ideal.span {f}).IsArtinRees) {K K₂ : Submodule R (Fin m → R)} (hK₂ : K₂.FG)
    (hpow : ∀ x ∈ K, ∃ k : ℕ, f ^ k • x ∈ K₂) (hmod : ∀ x ∈ K, ∃ y ∈ K, x - f • y ∈ K₂) :
    K ≤ K₂ := by
  have hreg : IsSMulRegular (Fin m → R) f :=
    IsSMulRegular.pi fun _ ↦ isSMulRegular_iff_mem_nonZeroSMulDivisors.mpr hf.1
  -- The `f`-power torsion of `Rᵐ ⧸ K₂` is killed by `f ^ c`.
  obtain ⟨c, hc⟩ := hAR.exists_pow_smul_mem_of_pow_smul_mem hreg hK₂
  have hpowc (x : Fin m → R) (hx : x ∈ K) : f ^ c • x ∈ K₂ :=
    (hpow x hx).elim fun k hk ↦ hc x k hk
  -- Iterating `K ⊆ K₂ + f • K` gives `K ⊆ K₂ + f ^ j • K` for every `j`.
  have hiter (j : ℕ) (x : Fin m → R) (hx : x ∈ K) : ∃ y ∈ K, x - f ^ j • y ∈ K₂ := by
    induction j generalizing x with
    | zero => exact ⟨x, hx, by simp⟩
    | succ j ih =>
      obtain ⟨y, hy, hxy⟩ := ih x hx
      obtain ⟨y', hy', hyy'⟩ := hmod y hy
      refine ⟨y', hy', ?_⟩
      have : x - f ^ (j + 1) • y' = (x - f ^ j • y) + f ^ j • (y - f • y') := by
        rw [smul_sub, smul_smul, ← pow_succ]
        abel
      rw [this]
      exact K₂.add_mem hxy (K₂.smul_mem _ hyy')
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hiter c x hx
  simpa using K₂.add_mem hxy (hpowc y hy)

/-- If $`R[1/f]` is coherent, then for every $`g : R^m \to R` there is a finitely generated
$`K_0 \le \ker g` such that every element of $`\ker g` has a multiple $`f^k \cdot x` in $`K_0`. -/
private theorem exists_fg_le_ker_pow_smul_mem {f : R} (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away f S] [IsCoherentRing S] {m : ℕ} (g : (Fin m → R) →ₗ[R] R) :
    ∃ K₀ ≤ LinearMap.ker g, K₀.FG ∧ ∀ x ∈ LinearMap.ker g, ∃ k : ℕ, f ^ k • x ∈ K₀ := by
  let φ := TensorProduct.mk R S (Fin m → R) 1
  -- Localization commutes with kernels, and the localized kernel is finitely generated.
  have hloc : ((LinearMap.ker g).localized' S (Submonoid.powers f) φ).FG := by
    rw [LinearMap.localized'_ker_eq_ker_localizedMap S (Submonoid.powers f) φ
      (Algebra.linearMap R S) g]
    have : Module.IsCoherent S (S ⊗[R] (Fin m → R)) :=
      IsCoherentRing.isCoherent_of_finitePresentation
    exact Module.Finite.iff_fg.mp inferInstance
  obtain ⟨K₀, hK₀K, hK₀, hK₀eq⟩ :=
    ((LinearMap.ker g).localized'_fg_iff S (Submonoid.powers f) φ).mp hloc
  refine ⟨K₀, hK₀K, hK₀, fun x hx ↦ ?_⟩
  have hφx : φ x ∈ K₀.localized' S (Submonoid.powers f) φ := by
    rw [hK₀eq, map_mem_localized'_iff]
    exact ⟨1, by simpa using hx⟩
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (map_mem_localized'_iff S _ _ _ _).mp hφx
  exact ⟨k, hk⟩

/-- If {lean}`f` is a nonzerodivisor of {lean}`R` with the Artin–Rees property and $`R / (f)` is
coherent, then for every $`g : R^m \to R` there is a finitely generated $`K_1 \le \ker g` such that
every element of $`\ker g` is congruent modulo $`f \cdot \ker g` to an element of $`K_1`. -/
private theorem exists_fg_le_ker_sub_smul_mem {f : R} [IsCoherentRing (R ⧸ Ideal.span {f})]
    (hf : f ∈ nonZeroDivisors R) (hAR : (Ideal.span {f}).IsArtinRees) {m : ℕ}
    (g : (Fin m → R) →ₗ[R] R) :
    ∃ K₁ ≤ LinearMap.ker g, K₁.FG ∧
      ∀ x ∈ LinearMap.ker g, ∃ y ∈ LinearMap.ker g, x - f • y ∈ K₁ := by
  obtain ⟨c, hc⟩ := hAR.exists_pow_smul_eq_smul (Submodule.fg_range g)
  have : Module.IsCoherent R (R ⧸ Ideal.span {f}) :=
    (Ideal.Quotient.isCoherent_iff (Submodule.fg_span_singleton f)).mp inferInstance
  have := Module.IsCoherent.quotient_span_singleton_pow hf c
  -- The kernel `J` of `Rᵐ → R ⧸ (f ^ c)` is finitely generated, and for every `t ∈ J` we have
  -- `g t ∈ range g ∩ (f ^ c) ⊆ f • range g`.
  let J := LinearMap.ker ((Ideal.span {f ^ c}).mkQ ∘ₗ g)
  obtain ⟨T, hT⟩ : J.FG := (Module.isCoherent_iff_forall_fg_ker.mp this).2 m _
  have hgen (t : Fin m → R) (ht : t ∈ J) : ∃ z, t - f • z ∈ LinearMap.ker g := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp
      ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp ht))
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
      hc a (by rw [smul_eq_mul, mul_comm, ha]; exact LinearMap.mem_range_self g t)
    exact ⟨z, by rw [smul_eq_mul, mul_comm] at hz; simp [← ha, hz]⟩
  choose! z hz using hgen
  set K₁ := span R ((fun t ↦ t - f • z t) '' T)
  have hK₁K : K₁ ≤ LinearMap.ker g := span_le.mpr <| by
    rintro _ ⟨t, ht, rfl⟩
    exact hz t (hT ▸ subset_span ht)
  -- Every `x ∈ J` is congruent modulo `f` to an element of `K₁`.
  have hJ (x : Fin m → R) (hx : x ∈ J) : ∃ y, x - f • y ∈ K₁ := by
    rw [← hT] at hx
    induction hx using Submodule.span_induction with
    | mem t ht => exact ⟨z t, subset_span ⟨t, ht, rfl⟩⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨ya, hya⟩ := ha
      obtain ⟨yb, hyb⟩ := hb
      exact ⟨ya + yb, by simpa [smul_add, add_sub_add_comm] using add_mem hya hyb⟩
    | smul r a _ ha =>
      obtain ⟨ya, hya⟩ := ha
      exact ⟨r • ya, by simpa [smul_sub, smul_comm r f] using smul_mem _ r hya⟩
  refine ⟨K₁, hK₁K, fg_span (T.finite_toSet.image _), fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hJ x (by simp [J, LinearMap.mem_ker.mp hx])
  -- Since `f • y = x - (x - f • y) ∈ ker g` and `f` is a nonzerodivisor, `y ∈ ker g`.
  have hfy : f * g y = 0 := by simpa using sub_mem hx (hK₁K hy)
  exact ⟨y, (mul_right_mem_nonZeroDivisors_eq_zero_iff hf).mp (by rwa [mul_comm]), hy⟩

/-- *Coherence from the Artin–Rees property and two charts* (Bhatt–Morrow–Scholze, Lemma 3.27). Let
{lean}`f` be a nonzerodivisor of {lean}`R` such that the ideal $`(f)` has the Artin–Rees property.
If the localization $`S = R[1/f]` and the quotient $`R / (f)` are coherent rings, then {lean}`R` is
coherent. -/
theorem IsCoherentRing.of_isArtinRees {f : R} (S : Type*) [CommRing S] [Algebra R S]
    [IsLocalization.Away f S] [IsCoherentRing S] [IsCoherentRing (R ⧸ Ideal.span {f})]
    (hf : f ∈ nonZeroDivisors R) (hAR : (Ideal.span {f}).IsArtinRees) : IsCoherentRing R := by
  rw [isCoherentRing_iff, Module.isCoherent_iff_forall_fg_ker]
  refine ⟨inferInstance, fun m g ↦ ?_⟩
  -- The chart `R[1/f]` gives `K₀` with `ker g ⊆ K₀ : f ^ ∞`, the chart `R ⧸ (f)` gives `K₁` with
  -- `ker g ⊆ K₁ + f • ker g`, and the Artin–Rees property for `K₀ + K₁` gives `ker g = K₀ + K₁`.
  obtain ⟨K₀, hK₀K, hK₀, hpow⟩ := exists_fg_le_ker_pow_smul_mem (f := f) S g
  obtain ⟨K₁, hK₁K, hK₁, hmod⟩ := exists_fg_le_ker_sub_smul_mem hf hAR g
  have hK : LinearMap.ker g = K₀ ⊔ K₁ := le_antisymm
    (le_of_isArtinRees hf hAR (hK₀.sup hK₁)
      (fun x hx ↦ (hpow x hx).imp fun _ hk ↦ mem_sup_left hk)
      (fun x hx ↦ (hmod x hx).imp fun _ ⟨hy, hxy⟩ ↦ ⟨hy, mem_sup_right hxy⟩))
    (sup_le hK₀K hK₁K)
  exact hK ▸ hK₀.sup hK₁

end TauCeti
