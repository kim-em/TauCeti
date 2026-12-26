/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Induction.ClassFunction
import scripts.DocRoles

set_option doc.verso true

/-!
# Subgroup eigenvectors from induced class-function sums

Let $`G` be a finite group, $`S \le G` a subgroup, and $`\rho` an $`R`-linear representation of $`G`
on an $`R`-module $`V` over a commutative semiring $`R`. For any function $`f : S \to R` and vector
$`x : V`, reindexing the defining coset sum of {name}`Subgroup.indClassFun` applied to $`S` and $`f`
decomposes the group-algebra action of $`\operatorname{indClassFun}_S(f)` on $`x` into translated
$`S`-coset sums:

$`\sum_{g : G} \operatorname{indClassFun}_S(f)(g) \cdot \rho(g)(x) =`
$`\sum_{t : G / S} \rho(\operatorname{out}(t))\left(\sum_{p : S} f(p) \cdot \rho(p \cdot \operatorname{out}(t)^{-1})(x)\right)`.

More generally, when $`\varphi : H \to G` is a group homomorphism with a section $`s : G \to H` and
$`x` is fixed by $`\ker(\varphi)` (for instance
$`\operatorname{GL}_n(\mathcal{O}) \to \operatorname{GL}_n(k)` with $`x` fixed by the principal
congruence subgroup), the same decomposition holds with $`\rho (s \cdot) x`. Consequently, whenever
$`\psi : S \to R^\times` is a linear character of $`S` and
$`\sum_{g : G} \operatorname{indClassFun}_S(p \mapsto \psi(p^{-1}))(g) \cdot \rho(s(g))(x) \neq 0`,
some coset sum $`y = \sum_{p : S} \psi(p^{-1}) \cdot \rho(s(p \cdot g_0))(x)` is a nonzero vector in
the cyclic span of $`x` on which $`\varphi^{-1}(S)` (the {name}`Subgroup.comap` of $`S` along
$`\varphi`) acts by $`\psi \circ \varphi`.

## Main results

* {forward}`Representation.apply_apply_section`: moving $`\rho h` through $`\rho(s(g))(x)` when $`s`
  is a section of $`\varphi : H \to G` and $`x` is fixed by $`\ker(\varphi)`.
* {forward}`Representation.sum_indClassFun_smul_apply_section`: coset-sum decomposition of
  $`\sum_{g : G} \operatorname{indClassFun}_S(f)(g) \cdot \rho(s(g))(x)` for a
  $`\ker(\varphi)`-fixed vector $`x` and section $`s` of $`\varphi : H \to G`.
* {forward}`Representation.sum_indClassFun_smul_apply`: specialization to $`H = G`, $`\varphi = id`,
  $`s = \operatorname{id}`.
* {forward}`Representation.apply_sum_inv_smul_section`,
  {forward}`Representation.apply_sum_inv_smul`: a coset sum weighted by $`\psi p^{-1}` for
  $`\psi : S \to R^\times` is a $`\varphi^{-1}(S)`-eigenvector (respectively $`S`-eigenvector) with
  eigencharacter $`\psi \circ \varphi` (respectively $`\psi`).
* {forward}`Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section`,
  {forward}`Representation.exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero`: nonvanishing of the
  induced-character sum produces a nonzero eigenvector in the {name}`Submodule.span` over $`R` of
  the range of $`g \mapsto \rho(g)(x)`.

## Provenance

* Adapted from the source's lemma on reindexing over $`\operatorname{GL}_n` with a nonvanishing
  finite sum in
  [src/Lib/LocalGL/Iwahori/SortedExponents.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Iwahori/SortedExponents.lean)
  of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC),
  generalized from $`\operatorname{GL}_n(\mathcal{O}) \to \operatorname{GL}_n(k)` and parabolic
  determinant characters over $`\mathbb{C}` to an arbitrary group homomorphism $`\varphi : H \to G`
  with section, subgroup $`S \le G`, linear character $`\psi : S \to R^\times`, and commutative
  semiring $`R`.
-/

public section

namespace Representation

variable {R G H V : Type*} [CommSemiring R] [Group G] [Group H] [AddCommMonoid V] [Module R V]

/-- *Group action through a section on a kernel-fixed vector.*
If {lean}`φ : H →* G` has section $`s : G \to H` and $`x : V` is fixed by {lean}`φ.ker`, then
{lean}`ρ h (ρ (s g) x) = ρ (s (φ h * g)) x` for all $`h : H` and $`g : G`. -/
theorem apply_apply_section (φ : H →* G) {s : G → H} (hs : ∀ g : G, φ (s g) = g)
    (ρ : Representation R H V) {x : V} (hx : ∀ k ∈ φ.ker, ρ k x = x) (h : H) (g : G) :
    ρ h (ρ (s g) x) = ρ (s (φ h * g)) x := by
  have hmem : (s (φ h * g))⁻¹ * (h * s g) ∈ φ.ker := by
    simp [MonoidHom.mem_ker, hs]
  have hfix := congrArg (ρ (s (φ h * g))) (hx _ hmem)
  simpa [← mul_apply_eq_comp, ← map_mul, mul_assoc] using hfix

/-- *Coset-sum decomposition of an induced class-function action along a section.* If
{lean}`φ : H →* G` has section $`s : G \to H` and $`x : V` is fixed by {lean}`φ.ker`, then acting on
{lean}`x` by {lean}`∑ g : G, S.indClassFun f g • ρ (s g)` decomposes over coset representatives
{forward_lean}`Quotient.out t` into translated {lean}`S`-coset sums. -/
theorem sum_indClassFun_smul_apply_section [Fintype G] {S : Subgroup G} [Fintype S]
    [Fintype (G ⧸ S)] (φ : H →* G) {s : G → H} (hs : ∀ g : G, φ (s g) = g)
    (ρ : Representation R H V) {x : V} (hx : ∀ k ∈ φ.ker, ρ k x = x) (f : S → R) :
    ∑ g : G, S.indClassFun f g • ρ (s g) x =
      ∑ t : G ⧸ S, ρ (s (Quotient.out t)) (∑ p : S, f p • ρ (s (p * (Quotient.out t)⁻¹)) x) := by
  classical
  simp_rw [Subgroup.indClassFun_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  -- Align the `Fintype.ofFinite (G ⧸ S)` instance from `indClassFun_apply` with `[Fintype _]`.
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun t _ ↦ ?_
  rw [map_sum]
  simp only [dite_smul, zero_smul]
  rw [← Finset.sum_filter_of_ne (p := fun g ↦ (Quotient.out t)⁻¹ * g * Quotient.out t ∈ S)
    fun g _ h ↦ by by_contra hg; exact h (by simp [hg])]
  refine (Finset.sum_bij (fun p (_ : p ∈ (Finset.univ : Finset S)) ↦
      Quotient.out t * (p : G) * (Quotient.out t)⁻¹)
    (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mul_assoc]⟩)
    (fun p₁ _ p₂ _ h ↦ Subtype.ext (by simpa [mul_assoc] using h))
    (fun g hg ↦ ⟨⟨(Quotient.out t)⁻¹ * g * Quotient.out t, (Finset.mem_filter.mp hg).right⟩,
      Finset.mem_univ _, by group⟩)
    (fun p _ ↦ ?_)).symm
  simp [map_smul, apply_apply_section φ hs ρ hx, hs, mul_assoc]

/-- *Coset-sum decomposition of an induced class-function action.* Specialization of
{name}`sum_indClassFun_smul_apply_section` to $`H = G`, $`\varphi = id`, $`s = \operatorname{id}`.
-/
theorem sum_indClassFun_smul_apply [Fintype G] {S : Subgroup G} [Fintype S] [Fintype (G ⧸ S)]
    (ρ : Representation R G V) (f : S → R) (x : V) :
    ∑ g : G, S.indClassFun f g • ρ g x =
      ∑ t : G ⧸ S, ρ (Quotient.out t) (∑ p : S, f p • ρ (p * (Quotient.out t)⁻¹) x) :=
  sum_indClassFun_smul_apply_section (MonoidHom.id G) (fun _ ↦ rfl) ρ
    (fun _ hk ↦ by rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hk; simp [hk]) f

/-- *Subgroup eigenvector property of a character-weighted coset sum along a section.* For a linear
character {lean}`ψ : S →* Rˣ`, a section {lean}`s` of {lean}`φ : H →* G`, and a {lean}`φ.ker`-fixed
vector {lean}`x`, every {lean}`h ∈ S.comap φ` acts on
{lean}`∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * g₀)) x` by {lean}`ψ ⟨φ h, hh⟩`. -/
theorem apply_sum_inv_smul_section {S : Subgroup G} [Fintype S] (φ : H →* G) {s : G → H}
    (hs : ∀ g : G, φ (s g) = g) (ρ : Representation R H V) {x : V}
    (hx : ∀ k ∈ φ.ker, ρ k x = x) (ψ : S →* Rˣ) (g₀ : G) {h : H} (hh : h ∈ S.comap φ) :
    ρ h (∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * g₀)) x) =
      (ψ ⟨φ h, hh⟩ : R) • ∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * g₀)) x := by
  rw [map_sum, Finset.smul_sum]
  refine (Fintype.sum_equiv (Equiv.mulLeft (⟨φ h, hh⟩ : S)⁻¹) _ _ fun p ↦ ?_).symm
  simp [map_smul, apply_apply_section φ hs ρ hx, smul_smul, ← Units.val_mul, mul_comm, ← mul_assoc]

/-- *Subgroup eigenvector property of a character-weighted coset sum.*
For a linear character {lean}`ψ : S →* Rˣ` of a finite subgroup $`S \le G`, every $`q : S` acts on
{lean}`∑ p : S, (ψ p⁻¹ : R) • ρ (p * g₀) x` by {lean}`ψ q`. -/
theorem apply_sum_inv_smul {S : Subgroup G} [Fintype S] (ρ : Representation R G V)
    (ψ : S →* Rˣ) (g₀ : G) (x : V) (q : S) :
    ρ q (∑ p : S, (ψ p⁻¹ : R) • ρ (p * g₀) x) =
      (ψ q : R) • ∑ p : S, (ψ p⁻¹ : R) • ρ (p * g₀) x :=
  apply_sum_inv_smul_section (MonoidHom.id G) (fun _ ↦ rfl) ρ
    (fun _ hk ↦ by rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hk; simp [hk]) ψ g₀ q.property

/-- *Extracting a lifted subgroup eigenvector from a nonzero induced-character sum.* If
{lean}`φ : H →* G` has section {lean}`s`, {lean}`x` is fixed by {lean}`φ.ker`, and
{lean}`∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ (s g) x ≠ 0`, then the cyclic
{lean}`H`-span of {lean}`x` contains a nonzero vector on which {lean}`S.comap φ` acts by
$`\psi \circ \varphi`. -/
theorem exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section [Fintype G] {S : Subgroup G}
    (φ : H →* G) {s : G → H} (hs : ∀ g : G, φ (s g) = g) (ρ : Representation R H V) {x : V}
    (hx : ∀ k ∈ φ.ker, ρ k x = x) (ψ : S →* Rˣ)
    (hne : ∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ (s g) x ≠ 0) :
    ∃ y ∈ Submodule.span R (Set.range fun h : H ↦ ρ h x), y ≠ 0 ∧
      ∀ (h : H) (hh : h ∈ S.comap φ), ρ h y = (ψ ⟨φ h, hh⟩ : R) • y := by
  classical
  have hdecomp := sum_indClassFun_smul_apply_section φ hs ρ hx (fun p : S ↦ (ψ p⁻¹ : R))
  rw [hdecomp] at hne
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨∑ p : S, (ψ p⁻¹ : R) • ρ (s (p * (Quotient.out t)⁻¹)) x,
    Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩),
    fun hy ↦ ht (by rw [hy, map_zero]),
    fun h hh ↦ apply_sum_inv_smul_section φ hs ρ hx ψ (Quotient.out t)⁻¹ hh⟩

/-- *Extracting a subgroup eigenvector from a nonzero induced-character sum.* If
{lean}`∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ g x ≠ 0` for a linear character
{lean}`ψ : S →* Rˣ` of a subgroup $`S \le G`, then the cyclic {lean}`G`-span of {lean}`x` contains a
nonzero {lean}`S`-eigenvector with eigencharacter {lean}`ψ`. -/
theorem exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero [Fintype G] {S : Subgroup G}
    (ρ : Representation R G V) {x : V} (ψ : S →* Rˣ)
    (hne : ∑ g : G, S.indClassFun (fun p ↦ (ψ p⁻¹ : R)) g • ρ g x ≠ 0) :
    ∃ y ∈ Submodule.span R (Set.range fun g : G ↦ ρ g x), y ≠ 0 ∧
      ∀ p : S, ρ p y = (ψ p : R) • y := by
  obtain ⟨y, hy, hy_ne, heig⟩ :=
    exists_mem_span_ne_zero_of_sum_indClassFun_ne_zero_section (MonoidHom.id G) (fun _ ↦ rfl) ρ
      (fun _ hk ↦ by rw [MonoidHom.mem_ker, MonoidHom.id_apply] at hk; simp [hk]) ψ hne
  exact ⟨y, hy, hy_ne, fun p ↦ heig p p.property⟩

end Representation
