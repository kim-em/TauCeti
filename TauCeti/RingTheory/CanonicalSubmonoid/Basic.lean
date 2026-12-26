/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.LinearAlgebra.Quotient.SpanSingleton
import scripts.DocRoles

set_option doc.verso true

/-!
# The canonical submonoid of elements with finite cyclic quotient

Let $`A` be a ring which is also a left module over a ring $`B`, compatibly with left multiplication
($`\operatorname{IsScalarTower}(B, A, A)`); for instance $`B` acts through a ring homomorphism
$`B \to A`. The _canonical submonoid_ {forward}`TauCeti.canonicalSubmonoid` of $`B` and $`A`
consists of the $`f : A` for which the cyclic left $`A`-module $`A / A f` is finitely generated over
$`B`.

This is the set $`S` of Coates, Fukaya, Kato, Sujatha and Venjakob: for a compact $`p`-adic Lie
group $`G` with a closed normal subgroup $`H` such that $`G / H \cong \mathbb{Z}_p`, the elements
$`f` of the Iwasawa algebra $`\Lambda(G)` such that $`\Lambda(G) / \Lambda(G) f` is finitely
generated over $`\Lambda(H)` form a left and right Ore set, and $`\Lambda(G)` is localized at it to
state the noncommutative main conjecture. The submonoid property needs none of this: it holds for
every $`B` and $`A`, without a noetherian hypothesis, by the exact sequence
$`A / A f \to A / A f g \to A / A g \to 0`, whose first map is right multiplication by $`g`.

## Main definitions

* {forward}`TauCeti.canonicalSubmonoid` of $`B` and $`A`: the elements $`f : A` such that $`A / A f`
  is finite over $`B`.

## Main results

* {forward}`TauCeti.mem_canonicalSubmonoid`: the defining finiteness condition.
* {forward}`TauCeti.mem_canonicalSubmonoid_of_isUnit`: units belong to the canonical submonoid.
* {forward}`TauCeti.zero_mem_canonicalSubmonoid_iff`: $`0` belongs to it exactly when $`A` is finite
  over $`B`.
* {forward}`TauCeti.canonicalSubmonoid_eq_top_iff`: every element is canonical exactly when $`A` is
  finite over $`B`; in particular for $`B = A` ({forward}`TauCeti.canonicalSubmonoid_self`).
* {forward}`TauCeti.canonicalSubmonoid_eq_of_finite`: the canonical submonoid does not change when
  $`B` is replaced by a ring $`C` over which $`B` is finite. Applied to an open subgroup $`H'` of
  $`H`, this is the statement that $`S` does not depend on replacing $`H` by $`H'`.
* {forward}`TauCeti.mem_canonicalSubmonoid_of_span_sup_eq_top`: $`f` is canonical once finitely many
  elements together with $`A f` span $`A` over $`B`.
* {forward}`RingHom.map_mem_canonicalSubmonoid`: a surjective ring homomorphism compatible with a
  map of the scalar rings sends canonical elements to canonical elements.

## References

* J. Coates, T. Fukaya, K. Kato, R. Sujatha, O. Venjakob, *The $`\operatorname{GL}_2` main
  conjecture for elliptic curves without complex multiplication*, Publ. Math. IHÉS 101 (2005), §2.
-/

public section

namespace TauCeti

variable (B A : Type*) [Ring B] [Ring A] [Module B A] [IsScalarTower B A A]

/-- The *canonical submonoid* of {lean}`A` relative to {lean}`B`: the elements $`f : A` such that
the cyclic left {lean}`A`-module $`A / A f` is finitely generated as a {lean}`B`-module. For the
Iwasawa algebra $`A = \Lambda(G)` of a compact $`p`-adic Lie group and $`B = \Lambda(H)` for a
closed normal subgroup $`H` with $`G / H \cong \mathbb{Z}_p`, this is the canonical Ore set $`S` of
Coates–Fukaya–Kato–Sujatha–Venjakob. -/
def canonicalSubmonoid : Submonoid A where
  carrier := {f | Module.Finite B (A ⧸ Submodule.span A {f})}
  one_mem' :=
    have := Submodule.subsingleton_quotient_span_singleton_of_isUnit (isUnit_one (M := A))
    Module.Finite.of_finite
  mul_mem' {f g} (hf : Module.Finite B _) (hg : Module.Finite B _) := by
    have hsurj : Function.Surjective (Submodule.factor (Submodule.span_singleton_mul_le f g)) :=
      Submodule.factor_surjective _
    exact Module.Finite.of_exact (f := (Submodule.quotSpanSingletonMulRight f g).restrictScalars B)
      (g := (Submodule.factor (Submodule.span_singleton_mul_le f g)).restrictScalars B)
      (Submodule.exact_quotSpanSingletonMulRight_factor f g) hsurj

variable {B A}

/-- An element is canonical exactly when the quotient $`A / A f` is finite over {lean}`B`. -/
theorem mem_canonicalSubmonoid {f : A} :
    f ∈ canonicalSubmonoid B A ↔ Module.Finite B (A ⧸ Submodule.span A {f}) :=
  Iff.rfl

/-- A unit {lean}`u` is canonical: $`A / A u` is zero. -/
theorem mem_canonicalSubmonoid_of_isUnit {u : A} (hu : IsUnit u) :
    u ∈ canonicalSubmonoid B A :=
  have := Submodule.subsingleton_quotient_span_singleton_of_isUnit hu
  mem_canonicalSubmonoid.mpr Module.Finite.of_finite

/-- Zero is canonical exactly when {lean}`A` itself is finite over {lean}`B`. -/
theorem zero_mem_canonicalSubmonoid_iff : (0 : A) ∈ canonicalSubmonoid B A ↔ Module.Finite B A := by
  rw [mem_canonicalSubmonoid, Submodule.span_zero_singleton]
  exact Module.Finite.equiv_iff ((Submodule.quotEquivOfEqBot ⊥ rfl).restrictScalars B)

/-- Every element is canonical exactly when {lean}`A` itself is finite over {lean}`B`: each
$`A / A f` is then a quotient of {lean}`A`. -/
theorem canonicalSubmonoid_eq_top_iff : canonicalSubmonoid B A = ⊤ ↔ Module.Finite B A :=
  ⟨fun h ↦ zero_mem_canonicalSubmonoid_iff.mp (h ▸ Submonoid.mem_top 0), fun _ ↦
    eq_top_iff.mpr fun f _ ↦ mem_canonicalSubmonoid.mpr <|
      Module.Finite.of_surjective ((Submodule.span A {f}).mkQ.restrictScalars B)
        (Submodule.mkQ_surjective _)⟩

variable (A) in
/-- Over $`B = A`, every element is canonical: $`A / A f` is a cyclic {lean}`A`-module. -/
@[simp]
theorem canonicalSubmonoid_self : canonicalSubmonoid A A = ⊤ :=
  canonicalSubmonoid_eq_top_iff.mpr inferInstance

/-- *Change of the base ring.* If {lean}`B` is a finite module over a ring {lean}`C` acting
compatibly on {lean}`A`, then an element of {lean}`A` is canonical over {lean}`C` exactly when it is
canonical over {lean}`B`. -/
theorem canonicalSubmonoid_eq_of_finite (C : Type*) [Ring C] [Module C B] [Module C A]
    [IsScalarTower C B A] [IsScalarTower C A A] [Module.Finite C B] :
    canonicalSubmonoid C A = canonicalSubmonoid B A := by
  ext f
  rw [mem_canonicalSubmonoid, mem_canonicalSubmonoid]
  exact ⟨fun _ ↦ .of_restrictScalars_finite C B _, fun _ ↦ .trans B _⟩

/-- *Canonical elements from generators.* If finitely many elements of {lean}`A` together with
$`A f` span {lean}`A` over {lean}`B`, then {lean}`f` is canonical: their images span $`A / A f`. -/
theorem mem_canonicalSubmonoid_of_span_sup_eq_top {f : A} {s : Set A} (hs : s.Finite)
    (h : Submodule.span B s ⊔ (Submodule.span A {f}).restrictScalars B = ⊤) :
    f ∈ canonicalSubmonoid B A := by
  let π := (Submodule.span A {f}).mkQ.restrictScalars B
  refine ⟨Submodule.fg_def.2 ⟨_, hs.image π, eq_top_iff.2 fun q _ ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : x ∈ _)
  have hb0 : (Submodule.Quotient.mk b : A ⧸ Submodule.span A {f}) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hb
  rw [Submodule.Quotient.mk_add, hb0, add_zero]
  exact Submodule.apply_mem_span_image_of_mem_span π ha

/-- *Canonical elements map to canonical elements.* Let {lean}`ψ : A →+* A'` be a surjective ring
homomorphism, compatible with a map $`\sigma : B \to B'` of the scalar rings in the sense that
$`\psi (b \cdot x) = \sigma b \cdot \psi x`. If $`A / A f` is finite over {lean}`B`, then
$`A' / A' \psi(f)` is finite over {lean}`B'`: it is a quotient of $`A / A f`, and generators over
{lean}`B` map to generators over {lean}`B'`. -/
theorem _root_.RingHom.map_mem_canonicalSubmonoid {B' A' : Type*} [Ring B'] [Ring A']
    [Module B' A'] [IsScalarTower B' A' A'] (ψ : A →+* A') (hψ : Function.Surjective ψ) (σ : B → B')
    (h : ∀ (b : B) (x : A), ψ (b • x) = σ b • ψ x) {f : A} (hf : f ∈ canonicalSubmonoid B A) :
    ψ f ∈ canonicalSubmonoid B' A' := by
  rw [mem_canonicalSubmonoid] at hf ⊢
  obtain ⟨t, ht⟩ := hf.fg_top
  choose lift hlift using Submodule.Quotient.mk_surjective (Submodule.span A {f})
  refine ⟨Submodule.fg_def.2 ⟨Set.range fun q : t ↦ Submodule.Quotient.mk (ψ (lift q)),
    Set.finite_range _, eq_top_iff.2 fun ξ _ ↦ ?_⟩⟩
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨x, rfl⟩ := hψ ξ
  -- Write `x` modulo `A f` as a combination `y` of the lifts of the generators.
  have hx : (Submodule.Quotient.mk x : A ⧸ Submodule.span A {f}) ∈ Submodule.span B t :=
    ht ▸ Submodule.mem_top
  obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 hx
  set y := ∑ q ∈ t, c q • lift q
  have hy : (Submodule.Quotient.mk y : A ⧸ Submodule.span A {f}) = Submodule.Quotient.mk x := by
    rw [← hc, ← Submodule.mkQ_apply, map_sum]
    simp [hlift]
  obtain ⟨w, hw⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.eq _).1 hy.symm)
  have hxy : (Submodule.Quotient.mk (ψ x) : A' ⧸ Submodule.span A' {ψ f}) =
      Submodule.Quotient.mk (ψ y) := by
    rw [Submodule.Quotient.eq, ← map_sub, ← hw, smul_eq_mul, map_mul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [hxy, ← Submodule.mkQ_apply]
  simp only [y, map_sum, h, Submodule.mkQ_apply, Submodule.Quotient.mk_smul]
  exact Submodule.sum_mem _ fun q hq ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (⟨q, hq⟩ : t)))

end TauCeti
