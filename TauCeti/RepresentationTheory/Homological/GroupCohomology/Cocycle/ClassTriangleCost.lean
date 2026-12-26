/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.Detection
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Character
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Vanishing
public import TauCeti.RingTheory.FittingIdeal.TriangleCost

import TauCeti.RepresentationTheory.ScalarAction
import TauCeti.RingTheory.Length.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# Class triangle costs and detection of classes

Let $`\rho` be a representation of a group $`G` on a $`k`-module $`V`. Ribet's method bounds the
extension classes of characters through two conditions on a submodule $`\mathcal{H}` of
$`H^1(G, V)`, stated with the evaluations $`H^1(G, V) \to V / (\rho g - 1) V`
({name}`groupCohomology.H1Eval`):

* $`\mathcal{H}` is _detected by $`(a; s)`_ ({forward}`Submodule.IsClassDetectedBy`) if a class of
  $`\mathcal{H}` whose evaluations at $`a` and at the elements of $`s` vanish is $`0`;
* $`\mathcal{H}` has _class triangle cost_ $`(I, C, C', b)`
  ({forward}`Submodule.HasClassTriangleCost`) for $`\tau, \tau', \varphi, \varphi' : J \to G`: the
  analogue for classes of the triangle cost of a module of functions
  ({name}`Submodule.HasTriangleCost`), with $`C'`-torsion in place of $`C`-torsion.

In the use, $`V = O / (p)` with $`g` acting by a character $`\chi g`, and $`\mathcal{H}` is the
module of _character classes_ of $`\chi`: the Ribet classes whose evaluations at the elements
$`\delta v` vanish ({name}`TauCeti.ribetClassesKerEval`).

The main results pass from classes back to the modules of character cocycles
({name}`TauCeti.IsCharacterCocycle`) used by the character step of Ribet's method
({name (scope := "TauCeti.RepresentationTheory.GroupAlgebra.Character.Rows")}`TauCeti.exists_tiedRows_det_map_eq`).
Let $`\chi \gamma = 1`, let $`\varphi`, $`\varphi'` act trivially, and let $`C' \mid C`, with
$`(\chi a - 1) C' \mid C` unless $`G` acts trivially. If the character classes have class triangle
cost $`(I, C, C', b)`, every module of character cocycles has triangle cost $`(I, C, b)`
({forward}`TauCeti.hasTriangleCost_of_hasClassTriangleCost`); if they are detected by $`(a; s)` and
every $`\rho g - 1` is a multiple of $`\rho a - 1`, every such module is detected by $`s \cup \{a\}`
({forward}`TauCeti.isDetectedBy_of_isClassDetectedBy`).

For $`V = k / (p)` with $`g` acting by $`\chi g`, the side conditions may be stated as
divisibilities modulo $`p`: {forward}`TauCeti.hasTriangleCost_of_hasClassTriangleCost_of_dvd` and
{forward}`TauCeti.isDetectedBy_of_isClassDetectedBy_of_dvd`.

The class map $`c \mapsto [c]` sends a module $`Z` of character cocycles into the character classes.
At a trivially acting element the value of a cocycle depends only on its class, so the members of
$`Z` vanishing on $`A` are those whose class lies in $`\mathcal{H}_0`, and $`Z / Z_0` injects into
$`\mathcal{H} / \mathcal{H}_0`. If $`c` is a member with $`C' [c] = 0`, then $`C' c` is the
coboundary of some $`y` and a character cocycle vanishing at $`\gamma`, so the clause at $`a` gives
$`(\chi g - 1)(\chi a - 1) y = 0` for all $`g`, that is $`(\chi a - 1) C' c = 0`, and $`C c = 0`.

## Provenance

The cocycle-level notions follow grh-lean (https://github.com/lsernau/grh-lean, at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), which states its hypotheses for the modules of character cocycles (the source's character
cocycle predicate, the source's triangle cost predicate, the source's detection predicate). Here the
hypotheses are stated for classes and passed down to the modules of character cocycles.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

universe u

open groupCohomology Module

variable {k G V : Type u} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

namespace Submodule

variable {J : Type*} [LinearOrder J]

/-- A submodule {lean}`ℋ` of $`H^1(G, V)` is *detected by $`(a; s)`* if its only class whose
evaluations at {lean}`a` and at the elements of {lean}`s` vanish is $`0`. -/
def IsClassDetectedBy (ℋ : Submodule k (H1 (Rep.of ρ))) (a : G) (s : Set G) : Prop :=
  ∀ x ∈ ℋ, H1Eval _ a x = 0 → (∀ g ∈ s, H1Eval _ g x = 0) → x = 0

/-- A submodule {lean}`ℋ` of $`H^1(G, V)` has *class triangle cost* $`(I, C, C', b)`, for
$`\tau, \tau', \varphi, \varphi' : J \to G`, if for some set $`A` of trivially acting elements, with
$`\mathcal{H}_0` the classes of {lean}`ℋ` whose evaluations at the elements of $`A` vanish:
* for $`j \in I` and every cocycle $`c` of a class of $`\mathcal{H}_0` with
  $`c(\tau i) = c(\tau' i)` for all $`i < j` and $`c(\varphi i) = c(\varphi' i)` for the $`i < j` in
  {lean}`I`, $`C \cdot c(\tau j) = C \cdot c(\tau' j)`;
* for every submodule $`\mathcal{H}_1 \subseteq \mathcal{H}_0` whose classes have evaluation $`0` at
  all $`\tau j`, $`\tau' j` and whose cocycles have $`c(\varphi j) = c(\varphi' j)` for $`j \in I`,
  the length of $`\mathcal{H} / \mathcal{H}_0` plus the length of $`\mathcal{H}_1` modulo its
  {lean}`C'`-torsion is at most {lean}`b`.

When the $`\tau j`, $`\tau' j`, $`\varphi j` and $`\varphi' j` act trivially, as in the use, the
values of a cocycle at them are the evaluations of its class, and the conditions are conditions on
the classes. -/
def HasClassTriangleCost (ℋ : Submodule k (H1 (Rep.of ρ))) (τ τ' φ φ' : J → G) (I : Finset J)
    (C C' : k) (b : ℕ∞) : Prop :=
  ∃ A : Set G, (∀ g ∈ A, ρ g = 1) ∧
    (∀ j ∈ I, ∀ c : cocycles₁ (Rep.of ρ), H1π _ c ∈ ℋ → (∀ g ∈ A, c g = 0) →
      (∀ i < j, c (τ i) = c (τ' i)) → (∀ i ∈ I, i < j → c (φ i) = c (φ' i)) →
        C • c (τ j) = C • c (τ' j)) ∧
    ∀ ℋ₁ : Submodule k (H1 (Rep.of ρ)), ℋ₁ ≤ ℋ ⊓ ⨅ g ∈ A, LinearMap.ker (H1Eval _ g) →
      (∀ x ∈ ℋ₁, ∀ j, H1Eval _ (τ j) x = 0 ∧ H1Eval _ (τ' j) x = 0) →
      (∀ c : cocycles₁ (Rep.of ρ), H1π _ c ∈ ℋ₁ → ∀ j ∈ I, c (φ j) = c (φ' j)) →
        length k (ℋ ⧸ (⨅ g ∈ A, LinearMap.ker (H1Eval (Rep.of ρ) g)).comap ℋ.subtype) +
          length k (ℋ₁ ⧸ Submodule.torsionBy k ℋ₁ C') ≤ b

variable {ℋ : Submodule k (H1 (Rep.of ρ))}

/-- Unfolding {name}`Submodule.IsClassDetectedBy`. -/
theorem isClassDetectedBy_iff {a : G} {s : Set G} : ℋ.IsClassDetectedBy a s ↔
    ∀ x ∈ ℋ, H1Eval _ a x = 0 → (∀ g ∈ s, H1Eval _ g x = 0) → x = 0 :=
  Iff.rfl

/-- Unfolding {name}`Submodule.HasClassTriangleCost`. -/
theorem hasClassTriangleCost_iff {τ τ' φ φ' : J → G} {I : Finset J} {C C' : k} {b : ℕ∞} :
    ℋ.HasClassTriangleCost τ τ' φ φ' I C C' b ↔ ∃ A : Set G, (∀ g ∈ A, ρ g = 1) ∧
      (∀ j ∈ I, ∀ c : cocycles₁ (Rep.of ρ), H1π _ c ∈ ℋ → (∀ g ∈ A, c g = 0) →
        (∀ i < j, c (τ i) = c (τ' i)) → (∀ i ∈ I, i < j → c (φ i) = c (φ' i)) →
          C • c (τ j) = C • c (τ' j)) ∧
      ∀ ℋ₁ : Submodule k (H1 (Rep.of ρ)), ℋ₁ ≤ ℋ ⊓ ⨅ g ∈ A, LinearMap.ker (H1Eval _ g) →
        (∀ x ∈ ℋ₁, ∀ j, H1Eval _ (τ j) x = 0 ∧ H1Eval _ (τ' j) x = 0) →
        (∀ c : cocycles₁ (Rep.of ρ), H1π _ c ∈ ℋ₁ → ∀ j ∈ I, c (φ j) = c (φ' j)) →
          length k (ℋ ⧸ (⨅ g ∈ A, LinearMap.ker (H1Eval (Rep.of ρ) g)).comap ℋ.subtype) +
            length k (ℋ₁ ⧸ Submodule.torsionBy k ℋ₁ C') ≤ b :=
  Iff.rfl

end Submodule

namespace TauCeti

section Character

variable {M : Type*} [AddCommMonoid M] [Module k M] {w : G → M} {χ : G → k} {T : Set G}
  {γ a : G} {Z : Submodule k (G → V)} (hρ : ∀ g v, ρ g v = χ g • v)
  (hZ : ∀ c ∈ Z, IsCharacterCocycle w χ T γ a c)
include hρ hZ

/-- Character cocycles are Ribet cocycles of the representation {lean}`ρ` by {lean}`χ`. -/
theorem le_ribetCocycles_of_isCharacterCocycle :
    Z ≤ ribetCocycles k V w (fun g ↦ ρ g) T := fun c hc ↦ by
  obtain ⟨hcoc, hT, hrel⟩ := mem_ribetCocycles_iff.1 (hZ c hc).mem_ribetCocycles
  exact mem_ribetCocycles_iff.2 ⟨fun g h ↦ by simp [hcoc, hρ], hT, hrel⟩

/-- The class of a character cocycle of {lean}`Z` is a character class: a Ribet class whose
evaluations at the elements of {lean}`T` vanish. -/
theorem H1π_mem_ribetClassesKerEval_of_isCharacterCocycle {c : cocycles₁ (Rep.of ρ)}
    (hc : ⇑c ∈ Z) : H1π _ c ∈ ribetClassesKerEval w ρ T :=
  ribetClassesKerRes_le_ribetClassesKerEval T
    (H1π_mem_ribetClassesKerRes (le_ribetCocycles_of_isCharacterCocycle hρ hZ hc))

/-- *The torsion step.* Let {lean}`ρ` act by {lean}`χ`, with {lean}`χ γ = 1`, and let $`C' \mid C`,
with $`(\chi a - 1) C' \mid C` unless {lean}`G` acts trivially. If {lean}`c` is a cocycle in a
module {lean}`Z` of character cocycles and $`C' [c] = 0`, then $`C c = 0`. -/
theorem smul_eq_zero_of_smul_H1π_eq_zero {C C' : k} (hγ : χ γ = 1) (hC : C' ∣ C)
    (haC : (∀ g, ρ g = 1) ∨ (χ a - 1) * C' ∣ C) {c : cocycles₁ (Rep.of ρ)} (hc : ⇑c ∈ Z)
    (hc' : C' • H1π (Rep.of ρ) c = 0) : C • (c : G → V) = 0 := by
  rw [← map_smul] at hc'
  obtain ⟨y, hy⟩ := (H1π_eq_zero_iff_exists_forall _).1 hc'
  have hy' (g : G) : C' • c g = (χ g - 1) • y := by
    rw [sub_smul, one_smul, ← hρ]
    simpa [← cocycles₁.val_eq_coe] using (hy g).symm
  have hval := (hZ _ (Z.smul_mem C' hc)).sub_one_smul_eq_zero (by simp [hy', hγ])
  refine funext fun g ↦ ?_
  rw [Pi.smul_apply, Pi.zero_apply]
  rcases haC with htriv | ⟨m, rfl⟩
  · obtain ⟨m, rfl⟩ := hC
    have hy0 : (χ g - 1) • y = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      simpa [hρ] using congrArg (· y) (htriv g)
    rw [mul_comm, mul_smul, hy', hy0, smul_zero]
  · rw [mul_comm, mul_smul, mul_smul, hy', smul_comm (χ a - 1)]
    simp only [Pi.smul_apply, hy'] at hval
    rw [hval g, smul_zero]

/-- *Class triangle costs give triangle costs of character cocycles.* Let {lean}`ρ` act by the
character {lean}`χ`, with {lean}`χ γ = 1`, let the $`\varphi j` and $`\varphi' j` act trivially, and
let $`C' \mid C`, with $`(\chi a - 1) C' \mid C` unless {lean}`G` acts trivially. If the character
classes (the Ribet classes whose evaluations at the elements of {lean}`T` vanish) have class
triangle cost $`(I, C, C', b)`, then every module {lean}`Z` of character cocycles for {lean}`χ` has
triangle cost $`(I, C, b)`. -/
theorem hasTriangleCost_of_hasClassTriangleCost {J : Type*} [LinearOrder J] {τ τ' φ φ' : J → G}
    {I : Finset J} {C C' : k} {b : ℕ∞} (hγ : χ γ = 1) (hφ : ∀ j ∈ I, ρ (φ j) = 1)
    (hφ' : ∀ j ∈ I, ρ (φ' j) = 1) (hC : C' ∣ C) (haC : (∀ g, ρ g = 1) ∨ (χ a - 1) * C' ∣ C)
    (h : (ribetClassesKerEval w ρ T).HasClassTriangleCost τ τ' φ φ' I C C' b) :
    Z.HasTriangleCost τ τ' φ φ' I C b := by
  obtain ⟨A, hA, ha, hb⟩ := h
  have hZc : Z ≤ cocycles₁ (Rep.of ρ) :=
    (le_ribetCocycles_of_isCharacterCocycle hρ hZ).trans (ribetCocycles_le_cocycles₁ T)
  set ℋ := ribetClassesKerEval w ρ T
  set K := ⨅ g ∈ A, LinearMap.ker (H1Eval (Rep.of ρ) g)
  -- At the elements of `A`, evaluations of classes are values of cocycles.
  have hK (c : cocycles₁ (Rep.of ρ)) : H1π _ c ∈ K ↔ ∀ g ∈ A, c g = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
    exact forall₂_congr fun g hg ↦ H1Eval_H1π_eq_zero_iff_of_eq_one (by simpa using hA g hg) c
  have hmemZ₀ {c : G → V} (hc : c ∈ Z ⊓ Submodule.pi A fun _ ↦ ⊥) : c ∈ Z ∧ ∀ g ∈ A, c g = 0 :=
    ⟨(Submodule.mem_inf.1 hc).1,
      fun g hg ↦ (Submodule.mem_bot k).1 (Submodule.mem_pi.1 (Submodule.mem_inf.1 hc).2 g hg)⟩
  refine Submodule.hasTriangleCost_iff.2 ⟨A, fun j hj c hc h₁ h₂ ↦ ?_, fun Z₁ hZ₁ h₀ hφZ ↦ ?_⟩
  · exact ha j hj ⟨c, hZc (hmemZ₀ hc).1⟩
      (H1π_mem_ribetClassesKerEval_of_isCharacterCocycle hρ hZ (hmemZ₀ hc).1) (hmemZ₀ hc).2 h₁ h₂
  -- `Z ⧸ Z₀` injects into `ℋ ⧸ ℋ₀` under the class map.
  let f : Z →ₗ[k] ℋ := LinearMap.codRestrict ℋ ((H1π (Rep.of ρ)).hom ∘ₗ Submodule.inclusion hZc)
    fun c ↦ H1π_mem_ribetClassesKerEval_of_isCharacterCocycle hρ hZ
      (c := Submodule.inclusion hZc c) c.property
  have h₁ := LinearMap.length_quotient_le_of_comap_eq
    (p := (Submodule.pi A fun _ ↦ ⊥).comap Z.subtype) (q := K.comap ℋ.subtype) f
    (Submodule.ext fun c ↦ by
      simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.codRestrict_apply, f,
        LinearMap.comp_apply, hK, Submodule.mem_pi, Submodule.mem_bot]
      rfl) -- `inclusion` keeps the underlying function, so this holds by definition
  -- The image `ℋ₁` of `Z₁` satisfies the conditions of the class triangle cost.
  have hZ₁c : Z₁ ≤ cocycles₁ (Rep.of ρ) := fun c hc ↦ hZc (hmemZ₀ (hZ₁ hc)).1
  let F := (H1π (Rep.of ρ)).hom ∘ₗ Submodule.inclusion hZ₁c
  let ℋ₁ := LinearMap.range F
  have hmem {x} (hx : x ∈ ℋ₁) : ∃ c : cocycles₁ (Rep.of ρ), ⇑c ∈ Z₁ ∧ H1π _ c = x := by
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.1 hx
    exact ⟨Submodule.inclusion hZ₁c c, c.property, rfl⟩
  -- A member `c` of `Z₁` with `C' [c] = 0` has `C c = 0`.
  have h₃ := Submodule.length_quotient_torsionBy_le_of_surjective (C := C)
    (f := F.rangeRestrict) F.surjective_rangeRestrict
    fun c hc ↦ Subtype.ext (smul_eq_zero_of_smul_H1π_eq_zero hρ hZ hγ hC haC
      (c := Submodule.inclusion hZ₁c c) (hmemZ₀ (hZ₁ c.property)).1
      (by simpa [F] using congrArg Subtype.val hc))
  refine (add_le_add h₁ h₃).trans (hb ℋ₁ (fun x hx ↦ ?_) (fun x hx j ↦ ?_) fun c' hc' j hj ↦ ?_)
  · obtain ⟨c, hc, rfl⟩ := hmem hx
    exact Submodule.mem_inf.2 ⟨H1π_mem_ribetClassesKerEval_of_isCharacterCocycle hρ hZ
      (hmemZ₀ (hZ₁ hc)).1, (hK c).2 (hmemZ₀ (hZ₁ hc)).2⟩
  · obtain ⟨c, hc, rfl⟩ := hmem hx
    rw [H1Eval_H1π, H1Eval_H1π, (h₀ _ hc j).1, (h₀ _ hc j).2]
    exact ⟨Submodule.Quotient.mk_zero _, Submodule.Quotient.mk_zero _⟩
  · obtain ⟨c, hc, hcc'⟩ := hmem hc'
    rw [← apply_eq_apply_of_H1π_eq (hφ j hj) hcc', ← apply_eq_apply_of_H1π_eq (hφ' j hj) hcc']
    exact hφZ _ hc j hj

/-- *Detection of classes gives detection of character cocycles.* Let {lean}`ρ` act by {lean}`χ`,
and let every $`\rho g - 1` be a multiple of {lean}`ρ a - 1`. If the character classes are detected
by $`(a; s)`, then every module {lean}`Z` of character cocycles for {lean}`χ` is detected by
{lean}`s ∪ {a}`. -/
theorem isDetectedBy_of_isClassDetectedBy {s : Set G}
    (hdvd : ∀ g, ∃ r : k, ∀ v, ρ g v - v = r • (ρ a v - v))
    (h : (ribetClassesKerEval w ρ T).IsClassDetectedBy a s) : Z.IsDetectedBy (s ∪ {a}) := by
  refine Submodule.isDetectedBy_iff.2 fun c hc hcs ↦ ?_
  have hZc := (le_ribetCocycles_of_isCharacterCocycle hρ hZ).trans (ribetCocycles_le_cocycles₁ T)
  have ha := hcs a (Set.mem_union_right _ rfl)
  have h0 : H1π (Rep.of ρ) ⟨c, hZc hc⟩ = 0 :=
    h _ (H1π_mem_ribetClassesKerEval_of_isCharacterCocycle hρ hZ hc)
      (by rw [H1Eval_H1π]; exact (congrArg _ ha).trans (Submodule.Quotient.mk_zero _))
      fun g hg ↦ by
        rw [H1Eval_H1π]
        exact (congrArg _ (hcs g (Set.mem_union_left _ hg))).trans (Submodule.Quotient.mk_zero _)
  obtain ⟨y, hy⟩ := (H1π_eq_zero_iff_exists_forall _).1 h0
  -- `Rep.of ρ` acts by `ρ` and the cocycle `⟨c, _⟩` coerces to `c`, both by definition.
  have hy' (g : G) : ρ g y - y = c g := hy g
  funext g
  obtain ⟨r, hr⟩ := hdvd g
  rw [Pi.zero_apply, ← hy', hr, hy', ha, smul_zero]

end Character

section Quotient

variable {M : Type*} [AddCommMonoid M] [Module k M] {w : G → M} {χ : G → k} {T : Set G}
  {γ a : G} {p : k} {ρ : Representation k G (k ⧸ Ideal.span {p})}
  {Z : Submodule k (G → k ⧸ Ideal.span {p})} (hρ : ∀ g v, ρ g v = χ g • v)
  (hZ : ∀ c ∈ Z, IsCharacterCocycle w χ T γ a c)
include hρ hZ

/-- *Class triangle costs give triangle costs of character cocycles, modulo {lean}`p`.* Let
{lean}`ρ` act on $`k / (p)` by the character {lean}`χ`, with {lean}`χ γ = 1`, let {lean}`p` divide
$`\chi (\varphi j) - 1` and $`\chi (\varphi' j) - 1` for $`j \in I`, and let $`C' \mid C`, with
$`(\chi a - 1) C' \mid C` unless {lean}`p` divides every $`\chi g - 1`. If the character classes
have class triangle cost $`(I, C, C', b)`, then every module {lean}`Z` of character cocycles for
{lean}`χ` has triangle cost $`(I, C, b)`. -/
theorem hasTriangleCost_of_hasClassTriangleCost_of_dvd {J : Type*} [LinearOrder J]
    {τ τ' φ φ' : J → G} {I : Finset J} {C C' : k} {b : ℕ∞} (hγ : χ γ = 1)
    (hφ : ∀ j ∈ I, p ∣ χ (φ j) - 1) (hφ' : ∀ j ∈ I, p ∣ χ (φ' j) - 1) (hC : C' ∣ C)
    (haC : (∀ g, p ∣ χ g - 1) ∨ (χ a - 1) * C' ∣ C)
    (h : (ribetClassesKerEval w ρ T).HasClassTriangleCost τ τ' φ φ' I C C' b) :
    Z.HasTriangleCost τ τ' φ φ' I C b :=
  have h₁ {g : G} (hg : p ∣ χ g - 1) : ρ g = 1 := Representation.eq_one_of_dvd_sub_one (hρ g) hg
  hasTriangleCost_of_hasClassTriangleCost hρ hZ hγ (fun j hj ↦ h₁ (hφ j hj))
    (fun j hj ↦ h₁ (hφ' j hj)) hC (haC.imp_left fun h g ↦ h₁ (h g)) h

/-- *Detection of classes gives detection of character cocycles, modulo {lean}`p`.* Let {lean}`ρ`
act on $`k / (p)` by {lean}`χ`, let every $`\chi g - 1` be a multiple of {lean}`χ a - 1` modulo
{lean}`p`, and let $`a \in s`. If the character classes are detected by $`(a; s \setminus \{a\})`,
then every module {lean}`Z` of character cocycles for {lean}`χ` is detected by {lean}`s`. -/
theorem isDetectedBy_of_isClassDetectedBy_of_dvd {s : Set G}
    (hdvd : ∀ g, ∃ r : k, p ∣ χ g - 1 - r * (χ a - 1)) (ha : a ∈ s)
    (h : (ribetClassesKerEval w ρ T).IsClassDetectedBy a (s \ {a})) : Z.IsDetectedBy s := by
  have hdvd' (g : G) : ∃ r : k, ∀ v, ρ g v - v = r • (ρ a v - v) := by
    obtain ⟨r, hr⟩ := hdvd g
    refine ⟨r, fun v ↦ ?_⟩
    rw [hρ, hρ]
    have hr' : _ • v = 0 := Module.mem_annihilator.1
      (Ideal.annihilator_quotient (I := Ideal.span {p}) ▸ Ideal.mem_span_singleton.2 hr) v
    linear_combination (norm := module) hr'
  simpa [Set.sdiff_union_self, Set.union_eq_left.2 (Set.singleton_subset_iff.2 ha)] using
    isDetectedBy_of_isClassDetectedBy hρ hZ hdvd' h

end Quotient

end TauCeti
