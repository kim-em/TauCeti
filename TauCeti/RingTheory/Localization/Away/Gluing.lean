/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Gluing elements of localizations along a family generating the unit ideal

Let $`B` be a commutative semiring and $`(g_i)` a family of elements generating the unit ideal, so
that the basic open subsets $`D(g_i)` cover $`\operatorname{Spec} B`. Elements $`x_i \in B[1/g_i]`
whose images in every $`B[1/(g_ig_j)]` agree are the images of a unique element of $`B`. This is the
sheaf property of the structure sheaf of $`\operatorname{Spec} B` for a cover by basic opens.

Mathlib states this as {name}`Localization.existsUnique_algebraMap_eq_of_span_eq_top`, for the
localizations {name}`Localization.Away` $`a` at the elements $`a` of a subset of $`B`. Here the
cover is an arbitrary family, which may repeat elements, the localizations are arbitrary
{name}`IsLocalization.Away` models, and the maps to $`B[1/(g_ig_j)]` are any ring homomorphisms
compatible with the maps from $`B` (they are unique, for instance
{name}`IsLocalization.Away.awayToAwayRight`). This is the form in which the sheaf property is met by
a presheaf whose sections over the members of a cover and over their pairwise intersections are only
known to be localizations of $`B`.

The second statement is relative to a basic open $`D(s)`: the members of the cover and their
pairwise intersections are $`D(\sigma_i)` and $`D(\sigma_i\sigma_j)` inside $`D(s)`, and the rings
involved are all localizations of the same base ring. This is how the sections of a presheaf over
rational subsets of an adic spectrum arise for a discrete Huber ring.

## Main results

* {forward}`IsLocalization.Away.injective_of_mul_self`: a ring homomorphism
  $`B[1/g] \to B[1/(g \cdot g)]` compatible with the maps from $`B` is injective.
* {forward}`IsLocalization.Away.existsUnique_algebraMap_eq_of_span_eq_top`: compatible elements of
  the localizations $`B[1/g_i]` come from a unique element of $`B`.
* {forward}`IsLocalization.Away.existsUnique_forall_eq_of_span_eq_top`: if the $`\sigma_i` generate
  the unit ideal of $`R[1/s]`, compatible elements of the localizations $`R[1/\sigma_i]` come from a
  unique element of $`R[1/s]`.

The same localness holds for ideals and elements, for any localizations $`B[1/g_i]` of a commutative
semiring: an ideal whose images in all the $`B[1/g_i]` are the unit ideal is the unit ideal
({forward}`Ideal.eq_top_of_map_algebraMap_away_eq_top`), and two elements whose images all agree are
equal ({forward}`IsLocalization.Away.eq_of_span_eq_top`, with the zero form
{forward}`IsLocalization.Away.eq_zero_of_span_eq_top`). Mathlib states these for a subset of
generators as
{name (scope := "Mathlib.RingTheory.LocalProperties.Submodule")}`Submodule.eq_top_of_isLocalized'_span`,
{name (scope := "Mathlib.RingTheory.LocalProperties.Submodule")}`Module.eq_of_isLocalized_span` and
{name (scope := "Mathlib.RingTheory.LocalProperties.Submodule")}`Module.eq_zero_of_isLocalized_span`;
here the family is indexed and may repeat elements, and
{forward}`IsLocalization.Away.eq_of_span_eq_top` follows the proof of
{name (scope := "Mathlib.RingTheory.LocalProperties.Submodule")}`Module.eq_of_isLocalized_span`. The
set-indexed form of the ideal statement is
{forward}`Ideal.eq_top_of_map_algebraMap_away_eq_top_of_span_eq_top`, and
{forward}`IsLocalization.Away.le_map_of_mul_mem` bounds an ideal of $`A[1/f]` by the image of an
ideal of $`A`.

## References

* [Stacks Project, Lemma 10.24.1 (Tag 00EJ)](https://stacks.math.columbia.edu/tag/00EJ).
-/

public section

namespace IsLocalization.Away

section Spec

variable {B : Type*} [CommSemiring B] {ι : Type*} {g : ι → B}
  {Bi : ι → Type*} [∀ i, CommSemiring (Bi i)] [∀ i, Algebra B (Bi i)]
  [∀ i, IsLocalization.Away (g i) (Bi i)]
  {Bij : ι → ι → Type*} [∀ i j, CommSemiring (Bij i j)] [∀ i j, Algebra B (Bij i j)]
  [∀ i j, IsLocalization.Away (g i * g j) (Bij i j)]

/-- A ring homomorphism $`B[1/g] \to B[1/(g \cdot g)]` compatible with the maps from {lean}`B` is
injective: $`g \cdot g` is already invertible in $`B[1/g]`, so both rings are localizations of
{lean}`B` away from $`g \cdot g`. -/
theorem injective_of_mul_self {g : B} {Bg Bgg : Type*} [CommSemiring Bg]
    [CommSemiring Bgg] [Algebra B Bg] [Algebra B Bgg] [IsLocalization.Away g Bg]
    [IsLocalization.Away (g * g) Bgg] {ρ : Bg →+* Bgg}
    (hρ : ∀ b, ρ (algebraMap B Bg b) = algebraMap B Bgg b) : Function.Injective ρ :=
  have := mul_of_isUnit (S := Bg) g g (algebraMap_isUnit g)
  (IsLocalization.bijective (.powers (g * g)) ρ (RingHom.ext hρ)).1

variable {ρl : ∀ i j, Bi i →+* Bij i j} {ρr : ∀ i j, Bi j →+* Bij i j}
  (hρl : ∀ i j b, ρl i j (algebraMap B (Bi i) b) = algebraMap B (Bij i j) b)
  (hρr : ∀ i j b, ρr i j (algebraMap B (Bi j) b) = algebraMap B (Bij i j) b)
include hρl hρr

/-- Members of a compatible family at two indices with the same element {lean}`g k = g i` determine
each other: an element of {lean}`B` mapping to {lean}`x k` maps to {lean}`x i`. -/
private theorem algebraMap_eq_of_eq {x : ∀ i, Bi i} (hx : ∀ i j, ρl i j (x i) = ρr i j (x j))
    {i k : ι} (hki : g k = g i) {b : B} (hb : algebraMap B (Bi k) b = x k) :
    algebraMap B (Bi i) b = x i := by
  have : IsLocalization.Away (g i * g i) (Bij i k) := by
    rw [← congrArg (g i * ·) hki]
    infer_instance
  refine injective_of_mul_self (g := g i) (Bg := Bi i) (Bgg := Bij i k) (hρl i k) ?_
  rw [hx, ← hb, hρl, hρr]

variable (hg : Ideal.span (Set.range g) = ⊤)
include hg

/-- *Gluing along a family generating the unit ideal.* Let $`(g_i)` generate the unit ideal of
{lean}`B`, and let $`x_i \in B[1/g_i]` have the same images in $`B[1/(g_ig_j)]` for all $`i` and
$`j`, along ring homomorphisms compatible with the maps from {lean}`B`. Then the $`x_i` are the
images of a unique element of {lean}`B`. The family may be infinite and may repeat elements. -/
theorem existsUnique_algebraMap_eq_of_span_eq_top (x : ∀ i, Bi i)
    (hx : ∀ i j, ρl i j (x i) = ρr i j (x j)) :
    ∃! b : B, ∀ i, algebraMap B (Bi i) b = x i := by
  classical
  -- Index the members of the range of `g` by a chosen preimage.
  let s : Set B := Set.range g
  choose k hk using fun a : s ↦ a.property
  -- Ring homomorphisms between `B[1/g (k a)]` and `Localization.Away a` in both directions.
  have hu₁ (a : s) : IsUnit (algebraMap B (Localization.Away a.val) (g (k a))) :=
    hk a ▸ IsLocalization.Away.algebraMap_isUnit _
  have hu₂ (a : s) : IsUnit (algebraMap B (Bi (k a)) a.val) :=
    hk a ▸ IsLocalization.Away.algebraMap_isUnit _
  let φ (a : s) : Bi (k a) →+* Localization.Away a.val := IsLocalization.Away.lift _ (hu₁ a)
  let ψ (a : s) : Localization.Away a.val →+* Bi (k a) := IsLocalization.Away.lift _ (hu₂ a)
  have hφ (a : s) (b : B) : φ a (algebraMap B _ b) = algebraMap B _ b :=
    IsLocalization.Away.lift_eq _ _ b
  have hψφ (a : s) (y : Bi (k a)) : ψ a (φ a y) = y :=
    RingHom.congr_fun (f := (ψ a).comp (φ a)) (g := RingHom.id _) (IsLocalization.ringHom_ext
      (.powers (g (k a))) <|
      RingHom.ext fun b ↦ by simp [φ, ψ, IsLocalization.Away.lift_eq]) y
  -- The images `φ a (x (k a))` are compatible in the sense of Mathlib's statement for subsets.
  have hu₃ (a c : s) :
      IsUnit (algebraMap B (Localization.Away (a.val * c.val)) (g (k a) * g (k c))) :=
    hk a ▸ hk c ▸ IsLocalization.Away.algebraMap_isUnit _
  let θ (a c : s) : Bij (k a) (k c) →+* Localization.Away (a.val * c.val) :=
    IsLocalization.Away.lift _ (hu₃ a c)
  have hθ (a c : s) (b : B) : θ a c (algebraMap B _ b) = algebraMap B _ b :=
    IsLocalization.Away.lift_eq _ _ b
  have hleft (a c : s) (y : Bi (k a)) :
      IsLocalization.Away.awayToAwayRight a.val c.val (φ a y) = θ a c (ρl _ _ y) :=
    RingHom.congr_fun (f := (IsLocalization.Away.awayToAwayRight
      (P := Localization.Away (a.val * c.val)) a.val c.val).comp (φ a)) (g := (θ a c).comp (ρl _ _))
      (IsLocalization.ringHom_ext
      (.powers (g (k a))) <| RingHom.ext fun b ↦ by
        simp [hφ, hθ, hρl, IsLocalization.Away.awayToAwayRight_eq]) y
  have hright (a c : s) (y : Bi (k c)) :
      IsLocalization.Away.awayToAwayLeft c.val a.val (φ c y) = θ a c (ρr _ _ y) :=
    RingHom.congr_fun (f := (IsLocalization.Away.awayToAwayLeft
      (P := Localization.Away (a.val * c.val)) c.val a.val).comp (φ c)) (g := (θ a c).comp (ρr _ _))
      (IsLocalization.ringHom_ext
      (.powers (g (k c))) <| RingHom.ext fun b ↦ by
        simp [hφ, hθ, hρr, IsLocalization.Away.awayToAwayLeft_eq]) y
  obtain ⟨b, hb, hbu⟩ := Localization.existsUnique_algebraMap_eq_of_span_eq_top s hg
    (fun a ↦ φ a (x (k a))) fun a c ↦ by rw [hleft, hright, hx]
  -- `b` is a preimage of each chosen `x (k a)`, and so of every `x i` by compatibility.
  have hbk (a : s) : algebraMap B (Bi (k a)) b = x (k a) := by
    rw [← hψφ a (x (k a)), ← hb a]
    exact (IsLocalization.Away.lift_eq a.val (hu₂ a) b).symm
  refine ⟨b, fun i ↦ algebraMap_eq_of_eq hρl hρr hx (hk ⟨g i, i, rfl⟩) (hbk _),
    fun b' hb' ↦ hbu b' fun a ↦ ?_⟩
  rw [← hb' (k a), hφ]

end Spec

section BasicOpen

variable {R : Type*} [CommSemiring R] {S : Type*} [CommSemiring S] [Algebra R S] {ι : Type*}
  {σ : ι → R}
  {Si : ι → Type*} [∀ i, CommSemiring (Si i)] [∀ i, Algebra R (Si i)]
  [∀ i, IsLocalization.Away (σ i) (Si i)]
  {Sij : ι → ι → Type*} [∀ i j, CommSemiring (Sij i j)] [∀ i j, Algebra R (Sij i j)]
  [∀ i j, IsLocalization.Away (σ i * σ j) (Sij i j)]

/-- *Gluing over a basic open.* Let $`S = R[1/s]`, and let $`(\sigma_i)` be a family whose images
generate the unit ideal of {lean}`S`, so that the $`D(\sigma_i)` cover $`D(s)` in
$`\operatorname{Spec} R`. Let $`S_i = R[1/\sigma_i]` and $`S_{ij} = R[1/(\sigma_i\sigma_j)]`, with
ring homomorphisms $`S \to S_i`, $`S_i \to S_{ij}` and $`S_j \to S_{ij}` compatible with the maps
from {lean}`R`. If $`x_i \in S_i` have the same images in every $`S_{ij}`, they are the images of a
unique element of {lean}`S`.

The case $`s = 1` is {name}`IsLocalization.Away.existsUnique_algebraMap_eq_of_span_eq_top`, which
this reduces to: since {lean}`s` becomes a unit in $`S_i`, the ring $`S_i` is also the localization
of {lean}`S` away from the image of $`\sigma_i`. -/
theorem existsUnique_forall_eq_of_span_eq_top (s : R) [IsLocalization.Away s S]
    (hσ : Ideal.span (Set.range fun i ↦ algebraMap R S (σ i)) = ⊤)
    {ρ : ∀ i, S →+* Si i} (hρ : ∀ i r, ρ i (algebraMap R S r) = algebraMap R (Si i) r)
    {ρl : ∀ i j, Si i →+* Sij i j} {ρr : ∀ i j, Si j →+* Sij i j}
    (hρl : ∀ i j r, ρl i j (algebraMap R (Si i) r) = algebraMap R (Sij i j) r)
    (hρr : ∀ i j r, ρr i j (algebraMap R (Si j) r) = algebraMap R (Sij i j) r)
    (x : ∀ i, Si i) (hx : ∀ i j, ρl i j (x i) = ρr i j (x j)) :
    ∃! b : S, ∀ i, ρ i b = x i := by
  classical
  let g (i : ι) : S := algebraMap R S (σ i)
  -- `s` is a unit in every `Si i` and every `Sij i j`, so these are localizations away from
  -- `s * σ i` and `s * (σ i * σ j)`, as are the localizations of `S` away from `g i` and
  -- `g i * g j`.
  have hs : IsUnit (algebraMap R S s) := IsLocalization.Away.algebraMap_isUnit s
  have hsi (i : ι) : IsUnit (algebraMap R (Si i) s) := by
    rw [← hρ]
    exact hs.map _
  have hsij (i j : ι) : IsUnit (algebraMap R (Sij i j) s) := by
    rw [← hρl, ← hρ]
    exact (hs.map _).map _
  have _ (i : ι) : IsLocalization.Away (s * σ i) (Si i) := mul_of_isUnit' _ _ (hsi i)
  have _ (i j : ι) : IsLocalization.Away (s * (σ i * σ j)) (Sij i j) :=
    mul_of_isUnit' _ _ (hsij i j)
  let Bi (i : ι) := Localization.Away (g i)
  let Bij (i j : ι) := Localization.Away (algebraMap R S (σ i * σ j))
  have _ (i j : ι) : IsLocalization.Away (g i * g j) (Bij i j) := by
    simp only [g, Bij, ← map_mul]
    infer_instance
  let ci (i : ι) : Si i ≃ₐ[R] Bi i := IsLocalization.algEquiv (.powers (s * σ i)) _ _
  let cij (i j : ι) : Sij i j ≃ₐ[R] Bij i j :=
    IsLocalization.algEquiv (.powers (s * (σ i * σ j))) _ _
  -- transport the family to the localizations `Bi i` of `S`
  have hc (i : ι) (b : S) : ci i (ρ i b) = algebraMap S (Bi i) b :=
    RingHom.congr_fun (f := (ci i : Si i →+* Bi i).comp (ρ i)) (IsLocalization.ringHom_ext
      (.powers s) <| RingHom.ext fun r ↦ by simp [hρ, ← IsScalarTower.algebraMap_apply]) b
  have hcl (i j : ι) (b : S) : cij i j (ρl i j (ρ i b)) = algebraMap S (Bij i j) b :=
    RingHom.congr_fun (f := (cij i j : Sij i j →+* Bij i j).comp ((ρl i j).comp (ρ i)))
      (IsLocalization.ringHom_ext (.powers s) <| RingHom.ext fun r ↦ by
        simp [hρ, hρl, ← IsScalarTower.algebraMap_apply]) b
  have hcr (i j : ι) (b : S) : cij i j (ρr i j (ρ j b)) = algebraMap S (Bij i j) b :=
    RingHom.congr_fun (f := (cij i j : Sij i j →+* Bij i j).comp ((ρr i j).comp (ρ j)))
      (IsLocalization.ringHom_ext (.powers s) <| RingHom.ext fun r ↦ by
        simp [hρ, hρr, ← IsScalarTower.algebraMap_apply]) b
  have hci (i : ι) (b : S) : (ci i).symm (algebraMap S (Bi i) b) = ρ i b := by
    rw [← hc, AlgEquiv.symm_apply_apply]
  obtain ⟨b, hb, hbu⟩ := existsUnique_algebraMap_eq_of_span_eq_top (Bi := Bi) (Bij := Bij)
    (ρl := fun i j ↦ (cij i j : Sij i j →+* Bij i j).comp ((ρl i j).comp (ci i).symm))
    (ρr := fun i j ↦ (cij i j : Sij i j →+* Bij i j).comp ((ρr i j).comp (ci j).symm))
    (fun i j b ↦ by simp [hci, hcl]) (fun i j b ↦ by simp [hci, hcr]) hσ
    (fun i ↦ ci i (x i)) fun i j ↦ by simp [hx]
  refine ⟨b, fun i ↦ (ci i).injective (by rw [hc, hb]), fun b' hb' ↦ hbu b' fun i ↦ ?_⟩
  rw [← hc, hb']

end BasicOpen

end IsLocalization.Away

section Localness

variable {A : Type*} [CommSemiring A] {ι : Type*} {f : ι → A}
  {S : ι → Type*} [∀ k, CommSemiring (S k)] [∀ k, Algebra A (S k)]
  [∀ k, IsLocalization.Away (f k) (S k)]

/-- An ideal whose images in the localizations $`A[1/f_k]` at a family generating the unit ideal
are all the unit ideal is the unit ideal. -/
theorem Ideal.eq_top_of_map_algebraMap_away_eq_top (hf : Ideal.span (Set.range f) = ⊤)
    {I : Ideal A} (hI : ∀ k, I.map (algebraMap A (S k)) = ⊤) : I = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 <|
    Submodule.mem_of_span_eq_top_of_smul_pow_mem I (Set.range f) hf 1 ?_
  rintro ⟨_, k, rfl⟩
  -- `I` meets the powers of `f k`, as its image in `A[1/f k]` is the unit ideal.
  have := mt (IsLocalization.map_algebraMap_ne_top_iff_disjoint (Submonoid.powers (f k))
    (S := S k) I).2 (not_not.2 (hI k))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Set.not_disjoint_iff.1 this
  exact ⟨n, by simpa using hn⟩

/-- Two elements whose images in the localizations $`A[1/f_k]` at a family generating the unit ideal
all agree are equal. -/
theorem IsLocalization.Away.eq_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤) {a b : A}
    (h : ∀ k, algebraMap A (S k) a = algebraMap A (S k) b) : a = b := by
  have := Submodule.mem_of_span_eq_top_of_smul_pow_mem (Module.eqIdeal A a b) (Set.range f) hf 1 ?_
  · simpa [Module.eqIdeal] using this
  rintro ⟨_, k, rfl⟩
  -- A power of `f k` equalizes `a` and `b`, as they agree in `A[1/f k]`.
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (f k)) (S k)).1 (h k)
  exact ⟨n, by simpa [Module.eqIdeal] using hn⟩

/-- An element whose images in the localizations $`A[1/f_k]` at a family generating the unit ideal
all vanish is zero. -/
theorem IsLocalization.Away.eq_zero_of_span_eq_top (hf : Ideal.span (Set.range f) = ⊤) {a : A}
    (ha : ∀ k, algebraMap A (S k) a = 0) : a = 0 :=
  eq_of_span_eq_top hf fun k ↦ by rw [ha k, map_zero]

end Localness

/-- An ideal whose images in the localizations $`A[1/g]` at the elements $`g` of a set generating
the unit ideal are all the unit ideal is the unit ideal. -/
theorem Ideal.eq_top_of_map_algebraMap_away_eq_top_of_span_eq_top {A : Type*} [CommSemiring A]
    {s : Set A} (hs : Ideal.span s = ⊤) {I : Ideal A}
    (hI : ∀ g ∈ s, I.map (algebraMap A (Localization.Away g)) = ⊤) : I = ⊤ :=
  Ideal.eq_top_of_map_algebraMap_away_eq_top (f := ((↑) : s → A))
    (S := fun g ↦ Localization.Away (g : A)) (by rwa [Subtype.range_coe]) fun g ↦ hI g g.property

/-- If $`f c \in K` whenever $`c / 1 \in J`, then the ideal {lean}`J` of $`A[1/f]` lies in the image
of {lean}`K`. -/
theorem IsLocalization.Away.le_map_of_mul_mem {A : Type*} [CommSemiring A] {f : A}
    {S : Type*} [CommSemiring S] [Algebra A S] [IsLocalization.Away f S] (J : Ideal S)
    {K : Ideal A} (hT : ∀ c, algebraMap A S c ∈ J → f * c ∈ K) :
    J ≤ K.map (algebraMap A S) := by
  rw [← IsLocalization.map_under (M := Submonoid.powers f) (J := J), Ideal.map_le_iff_le_comap]
  intro c hc
  have hfc := Ideal.mem_map_of_mem (algebraMap A S) (hT c hc)
  have hu := IsLocalization.Away.algebraMap_isUnit (S := S) f
  have := Ideal.mul_mem_left _ (↑(hu.unit⁻¹)) hfc
  rwa [map_mul, ← mul_assoc, IsUnit.val_inv_mul, one_mul] at this
