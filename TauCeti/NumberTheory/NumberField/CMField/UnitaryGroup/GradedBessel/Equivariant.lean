/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.UnipotentChar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
import scripts.DocRoles

set_option doc.verso true

/-!
# The unipotent character and equivariant functions on the adelic Bessel group

Let $`Y` be a grading of the hermitian space $`V = (J, x)` over a CM field $`E`, with shift
$`\mathfrak{e}`, and let $`\psi` be an additive character of the adeles
$`\mathbb{A} = E_{\infty} \times \mathbb{A}_f` of $`E`. The *unipotent character* of $`G(s)` is
$`\psi_U(g) = \psi(tr(\mathfrak{e} g))`, where $`g` is read in rational coordinates and in the
grading at the infinite and at the finite places
({forward}`TauCeti.FramedHermitianSpace.besselUnipotentChar`). For the standard character twisted by
$`j / 2`, for a fixed purely imaginary unit $`j`, this is the character
$`u \mapsto \psi(\tfrac{1}{2} j \operatorname{tr}(\mathfrak{e} u))`.

Write $`U^{\ge d}` for the $`g` whose graded coordinates $`g` have $`g - 1` raising the grade by at
least $`d` at every place ({forward}`TauCeti.FramedHermitianSpace.besselUnipotentFiltration`). Then
$`\psi_U` is multiplicative on $`U^{\ge2}`, trivial on the rational points when $`\psi` is trivial
on $`E`, and invariant under conjugation by the image $`\sigma(a)` of $`a \in U(X)(\mathbb{A})`.

A function $`W` on the adelic Bessel group $`R(\mathbb{A})` is *equivariant*
({forward}`TauCeti.FramedHermitianSpace.IsBesselEquivariant`) if it is continuous, left invariant
under $`R(E)`, and $`W(u r) = \psi_U(u) W(r)` for $`u \in R(\mathbb{A}) \cap U^{\ge2}`. For a
function $`F` on $`U(X)(\mathbb{A})`, put $`\mathcal{W}_F(r) = \psi_U(r \sigma(p(r))^{-1}) F(p(r))`,
with $`p` the Levi projection ({forward}`TauCeti.FramedHermitianSpace.besselSourceFn`); for
$`F = \varphi_t` the function $`a \mapsto t(\rho(a_{\infty})^{-1} \varphi(a_f))` of an algebraic
modular form $`\varphi` ({name}`Representation.adelicFunction`) this is the function
$`\mathcal{W}_{\varphi}` attached to $`\varphi`. Then $`\mathcal{W}_F(u \sigma(a)) = \psi_U(u) F(a)`
for $`u \in U`. When $`N \ne 0` and the string has odd length, $`\mathcal{W}_F` is equivariant when
$`\psi` is continuous and trivial on $`E` and $`F` is continuous and invariant under the rational
points of $`U(X)`; in particular for $`F = \varphi_t` with $`\varphi` locally constant and
$`z \mapsto t(\rho(z) w)` continuous for every $`w`. Every equivariant $`W` with
$`W(\sigma(a)) = F(a)` is $`\mathcal{W}_F`.

## Main definitions

* {forward}`TauCeti.FramedHermitianSpace.besselUnipotentFiltration`: the subgroups $`U^{\ge d}` of
  $`G(s)`.
* {forward}`TauCeti.FramedHermitianSpace.besselUnipotentChar`: the unipotent character $`\psi_U`.
* {forward}`TauCeti.FramedHermitianSpace.IsBesselEquivariant`: equivariant functions on
  $`R(\mathbb{A})`.
* {forward}`TauCeti.FramedHermitianSpace.besselSourceFn`: the function $`\mathcal{W}_F`.

## Main results

* {forward}`TauCeti.FramedHermitianSpace.besselUnipotentChar_mul`,
  {forward}`TauCeti.FramedHermitianSpace.besselUnipotentChar_eq_one_of_mem_rationalPoints`,
  {forward}`TauCeti.FramedHermitianSpace.besselUnipotentChar_besselLeviSection_mul_mul_inv`: the
  laws of $`\psi_U`.
* {forward}`TauCeti.FramedHermitianSpace.besselSourceFn_mul_besselLeviSection`:
  $`\mathcal{W}_F(u \sigma(a)) = \psi_U(u) F(a)`, in particular $`\mathcal{W}_F(\sigma(a)) = F(a)`
  ({forward}`TauCeti.FramedHermitianSpace.besselSourceFn_besselLeviSection`).
* {forward}`TauCeti.FramedHermitianSpace.isBesselEquivariant_besselSourceFn`,
  {forward}`TauCeti.FramedHermitianSpace.IsBesselEquivariant.eq_besselSourceFn`: existence and
  uniqueness of the equivariant function with given values on $`U(X)(\mathbb{A})`, for odd string
  length and $`N \ne 0`.
* {forward}`TauCeti.FramedHermitianSpace.isBesselEquivariant_besselSourceFn_adelicFunction`:
  $`\mathcal{W}_{\varphi}` is equivariant for an algebraic modular form $`\varphi` on $`U(X)`.

## Attribution

Adapted from the source's New.Grading.unipotentChar, its multiplicativity lemma, its lemma on the
value at elements of Gamma, its conjugation lemma, the source's New.Grading.IsEquivariant, the
source's New.Grading.sourceFn, its multiplicativity lemma for the source function, the lemma that
the source function is equivariant and the lemma that every equivariant function equals the source
function in
[src/Lib/Weil/Periods/Equivariant.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/Periods/Equivariant.lean)
of leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, Copyright 2026
Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There $`\psi` is the
standard character twisted by $`j / 2` and $`F` the coefficient of an algebraic form; here both are
parameters.
-/

public section
noncomputable section

open Matrix NumberField TauCeti adelicUnitaryGroup
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s) {X : Type*} [Fintype X]
  [DecidableEq X] {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-! ### The degree filtration of the unipotent subgroup -/

/-- The {lean}`d`-th term $`U^{\ge d}` of the degree filtration of the unipotent subgroup of
$`G(s)`: the $`g` whose graded coordinates $`g` have $`g - 1` raising the grade by at least
{lean}`d`, at the infinite and at the finite places. -/
def besselUnipotentFiltration (d : ℤ) : Subgroup (adelicUnitaryGroup E s) :=
  (gradedUnipotentFiltration X m _ d).comap (V.infiniteGradedCoords Y) ⊓
    (gradedUnipotentFiltration X m _ d).comap (V.finiteGradedCoords Y)

/-- $`g \in U^{\ge d}` exactly when its graded coordinates lie in the {lean}`d`-th term of the
degree filtration at the infinite and at the finite places. -/
@[simp] theorem mem_besselUnipotentFiltration_iff {d : ℤ} {g : adelicUnitaryGroup E s} :
    g ∈ V.besselUnipotentFiltration Y d ↔
      V.infiniteGradedCoords Y g ∈ gradedUnipotentFiltration X m _ d ∧
        V.finiteGradedCoords Y g ∈ gradedUnipotentFiltration X m _ d :=
  -- `besselUnipotentFiltration` is by definition the intersection of the two preimages.
  Iff.rfl

/-- $`U^{\ge d}` lies in the unipotent subgroup $`U`. -/
theorem besselUnipotentFiltration_le_besselUnipotent (d : ℤ) :
    V.besselUnipotentFiltration Y d ≤ V.besselUnipotent Y := fun _ hg ↦
  have hg := (V.mem_besselUnipotentFiltration_iff Y).1 hg
  (V.mem_besselUnipotent_iff Y).2 ⟨gradedUnipotentFiltration_le_gradedUnipotent d hg.1,
    gradedUnipotentFiltration_le_gradedUnipotent d hg.2⟩

/-- For $`d \le 1`, $`U^{\ge d}` is the whole unipotent subgroup $`U`. -/
theorem besselUnipotentFiltration_eq_besselUnipotent {d : ℤ} (hd : d ≤ 1) :
    V.besselUnipotentFiltration Y d = V.besselUnipotent Y := by
  ext g
  simp [gradedUnipotentFiltration_eq_gradedUnipotent hd]

/-- The degree filtration $`d \mapsto U^{\ge d}` is decreasing. -/
theorem besselUnipotentFiltration_antitone : Antitone (V.besselUnipotentFiltration Y) :=
  fun _ _ hd _ hg ↦ (V.mem_besselUnipotentFiltration_iff Y).2
    ⟨gradedUnipotentFiltration_antitone hd ((V.mem_besselUnipotentFiltration_iff Y).1 hg).1,
      gradedUnipotentFiltration_antitone hd ((V.mem_besselUnipotentFiltration_iff Y).1 hg).2⟩

/-- For a string of odd length, $`U^{\ge2}` is the whole unipotent subgroup $`U`. -/
theorem besselUnipotentFiltration_two (hm : Odd m) :
    V.besselUnipotentFiltration Y 2 = V.besselUnipotent Y := by
  ext g
  simp [gradedUnipotentFiltration_two hm]

/-- Conjugation by the image $`\sigma(a)` of $`a \in U(X)(\mathbb{A})` preserves $`U^{\ge d}`. -/
theorem besselLeviSection_mul_mul_inv_mem_besselUnipotentFiltration {d : ℤ}
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) {u : adelicUnitaryGroup E s}
    (hu : u ∈ V.besselUnipotentFiltration Y d) :
    V.besselLeviSection Y a * u * (V.besselLeviSection Y a)⁻¹ ∈
      V.besselUnipotentFiltration Y d := by
  rw [mem_besselUnipotentFiltration_iff] at hu ⊢
  simp only [map_mul, map_inv, infiniteGradedCoords_besselLeviSection,
    finiteGradedCoords_besselLeviSection]
  exact ⟨gradedInclusion_mul_mul_inv_mem_gradedUnipotentFiltration _ hu.1,
    gradedInclusion_mul_mul_inv_mem_gradedUnipotentFiltration _ hu.2⟩

/-! ### The unipotent character -/

variable {M : Type*} [CommMonoid M] (ψ : AddChar 𝔸[E] M)

/-- The *unipotent character* $`\psi_U(g) = \psi(tr(\mathfrak{e} g))` of $`G(s)`, for the shift
$`\mathfrak{e}` of the grading and {lean}`g` read in rational coordinates and in the grading at the
infinite and at the finite places: the product of the unipotent characters of the graded coordinates
for the restrictions of {lean}`ψ` to $`E_{\infty}` and to $`\mathbb{A}_f`
({forward}`besselUnipotentChar_apply`). -/
def besselUnipotentChar (g : adelicUnitaryGroup E s) : M :=
  gradedUnipotentChar X m _ (algebraMap E (InfiniteAdeleRing E) c)
      (ψ.compAddMonoidHom (AddMonoidHom.inl _ _)) (V.infiniteGradedCoords Y g) *
    gradedUnipotentChar X m _ (algebraMap E 𝔸ᶠ[E] c)
      (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) (V.finiteGradedCoords Y g)

/-- $`\psi_U(g)` is the product of the unipotent characters of the graded coordinates $`g_{\infty}`
and $`g_f` for the restrictions of {lean}`ψ` to $`E_{\infty}` and to $`\mathbb{A}_f`. -/
theorem besselUnipotentChar_def (g : adelicUnitaryGroup E s) :
    V.besselUnipotentChar Y ψ g =
      gradedUnipotentChar X m _ (algebraMap E (InfiniteAdeleRing E) c)
          (ψ.compAddMonoidHom (AddMonoidHom.inl _ _)) (V.infiniteGradedCoords Y g) *
        gradedUnipotentChar X m _ (algebraMap E 𝔸ᶠ[E] c)
          (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) (V.finiteGradedCoords Y g) :=
  (rfl)

/-- $`\psi_U(g) = \psi(tr(\mathfrak{e} g_{\infty}), tr(\mathfrak{e} g_f))`, with $`g_{\infty}` and
$`g_f` the graded coordinates of {lean}`g`. -/
theorem besselUnipotentChar_apply (g : adelicUnitaryGroup E s) :
    V.besselUnipotentChar Y ψ g =
      ψ ((gradedShift X m (algebraMap E (InfiniteAdeleRing E) N)
          (algebraMap E (InfiniteAdeleRing E) c) *
          ((V.infiniteGradedCoords Y g : GL (X ⊕ Fin m) (InfiniteAdeleRing E)) :
            Matrix (X ⊕ Fin m) (X ⊕ Fin m) (InfiniteAdeleRing E))).trace,
        (gradedShift X m (algebraMap E 𝔸ᶠ[E] N) (algebraMap E 𝔸ᶠ[E] c) *
          ((V.finiteGradedCoords Y g : GL (X ⊕ Fin m) 𝔸ᶠ[E]) :
            Matrix (X ⊕ Fin m) (X ⊕ Fin m) 𝔸ᶠ[E])).trace) := by
  simp only [besselUnipotentChar_def, gradedUnipotentChar_apply, AddChar.compAddMonoidHom_apply,
    ← AddChar.map_add_eq_mul]
  -- `simp` does not see through the coercion of `AddMonoidHom.inl` and `AddMonoidHom.inr` here.
  rw [AddMonoidHom.inl_apply, AddMonoidHom.inr_apply, Prod.mk_add_mk, add_zero, zero_add]

/-- $`\psi_U(1) = 1`. -/
@[simp] theorem besselUnipotentChar_one : V.besselUnipotentChar Y ψ 1 = 1 := by
  simp [besselUnipotentChar_def]

/-- $`\psi_U(u u') = \psi_U(u) \psi_U(u')` for $`u \in U^{\ge d}` and $`u' \in U^{\ge d'}` with
$`2 < d + d'`; in particular $`\psi_U` is multiplicative on $`U^{\ge2}`. -/
theorem besselUnipotentChar_mul {d d' : ℤ} (hdd' : 2 < d + d') {u u' : adelicUnitaryGroup E s}
    (hu : u ∈ V.besselUnipotentFiltration Y d) (hu' : u' ∈ V.besselUnipotentFiltration Y d') :
    V.besselUnipotentChar Y ψ (u * u') =
      V.besselUnipotentChar Y ψ u * V.besselUnipotentChar Y ψ u' := by
  simp only [mem_besselUnipotentFiltration_iff, mem_gradedUnipotentFiltration_iff_raisesDegree]
    at hu hu'
  rw [besselUnipotentChar_def, map_mul, map_mul, gradedUnipotentChar_mul (by omega) hu.1 hu'.1,
    gradedUnipotentChar_mul (by omega) hu.2 hu'.2, besselUnipotentChar_def,
    besselUnipotentChar_def, mul_mul_mul_comm]

/-- At a rational point {lean}`γ`, $`\psi_U(\gamma) = \psi(tr(\mathfrak{e} \gamma))` with {lean}`γ`
read in the grading over {lean}`E`. -/
theorem besselUnipotentChar_rationalEmbedding (γ : unitaryGroupOf V.gram) :
    V.besselUnipotentChar Y ψ (V.rationalEmbedding γ) =
      ψ (algebraMap E 𝔸[E] (gradedShift X m N c * ((Y.unitaryGroupEquiv γ : GL (X ⊕ Fin m) E) :
        Matrix (X ⊕ Fin m) (X ⊕ Fin m) E)).trace) := by
  rw [besselUnipotentChar_apply, coe_infiniteGradedCoords_rationalEmbedding,
    coe_finiteGradedCoords_rationalEmbedding]
  congr 1
  refine Prod.ext ?_ ?_
  · rw [AdeleRing.algebraMap_fst_def, AddMonoidHom.map_trace, Matrix.map_mul, gradedShift_map]
  · rw [AdeleRing.algebraMap_snd_def, AddMonoidHom.map_trace, Matrix.map_mul, gradedShift_map]

/-- $`\psi_U` is trivial on the rational points $`\Gamma_V` when {lean}`ψ` is trivial on {lean}`E`.
-/
theorem besselUnipotentChar_eq_one_of_mem_rationalPoints
    (hψ : ∀ x : E, ψ (algebraMap E 𝔸[E] x) = 1) {γ : adelicUnitaryGroup E s}
    (hγ : γ ∈ V.rationalPoints) : V.besselUnipotentChar Y ψ γ = 1 := by
  rw [rationalPoints_def, MonoidHom.mem_range] at hγ
  obtain ⟨γ, rfl⟩ := hγ
  rw [besselUnipotentChar_rationalEmbedding, hψ]

/-- $`\psi_U` is invariant under conjugation by the image $`\sigma(a)` of $`a \in U(X)(\mathbb{A})`.
-/
@[simp] theorem besselUnipotentChar_besselLeviSection_mul_mul_inv
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) (u : adelicUnitaryGroup E s) :
    V.besselUnipotentChar Y ψ (V.besselLeviSection Y a * u * (V.besselLeviSection Y a)⁻¹) =
      V.besselUnipotentChar Y ψ u := by
  simp only [besselUnipotentChar_def, map_mul, map_inv, infiniteGradedCoords_besselLeviSection,
    finiteGradedCoords_besselLeviSection, gradedUnipotentChar_gradedInclusion_mul_mul_inv]

/-- $`\psi_U` is continuous when {lean}`ψ` is. -/
theorem continuous_besselUnipotentChar [TopologicalSpace M] [ContinuousMul M]
    (hψ : Continuous ψ) : Continuous (V.besselUnipotentChar Y ψ) :=
  ((continuous_gradedUnipotentChar (R := InfiniteAdeleRing E)
      (ψ := ψ.compAddMonoidHom (AddMonoidHom.inl _ _)) (hψ.comp (.prodMk_left 0))).comp
      (V.continuous_infiniteGradedCoords Y)).mul
    ((continuous_gradedUnipotentChar (R := 𝔸ᶠ[E])
      (ψ := ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) (hψ.comp (.prodMk_right 0))).comp
      (V.continuous_finiteGradedCoords Y))

/-! ### Equivariant functions -/

/-- A function {lean}`W` on the adelic Bessel group $`R(\mathbb{A})` is *equivariant* for the
character {lean}`ψ` if it is continuous, left invariant under the rational points $`R(E)`, and
transforms by the unipotent character: $`W(u r) = \psi_U(u) W(r)` for $`u \in U^{\ge2}`. -/
structure IsBesselEquivariant [TopologicalSpace M] (W : V.besselGroup Y → M) : Prop where
  /-- {lean}`W` is continuous. -/
  continuous : Continuous W
  /-- {lean}`W` is left invariant under $`R(E)`. -/
  rational_mul : ∀ γ r : V.besselGroup Y, (γ : adelicUnitaryGroup E s) ∈ V.besselRationalPoints Y →
    W (γ * r) = W r
  /-- {lean}`W` transforms under $`U^{\ge2}` by the unipotent character. -/
  unipotent_mul : ∀ u r : V.besselGroup Y,
    (u : adelicUnitaryGroup E s) ∈ V.besselUnipotentFiltration Y 2 →
    W (u * r) = V.besselUnipotentChar Y ψ u * W r

/-- The function $`\mathcal{W}_F(r) = \psi_U(r \sigma(p(r))^{-1}) F(p(r))` on $`R(\mathbb{A})`
attached to a function {lean}`F` on $`U(X)(\mathbb{A})`, with $`p` the Levi projection and $`\sigma`
its section. -/
def besselSourceFn (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M) (r : V.besselGroup Y) : M :=
  V.besselUnipotentChar Y ψ (r * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) *
    F (V.besselLevi Y r)

/-- $`\mathcal{W}_F(r) = \psi_U(r \sigma(p(r))^{-1}) F(p(r))`. -/
theorem besselSourceFn_apply (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M) (r : V.besselGroup Y) :
    V.besselSourceFn Y ψ F r =
      V.besselUnipotentChar Y ψ (r * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) *
        F (V.besselLevi Y r) :=
  (rfl)

/-- $`\mathcal{W}_F(u \sigma(a)) = \psi_U(u) F(a)` for $`u \in U` and $`a \in U(X)(\mathbb{A})`. -/
theorem besselSourceFn_mul_besselLeviSection (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M)
    {u : adelicUnitaryGroup E s} (hu : u ∈ V.besselUnipotent Y)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ))
    {r : V.besselGroup Y} (hr : (r : adelicUnitaryGroup E s) = u * V.besselLeviSection Y a) :
    V.besselSourceFn Y ψ F r = V.besselUnipotentChar Y ψ u * F a := by
  have hp : V.besselLevi Y r = a := by
    have hr' : r = ⟨u, V.besselUnipotent_le_besselGroup Y hu⟩ *
        ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ := Subtype.ext hr
    rw [hr', map_mul, besselLevi_besselLeviSection,
      V.besselLevi_eq_one_of_mem_besselUnipotent Y hu, one_mul]
  rw [besselSourceFn_apply, hp, hr, mul_inv_cancel_right]

/-- $`\mathcal{W}_F(\sigma(a)) = F(a)` for $`a \in U(X)(\mathbb{A})`. -/
@[simp] theorem besselSourceFn_besselLeviSection (F : adelicUnitaryGroup E (1 : X → ℤˣ) → M)
    (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselSourceFn Y ψ F ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ =
      F a := by
  rw [V.besselSourceFn_mul_besselLeviSection Y ψ F (one_mem _) a
    (r := ⟨_, V.besselLeviSection_mem_besselGroup Y a⟩) (one_mul _).symm,
    besselUnipotentChar_one, one_mul]

variable {ψ} in
/-- For a string of odd length and $`N \ne 0`, every equivariant function {lean}`W` with
$`W(\sigma(a)) = F(a)` for all $`a \in U(X)(\mathbb{A})` is $`\mathcal{W}_F`. -/
theorem IsBesselEquivariant.eq_besselSourceFn [TopologicalSpace M] (hm : Odd m) (hN : N ≠ 0)
    {W : V.besselGroup Y → M} (hW : V.IsBesselEquivariant Y ψ W)
    {F : adelicUnitaryGroup E (1 : X → ℤˣ) → M}
    (hWF : ∀ a, W ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ = F a) :
    W = V.besselSourceFn Y ψ F := by
  funext r
  have hn := (V.mem_besselUnipotent_iff Y).2
    (V.mul_inv_besselLeviSection_besselLevi_mem_gradedUnipotent Y hN r)
  have hr : r = ⟨_, V.besselUnipotent_le_besselGroup Y hn⟩ *
      ⟨V.besselLeviSection Y (V.besselLevi Y r),
        V.besselLeviSection_mem_besselGroup Y (V.besselLevi Y r)⟩ :=
    Subtype.ext (inv_mul_cancel_right _ _).symm
  conv_lhs => rw [hr]
  rw [hW.unipotent_mul _ _ ((V.besselUnipotentFiltration_two Y hm).ge hn), hWF,
    besselSourceFn_apply]

/-- For a string of odd length and $`N \ne 0`, $`\mathcal{W}_F` is equivariant when {lean}`ψ` is
continuous and trivial on {lean}`E`, and {lean}`F` is continuous and left invariant under the
rational points of $`U(X)`. -/
theorem isBesselEquivariant_besselSourceFn [TopologicalSpace M] [ContinuousMul M] (hm : Odd m)
    (hN : N ≠ 0) (hψc : Continuous ψ) (hψ : ∀ x : E, ψ (algebraMap E 𝔸[E] x) = 1)
    {F : adelicUnitaryGroup E (1 : X → ℤˣ) → M} (hFc : Continuous F)
    (hFΓ : ∀ γ ∈ (standard E X).rationalPoints, ∀ a, F (γ * a) = F a) :
    V.IsBesselEquivariant Y ψ (V.besselSourceFn Y ψ F) := by
  have hU : V.besselUnipotent Y ≤ V.besselUnipotentFiltration Y 2 :=
    (V.besselUnipotentFiltration_two Y hm).ge
  have hn (r : V.besselGroup Y) :
      (r : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹ ∈
        V.besselUnipotent Y :=
    (V.mem_besselUnipotent_iff Y).2
      (V.mul_inv_besselLeviSection_besselLevi_mem_gradedUnipotent Y hN r)
  refine ⟨?_, fun γ r hγ ↦ ?_, fun u r hu ↦ ?_⟩
  · exact ((V.continuous_besselUnipotentChar Y ψ hψc).comp (continuous_subtypeVal.mul
      ((V.continuous_besselLeviSection Y).comp (V.continuous_besselLevi Y)).inv)).mul
      (hFc.comp (V.continuous_besselLevi Y))
  · -- `γ r σ(p(γ r))⁻¹ = (γ σ(p(γ))⁻¹) (σ(p(γ)) n σ(p(γ))⁻¹)` for `n = r σ(p(r))⁻¹`, and the first
    -- factor is a rational point.
    have hpγ := V.besselLevi_mem_rationalPoints Y hγ
    have hγσ : (γ : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y γ))⁻¹ ∈
        V.rationalPoints := V.besselRationalPoints_le_rationalPoints Y <|
      mul_mem hγ (inv_mem (V.besselLeviSection_mem_besselRationalPoints Y hpγ))
    have key : ((γ * r : V.besselGroup Y) : adelicUnitaryGroup E s) *
        (V.besselLeviSection Y (V.besselLevi Y (γ * r)))⁻¹ =
          ((γ : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y γ))⁻¹) *
            (V.besselLeviSection Y (V.besselLevi Y γ) *
              ((r : adelicUnitaryGroup E s) * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) *
              (V.besselLeviSection Y (V.besselLevi Y γ))⁻¹) := by
      simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul, mul_assoc, inv_mul_cancel_left]
    rw [besselSourceFn_apply, besselSourceFn_apply, key, map_mul, hFΓ _ hpγ,
      V.besselUnipotentChar_mul Y ψ (by norm_num) (hU (hn γ))
        (V.besselLeviSection_mul_mul_inv_mem_besselUnipotentFiltration
          Y _ (hU (hn r))), V.besselUnipotentChar_eq_one_of_mem_rationalPoints Y ψ hψ hγσ,
      besselUnipotentChar_besselLeviSection_mul_mul_inv, one_mul]
  · -- `p(u r) = p(r)` since `u ∈ ker p`.
    have hpu : V.besselLevi Y u = 1 := V.besselLevi_eq_one_of_mem_besselUnipotent Y
      (V.besselUnipotentFiltration_le_besselUnipotent Y 2 hu)
    rw [besselSourceFn_apply, besselSourceFn_apply, map_mul, hpu, one_mul, Subgroup.coe_mul,
      mul_assoc, V.besselUnipotentChar_mul Y ψ (by norm_num) hu (hU (hn r)), mul_assoc]

/-- For a string of odd length and $`N \ne 0`, the function $`\mathcal{W}_{\varphi}` attached to an
algebraic modular form {lean}`φ` on $`U(X)`, a linear form {lean}`L` on its values and an additive
character {lean}`ψ` of the adeles, continuous and trivial on {lean}`E`, is equivariant: $`F` is here
$`a \mapsto L(\rho(a_{\infty})^{-1} \varphi(a_f))`. -/
theorem isBesselEquivariant_besselSourceFn_adelicFunction {A W : Type*} [CommSemiring A]
    [TopologicalSpace A] [ContinuousMul A] [AddCommMonoid W] [Module A W]
    (ρ : Representation A (infiniteAdelicUnitaryGroup E (1 : X → ℤˣ)) W) (L : W →ₗ[A] A)
    (hL : ∀ w, Continuous fun z ↦ L (ρ z w)) {φ : finiteAdelicUnitaryGroup E X → W}
    (hφ : φ ∈ Representation.coindV (standard E X).finiteRationalEmbedding
      ((standard E X).coefficientRep ρ))
    (hφc : IsLocallyConstant φ) (hm : Odd m) (hN : N ≠ 0) (ψ : AddChar 𝔸[E] A)
    (hψc : Continuous ψ) (hψ : ∀ x : E, ψ (algebraMap E 𝔸[E] x) = 1) :
    V.IsBesselEquivariant Y ψ (V.besselSourceFn Y ψ (Representation.adelicFunction ρ L φ)) :=
  V.isBesselEquivariant_besselSourceFn Y ψ hm hN hψc hψ
    (Representation.continuous_adelicFunction ρ L hL hφc)
    fun _ hγ a ↦ Representation.adelicFunction_rationalPoint_mul ρ L hφ hγ a

end TauCeti.FramedHermitianSpace
