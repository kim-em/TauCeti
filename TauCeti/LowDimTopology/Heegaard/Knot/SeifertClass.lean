/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.LowDimTopology.Heegaard.Knot.CurveHomology
public import Mathlib.GroupTheory.Torsion
import scripts.DocRoles

set_option doc.verso true

/-!
# Seifert classes and the normalization of the Alexander grading

Let $`(\Sigma, \alpha, \beta, w, z)` be a doubly pointed Heegaard diagram of a knot $`K` in a closed
$`3`-manifold $`Y`. Two generators $`x`, $`y` carry the class
$`\varepsilon(x, y) \in H_1(Y \setminus K)` of
{module}`TauCeti.LowDimTopology.Heegaard.Knot.CurveHomology`, and when they are joined by a Whitney
disk $`\varphi` this class is $`(n_z(\varphi) - n_w(\varphi)) \mu`, a multiple of the meridian
$`\mu`. Generators in different spin^c structures of $`Y` are joined by no disk, and their relative
Alexander grading is not determined by the diagram alone. When $`K` is null-homologous, Ozsváth and
Szabó normalize it by a Seifert surface $`F`: intersection with $`F` is a homomorphism
$`H_1(Y \setminus K) \to \mathbb{Z}` sending $`\mu` to $`1`, and the Alexander grading difference of
$`x` and $`y` is the intersection number of $`\varepsilon(x, y)` with $`F`. Another Seifert surface
$`F'` differs from $`F` by a closed surface, whose intersection pairing only sees the image of a
class in $`H_1(Y)`; so the two normalizations differ by a homomorphism $`H_1(Y) \to \mathbb{Z}`
evaluated on $`\varepsilon(x, y) \in H_1(Y)`, and they agree on generators in the same spin^c
structure.

This file develops this normalization for the incidence data {name}`TauCeti.HeegaardRegionSystem`,
with {forward_lean}`TauCeti.HeegaardRegionSystem.KnotCurveHomology w z` in the role of
$`H_1(Y \setminus K)` and {name}`TauCeti.HeegaardRegionSystem.CurveHomology` in the role of
$`H_1(Y)`. A _Seifert class_ is an additive homomorphism $`\varphi` from
{forward_lean (ns := TauCeti.HeegaardRegionSystem.IsSeifertClass)}`KnotCurveHomology w z` to
$`\mathbb{Z}` with $`\varphi(\mu) = 1` ({forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass`), and
the Alexander grading difference it normalizes is $`\varphi(\varepsilon(x, y))`. The identification
of a Seifert class with the intersection pairing of an actual Seifert surface is geometric and is
not formalized here.

A Seifert class gives $`\varphi(\varepsilon(x, y)) = n_z(D) - n_w(D)` for every domain $`D` from
$`x` to $`y`, so it agrees with the relative Alexander grading on generators joined by a domain.
Across spin^c structures, $`x \mapsto \varphi(\varepsilon(x, x_0))` is an Alexander function for
$`w`, with no hypothesis that the generators are joined by domains: the hat differential of the
diagram pointed at $`w` is filtered by it on the whole chain group. A Seifert class forces the
meridian to have infinite order, hence the periodic Alexander values to vanish, and it splits the
knot complement as
$`\operatorname{KnotCurveHomology}(w, z) \simeq_{+} \mathbb{Z} \times \operatorname{CurveHomology}`,
the combinatorial counterpart of $`H_1(Y \setminus K) \cong \mathbb{Z} \mu \oplus H_1(Y)` for a
null-homologous knot. Conversely, when
{forward_lean (ns := TauCeti.HeegaardRegionSystem.IsSeifertClass)}`CurveHomology` is a projective
$`\mathbb{Z}`-module, as for a diagram of a knot in $`S^3`, a Seifert class exists exactly when the
meridian has infinite order.

*Change of choice.* The Seifert classes form a torsor under
$`\operatorname{CurveHomology} \to \mathbb{Z}`: adding $`\psi \circ \operatorname{toCurveHomology}`
to a Seifert class gives a Seifert class, and any two Seifert classes differ by
$`\psi \circ \operatorname{toCurveHomology}` for a unique $`\psi`. So two normalizations of the
Alexander grading differ by $`\psi(\varepsilon(x, y))` with
$`\varepsilon(x, y) \in \operatorname{CurveHomology}`, and when
{forward_lean (ns := TauCeti.HeegaardRegionSystem.IsSeifertClass)}`CurveHomology` is torsion, as for
a rational homology sphere, there is at most one Seifert class.

## Main definitions

* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass`: a homomorphism from
  {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsSeifertClass)}`KnotCurveHomology w z` to
  $`\mathbb{Z}` sending the meridian to $`1`.
* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass.knotCurveHomologyEquivProd`: the splitting
  $`\operatorname{KnotCurveHomology}(w, z) \simeq_{+} \mathbb{Z} \times \operatorname{CurveHomology}`
  given by a Seifert class.

## Main results

* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass.apply_knotEpsilon_eq`:
  $`\varphi(\varepsilon(x, y)) = n_z(D) - n_w(D)` for every domain $`D` from $`x` to $`y`.
* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass.apply_knotEpsilon_eq_relativeAlexanderGrading`:
  on generators in the same spin^c structure, $`\varphi(\varepsilon(x, y))` is the relative
  Alexander grading.
* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass.isAlexanderFunction`:
  $`x \mapsto \varphi(\varepsilon(x, x_0))` is an Alexander function for $`w`.
* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass.periodicAlexanderValues_eq_bot`: a Seifert
  class forces the periodic Alexander values to vanish.
* {forward}`TauCeti.HeegaardRegionSystem.exists_isSeifertClass_iff` and
  {forward}`TauCeti.HeegaardRegionSystem.exists_isSeifertClass_iff_periodicAlexanderValues_eq_bot`:
  existence of a Seifert class when
  {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsSeifertClass)}`CurveHomology` is projective.
* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass.existsUnique_eq_add_comp_toCurveHomology`:
  two Seifert classes differ by a unique homomorphism
  $`\operatorname{CurveHomology} \to \mathbb{Z}`.
* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass.exists_forall_apply_knotEpsilon_eq_add`: the
  change-of-choice law
  $`\varphi'(\varepsilon(x, y)) = \varphi(\varepsilon(x, y)) + \psi(\varepsilon(x, y))`.
* {forward}`TauCeti.HeegaardRegionSystem.IsSeifertClass.eq_of_isAddTorsion`: there is at most one
  Seifert class when
  {forward_lean (ns := TauCeti.HeegaardRegionSystem.IsSeifertClass)}`CurveHomology` is torsion.

The trefoil diagram has a unique Seifert class
({name (scope := "TauCeti.LowDimTopology.Heegaard.Trefoil")}`TauCeti.HeegaardRegionSystem.existsUnique_isSeifertClass_trefoil`,
in {module -checked}`TauCeti.LowDimTopology.Heegaard.Trefoil`).

## References

* P. Ozsváth and Z. Szabó, _Holomorphic disks and knot invariants_, Adv. Math. *186* (2004),
  [arXiv:math/0209056](https://arxiv.org/abs/math/0209056), §2.3: relative spin^c structures of
  a doubly pointed diagram and the Alexander grading of a null-homologous knot normalized by a
  Seifert surface.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

universe u v w

variable {n : ℕ} {Point : Type u} {Region : Type v} {Basepoint : Type w}
  (H : HeegaardRegionSystem n Point Region Basepoint) (w z : Basepoint)

/-- A _Seifert class_ of the knot presented by the doubly pointed diagram $`(H, w, z)`: an additive
homomorphism {lean}`φ` from {forward_lean}`KnotCurveHomology w z`, the model of
$`H_1(Y \setminus K)`, to $`\mathbb{Z}` which sends the meridian to $`1`. For an actual
null-homologous knot, intersection with a Seifert surface is such a homomorphism, and
$`\varphi(\varepsilon(x, y))` is the Alexander grading difference of $`x` and $`y` that it
normalizes. -/
def IsSeifertClass (φ : H.KnotCurveHomology w z →+ ℤ) : Prop :=
  φ (H.knotMeridian w z) = 1

variable {H w z} {φ φ' : H.KnotCurveHomology w z →+ ℤ}

/-- Unfold the definition of a Seifert class. -/
theorem isSeifertClass_iff : H.IsSeifertClass w z φ ↔ φ (H.knotMeridian w z) = 1 :=
  Iff.rfl

namespace IsSeifertClass

/-- A Seifert class sends $`k \mu` to {lean}`k`. -/
theorem apply_zsmul_knotMeridian (hφ : H.IsSeifertClass w z φ) (k : ℤ) :
    φ (k • H.knotMeridian w z) = k := by
  rw [map_zsmul, isSeifertClass_iff.mp hφ, smul_eq_mul, mul_one]

/-- *The Alexander grading normalized by a Seifert class.* For every domain {lean}`D` from {lean}`x`
to {lean}`y`, $`\varphi(\varepsilon(x, y)) = n_z(D) - n_w(D)`. -/
theorem apply_knotEpsilon_eq (hφ : H.IsSeifertClass w z φ) {x y : H.Generator}
    {D : Region → ℤ} (hD : H.IsDomainBetween x y D) :
    φ (H.knotEpsilon w z x y) = D (H.basepoint z) - D (H.basepoint w) := by
  rw [hD.knotEpsilon_eq, hφ.apply_zsmul_knotMeridian]

/-- A Seifert class forces the meridian to have infinite order. -/
theorem not_isOfFinAddOrder_knotMeridian (hφ : H.IsSeifertClass w z φ) :
    ¬IsOfFinAddOrder (H.knotMeridian w z) := by
  rw [← injective_zsmul_iff_not_isOfFinAddOrder]
  intro k l hkl
  simpa only [hφ.apply_zsmul_knotMeridian] using congrArg φ hkl

/-- A Seifert class forces {lean}`w` and {lean}`z` to lie in different regions: otherwise the
meridian vanishes. -/
theorem basepoint_ne (hφ : H.IsSeifertClass w z φ) : H.basepoint w ≠ H.basepoint z := by
  intro h
  exact hφ.not_isOfFinAddOrder_knotMeridian
    (knotMeridian_eq_zero_of_basepoint_eq h ▸ IsOfFinAddOrder.zero)

/-- A Seifert class forces the periodic Alexander values to vanish, so that the relative
Alexander grading $`n_z(D) - n_w(D)` of generators joined by a domain does not depend on the
choice of $`D`. -/
theorem periodicAlexanderValues_eq_bot (hφ : H.IsSeifertClass w z φ) :
    H.periodicAlexanderValues w z = ⊥ := by
  by_contra h
  exact hφ.not_isOfFinAddOrder_knotMeridian
    ((isOfFinAddOrder_knotMeridian_iff hφ.basepoint_ne).mpr h)

/-- On generators in the same spin^c structure, the Alexander grading normalized by a Seifert
class is the relative Alexander grading. -/
theorem apply_knotEpsilon_eq_relativeAlexanderGrading (hφ : H.IsSeifertClass w z φ)
    {x y : H.Generator} (h : H.epsilon x y = 0) :
    φ (H.knotEpsilon w z x y) = H.relativeAlexanderGrading w z x y := by
  rw [knotEpsilon_eq_relativeAlexanderGrading_smul h, hφ.apply_zsmul_knotMeridian]

/-- *The Alexander filtration across spin^c structures.* In a diagram whose basepoints are {lean}`w`
and {lean}`z`, the Alexander grading $`x \mapsto \varphi(\varepsilon(x, x_0))` normalized by a
Seifert class is an Alexander function for {lean}`w`: $`A(x) - A(y) = n_z(D)` for every domain
{lean}`D` from {lean}`x` to {lean}`y` avoiding {lean}`w`. No generator needs to be joined to the
others by domains. -/
theorem isAlexanderFunction [Fintype Basepoint] (hφ : H.IsSeifertClass w z φ)
    (hB : ∀ b, b = w ∨ b = z) (x₀ : H.Generator) :
    H.IsAlexanderFunction (fun _ : Unit => w) (fun x => φ (H.knotEpsilon w z x x₀)) := by
  rw [isAlexanderFunction_iff]
  intro x y D hD hw
  have hwz : w ≠ z := fun h => hφ.basepoint_ne (congrArg H.basepoint h)
  rw [← map_sub, ← knotEpsilon_add_knotEpsilon x y x₀, add_sub_cancel_right,
    hφ.apply_knotEpsilon_eq hD,
    Fintype.sum_eq_add w z hwz fun b hb => absurd (hB b) (not_or.mpr hb)]
  simp only [hw ()]
  ring

/-- *The splitting of the knot complement.* A Seifert class {lean}`φ` identifies
{forward_lean}`KnotCurveHomology w z` with {lean}`ℤ × H.CurveHomology` by
{lean}`fun a => (φ a, KnotCurveHomology.toCurveHomology H w z a)`, the combinatorial counterpart of
$`H_1(Y \setminus K) \cong \mathbb{Z} \mu \oplus H_1(Y)` for a null-homologous knot. -/
noncomputable def knotCurveHomologyEquivProd (hφ : H.IsSeifertClass w z φ) :
    H.KnotCurveHomology w z ≃+ ℤ × H.CurveHomology :=
  (KnotCurveHomology.exact_zmultiplesHom_toCurveHomology.splitInjectiveEquiv
    (KnotCurveHomology.toCurveHomology_surjective (H := H) (w := w) (z := z))
    ⟨φ.toIntLinearMap, by ext; simpa using isSeifertClass_iff.mp hφ⟩).val.toAddEquiv

@[simp]
theorem knotCurveHomologyEquivProd_apply (hφ : H.IsSeifertClass w z φ)
    (a : H.KnotCurveHomology w z) :
    hφ.knotCurveHomologyEquivProd a = (φ a, KnotCurveHomology.toCurveHomology H w z a) :=
  -- Mathlib has no apply lemma for `Function.Exact.splitInjectiveEquiv`, and `simp` cannot unfold
  -- it past its dependent proof fields. Its forward map sends a retraction `l` to
  -- `LinearEquiv.ofBijective (l.prod g) _`, whose application is `l.prod g` by the definitional
  -- `LinearEquiv.ofBijective_apply`; `toAddEquiv` and `toIntLinearMap` keep the same function.
  (rfl)

/-! ### Change of choice -/

/-- Adding a homomorphism of {name}`CurveHomology` to a Seifert class gives a Seifert class. -/
theorem add_comp_toCurveHomology (hφ : H.IsSeifertClass w z φ)
    (ψ : H.CurveHomology →+ ℤ) :
    H.IsSeifertClass w z (φ + ψ.comp (KnotCurveHomology.toCurveHomology H w z)) := by
  simp [isSeifertClass_iff.mp hφ, isSeifertClass_iff]

/-- *Seifert classes form a torsor.* Two Seifert classes differ by
$`\psi \circ \operatorname{toCurveHomology}` for a unique homomorphism $`\psi` from
{lean}`H.CurveHomology` to $`\mathbb{Z}`, the combinatorial counterpart of two Seifert surfaces
differing by a closed surface. -/
theorem existsUnique_eq_add_comp_toCurveHomology (hφ : H.IsSeifertClass w z φ)
    (hφ' : H.IsSeifertClass w z φ') :
    ∃! ψ : H.CurveHomology →+ ℤ, φ' = φ + ψ.comp (KnotCurveHomology.toCurveHomology H w z) := by
  -- `φ' - φ` vanishes on the meridian, which spans the kernel of `toCurveHomology`
  have hker (a : H.KnotCurveHomology w z) (ha : KnotCurveHomology.toCurveHomology H w z a = 0) :
      (φ' - φ) a = 0 := by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (KnotCurveHomology.ker_toCurveHomology ▸ AddMonoidHom.mem_ker.mpr ha)
    simp [hφ.apply_zsmul_knotMeridian, hφ'.apply_zsmul_knotMeridian]
  have hsurj := KnotCurveHomology.toCurveHomology_surjective (H := H) (w := w) (z := z)
  refine ⟨CurveHomology.lift H ((φ' - φ).comp (KnotCurveHomology.mk H w z)) fun c hc =>
    hker _ (by simpa using (CurveHomology.mk_eq_zero_iff H).mpr hc), ?_, fun ψ hψ => ?_⟩
  · ext c
    simp
  · refine (AddMonoidHom.cancel_right hsurj).mp ?_
    ext c
    simp [hψ]

/-- *The change-of-choice law.* The Alexander gradings normalized by two Seifert classes differ by a
homomorphism $`\psi` from {lean}`H.CurveHomology` to $`\mathbb{Z}` evaluated on the class
$`\varepsilon(x, y)` of the closed diagram:
$`\varphi'(\varepsilon(x, y)) = \varphi(\varepsilon(x, y)) + \psi(\varepsilon(x, y))`. In particular
they agree on generators in the same spin^c structure. -/
theorem exists_forall_apply_knotEpsilon_eq_add (hφ : H.IsSeifertClass w z φ)
    (hφ' : H.IsSeifertClass w z φ') :
    ∃ ψ : H.CurveHomology →+ ℤ, ∀ x y : H.Generator,
      φ' (H.knotEpsilon w z x y) = φ (H.knotEpsilon w z x y) + ψ (H.epsilon x y) := by
  obtain ⟨ψ, rfl, -⟩ := hφ.existsUnique_eq_add_comp_toCurveHomology hφ'
  exact ⟨ψ, fun x y => by simp⟩

/-- When {name}`CurveHomology` is torsion, as for a diagram of a rational homology sphere, a knot
has at most one Seifert class. -/
theorem eq_of_isAddTorsion (hφ : H.IsSeifertClass w z φ) (hφ' : H.IsSeifertClass w z φ')
    (hY : IsAddTorsion H.CurveHomology) : φ = φ' := by
  obtain ⟨ψ, rfl, -⟩ := hφ.existsUnique_eq_add_comp_toCurveHomology hφ'
  have hψ : ψ = 0 := AddMonoidHom.ext fun c =>
    (isOfFinAddOrder_iff_eq_zero _).mp (ψ.isOfFinAddOrder (hY c))
  simp [hψ]

end IsSeifertClass

/-! ### Existence -/

/-- *Existence of a Seifert class.* When {name}`CurveHomology` is a projective $`\mathbb{Z}`-module,
as for a diagram of a knot in $`S^3`, a Seifert class exists exactly when the meridian has infinite
order: a section of
{name (full := TauCeti.HeegaardRegionSystem.KnotCurveHomology.toCurveHomology)}`toCurveHomology`
splits off the meridian. -/
theorem exists_isSeifertClass_iff [Module.Projective ℤ H.CurveHomology] :
    (∃ φ, H.IsSeifertClass w z φ) ↔ ¬IsOfFinAddOrder (H.knotMeridian w z) := by
  refine ⟨fun ⟨φ, hφ⟩ => hφ.not_isOfFinAddOrder_knotMeridian, fun hμ => ?_⟩
  have hsurj := KnotCurveHomology.toCurveHomology_surjective (H := H) (w := w) (z := z)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (KnotCurveHomology.toCurveHomology H w z).toIntLinearMap LinearMap.id hsurj
  -- the section splits the exact sequence `ℤ → KnotCurveHomology w z → CurveHomology`, which
  -- is injective on the left since `μ` has infinite order, so it has a retraction onto `ℤ`
  obtain ⟨l, hl⟩ := ((KnotCurveHomology.exact_zmultiplesHom_toCurveHomology.split_tfae
    (injective_zsmul_iff_not_isOfFinAddOrder.mpr hμ) hsurj).out 1 2).mp (Exists.intro s hs)
  exact ⟨l.toAddMonoidHom, isSeifertClass_iff.mpr (by simpa using LinearMap.congr_fun hl 1)⟩

/-- When {name}`CurveHomology` is a projective $`\mathbb{Z}`-module, a Seifert class exists exactly
when {lean}`w` and {lean}`z` lie in different regions and the periodic Alexander values vanish. -/
theorem exists_isSeifertClass_iff_periodicAlexanderValues_eq_bot
    [Module.Projective ℤ H.CurveHomology] :
    (∃ φ, H.IsSeifertClass w z φ) ↔
      H.basepoint w ≠ H.basepoint z ∧ H.periodicAlexanderValues w z = ⊥ := by
  refine ⟨fun ⟨_, hφ⟩ => ⟨hφ.basepoint_ne, hφ.periodicAlexanderValues_eq_bot⟩, fun ⟨hwz, hA⟩ => ?_⟩
  rw [exists_isSeifertClass_iff, isOfFinAddOrder_knotMeridian_iff hwz, not_not]
  exact hA

end HeegaardRegionSystem

end TauCeti
