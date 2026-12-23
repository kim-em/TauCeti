/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FormalScheme.Noetherian
public import TauCeti.RingTheory.AdicRing.Quotient
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import Mathlib.RingTheory.Ideal.Height

import TauCeti.AlgebraicGeometry.FormalScheme.Spf.Stalk
import TauCeti.RingTheory.CohenMacaulay.Codimension
import TauCeti.RingTheory.KrullDimension.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# The codimension of a morphism of formal schemes

For a morphism $`f : Z \longrightarrow X` of formal schemes and a point $`z` of $`Z`, the _local
codimension_ {forward_lean}`TauCeti.FormalScheme.localCodim f z` is
$`\dim \mathcal{O}_{X,f(z)} - \dim \mathcal{O}_{Z,z}`, the difference of the Krull dimensions of the
local rings. The _codimension_ {forward_lean}`TauCeti.FormalScheme.codim f` is the infimum of the
local codimensions over the points of $`Z`, which is $`\top` exactly when $`Z` is empty (for $`X`
locally noetherian). For a closed formal subscheme $`Z` of $`X` these are the local and global
codimensions of $`Z` in $`X` of Zhang's Appendix B.1.

As for the dimension of a formal scheme, the codimension is measured by local rings, not by the
underlying spaces. With the maximal-ideal-adic topology the formal spectrum of $`\mathbb{Z}_p[[t]]`
is a single point, and so is its closed formal subscheme $`V(t) = \operatorname{Spf} \mathbb{Z}_p`,
but $`V(t)` has codimension $`1`: the local rings $`\mathbb{Z}_p[[t]]` and $`\mathbb{Z}_p` have
dimensions $`2` and $`1`.

A morphism with surjective maps on local rings, such as a closed immersion, does not raise the
dimension of local rings. So if $`Z \to Z'` is such a morphism, then the codimension of $`Z' \to X`
is at most that of the composite $`Z \to X`: a smaller closed formal subscheme has larger
codimension.

For a noetherian adic ring $`A` and an ideal $`\mathfrak{a}`, the local ring of
$`\operatorname{Spf} A` at an open prime $`\mathfrak{p}` has dimension $`ht \mathfrak{p}`, so the
local codimension of $`\operatorname{Spf}(A / \mathfrak{a}) \to \operatorname{Spf} A` at
$`\mathfrak{p}` is $`ht \mathfrak{p} - ht (\mathfrak{p} / \mathfrak{a})`. This is always at least
$`ht \mathfrak{a}` ({name}`Ideal.height_add_height_map_quotientMk_le`), so the codimension of
$`\operatorname{Spf}(A / \mathfrak{a})` in $`\operatorname{Spf} A` is at least the height of
$`\mathfrak{a}`. If $`A` is Cohen–Macaulay, the infimum of
$`ht \mathfrak{p} - ht (\mathfrak{p} / \mathfrak{a})` over maximal ideals containing $`\mathfrak{a}`
is $`ht \mathfrak{a}` ({name}`Ideal.iInf_isMaximal_height_sub_height_map_quotientMk`). Every maximal
ideal is open, so the codimension of $`\operatorname{Spf}(A / \mathfrak{a})` in
$`\operatorname{Spf} A` is then $`ht \mathfrak{a}`. Without the Cohen–Macaulay hypothesis the
inequality can be strict. In $`k[[x, y, z]] / (x z, y z)`, a plane and a line through the origin,
the line $`V(x, y)` has height $`0` but codimension $`1`.

## Main definitions

* {forward}`TauCeti.FormalScheme.localCodim`: the local codimension
  $`\dim \mathcal{O}_{X,f(z)} - \dim \mathcal{O}_{Z,z}`.
* {forward}`TauCeti.FormalScheme.codim`: the infimum of the local codimensions.

## Main results

* {forward}`TauCeti.FormalScheme.coe_localCodim_add_ringKrullDim_stalk`: if the source stalk has
  dimension at most that of the target stalk, its dimension plus the local codimension equals the
  target stalk dimension.
* {forward}`TauCeti.FormalScheme.codim_eq_top_iff`: over a locally noetherian formal scheme, the
  codimension is $`\top` exactly for an empty source.
* {forward}`TauCeti.FormalScheme.codim_le_codim_comp`: precomposing with a morphism that is
  surjective on local rings does not lower the codimension.
* {forward}`TauCeti.FormalScheme.localCodim_eq_of_isOpenImmersion`: local codimension agrees at
  corresponding points in a commuting square with vertical open immersions.
* {forward}`TauCeti.FormalScheme.localCodim_ofSpfMap`: for a continuous homomorphism $`\varphi` of
  noetherian adic rings, the local codimension of $`\operatorname{Spf} \varphi` at $`\mathfrak{q}`
  is $`ht(\varphi^{-1} \mathfrak{q}) - ht \mathfrak{q}`.
* {forward}`TauCeti.FormalScheme.height_le_codim_ofSpfMap_quotientMk`:
  $`\operatorname{Spf}(A / \mathfrak{a})` has codimension at least $`ht \mathfrak{a}` in
  $`\operatorname{Spf} A`.
* {forward}`TauCeti.FormalScheme.codim_ofSpfMap_quotientMk`: if $`A` is Cohen–Macaulay,
  $`\operatorname{Spf}(A / \mathfrak{a})` has codimension $`ht \mathfrak{a}` in
  $`\operatorname{Spf} A`.

## References

* W. Zhang, _Weil representation and arithmetic fundamental lemma_, Ann. of Math. 193 (2021),
  Appendix B.1.
* H. Matsumura, _Commutative Ring Theory_, Theorem 17.4, for heights in Cohen–Macaulay rings.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace TauCeti.FormalScheme

variable {X Y Z : FormalScheme.{u}}

/-- The *local codimension* of a morphism $`f : Z \longrightarrow X` of formal schemes at a point
{lean}`z` of {lean}`Z`: the Krull dimension of the local ring $`\mathcal{O}_{X,f(z)}` minus that of
$`\mathcal{O}_{Z,z}`, with truncated subtraction
({forward}`TauCeti.FormalScheme.coe_localCodim_add_ringKrullDim_stalk`). For a closed formal
subscheme {lean}`Z` of {lean}`X` it is the codimension of {lean}`Z` in {lean}`X` at {lean}`z`,
measured by local rings rather than by the underlying spaces. -/
noncomputable def localCodim (f : Z ⟶ X) (z : Z) : ℕ∞ :=
  (maximalIdeal (X.presheaf.stalk (f.hom.base z))).height -
    (maximalIdeal (Z.presheaf.stalk z)).height

/-- The *codimension* of a morphism $`f : Z \longrightarrow X` of formal schemes: the infimum over
the points of {lean}`Z` of the local codimensions. It is $`\top` when {lean}`Z` is empty. -/
noncomputable def codim (f : Z ⟶ X) : ℕ∞ :=
  ⨅ z, localCodim f z

/-! ### Local codimension -/

section LocalCodim

variable (f : Z ⟶ X) (z : Z)

theorem localCodim_def : localCodim f z =
    (maximalIdeal (X.presheaf.stalk (f.hom.base z))).height -
      (maximalIdeal (Z.presheaf.stalk z)).height :=
  (rfl)

variable {f z} in
/-- The local codimension is the difference of the Krull dimensions of the local rings. -/
theorem localCodim_eq_sub {a b : ℕ∞} (ha : ringKrullDim (X.presheaf.stalk (f.hom.base z)) = a)
    (hb : ringKrullDim (Z.presheaf.stalk z) = b) : localCodim f z = a - b := by
  rw [localCodim_def]
  congr 1
  · exact WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans ha)
  · exact WithBot.coe_injective (maximalIdeal_height_eq_ringKrullDim.trans hb)

/-- If the local ring $`\mathcal{O}_{Z,z}` has dimension at most that of $`\mathcal{O}_{X,f(z)}`,
the local codimension of {lean}`f` at {lean}`z` is the difference of their dimensions. -/
theorem coe_localCodim_add_ringKrullDim_stalk
    (h : ringKrullDim (Z.presheaf.stalk z) ≤ ringKrullDim (X.presheaf.stalk (f.hom.base z))) :
    (localCodim f z : WithBot ℕ∞) + ringKrullDim (Z.presheaf.stalk z) =
      ringKrullDim (X.presheaf.stalk (f.hom.base z)) := by
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim] at h ⊢
  rw [localCodim_def]
  exact_mod_cast tsub_add_cancel_of_le (WithBot.coe_le_coe.mp h)

/-- The local codimension is finite when the target local ring has finite Krull dimension,
for instance over a locally noetherian formal scheme. -/
theorem localCodim_lt_top [(maximalIdeal (X.presheaf.stalk (f.hom.base z))).FiniteHeight] :
    localCodim f z < ⊤ :=
  (tsub_le_self.trans_lt (Ideal.height_lt_top_of_isPrime)).trans_eq' (localCodim_def f z)

@[simp]
theorem localCodim_id (x : X) : localCodim (𝟙 X) x = 0 := by
  rw [localCodim_def, InducedCategory.id_hom, LocallyRingedSpace.id_toHom,
    PresheafedSpace.id_base, TopCat.id_app, tsub_self]

/-- Precomposing with a morphism $`g : Z \longrightarrow Y` that is surjective on the local ring at
{lean}`z` does not lower the local codimension: $`\mathcal{O}_{Z,z}` is a quotient of
$`\mathcal{O}_{Y,g(z)}`, so it has no larger dimension. -/
theorem localCodim_le_localCodim_comp (g : Z ⟶ Y) (f : Y ⟶ X) (z : Z)
    (hg : Function.Surjective (g.hom.stalkMap z)) :
    localCodim f (g.hom.base z) ≤ localCodim (g ≫ f) z := by
  have h : (maximalIdeal (Z.presheaf.stalk z)).height ≤
      (maximalIdeal (Y.presheaf.stalk (g.hom.base z))).height := by
    rw [← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim,
      maximalIdeal_height_eq_ringKrullDim]
    exact ringKrullDim_le_of_surjective (g.hom.stalkMap z).hom hg
  rw [localCodim_def, localCodim_def, InducedCategory.comp_hom, LocallyRingedSpace.comp_base,
    TopCat.comp_app]
  exact tsub_le_tsub_left h _

/-- In a commuting square with vertical open immersions $`j : Z' \longrightarrow Z` and
$`i : X' \longrightarrow X`, the local codimension of the top arrow at {lean}`z` equals that of the
bottom arrow at $`j(z)`. -/
theorem localCodim_eq_of_isOpenImmersion {Z' X' : FormalScheme.{u}} (g : Z' ⟶ X') (f : Z ⟶ X)
    (j : Z' ⟶ Z) (i : X' ⟶ X)
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map j)]
    [LocallyRingedSpace.IsOpenImmersion (forgetToLocallyRingedSpace.map i)]
    (h : g ≫ i = j ≫ f) (z : Z') : localCodim g z = localCodim f (j.hom.base z) := by
  have hbase : i.hom.base (g.hom.base z) = f.hom.base (j.hom.base z) := by
    have hcomp : (g ≫ i).hom.base z = (j ≫ f).hom.base z :=
      congrArg (fun k : Z' ⟶ X ↦ k.hom.base z) h
    rw [InducedCategory.comp_hom, InducedCategory.comp_hom,
      LocallyRingedSpace.comp_base, LocallyRingedSpace.comp_base, TopCat.comp_app,
      TopCat.comp_app] at hcomp
    exact hcomp
  rw [localCodim_def, localCodim_def]
  congr 1
  · apply WithBot.coe_injective
    rw [maximalIdeal_height_eq_ringKrullDim, maximalIdeal_height_eq_ringKrullDim, ← hbase]
    exact (ringKrullDim_eq_of_ringEquiv (LocallyRingedSpace.IsOpenImmersion.stalkRingEquiv
      (forgetToLocallyRingedSpace.map i) (g.hom.base z))).symm
  · apply WithBot.coe_injective
    rw [maximalIdeal_height_eq_ringKrullDim, maximalIdeal_height_eq_ringKrullDim]
    exact (ringKrullDim_eq_of_ringEquiv (LocallyRingedSpace.IsOpenImmersion.stalkRingEquiv
      (forgetToLocallyRingedSpace.map j) z)).symm

end LocalCodim

/-! ### Codimension -/

section Codim

variable (f : Z ⟶ X)

theorem codim_def : codim f = ⨅ z, localCodim f z :=
  (rfl)

theorem codim_le_localCodim (z : Z) : codim f ≤ localCodim f z :=
  iInf_le _ z

variable {f} in
theorem le_codim_iff {n : ℕ∞} : n ≤ codim f ↔ ∀ z, n ≤ localCodim f z :=
  le_iInf_iff

@[simp]
theorem codim_of_isEmpty [IsEmpty Z] : codim f = ⊤ :=
  iInf_of_empty _

/-- Over a locally noetherian formal scheme, the codimension of a morphism is $`\top` exactly when
its source is empty. -/
@[simp]
theorem codim_eq_top_iff [X.IsLocallyNoetherian] : codim f = ⊤ ↔ IsEmpty Z := by
  simp only [codim_def, iInf_eq_top, isEmpty_iff]
  exact ⟨fun h z ↦ (localCodim_lt_top f z).ne (h z), fun h z ↦ (h z).elim⟩

@[simp]
theorem codim_id [Nonempty X] : codim (𝟙 X) = 0 := by
  simp [codim_def]

/-- Precomposing with a morphism $`g : Z \longrightarrow Y` that is surjective on local rings, such
as a closed immersion, does not lower the codimension: if $`Z \subseteq Y` are closed formal
subschemes of {lean}`X`, then the codimension of {lean}`Y` in {lean}`X` is at most that of
{lean}`Z`. -/
theorem codim_le_codim_comp (g : Z ⟶ Y) (f : Y ⟶ X)
    (hg : ∀ z, Function.Surjective (g.hom.stalkMap z)) : codim f ≤ codim (g ≫ f) :=
  le_codim_iff.mpr fun z ↦
    (codim_le_localCodim f _).trans (localCodim_le_localCodim_comp g f z (hg z))

end Codim

/-! ### Formal spectra -/

section Spf

variable {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsAdicRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsAdicRing B]

/-- For a continuous homomorphism {lean}`φ : A →+* B` of noetherian adic rings, the local
codimension of {lean}`Spf B → Spf A` at an open prime $`\mathfrak{q}` of {lean}`B` is
$`ht(\varphi^{-1} \mathfrak{q}) - ht \mathfrak{q}`. -/
@[simp]
theorem localCodim_ofSpfMap [IsNoetherianRing A] [IsNoetherianRing B] (φ : A →+* B)
    (hφ : Continuous φ) (q : Spf.carrier B) :
    localCodim (ofSpfMap φ hφ) q =
      ((q : PrimeSpectrum B).asIdeal.comap φ).height - (q : PrimeSpectrum B).asIdeal.height := by
  -- The local rings of `ofSpf A` are definitionally those of `Spf A`.
  refine localCodim_eq_sub ?_ (Spf.ringKrullDim_stalk_eq_height q)
  rw [ofSpfMap_base_apply]
  exact (Spf.ringKrullDim_stalk_eq_height (Spf.comap φ hφ q)).trans
    (by rw [Spf.coe_comap_apply, PrimeSpectrum.comap_asIdeal])

/-- For a noetherian adic ring {lean}`A` and an ideal {lean}`𝔞`, the closed formal subscheme
{lean}`Spf (A ⧸ 𝔞)` of {lean}`Spf A` has codimension at least the height of {lean}`𝔞`. -/
theorem height_le_codim_ofSpfMap_quotientMk [IsNoetherianRing A] (𝔞 : Ideal A) :
    𝔞.height ≤
      codim (ofSpfMap (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous) := by
  refine le_codim_iff.mpr fun (q : Spf.carrier (A ⧸ 𝔞)) ↦ ?_
  rw [localCodim_ofSpfMap (Ideal.Quotient.mk 𝔞) _ q]
  -- the open prime `q` of `A ⧸ 𝔞` is the image of the prime `p = q ∩ A ⊇ 𝔞` of `A`
  set p := (q : PrimeSpectrum (A ⧸ 𝔞)).asIdeal.comap (Ideal.Quotient.mk 𝔞)
  have hq : (q : PrimeSpectrum (A ⧸ 𝔞)).asIdeal = p.map (Ideal.Quotient.mk 𝔞) :=
    (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
  have h𝔞p : 𝔞 ≤ p := by
    simpa [p, Ideal.mk_ker] using Ideal.ker_le_comap (Ideal.Quotient.mk 𝔞)
      (K := (q : PrimeSpectrum (A ⧸ 𝔞)).asIdeal)
  refine ENat.le_sub_of_add_le_right Ideal.height_ne_top_of_isPrime ?_
  rw [hq]
  exact Ideal.height_add_height_map_quotientMk_le h𝔞p

/-- *The codimension formula on a Cohen–Macaulay formal spectrum.* For a Cohen–Macaulay adic ring
{lean}`A` and an ideal {lean}`𝔞`, the closed formal subscheme {lean}`Spf (A ⧸ 𝔞)` of {lean}`Spf A`
has codimension the height of {lean}`𝔞`, the codimension of $`V(\mathfrak{a})` in
$`\operatorname{Spec} A`. -/
@[simp]
theorem codim_ofSpfMap_quotientMk [Ring.IsCohenMacaulay A] (𝔞 : Ideal A) :
    codim (ofSpfMap (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous) =
      𝔞.height := by
  refine le_antisymm ?_ (height_le_codim_ofSpfMap_quotientMk 𝔞)
  rw [← Ideal.iInf_isMaximal_height_sub_height_map_quotientMk 𝔞]
  refine le_iInf₂ fun m hm ↦ le_iInf fun h𝔞m ↦ ?_
  have : (m.map (Ideal.Quotient.mk 𝔞)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (Ideal.mk_ker.trans_le h𝔞m)
  refine (codim_le_localCodim
    (ofSpfMap (Ideal.Quotient.mk 𝔞) (QuotientRing.isOpenQuotientMap_mk 𝔞).continuous)
    (Spf.pointOfIsMaximal (m.map (Ideal.Quotient.mk 𝔞)))).trans ?_
  rw [localCodim_ofSpfMap, Spf.pointOfIsMaximal_asIdeal, Ideal.comap_map_mk h𝔞m]

end Spf

end TauCeti.FormalScheme
