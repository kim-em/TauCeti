/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomotopyCofiber.HomologySequence
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative group homology

A group homomorphism $`f` from $`G` to $`H` together with a morphism of representations
$`\varphi : A \longrightarrow \operatorname{Res}_f B` induces the chain map
{name}`groupHomology.chainsMap` of $`f` and $`\varphi` between the complexes of inhomogeneous
chains computing $`H_*(G; A)` and $`H_*(H; B)`. The _relative group homology_
$`H_n(H, G; B, A)`, written
{forward_lean (ns := TauCeti)}`TauCeti.relativeGroupHomology f φ n` is the homology of its mapping
cone (van der Kallen 1980, 3.8–3.10). It sits in the long exact sequence

$`H_n(G; A) \longrightarrow H_n(H; B) \longrightarrow H_n(H, G; B, A) \longrightarrow H_{n-1}(G; A) \longrightarrow H_{n-1}(H; B)`,

whose first map is {name}`groupHomology.map` of $`f` and $`\varphi` in degree $`n`, and which ends
with the surjection $`H_0(H; B) \longrightarrow H_0(H, G; B, A)`. Its maps are
{forward}`TauCeti.relativeGroupHomology.ι` and {forward}`TauCeti.relativeGroupHomology.δ`.

The relative groups measure the failure of {name}`groupHomology.map` of $`f` and $`\varphi` to be
bijective: if they vanish in degree $`n + 1`, the map in degree $`n` is injective, and if they
vanish in degree $`n`, the map in degree $`n` is onto; conversely they vanish in degree $`n + 1`
when the map is onto in degree $`n + 1` and injective in degree $`n`. This is how homological
stability theorems are stated and proved: one shows that the relative groups of the stabilization
maps vanish in a range of degrees. For the identity of a group and of a representation every
relative group vanishes, and the relative group in degree $`0` vanishes as soon as $`\varphi` is
onto.

## Main definitions

* {forward}`TauCeti.relativeGroupHomology.chains`: the mapping cone of
  {name}`groupHomology.chainsMap` of $`f` and $`\varphi`.
* {forward}`TauCeti.relativeGroupHomology`: the relative group homology $`H_n(H, G; B, A)`.
* {forward}`TauCeti.relativeGroupHomology.ι`: the map $`H_n(H; B) \longrightarrow H_n(H, G; B, A)`.
* {forward}`TauCeti.relativeGroupHomology.δ`: the connecting map
  $`H_{n+1}(H, G; B, A) \longrightarrow H_n(G; A)`, computed on relative cycles by
  {forward}`TauCeti.relativeGroupHomology.homologyπ_δ`.

## Main results

* {forward}`TauCeti.relativeGroupHomology.exact_map_ι`,
  {forward}`TauCeti.relativeGroupHomology.exact_ι_δ`,
  {forward}`TauCeti.relativeGroupHomology.exact_δ_map`: exactness of the long exact sequence.
* {forward}`TauCeti.relativeGroupHomology.epi_ι_zero`: the sequence ends with a surjection in degree
  $`0`.
* {forward}`TauCeti.relativeGroupHomology.epi_map_of_isZero`,
  {forward}`TauCeti.relativeGroupHomology.mono_map_of_isZero`: vanishing relative groups make
  {name}`groupHomology.map` of $`f` and $`\varphi` onto or injective.
* {forward}`TauCeti.relativeGroupHomology.isZero_succ_of_epi_of_mono`,
  {forward}`TauCeti.relativeGroupHomology.isZero_zero_of_epi`: conversely, the relative groups
  vanish when {name}`groupHomology.map` of $`f` and $`\varphi` is onto and injective in the adjacent
  degrees.
* {forward}`TauCeti.relativeGroupHomology.isZero_id`: the relative groups of an identity vanish.
* {forward}`TauCeti.relativeGroupHomology.isZero_zero_of_surjective`: the relative group in degree
  $`0` vanishes when $`\varphi` is onto.

## References

* W. van der Kallen, _Homology stability for linear groups_, Invent. Math. 60 (1980), 269–295,
  3.8–3.10.
-/

public section

open CategoryTheory Limits HomologicalComplex groupHomology

namespace TauCeti

universe u

variable {k G H : Type u} [CommRing k] [Group G] [Group H] {A : Rep k G} {B : Rep k H}
  (f : G →* H) (φ : A ⟶ Rep.res f B)

/-- The complex of relative chains of $`(f, \varphi)`: the mapping cone of the map
{lean}`groupHomology.chainsMap f φ` of inhomogeneous chains. -/
noncomputable abbrev relativeGroupHomology.chains : ChainComplex (ModuleCat k) ℕ :=
  homotopyCofiber (chainsMap f φ)

/-- The *relative group homology* $`H_n(H, G; B, A)` of a group homomorphism {lean}`f : G →* H` and
a morphism of representations $`\varphi : A \longrightarrow \operatorname{Res}_f B`: the homology of
the mapping cone of the map {lean}`groupHomology.chainsMap f φ` of inhomogeneous chains. -/
noncomputable abbrev relativeGroupHomology (n : ℕ) : ModuleCat k :=
  (relativeGroupHomology.chains f φ).homology n

namespace relativeGroupHomology

/-- The map $`H_n(H; B) \longrightarrow H_n(H, G; B, A)` of the long exact sequence of relative
group homology, induced by the inclusion of the chains of {lean}`H` into the relative chains. -/
noncomputable def ι (n : ℕ) : groupHomology B n ⟶ relativeGroupHomology f φ n :=
  homologyMap (homotopyCofiber.inr (chainsMap f φ)) n

/-- The connecting map $`H_{n+1}(H, G; B, A) \longrightarrow H_n(G; A)` of the long exact sequence
of relative group homology. On the class of a relative cycle $`(x, y)`, with $`x` a chain of
{lean}`G` of degree {lean}`n` and $`y` a chain of {lean}`H` of degree $`n + 1` whose boundary is
minus the image of $`x`, it is the class of the cycle $`x`
({forward}`TauCeti.relativeGroupHomology.homologyπ_δ`). -/
noncomputable def δ (n : ℕ) : relativeGroupHomology f φ (n + 1) ⟶ groupHomology A n :=
  homotopyCofiber.homologyδ (chainsMap f φ) ComplexShape.down_nat_exists_rel (n + 1) n rfl

/-- The map {name}`ι` is the map on homology induced by the inclusion {name}`homotopyCofiber.inr` of
the chains of {lean}`H` into the relative chains. -/
lemma ι_eq (n : ℕ) : ι f φ n = homologyMap (homotopyCofiber.inr (chainsMap f φ)) n := (rfl)

/-- The connecting map {name}`δ` is the connecting map {name}`homotopyCofiber.homologyδ` of the
homology sequence of the mapping cone of {lean}`groupHomology.chainsMap f φ`. -/
lemma δ_eq (n : ℕ) :
    δ f φ n = homotopyCofiber.homologyδ (chainsMap f φ) ComplexShape.down_nat_exists_rel
      (n + 1) n rfl := (rfl)

/-- The connecting map {name}`δ` sends the class of a relative cycle $`(x, y)` of degree $`n + 1` to
the class of the cycle $`x` of {lean}`G` of degree {lean}`n`. -/
@[reassoc]
lemma homologyπ_δ (n : ℕ) :
    (chains f φ).homologyπ (n + 1) ≫ δ f φ n =
      (inhomogeneousChains A).liftCycles
        ((chains f φ).iCycles (n + 1) ≫ homotopyCofiber.fstX (chainsMap f φ) (n + 1) n rfl)
        ((ComplexShape.down ℕ).next n) rfl
        ((Category.assoc _ _ _).trans (homotopyCofiber.iCycles_fstX_d _ _ _ _ _)) ≫
      (inhomogeneousChains A).homologyπ n :=
  homotopyCofiber.homologyπ_homologyδ _ ComplexShape.down_nat_exists_rel (n + 1) n rfl

@[reassoc (attr := simp)]
lemma map_comp_ι (n : ℕ) : map f φ n ≫ ι f φ n = 0 :=
  homotopyCofiber.homologyMap_comp_homologyMap_inr _ ComplexShape.down_nat_exists_rel n

@[reassoc (attr := simp)]
lemma ι_comp_δ (n : ℕ) : ι f φ (n + 1) ≫ δ f φ n = 0 :=
  homotopyCofiber.homologyMap_inr_comp_homologyδ _ ComplexShape.down_nat_exists_rel (n + 1) n rfl

@[reassoc (attr := simp)]
lemma δ_comp_map (n : ℕ) : δ f φ n ≫ map f φ n = 0 :=
  homotopyCofiber.homologyδ_comp_homologyMap _ ComplexShape.down_nat_exists_rel (n + 1) n rfl

/-- Exactness of $`H_n(G; A) \longrightarrow H_n(H; B) \longrightarrow H_n(H, G; B, A)`. -/
theorem exact_map_ι (n : ℕ) : (ShortComplex.mk _ _ (map_comp_ι f φ n)).Exact :=
  homotopyCofiber.exact_homologyMap_homologyMap_inr _ ComplexShape.down_nat_exists_rel n

/-- Exactness of $`H_{n+1}(H; B) \longrightarrow H_{n+1}(H, G; B, A) \longrightarrow H_n(G; A)`. -/
theorem exact_ι_δ (n : ℕ) : (ShortComplex.mk _ _ (ι_comp_δ f φ n)).Exact :=
  homotopyCofiber.exact_homologyMap_inr_homologyδ _ ComplexShape.down_nat_exists_rel (n + 1) n rfl

/-- Exactness of $`H_{n+1}(H, G; B, A) \longrightarrow H_n(G; A) \longrightarrow H_n(H; B)`. -/
theorem exact_δ_map (n : ℕ) : (ShortComplex.mk _ _ (δ_comp_map f φ n)).Exact :=
  homotopyCofiber.exact_homologyδ_homologyMap _ ComplexShape.down_nat_exists_rel (n + 1) n rfl

/-- The long exact sequence of relative group homology ends with the surjection
$`H_0(H; B) \longrightarrow H_0(H, G; B, A)`. -/
instance epi_ι_zero : Epi (ι f φ 0) :=
  homotopyCofiber.epi_homologyMap_inr _ ComplexShape.down_nat_exists_rel 0 (by simp)

/-- If the relative group homology vanishes in degree {lean}`n`, then
$`H_n(G; A) \longrightarrow H_n(H; B)` is onto. -/
theorem epi_map_of_isZero {n : ℕ} (h : IsZero (relativeGroupHomology f φ n)) :
    Epi (map f φ n) :=
  homotopyCofiber.epi_homologyMap_of_isZero _ ComplexShape.down_nat_exists_rel n h

/-- If the relative group homology vanishes in degree $`n + 1`, then
$`H_n(G; A) \longrightarrow H_n(H; B)` is injective. -/
theorem mono_map_of_isZero {n : ℕ} (h : IsZero (relativeGroupHomology f φ (n + 1))) :
    Mono (map f φ n) :=
  homotopyCofiber.mono_homologyMap_of_isZero _ ComplexShape.down_nat_exists_rel (n + 1) n rfl h

/-- If $`H_{n+1}(G; A) \longrightarrow H_{n+1}(H; B)` is onto and
$`H_n(G; A) \longrightarrow H_n(H; B)` is injective, then the relative group homology vanishes in
degree $`n + 1`. -/
theorem isZero_succ_of_epi_of_mono (n : ℕ) [Epi (map f φ (n + 1))] [Mono (map f φ n)] :
    IsZero (relativeGroupHomology f φ (n + 1)) :=
  homotopyCofiber.isZero_homology_of_epi_of_mono _ ComplexShape.down_nat_exists_rel (n + 1) n rfl

/-- If $`H_0(G; A) \longrightarrow H_0(H; B)` is onto, then the relative group homology vanishes in
degree $`0`. -/
theorem isZero_zero_of_epi [Epi (map f φ 0)] : IsZero (relativeGroupHomology f φ 0) :=
  homotopyCofiber.isZero_homology_of_epi _ ComplexShape.down_nat_exists_rel 0 (by simp)

/-- The relative group homology of the identity of a group and of a representation vanishes in
every degree. -/
theorem isZero_id (n : ℕ) : IsZero (relativeGroupHomology (MonoidHom.id G) (𝟙 A) n) := by
  simp only [relativeGroupHomology, chains, chainsMap_id]
  exact (homotopyCofiber.acyclic_id _ ComplexShape.down_nat_exists_rel n).isZero_homology

/-- If {lean}`φ` is onto, then the relative group homology vanishes in degree $`0`. -/
theorem isZero_zero_of_surjective (hφ : Function.Surjective φ.hom) :
    IsZero (relativeGroupHomology f φ 0) :=
  have := groupHomology.epi_map_0_of_surjective f φ hφ
  isZero_zero_of_epi f φ

end relativeGroupHomology

end TauCeti
