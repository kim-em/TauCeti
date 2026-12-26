/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialF2.Character
import scripts.DocRoles

set_option doc.verso true

/-!
# The mod-two cup product of inhomogeneous one-cochains

With trivial $`\mathbb{F}_2` coefficients, the explicit formulas
{forward_lean (ns := TauCeti.ContCohomology)}`(f : G → ZMod 2)` enter Mathlib's homogeneous cochains
through {name}`TauCeti.ContCohomology.inhomogeneousCochain1` and
{name}`TauCeti.ContCohomology.inhomogeneousCochain2`. This file computes the cup product along the
multiplication pairing {name}`TauCeti.trivialF2TopPairing` in these terms: the Alexander–Whitney
product of the images of $`f` and $`f'` is the image of the product cochain
$`(g, h) \mapsto f(g) \cdot f'(h)`, already at cochain level, so the cup product of the classes of
two continuous homomorphisms $`G \to \mathbb{F}_2` is the class of that product cochain. The action
being trivial, the factor $`g \cdot f' h` of the general explicit $`(1, 1)` cup product loses its
action.

No local compactness is needed, unlike for the explicit comparison
{name}`TauCeti.trivialF2TopPairing_cup_one_one_explicitH1` in degree two: both sides are canonical
cochain classes.

## Main results

* {forward}`TauCeti.ContCohomology.cupCochain_inhomogeneousCochain1`: at cochain level, the cup
  product of the images of $`f` and $`f'` is the image of $`(g, h) \mapsto f(g) \cdot f'(h)`.
* {forward}`TauCeti.ContCohomology.cup_cochainClass_inhomogeneousCochain1`: the same statement on
  classes.
* {forward}`TauCeti.ContCohomology.cup11_homClass`: the cup product of the classes
  {forward_lean (ns := TauCeti.ContCohomology)}`homClass` of two continuous homomorphisms
  $`\chi \psi : G \to \mathbb{F}_2` is the class
  {name (full := TauCeti.ContCohomology.f2CocycleClass)}`f2CocycleClass` of the explicit cocycle
  $`(g, h) \mapsto \chi(g) \cdot \psi(h)`.
-/

public section

namespace TauCeti.ContCohomology

open TopRep

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- *The cup product of two inhomogeneous one-cochains is their product cochain.* Along the
multiplication pairing of the trivial $`\mathbb{F}_2` coefficients, the Alexander–Whitney product of
the images of {lean}`f` and {lean}`f'` is the image of $`(g, h) \mapsto f(g) \cdot f'(h)`. -/
theorem cupCochain_inhomogeneousCochain1 (f f' : G → ZMod 2) (hf : Continuous f)
    (hf' : Continuous f') :
    (trivialF2TopPairing G).cupCochain 1 1 (inhomogeneousCochain1 f hf)
        (inhomogeneousCochain1 f' hf') =
      inhomogeneousCochain2 (fun q ↦ f q.1 * f' q.2)
        ((hf.comp continuous_fst).mul (hf'.comp continuous_snd)) := by
  apply Subtype.ext
  ext g₀ g₁ g₂
  rw [TopPairing.cupCochain_one_one_apply, inhomogeneousCochain1_apply,
    inhomogeneousCochain1_apply, inhomogeneousCochain2_apply, trivialF2TopPairing_bil_apply,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- *The cup product of the classes of two inhomogeneous one-cocycles is the class of their product
cochain.* For continuous {lean}`f` and {lean}`f'` of type {lean}`G → ZMod 2` whose images are
cocycles, that is, continuous homomorphisms, the cup product along {name}`trivialF2TopPairing` of
their classes is the class of $`(g, h) \mapsto f(g) \cdot f'(h)`. -/
theorem cup_cochainClass_inhomogeneousCochain1 (f f' : G → ZMod 2) (hf : Continuous f)
    (hf' : Continuous f')
    (hd : ((homogeneousCochains (trivialF2 G)).d 1 2).hom (inhomogeneousCochain1 f hf) = 0)
    (hd' : ((homogeneousCochains (trivialF2 G)).d 1 2).hom (inhomogeneousCochain1 f' hf') = 0)
    (hd'' : ((homogeneousCochains (trivialF2 G)).d 2 3).hom
      (inhomogeneousCochain2 (fun q ↦ f q.1 * f' q.2)
        ((hf.comp continuous_fst).mul (hf'.comp continuous_snd))) = 0) :
    (trivialF2TopPairing G).cup 1 1 ((trivialF2 G).cochainClass 1 (inhomogeneousCochain1 f hf) hd)
        ((trivialF2 G).cochainClass 1 (inhomogeneousCochain1 f' hf') hd') =
      (trivialF2 G).cochainClass 2
        (inhomogeneousCochain2 (fun q ↦ f q.1 * f' q.2)
          ((hf.comp continuous_fst).mul (hf'.comp continuous_snd))) hd'' := by
  rw [TopPairing.cup_cochainClass _ 1 1 _ hd _ hd'
    (by rw [cupCochain_inhomogeneousCochain1]; exact hd'')]
  simp only [cupCochain_inhomogeneousCochain1]

/-- *The cup product of the classes of two continuous homomorphisms to $`\mathbb{F}_2`* is the class
of the product cocycle $`(g, h) \mapsto \chi(g) \cdot \psi(h)`: the cup product along
{name}`trivialF2TopPairing` of $`\operatorname{homClass}(\chi)` and $`\operatorname{homClass}(\psi)`
is {name}`f2CocycleClass` of that cocycle. -/
theorem cup11_homClass (χ ψ : G →* Multiplicative (ZMod 2)) (hχ : Continuous χ)
    (hψ : Continuous ψ) :
    (trivialF2TopPairing G).cup 1 1 (homClass G χ hχ) (homClass G ψ hψ) =
      f2CocycleClass (fun q ↦ Multiplicative.toAdd (χ q.1) * Multiplicative.toAdd (ψ q.2))
        (((continuous_toAdd.comp hχ).comp continuous_fst).mul
          ((continuous_toAdd.comp hψ).comp continuous_snd))
        (fun g h j ↦ by simp only [map_mul, toAdd_mul]; ring) := by
  rw [homClass_eq_cochainClass, homClass_eq_cochainClass, f2CocycleClass_def]
  exact cup_cochainClass_inhomogeneousCochain1 _ _ _ _ _ _ _

end TauCeti.ContCohomology
