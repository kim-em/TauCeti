/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.EvensNorm
public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.KummerCharacter
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.Inhomogeneous
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.DihedralPullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The Evens norm of a mod-two Kummer class as a pullback of the $`D_{16}` class

Let $`L/K` be a quadratic extension, $`\sigma`, an algebra map over $`K` from $`L` to $`K^s`, a
$`K`-embedding, and write $`G_L = \operatorname{galoisSubgroup}(K, L, \sigma)`, an open subgroup of
index two in $`G_K`. For $`a \in L^x` choose a square root $`r \in K^s` of $`\sigma a` and an
element $`s \in G_K \setminus G_L`. The Kummer class $`(a) \in H^1(G_L, \mathbb{F}_2)` is the class
of the Kummer character $`\alpha_a : \gamma \mapsto \operatorname{rootSign}(r, \gamma)` of $`G_L`
({name}`TauCeti.galoisF2Iso_inv_kummerClass`), and its induced homomorphism

```
ρ_a = Ind α_a : G_K → C₂ ≀ C₂
```

at $`s` is {forward}`TauCeti.kummerInd`. Read through the signed-permutation representation of
$`C_2 \wr C_2`, $`\rho_a` is the action of $`G_K` on the roots $`r, s(r)` of $`X^2 - \sigma a` and
$`X^2 - s(\sigma(a))`; that reading is not formalised here.

Since the index-two Evens norm of the class of a continuous homomorphism is the pullback of the
$`D_{16}` extension class $`c_{D_{16}}` along its induced homomorphism
({name}`TauCeti.ContCohomology.evensNormIndexTwo_eq_ind_pullback`), the Evens norm of the Kummer
class is the class of the explicit $`2`-cocycle $`c_{D_{16}} \circ (\rho_a \times \rho_a)` of
$`G_K`:

```
N^{Ev}((a)) = ρ_a^* c_{D₁₆}
```

({forward}`TauCeti.galoisEvens2_kummerClass_eq_pullback`). This is the first step of Serre's
computation of $`N^{Ev}((a))` in terms of Kummer classes of $`K`, which evaluates
$`c_{D_{16}} \circ (\rho_a \times \rho_a)` through a lift of $`\rho_a` to the dihedral group of
order sixteen in $`\operatorname{Pin}^+_2`.

## Main definitions

* {forward}`TauCeti.kummerInd`: the induced homomorphism
  $`\rho_a = \operatorname{Ind} \alpha_a : G_K \to C_2 \wr C_2` of the Kummer character of
  $`a \in L^x` on $`G_L`.

## Main results

* {forward}`TauCeti.coordC_kummerInd`: the swap coordinate of $`\rho_a(h)` is
  $`\operatorname{rootSign}(\sigma(x), h)` for any $`x \in L \setminus K`, the character of $`G_K`
  with kernel $`G_L`.
* {forward}`TauCeti.galoisEvens2_kummerClass_eq_pullback`: $`N^{Ev}((a))` is the class of
  $`c_{D_{16}} \circ (\rho_a \times \rho_a)`.

## References

* J.-P. Serre, _L'invariant de Witt de la forme Tr(x²)_, Comment. Math. Helv. *59* (1984),
  651–676, §2.
* B. Kahn, *Classes de Stiefel-Whitney de formes quadratiques et de représentations galoisiennes
  réelles*, Invent. Math. *78* (1984), 223–256, Lemme II.2.1.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology WreathC2

universe u

variable {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- *The representation $`\rho_a = \operatorname{Ind} \alpha_a : G_K \to C_2 \wr C_2`* of
$`a \in L^x` for a quadratic extension $`L/K`: the induced homomorphism {name}`indexTwoInd`, at an
element $`s \notin G_L`, of the Kummer character
$`\alpha_a = \operatorname{galoisKummerCharacter}(\sigma, a, r, hr)` of
$`G_L = \operatorname{galoisSubgroup}(K, L, \sigma)`, for a square root {lean}`r` of {lean}`σ a`.
Read through the signed-permutation representation of $`C_2 \wr C_2`, it is the action of $`G_K` on
the roots $`r, s(r)` of $`X^2 - \sigma a` and $`X^2 - s(\sigma(a))`. -/
def kummerInd (σ : L →ₐ[K] SeparableClosure K) (hdeg : Module.finrank K L = 2) (a : Lˣ)
    (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L)) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) : AbsoluteGaloisGroup K →* WreathC2 :=
  indexTwoInd (galoisSubgroup K L σ).toSubgroup ((galoisSubgroup_index K L σ).trans hdeg) s hs
    (galoisKummerCharacter σ a r hr)

/-- {name}`kummerInd` is the induced homomorphism of the Kummer character on
{lean}`galoisSubgroup K L σ`. -/
theorem kummerInd_def (σ : L →ₐ[K] SeparableClosure K) (hdeg : Module.finrank K L = 2) (a : Lˣ)
    (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L)) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) :
    kummerInd σ hdeg a r hr s hs =
      indexTwoInd (galoisSubgroup K L σ).toSubgroup ((galoisSubgroup_index K L σ).trans hdeg) s hs
        (galoisKummerCharacter σ a r hr) :=
  (rfl)

/-- *The top coordinate of $`\rho_a(h)` is {lean}`rootSign (σ x) h`* for a generator {lean}`x` of
the quadratic extension $`L = K(x)`: both are the character of $`G_K` with kernel $`G_L`. -/
theorem coordC_kummerInd (σ : L →ₐ[K] SeparableClosure K) (hdeg : Module.finrank K L = 2)
    (a : Lˣ) (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L)) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) {x : L} (hx : x ∉ Set.range (algebraMap K L))
    (h : AbsoluteGaloisGroup K) : coordC (kummerInd σ hdeg a r hr s hs h) = rootSign (σ x) h := by
  rw [kummerInd_def, coordC_indexTwoInd, toAdd_indexTwoCharacter_galoisSubgroup_eq_rootSign σ _ hx]

/-- The pullback $`c_{D_{16}} \circ (\rho_a \times \rho_a)` of the $`D_{16}` extension cocycle along
{name}`kummerInd` is continuous: $`\rho_a` is locally constant, because {lean}`galoisSubgroup K L σ`
is open and the Kummer character is continuous. -/
theorem continuous_wreathD16Cocycle_kummerInd (σ : L →ₐ[K] SeparableClosure K)
    (hdeg : Module.finrank K L = 2) (a : Lˣ) (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L))
    (s : AbsoluteGaloisGroup K) (hs : s ∉ galoisSubgroup K L σ) :
    Continuous fun q : AbsoluteGaloisGroup K × AbsoluteGaloisGroup K =>
      wreathD16Cocycle (kummerInd σ hdeg a r hr s hs q.1, kummerInd σ hdeg a r hr s hs q.2) := by
  rw [kummerInd_def]
  exact continuous_wreathD16Cocycle_indexTwoInd _ _ s hs _ (galoisSubgroup K L σ).isOpen'
    (continuous_galoisKummerCharacter σ a r hr)

/-- *The Evens norm of a Kummer class is the pullback of the $`D_{16}` class:* for a quadratic
extension $`L/K`, $`a \in L^x`, a square root {lean}`r` of {lean}`σ a` and any
{lean}`s ∉ galoisSubgroup K L σ`, $`N^{Ev}((a)) \in H^2(G_K, \mathbb{F}_2)` is the class of the
$`2`-cocycle $`c_{D_{16}} \circ (\rho_a \times \rho_a)`, where $`\rho_a` =
{lean}`kummerInd σ hdeg a r hr s hs` and $`c_{D_{16}}` = {name}`wreathD16Cocycle`. -/
theorem galoisEvens2_kummerClass_eq_pullback [Invertible (2 : L)]
    (σ : L →ₐ[K] SeparableClosure K) (hdeg : Module.finrank K L = 2) (a : Lˣ)
    (r : SeparableClosure K) (hr : r ^ 2 = σ (a : L)) (s : AbsoluteGaloisGroup K)
    (hs : s ∉ galoisSubgroup K L σ) :
    galoisEvens K L σ hdeg (kummerClass a) =
      f2CocycleClass
        (fun q => wreathD16Cocycle (kummerInd σ hdeg a r hr s hs q.1,
          kummerInd σ hdeg a r hr s hs q.2))
        (continuous_wreathD16Cocycle_kummerInd σ hdeg a r hr s hs)
        (fun g h j => by simp only [map_mul]; exact wreathD16Cocycle_isCocycle _ _ _) := by
  -- Instance search does not find local compactness within its default budget under these
  -- imports, so assemble it from the Krull topology being compact and Hausdorff.
  have : LocallyCompactSpace (AbsoluteGaloisGroup K) :=
    have : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
    have : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
      ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
    WeaklyLocallyCompactSpace.locallyCompactSpace
  rw [galoisEvens_def, galoisF2Iso_inv_kummerClass σ a r hr,
    evensNormIndexTwo_eq_ind_pullback _ _ s hs, f2CocycleClass_def]
  simp only [kummerInd_def]

end TauCeti
