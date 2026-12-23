/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Support
public import TauCeti.Topology.PathSpace.Moore.From
public import TauCeti.Topology.PathSpace.Moore.From.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# The chains on the based path space as a left module over the loop algebra

For a pointed space $`(B, b)`, the Moore loops at $`b` act on the Moore paths starting at $`b` by
concatenation in front ({name}`TauCeti.MoorePathFrom`). So the normalized cubical chains
$`C_*(P_b B; R)` form a differential graded *left* module over the DG algebra $`C_*(\Omega_b B; R)`
({forward}`TauCeti.pathFromChain_isDGLeftModule`).

The based path space is contractible, by truncation of paths
({name}`TauCeti.MoorePathFrom.truncateHomotopy`). Hence the augmentation
$`\varepsilon : C_*(P_b B; R) \to R` is a quasi-isomorphism onto $`R` with the action of
$`C_*(\Omega_b B; R)` through its augmentation:

* it is linear over the augmentation of the loop algebra,
  $`\varepsilon (a \cdot m) = \varepsilon(a) \varepsilon(m)`
  ({forward}`TauCeti.pathFromChainAugmentation_smul`), and so is the push-forward along the end
  point map $`P_b B \to B` ({forward}`TauCeti.cubicalChainModuleLinearMap_endpoint_smul`);
* it vanishes on boundaries ({name}`TauCeti.cubicalChainModuleAugmentation_differential`) and is
  onto ({name}`TauCeti.cubicalChainModuleAugmentation_surjective`);
* a cycle of augmentation zero is a boundary
  ({forward}`TauCeti.exists_pathFromChainDifferential_eq_of_augmentation_eq_zero`).

The contracting homotopy is the cone along the truncation homotopy
({name}`TauCeti.cubicalChainModuleCone`). It is linear over $`R` but not over $`C_*(\Omega_b B; R)`,
since truncation does not commute with concatenation in front.

This is the augmentation of the path fibration $`\Omega_b B \to P_b B \to B` against which a
semi-free resolution of $`R` over $`C_*(\Omega_b B; R)` is compared, as in Brown's twisted tensor
products.

The Moore paths from $`b` to a point $`c` are the fibre over $`c` of the end point map
$`P_b B \to B`. Pushing their chains forward along the inclusion
({name}`TauCeti.cubicalChainModuleLinearMap`) identifies $`C_*(P_{b \to c} B; R)` with the chains of
$`P_b B` supported in that fibre ({name}`TauCeti.cubicalChainModuleLinearMap_injective`,
{forward}`TauCeti.range_cubicalChainModuleLinearMap_moorePathBetweenToMoorePathFrom`). Since the
inclusion commutes with the concatenation of loops in front
({name}`TauCeti.MoorePathBetween.toMoorePathFrom_smul`), the push-forward is linear over
$`C_*(\Omega_b B; R)` ({name}`TauCeti.cubicalChainModuleLinearMap_smul`).

A map $`\varphi : B \to B'` with $`\varphi b = b'` sends the Moore paths from $`b` to those from
$`b'` ({name}`TauCeti.MoorePathFrom.map`), compatibly with the action of the loops. So pushing
chains forward along it is semilinear over the morphism $`C_*(\Omega\varphi)` of loop chain algebras
({forward}`TauCeti.cubicalChainModuleLinearMap_moorePathFromMap_smul`), and it sends linear
combinations of chains with coefficients in $`C_*(\Omega_b B; R)` to linear combinations with the
coefficients mapped by $`C_*(\Omega\varphi)`
({forward}`TauCeti.cubicalChainModuleLinearMap_moorePathFromMap_linearCombination`).

The monoid $`H` is the phantom parameter of {name}`TauCeti.cubicalChainModule`: no monoid acts on
the free end point of a path from $`b`, and it plays no role.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 3--4 and §7.1.
* E. H. Brown, _Twisted tensor products, I_, Ann. of Math. (2) 69 (1959), 223–246.
-/

public section

namespace TauCeti

variable (B : Type*) [TopologicalSpace B] (b : B) (H : Type*) (R : Type*) [CommRing R]

/-- *The chains on the Moore paths from {lean}`b` form a differential graded left module over
$`C_*(\Omega_b B; R)`*: the loops at {lean}`b` act by concatenation in front, the chains of
dimension $`n` lie in cohomological degree $`-n`, and the boundary is the differential. -/
theorem pathFromChain_isDGLeftModule :
    IsDGLeftModule (loopChain_isDGAlgebra B b R)
      (cubicalChainModuleGrading (MoorePathFrom B b) H R)
      (cubicalChainModuleDifferential (MoorePathFrom B b) H R) :=
  cubicalChainModule_isDGLeftModule (MooreLoopSpace B b) (MoorePathFrom B b) H R

variable {B b H R}

/-- *The augmentation of the chains on the based path space is linear over the augmentation of
the loop algebra*: $`\varepsilon (a \cdot m) = \varepsilon(a) \varepsilon(m)`. -/
theorem pathFromChainAugmentation_smul (a : loopChainAlgebra B b R)
    (m : cubicalChainModule (MoorePathFrom B b) H R) :
    cubicalChainModuleAugmentation (MoorePathFrom B b) H R (a • m) =
      loopChainAugmentation B b R a * cubicalChainModuleAugmentation (MoorePathFrom B b) H R m := by
  rw [loopChainAugmentation_def]
  exact cubicalChainModuleAugmentation_smul a m

/-- *The end point map is linear over the augmentation of the loop chains*: pushing a chain on the
based path space forward to {lean}`B` along the end point,
$`\operatorname{ev}_*(a \cdot m) = \varepsilon(a) \operatorname{ev}_*(m)` for a chain {lean}`a` on
the Moore loops at {lean}`b`. -/
theorem cubicalChainModuleLinearMap_endpoint_smul {H' : Type*} (a : loopChainAlgebra B b R)
    (m : cubicalChainModule (MoorePathFrom B b) H R) :
    cubicalChainModuleLinearMap (G' := H') R (MoorePathFrom.endpoint B b) (a • m) =
      loopChainAugmentation B b R a •
        cubicalChainModuleLinearMap R (MoorePathFrom.endpoint B b) m := by
  rw [loopChainAugmentation_def]
  exact cubicalChainModuleLinearMap_smul_of_apply_smul _ MoorePathFrom.endpoint_leftAct a m

/-- *The augmented chains on the based path space are acyclic*: a cycle of $`C_*(P_b B; R)` of
augmentation zero is a boundary. -/
theorem exists_pathFromChainDifferential_eq_of_augmentation_eq_zero
    {m : cubicalChainModule (MoorePathFrom B b) H R}
    (hd : cubicalChainModuleDifferential (MoorePathFrom B b) H R m = 0)
    (hε : cubicalChainModuleAugmentation (MoorePathFrom B b) H R m = 0) :
    ∃ n, cubicalChainModuleDifferential (MoorePathFrom B b) H R n = m :=
  exists_cubicalChainModuleDifferential_eq_of_augmentation_eq_zero hd hε

/-! ### The chains on a fibre of the end point map -/

/-- *The chains on the paths from {lean}`b` to {lean}`c` are the chains of $`P_b B` supported over
{lean}`c`*: the image of the push-forward along the inclusion of the Moore paths from {lean}`b` to
{lean}`c` is the chains supported in the fibre of the end point map over {lean}`c`. -/
theorem range_cubicalChainModuleLinearMap_moorePathBetweenToMoorePathFrom {G : Type*} (c : B) :
    LinearMap.range (cubicalChainModuleLinearMap (G := G) (G' := H) R
      (MoorePathBetween.toMoorePathFrom b c)) =
      cubicalChainModuleSupportedIn H R (MoorePathFrom.endpoint B b ⁻¹' {c}) := by
  rw [← MoorePathBetween.range_toMoorePathFrom]
  exact range_cubicalChainModuleLinearMap MoorePathBetween.isEmbedding_toMoorePathFrom.isInducing

/-! ### The chains on the based path space along a map -/

section Map

variable {B' : Type*} [TopologicalSpace B'] {b' : B'}

/-- Pushing chains on the based path space forward along {lean}`φ` is semilinear over
$`C_*(\Omega\varphi)`. -/
theorem cubicalChainModuleLinearMap_moorePathFromMap_smul (φ : C(B, B')) (hb : φ b = b')
    (a : loopChainAlgebra B b R) (c : cubicalChainModule (MoorePathFrom B b) H R) :
    cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb) (a • c) =
      loopChainMap R φ hb a • cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) c := by
  rw [loopChainMap_apply]
  exact cubicalChainModuleLinearMap_smul_map _ _ (MoorePathFrom.map_smul φ hb) a c

/-- *Pushing linear combinations of chains forward along {lean}`φ`*: the push-forward of a linear
combination of chains on the based path space is the linear combination of their push-forwards,
with the coefficients mapped by $`C_*(\Omega\varphi)`. -/
theorem cubicalChainModuleLinearMap_moorePathFromMap_linearCombination {P : Type*} (φ : C(B, B'))
    (hb : φ b = b') (c : P → cubicalChainModule (MoorePathFrom B b) H R)
    (u : P →₀ loopChainAlgebra B b R) :
    cubicalChainModuleLinearMap (G' := H) R (MoorePathFrom.map φ hb)
        (Finsupp.linearCombination (loopChainAlgebra B b R) c u) =
      Finsupp.linearCombination (loopChainAlgebra B' b' R)
        (fun x ↦ cubicalChainModuleLinearMap R (MoorePathFrom.map φ hb) (c x))
        (Finsupp.mapRange (loopChainMap R φ hb) (map_zero _) u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => rw [map_add, map_add, hu, hu', Finsupp.mapRange_add (map_add _), map_add]
  | single x a =>
    rw [Finsupp.linearCombination_single, cubicalChainModuleLinearMap_moorePathFromMap_smul,
      Finsupp.mapRange_single, Finsupp.linearCombination_single]

end Map

end TauCeti
