/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Acyclic
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.ReducedHomology
public import TauCeti.AlgebraicTopology.Homotopy.ModTwoVanishing
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Contractible
import scripts.DocRoles

set_option doc.verso true

/-!
# Mod-two vanishing for the contractible loops of a space

Serre's mod-two vanishing theorem says that the homotopy groups of a simply connected space with
the mod-two homology of a point are uniquely two-divisible
({name}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology`). This file
applies it to the component $`\Omega_0X` of the constant loop in the loop space of a pointed space
$`(X, x)`, the space of contractible loops at $`x`.

The path-component form of the theorem applies to the component of the constant loop
({name}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent`),
and the loop-space shift $`\pi_{k+1}(\Omega X) \cong \pi_{k+2}(X)` turns its conclusion into a
statement about $`X`. Suppose $`\pi_2(X, x) = 0`, so that $`\Omega_0X` is simply connected. If
$`H_i(\Omega_0X; \mathbb{F}_2) = 0` for $`i > 0`, then every homotopy group $`\pi_{n+3}(X, x)` is
uniquely two-divisible, hence $`\pi_{n+3}(X, x) \otimes \mathbb{Z}/2 = 0`. Contrapositively, a space
with $`\pi_2(X) = 0` and $`\pi_{\mathcal{l}}(X) \otimes \mathbb{Z}/2 \ne 0` for some
$`\mathcal{l} \ge 3` has contractible loops with nonzero reduced mod-two homology. This is the
topological step in Barraud–Damian–Humilière–Oancea's proof of their Theorem 5.15, where it replaces
an appeal to Hurewicz modulo the class of groups $`G` with $`G \otimes \mathbb{Z}/2 = 0`, which is
not a Serre class.

Both loop models are treated: the fixed-interval loops $`\Omega X x = \operatorname{Path}(x, x)`
({forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_loopSpace`),
and the Moore loops {name (full := TauCeti.MooreLoopSpace)}`MooreLoopSpace` of $`X` and $`x`
({forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace`),
whose constant loop is the loop $`1` of length zero.

The same conclusion holds with the hypothesis on the double loop space $`\Omega^2X`, the loop space
of $`\Omega_0X` at the constant loop, as in the source's proof. If $`\pi_2(X, x) = 0`, then
$`\Omega^2X` is path connected, and if it moreover has the mod-two homology of a point, so does
$`\Omega_0X` ({name}`TauCeti.isIso_singularHomologyMap_pathComponent_of_isIso_loopSpace`). So every
$`\pi_{n+3}(X, x)` is uniquely two-divisible
({forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace`).
Contrapositively, if $`\pi_2(X, x) \ne 0` or $`\pi_{n+3}(X, x) \otimes \mathbb{Z}/2 \ne 0` for some
$`n`, the reduced mod-two homology $`\tilde{H}_*(\Omega^2X; \mathbb{F}_2)` does not vanish
({forward}`TauCeti.exists_nontrivial_reducedSingularHomology_doubleLoopSpace`): when
$`\pi_2(X, x) \ne 0` it is nonzero in degree zero, since $`\Omega^2X` is not path connected. In the
source's proof, the map
$`i_{Q*} : H_*(Q; i_Q^*\mathcal{F} \otimes \mathbb{F}_2) \to H_*(\mathcal{L}_0Q; \mathcal{F} \otimes \mathbb{F}_2)`
for $`\mathcal{F} = C_*(\Omega\mathcal{L}_0Q)` is identified with the map
$`H_*(\Omega^2Q; \mathbb{F}_2) \to H_*(\mathrm{pt}; \mathbb{F}_2)`, whose kernel is
$`\tilde{H}_*(\Omega^2Q; \mathbb{F}_2)`; that identification is
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop")}`TauCeti.BrownModel.kernelHomologyMapDirectMapConstContractibleLoopIso`,
and the resulting nonzero mod-two kernel of $`i_{Q^*}` is
{name (scope := "TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.ConstantLoop")}`TauCeti.BrownModel.exists_ne_zero_homologyMap_directMap_constContractibleLoop_zmod_two`.

## Main results

* {forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_loopSpace`,
  {forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace`:
  if $`\pi_2(X, x) = 0` and the contractible loops at $`x` have the mod-two homology of a point, the
  homotopy groups $`\pi_{n+3}(X, x)` are uniquely two-divisible.
* {forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace`
  and its Moore form
  {forward}`TauCeti.isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleMooreLoopSpace`:
  the same with the hypothesis on the double loop space.
* {forward}`TauCeti.exists_nontrivial_reducedSingularHomology_doubleLoopSpace`,
  {forward}`TauCeti.exists_nontrivial_reducedSingularHomology_doubleMooreLoopSpace`: if
  $`\pi_2(X, x) \ne 0` or some $`\pi_{n+3}(X, x) \otimes \mathbb{Z}/2 \ne 0`, the double loop space
  has nonzero reduced mod-two homology.

## References

* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, proof of Theorem 5.15.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

open scoped Topology Topology.Homotopy TensorProduct

namespace TauCeti

variable {X : Type} [TopologicalSpace X] (x : X)

/-- *Mod-two vanishing for the contractible loops.* If $`\pi_2(X, x)` is trivial and the path
component of the constant loop in the loop space {lean}`Ω X x` has the mod-two homology of a point,
then every homotopy group $`\pi_{n+3}(X, x)` is uniquely two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_loopSpace
    [Subsingleton (π_ 2 X x)]
    (hX : ∀ i, Subsingleton
      (((singularChains (ZMod 2)).obj (TopCat.of (pathComponent (Path.refl x)))).homology (i + 1)))
    (n : ℕ) : IsUniquelyTwoDivisible (Additive (π_ (n + 3) X x)) :=
  -- The fundamental group of the loop space is `π₂(X, x)`.
  have : Subsingleton (FundamentalGroup (Ω X x) (Path.refl x)) :=
    HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv.toEquiv.subsingleton_congr.2 ‹_›
  (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent
    (RingEquiv.refl _) (Path.refl x) hX n).of_addEquiv
      (HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).toAdditive

/-- *Mod-two vanishing for the contractible Moore loops.* If $`\pi_2(X, x)` is trivial and the path
component of the constant loop $`1` in the Moore loop space has the mod-two homology of a point,
then every homotopy group $`\pi_{n+3}(X, x)` is uniquely two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace
    [Subsingleton (π_ 2 X x)]
    (hX : ∀ i, Subsingleton (((singularChains (ZMod 2)).obj
      (TopCat.of (pathComponent (1 : MooreLoopSpace X x)))).homology (i + 1)))
    (n : ℕ) : IsUniquelyTwoDivisible (Additive (π_ (n + 3) X x)) :=
  -- The fundamental group of the Moore loop space is `π₂(X, x)`.
  have : Subsingleton (FundamentalGroup (MooreLoopSpace X x) 1) :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
      (MooreLoopSpace.homotopyGroupMulEquiv x 0)).toEquiv.subsingleton_congr.2 ‹_›
  (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_pathComponent
    (RingEquiv.refl _) (1 : MooreLoopSpace X x) hX n).of_addEquiv
      (MooreLoopSpace.homotopyGroupMulEquiv x (n + 1)).toAdditive

/-! ### The double loop space -/

/-- *Mod-two vanishing for the double loop space.* If $`\pi_2(X, x)` is trivial and the double loop
space $`\Omega^2X` has no mod-two homology in positive degrees, then every homotopy group
$`\pi_{n+3}(X, x)` is uniquely two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace
    [Subsingleton (π_ 2 X x)]
    (hX : ∀ i, Subsingleton (((singularChains (ZMod 2)).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology (i + 1)))
    (n : ℕ) : IsUniquelyTwoDivisible (Additive (π_ (n + 3) X x)) := by
  have := (pathConnectedSpace_doubleLoopSpace_iff x).2 ‹_›
  -- `Ω²X` is the loop space of `Ω₀X`, which therefore has the mod-two homology of a point.
  refine isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_loopSpace x
    (fun i ↦ ?_) n
  have := isIso_singularHomologyMap_pathComponent_of_isIso_loopSpace (ZMod 2) (Path.refl x)
    (i + 1) fun q _ ↦ isIso_singularHomologyMap_isTerminalPUnit_from_of_subsingleton _ _ hX q
  exact (isIso_singularHomologyMap_isTerminalPUnit_from_succ_iff _ _ i).1 this

/-- *Nonvanishing of the reduced mod-two homology of the double loop space.* If $`\pi_2(X, x)` is
nontrivial, or $`\pi_{n+3}(X, x) \otimes \mathbb{Z}/2` is nontrivial for some $`n`, then the reduced
mod-two homology $`\tilde{H}_k(\Omega^2X; \mathbb{F}_2)` is nonzero in some degree $`k`. This is the
topological input to Theorem 5.15 of Barraud–Damian–Humilière–Oancea, where
$`\tilde{H}_*(\Omega^2Q; \mathbb{F}_2)` is the kernel of $`i_{Q^*}`.
-/
theorem exists_nontrivial_reducedSingularHomology_doubleLoopSpace
    (h : Nontrivial (π_ 2 X x) ∨ ∃ n, Nontrivial (Additive (π_ (n + 3) X x) ⊗[ℤ] ZMod 2)) :
    ∃ k, Nontrivial ((reducedSingularHomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) k).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) := by
  by_contra! hX
  -- A nontrivial `π₂(X, x)` gives nonzero reduced homology in degree zero.
  have : Subsingleton (π_ 2 X x) := not_nontrivial_iff_subsingleton.1 fun _ ↦
    have ⟨_, hf⟩ := exists_injective_doubleLoopSpaceReducedHomology₀ (R := ZMod 2) x
    not_nontrivial_iff_subsingleton.2 (hX 0) hf.nontrivial
  obtain h | ⟨n, hn⟩ := h
  · exact not_nontrivial_iff_subsingleton.2 this h
  -- Otherwise every `πₙ₊₃(X, x)` is uniquely two-divisible, so `πₙ₊₃(X, x) ⊗ ℤ/2` vanishes.
  have hX' (i : ℕ) := hX (i + 1)
  simp only [reducedSingularHomologyFunctor_succ, singularHomologyFunctor_obj_obj] at hX'
  exact not_nontrivial_iff_subsingleton.2
    (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace x hX'
      n).subsingleton_tensorProduct_zmod_two hn

/-- *Mod-two vanishing for the double Moore loop space.* If $`\pi_2(X, x)` is trivial and the
double Moore loop space has no mod-two homology in positive degrees, then every homotopy group
$`\pi_{n+3}(X, x)` is uniquely two-divisible. -/
theorem isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleMooreLoopSpace
    [Subsingleton (π_ 2 X x)]
    (hX : ∀ i, Subsingleton (((singularChains (ZMod 2)).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))).homology (i + 1)))
    (n : ℕ) : IsUniquelyTwoDivisible (Additive (π_ (n + 3) X x)) := by
  have := MooreLoopSpace.pathConnectedSpace_double x
  -- It is the Moore loop space of the contractible Moore loops, which therefore have the mod-two
  -- homology of a point.
  refine isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace x
    (fun i ↦ ?_) n
  have := isIso_singularHomologyMap_pathComponent_of_isIso_mooreLoopSpace (ZMod 2)
    (1 : MooreLoopSpace X x) (i + 1) fun q _ ↦
      isIso_singularHomologyMap_isTerminalPUnit_from_of_subsingleton _ _ hX q
  exact (isIso_singularHomologyMap_isTerminalPUnit_from_succ_iff _ _ i).1 this

/-- *Nonvanishing of the reduced mod-two homology of the double Moore loop space.* If $`\pi_2(X, x)`
is nontrivial, or $`\pi_{n+3}(X, x) \otimes \mathbb{Z}/2` is nontrivial for some $`n`, then the
reduced mod-two homology of the double Moore loop space is nonzero in some degree. -/
theorem exists_nontrivial_reducedSingularHomology_doubleMooreLoopSpace
    (h : Nontrivial (π_ 2 X x) ∨ ∃ n, Nontrivial (Additive (π_ (n + 3) X x) ⊗[ℤ] ZMod 2)) :
    ∃ k, Nontrivial ((reducedSingularHomologyFunctor (ModuleCat.of (ZMod 2) (ZMod 2)) k).obj
      (TopCat.of (MooreLoopSpace (MooreLoopSpace X x) 1))) := by
  by_contra! hX
  -- A nontrivial `π₂(X, x)` gives nonzero reduced homology in degree zero.
  have : Subsingleton (π_ 2 X x) := not_nontrivial_iff_subsingleton.1 fun _ ↦
    have ⟨_, hf⟩ := MooreLoopSpace.exists_injective_doubleReducedHomology₀ (R := ZMod 2) x
    not_nontrivial_iff_subsingleton.2 (hX 0) hf.nontrivial
  obtain h | ⟨n, hn⟩ := h
  · exact not_nontrivial_iff_subsingleton.2 this h
  -- Otherwise every `πₙ₊₃(X, x)` is uniquely two-divisible, so `πₙ₊₃(X, x) ⊗ ℤ/2` vanishes.
  have hX' (i : ℕ) := hX (i + 1)
  simp only [reducedSingularHomologyFunctor_succ, singularHomologyFunctor_obj_obj] at hX'
  exact not_nontrivial_iff_subsingleton.2
    (isUniquelyTwoDivisible_homotopyGroup_of_subsingleton_singularHomology_doubleMooreLoopSpace x
      hX' n).subsingleton_tensorProduct_zmod_two hn

end TauCeti
