/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Torsion.Basic
public import TauCeti.AlgebraicTopology.Homotopy.TorsionVanishing
public import TauCeti.Topology.PathSpace.Moore.Comparison.HomotopyGroup
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Acyclic
import TauCeti.AlgebraicTopology.Singular.Coefficients.FlatBaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsion homotopy groups from the homology of loop spaces

Let $`S` be a submonoid of $`\mathbb{Z}`, for instance the nonzero integers or the powers of an
integer $`d`. Serre's theorem modulo $`S`-torsion says that the homotopy groups of a simply
connected space whose reduced integral homology is $`S`-torsion are $`S`-torsion
({name}`TauCeti.isTorsion'_homotopyGroup_of_isTorsion'_singularHomology`), and its path-component
form ({name}`TauCeti.isTorsion'_homotopyGroup_of_subsingleton_singularHomology_pathComponent`) needs
only the path component of the base point to be simply connected. This file applies it to the
component $`\Omega_0X` of the constant loop in the loop space of a pointed space $`(X, x)`, and then
to the double loop space $`\Omega^2X`.

Suppose that $`\pi_2(X, x)` is trivial, so that $`\Omega_0X` is simply connected and $`\Omega^2X` is
path connected.

* If $`\Omega_0X` has the homology of a point with coefficients in the localization
  $`S^{-1}\mathbb{Z}`, then every homotopy group $`\pi_{n+3}(X, x) \cong \pi_{n+2}(\Omega_0X)` is
  $`S`-torsion
  ({forward}`TauCeti.isTorsion'_homotopyGroup_of_subsingleton_singularHomology_loopSpace`, and
  {forward}`TauCeti.isTorsion'_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace` for
  the Moore loops).
* If $`\Omega^2X` has the homology of a point over $`S^{-1}\mathbb{Z}`, so does its delooping
  $`\Omega_0X`, through the path fibration $`\Omega^2X \to P \to \Omega_0X` with contractible total
  space ({name}`TauCeti.isIso_singularHomologyMap_pathComponent_of_isIso_loopSpace`). By flat base
  change, the hypothesis says that the positive-degree integral homology of $`\Omega^2X` is
  $`S`-torsion
  ({forward}`TauCeti.isTorsion'_homotopyGroup_of_isTorsion'_singularHomology_doubleLoopSpace`).

Contrapositively, if $`\pi_2(X, x)` is nontrivial, or if some $`\pi_{\mathcal{l}}(X, x)`,
$`\mathcal{l} \ge 3`, has an element killed by no element of $`S`, then the reduced integral
homology $`\tilde{H}_*(\Omega^2 X; \mathbb{Z})` has a class killed by no element of $`S`, provided
$`0 \notin S` ({forward}`TauCeti.exists_not_isTorsion'_reducedSingularHomology_doubleLoopSpace`). In
degree zero this is the copy of $`\mathbb{Z}` in $`\tilde{H}_0(\Omega^2 X; \mathbb{Z})` indexed by a
nontrivial element of $`\pi_2(X, x)`
({name}`TauCeti.exists_injective_doubleLoopSpaceReducedHomology₀`). For the nonzero integers: if
$`\pi_2(X, x) \ne 0` or some $`\pi_{\mathcal{l}}(X, x)`, $`\mathcal{l} \ge 3`, has an element of
infinite order, then $`\tilde{H}_*(\Omega^2 X; \mathbb{Z})` is not a torsion group
({forward}`TauCeti.exists_not_isAddTorsion_reducedSingularHomology_doubleLoopSpace`).

This is the topological input of Barraud–Damian–Humilière–Oancea's proof of their Theorem 5.14
(Theorem B of the introduction): there the kernel of the map $`i_{Q^*}` induced by the constant
loops is identified with $`\tilde{H}_*(\Omega^2 Q; \mathbb{Z})`, and the theorem needs it to contain
a non-torsion class. With $`S` the powers of an integer $`d`, it gives an elementwise analogue of
the homotopy-to-homology content of the second part of their Proposition 5.11. Here $`d`-torsion is
elementwise, each element being annihilated by some power of $`d`, while the source states that
proposition for groups annihilated by a single power of $`d`, a stronger condition for groups that
are not finitely generated. Their proof applies the Hurewicz theorem modulo the class of torsion
groups (their Theorem 5.12) to $`\Omega_0Q` and the Leray–Serre spectral sequence of the path
fibration over $`\Omega_0Q`; here both steps are replaced by the vanishing theorems with localized
coefficients.

The double loop space is the fixed-interval model $`\Omega(\Omega(X, x), \operatorname{refl}(x))`,
based at {name}`Path.refl` of $`x`.

## Main results

* {forward}`TauCeti.isTorsion'_homotopyGroup_of_subsingleton_singularHomology_loopSpace`,
  {forward}`TauCeti.isTorsion'_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace`: if
  $`\pi_2(X, x) = 0` and the contractible loops at $`x` have the homology of a point over
  $`S^{-1}\mathbb{Z}`, the homotopy groups $`\pi_{n+3}(X, x)` are $`S`-torsion.
* {forward}`TauCeti.isTorsion'_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace`: the
  same with the hypothesis on the double loop space.
* {forward}`TauCeti.isTorsion'_homotopyGroup_of_isTorsion'_singularHomology_doubleLoopSpace`: if
  $`\pi_2(X, x) = 0` and the positive-degree integral homology of $`\Omega^2X` is $`S`-torsion, so
  are the homotopy groups $`\pi_{n+3}(X, x)`.
* {forward}`TauCeti.exists_not_isTorsion'_reducedSingularHomology_doubleLoopSpace`,
  {forward}`TauCeti.exists_not_isAddTorsion_reducedSingularHomology_doubleLoopSpace`: the
  contrapositive, stated on the reduced homology of $`\Omega^2X`.

## References

* J.-P. Serre, _Groupes d'homotopie et classes de groupes abéliens_, Ann. of Math. 58 (1953),
  258–294.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.11 and the proof of
  Theorem 5.14.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology

open scoped Topology Topology.Homotopy

namespace TauCeti

variable (S : Submonoid ℤ) {X : Type} [TopologicalSpace X] (x : X)

/-- *Torsion homotopy groups from the contractible loops.* Let {lean}`k` be a localization of
$`\mathbb{Z}` at a submonoid {lean}`S`. If $`\pi_2(X, x)` is trivial and the path component of the
constant loop in the loop space $`\Omega X x` has the {lean}`k`-homology of a point, then every
homotopy group $`\pi_{n+3}(X, x)` is {lean}`S`-torsion. -/
theorem isTorsion'_homotopyGroup_of_subsingleton_singularHomology_loopSpace (k : Type) [CommRing k]
    [Algebra ℤ k] [IsLocalization S k] [Subsingleton (π_ 2 X x)]
    (hX : ∀ i, Subsingleton
      (((singularChains k).obj (TopCat.of (pathComponent (Path.refl x)))).homology (i + 1)))
    (n : ℕ) : Module.IsTorsion' (Additive (π_ (n + 3) X x)) S :=
  -- The fundamental group of the loop space is `π₂(X, x)`.
  have : Subsingleton (FundamentalGroup (Ω X x) (Path.refl x)) :=
    HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv.toEquiv.subsingleton_congr.2 ‹_›
  (HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).toAdditive.isTorsion'_iff.1
    (isTorsion'_homotopyGroup_of_subsingleton_singularHomology_pathComponent S k (Path.refl x) hX
      n)

/-- *Torsion homotopy groups from the contractible Moore loops.* Let {lean}`k` be a localization of
$`\mathbb{Z}` at a submonoid {lean}`S`. If $`\pi_2(X, x)` is trivial and the path component of the
constant loop $`1` in the Moore loop space has the {lean}`k`-homology of a point, then every
homotopy group $`\pi_{n+3}(X, x)` is {lean}`S`-torsion. -/
theorem isTorsion'_homotopyGroup_of_subsingleton_singularHomology_mooreLoopSpace (k : Type)
    [CommRing k] [Algebra ℤ k] [IsLocalization S k] [Subsingleton (π_ 2 X x)]
    (hX : ∀ i, Subsingleton (((singularChains k).obj
      (TopCat.of (pathComponent (1 : MooreLoopSpace X x)))).homology (i + 1)))
    (n : ℕ) : Module.IsTorsion' (Additive (π_ (n + 3) X x)) S :=
  -- The fundamental group of the Moore loop space is `π₂(X, x)`.
  have : Subsingleton (FundamentalGroup (MooreLoopSpace X x) 1) :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans
      (MooreLoopSpace.homotopyGroupMulEquiv x 0)).toEquiv.subsingleton_congr.2 ‹_›
  (MooreLoopSpace.homotopyGroupMulEquiv x (n + 1)).toAdditive.isTorsion'_iff.1
    (isTorsion'_homotopyGroup_of_subsingleton_singularHomology_pathComponent S k
      (1 : MooreLoopSpace X x) hX n)

/-- *Torsion homotopy groups from the double loop space.* Let {lean}`k` be a localization of
$`\mathbb{Z}` at a submonoid {lean}`S`. If $`\pi_2(X, x)` is trivial and the double loop space
$`\Omega^2X` has no {lean}`k`-homology in positive degrees, then every homotopy group
$`\pi_{n+3}(X, x)` is {lean}`S`-torsion. The double loop space is then path connected, so it has the
{lean}`k`-homology of a point, and so does its delooping $`\Omega_0X`. -/
theorem isTorsion'_homotopyGroup_of_subsingleton_singularHomology_doubleLoopSpace (k : Type)
    [CommRing k] [Algebra ℤ k] [IsLocalization S k] [Subsingleton (π_ 2 X x)]
    (hX : ∀ i, Subsingleton (((singularChains k).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology (i + 1)))
    (n : ℕ) : Module.IsTorsion' (Additive (π_ (n + 3) X x)) S := by
  have := (pathConnectedSpace_doubleLoopSpace_iff x).2 ‹_›
  let H (q : ℕ) := (singularHomologyFunctor (ModuleCat.{0} k) q).obj (ModuleCat.of k k)
  have hpt (i : ℕ) : IsZero ((H (i + 1)).obj (TopCat.of PUnit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ (i + 1) _ _ i.succ_ne_zero
  -- The path-connected space `Ω²X` without positive-degree homology has the homology of a point.
  have hΩ (q : ℕ) : IsIso ((H q).map (TopCat.isTerminalPUnit.from
      (TopCat.of (Ω (Ω X x) (Path.refl x))))) := by
    rcases q with _ | i
    · exact IsIso.of_isIso_fac_right (singularHomologyMap_singularHomology₀ε _ _)
    · exact (ModuleCat.isZero_iff_subsingleton.2 (hX i)).isIso (hpt i) _
  refine isTorsion'_homotopyGroup_of_subsingleton_singularHomology_loopSpace S x k (fun i ↦ ?_) n
  -- So does the path component `Ω₀X` of the constant loop, whose loop space is `Ω²X`.
  have := isIso_singularHomologyMap_pathComponent_of_isIso_loopSpace k (Path.refl x) (i + 1)
    fun q _ ↦ hΩ q
  exact (subsingleton_singularChains_homology_iff_of_isIso k
    (TopCat.isTerminalPUnit.from (TopCat.of (pathComponent (Path.refl x)))) (i + 1)).2
    (ModuleCat.isZero_iff_subsingleton.1 (hpt i))

/-- *Torsion homotopy groups from the integral homology of the double loop space.* Let {lean}`S` be
a submonoid of $`\mathbb{Z}`. If $`\pi_2(X, x)` is trivial and every class of the positive-degree
integral homology of the double loop space $`\Omega^2X` is killed by an element of {lean}`S`, then
so is every element of every homotopy group $`\pi_{n+3}(X, x)`. -/
theorem isTorsion'_homotopyGroup_of_isTorsion'_singularHomology_doubleLoopSpace
    [Subsingleton (π_ 2 X x)]
    (hX : ∀ i, Module.IsTorsion' (((singularChains ℤ).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))).homology (i + 1)) S)
    (n : ℕ) : Module.IsTorsion' (Additive (π_ (n + 3) X x)) S :=
  have := (pathConnectedSpace_doubleLoopSpace_iff x).2 ‹_›
  have : Subsingleton ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 0).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_reducedSingularHomologyFunctor_zero _ _)
  isTorsion'_homotopyGroup_of_forall_isTorsion'_reducedSingularHomology_doubleLoopSpace x S (n + 1)
    fun
    | 0, _ => fun _ ↦ ⟨1, Subsingleton.elim _ _⟩
    | i + 1, _ => ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) i).app
        (TopCat.of (Ω (Ω X x) (Path.refl x)))).toLinearEquiv.toAddEquiv.isTorsion'_iff.2 (hX i)

/-- *The reduced homology of the double loop space is not {lean}`S`-torsion.* Let {lean}`S` be a
submonoid of $`\mathbb{Z}` not containing $`0`. If $`\pi_2(X, x)` is nontrivial, or if some homotopy
group $`\pi_{n+3}(X, x)` has an element killed by no element of {lean}`S`, then some reduced
integral homology group $`\tilde{H}_i(\Omega^2 X; \mathbb{Z})` has a class killed by no element of
{lean}`S`. -/
theorem exists_not_isTorsion'_reducedSingularHomology_doubleLoopSpace (hS : (0 : ℤ) ∉ S)
    (h : Nontrivial (π_ 2 X x) ∨ ∃ n, ¬ Module.IsTorsion' (Additive (π_ (n + 3) X x)) S) :
    ∃ i, ¬ Module.IsTorsion' ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) S := by
  rcases h with _ | ⟨n, hn⟩
  · refine ⟨0, fun hT ↦ ?_⟩
    obtain ⟨f, hf⟩ := exists_injective_doubleLoopSpaceReducedHomology₀ (R := ℤ) x
    exact hS (f.toAddMonoidHom.zero_mem_of_injective_of_isTorsion' hf hT)
  · obtain ⟨k, _, y, hy⟩ :=
      exists_forall_smul_ne_zero_reducedSingularHomology_doubleLoopSpace x S (n + 1) hn
    exact ⟨k, Module.not_isTorsion'_iff.2 ⟨y, hy⟩⟩

/-- *The reduced homology of the double loop space is not torsion.* If $`\pi_2(X, x)` is
nontrivial, or if some homotopy group $`\pi_{n+3}(X, x)` has an element of infinite order, then the
reduced integral homology of the double loop space $`\Omega^2X` is not a torsion group in some
degree. -/
theorem exists_not_isAddTorsion_reducedSingularHomology_doubleLoopSpace
    (h : Nontrivial (π_ 2 X x) ∨ ∃ n, ∃ g : π_ (n + 3) X x, ¬ IsOfFinOrder g) :
    ∃ i, ¬ IsAddTorsion ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) i).obj
      (TopCat.of (Ω (Ω X x) (Path.refl x)))) := by
  simp_rw [isAddTorsion_iff_isTorsion_int]
  refine exists_not_isTorsion'_reducedSingularHomology_doubleLoopSpace (nonZeroDivisors ℤ) x
    zero_notMem_nonZeroDivisors (h.imp_right fun ⟨n, g, hg⟩ ↦ ⟨n, fun hT ↦ hg ?_⟩)
  exact isOfFinAddOrder_ofMul_iff.1
    (isAddTorsion_iff_isTorsion_int.2 hT (Additive.ofMul g))

end TauCeti
