/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coefficients.Localization.Padic.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopHomologySequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The sequence $`T \to V \to W` and the torsion of lattice cohomology

Let $`G` be a compact group, $`T` a finitely generated topological $`\mathbb{Z}_p`-module with a
continuous $`G`-action, $`V = T \otimes \mathbb{Q}_p` with its $`\mathbb{Q}_p`-module topology, and
$`0 \to T \to V \to W \to 0` a topologically short exact sequence of topological representations
({name}`CategoryTheory.ShortComplex.TopShortExact`) whose first map $`\iota : T \to V` has bijective
scalar extension $`\mathbb{Q}_p \otimes T \to V`. For instance $`T` is open in $`V`, $`W = V/T` is
discrete, and every set-theoretic section of $`V \to W` is continuous
({name}`CategoryTheory.ShortComplex.TopShortExact.of_discreteTopology`).

The long exact sequence of continuous cohomology identifies the image of the connecting map
$`\delta : H^n(G, W) \to H^{n+1}(G, T)` with the kernel of $`H^{n+1}(G, T) \to H^{n+1}(G, V)`, which
is the torsion submodule of $`H^{n+1}(G, T)` because $`H^{n+1}(G, V)` is the rationalisation of
$`H^{n+1}(G, T)` ({name}`TauCeti.ContinuousCohomology.ker_coeffMap_eq_torsion`). In degree $`0` this
is the exact sequence $`V^G \to W^G \to H^1(G, T)_{\mathrm{tors}} \to 0` (Rubin, _Euler Systems_,
Chapter I, §2, Lemma 2.2(ii)).

## Main results

* {forward}`TauCeti.ContinuousCohomology.range_delta_eq_torsion`: the image of
  $`\delta : H^n(G, W) \to H^{n+1}(G, T)` is the torsion submodule of $`H^{n+1}(G, T)`.
* {forward}`TauCeti.ContinuousCohomology.exists_delta_eq_iff_exists_pow_smul_eq_zero`: elementwise,
  a class in $`H^{n+1}(G, T)` is in the image of $`\delta` exactly when a power of $`p` kills it.
* {forward}`TauCeti.ContinuousCohomology.torsion_eq_bot_iff_surjective`: $`H^{n+1}(G, T)` is
  torsion-free exactly when $`H^n(G, V) \to H^n(G, W)` is surjective; in degree $`0`, when every
  invariant of $`W` lifts to an invariant of $`V`.
* {forward}`TauCeti.ContinuousCohomology.torsion_eq_bot_of_subsingleton`: in particular
  $`H^{n+1}(G, T)` is torsion-free when $`H^n(G, W) = 0`, for instance $`H^1(G, T)` when $`W^G = 0`.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press (2000),
  Chapter I, §2, Lemma 2.2(ii).
-/

public section

open CategoryTheory TopRep

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology

universe v

variable {p : ℕ} [Fact p.Prime] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] {S : ShortComplex (TopRep.{v} ℤ_[p] G)} [Module ℚ_[p] S.X₂]
  [IsScalarTower ℤ_[p] ℚ_[p] S.X₂] [IsModuleTopology ℚ_[p] S.X₂] [Module.Finite ℤ_[p] S.X₁]
  (hS : S.TopShortExact) (hι : Function.Bijective (S.f.hom.toLinearMap.liftBaseChange ℚ_[p]))
include hι

/-- *The image of the connecting map is the torsion.* For a topologically short exact sequence
$`0 \to T \to V \to W \to 0` with $`\mathbb{Q}_p \otimes T \to V` bijective, the image of the
connecting map $`\delta : H^n(G, W) \to H^{n+1}(G, T)` is the torsion submodule of $`H^{n+1}(G, T)`:
it is the kernel of $`H^{n+1}(G, T) \to H^{n+1}(G, V)`, the rationalisation map. In degree $`0` this
gives the exact sequence $`V^G \to W^G \to H^1(G, T)_{\mathrm{tors}} \to 0`, the first part being
{name (full := CategoryTheory.ShortComplex.TopShortExact.longExact_exact₃)}`TopShortExact.longExact_exact₃`.
-/
theorem range_delta_eq_torsion (n : ℕ) :
    LinearMap.range (hS.delta n).hom =
      Submodule.torsion ℤ_[p] (continuousCohomology (n + 1) S.X₁) := by
  ext x
  rw [LinearMap.mem_range, ← ker_coeffMap_eq_torsion hι (n + 1), LinearMap.mem_ker]
  exact ((hS.longExact_exact₁ n) x).symm

/-- A class in $`H^{n+1}(G, T)` is the image under the connecting map of a class in $`H^n(G, W)`
exactly when a power of {lean}`p` kills it. -/
theorem exists_delta_eq_iff_exists_pow_smul_eq_zero (n : ℕ)
    (x : continuousCohomology (n + 1) S.X₁) :
    (∃ y, hS.delta n y = x) ↔ ∃ k : ℕ, (p : ℤ_[p]) ^ k • x = 0 := by
  rw [← coeffMap_eq_zero_iff hι (n + 1)]
  exact ((hS.longExact_exact₁ n) x).symm

include hS in
/-- *Torsion-freeness of lattice cohomology.* $`H^{n+1}(G, T)` is torsion-free exactly when
$`H^n(G, V) \to H^n(G, W)` is surjective: its torsion is the image of the connecting map, whose
kernel is the image of $`H^n(G, V)`. In degree $`0`, $`H^1(G, T)` is torsion-free exactly when every
invariant of $`W` lifts to an invariant of {name}`V`. -/
theorem torsion_eq_bot_iff_surjective (n : ℕ) :
    Submodule.torsion ℤ_[p] (continuousCohomology (n + 1) S.X₁) = ⊥ ↔
      Function.Surjective (coeffMap S.g n).hom := by
  rw [← range_delta_eq_torsion hS hι n, LinearMap.range_eq_bot]
  exact (LinearMap.surjective_iff_eq_zero_of_exact (hS.longExact_exact₃ n)).symm

include hS in
/-- *Lattice cohomology is torsion-free above a vanishing degree of $`W`.* If $`H^n(G, W) = 0`
then $`H^{n+1}(G, T)` is torsion-free; for instance $`H^1(G, T)` is torsion-free when $`W^G = 0`. -/
theorem torsion_eq_bot_of_subsingleton (n : ℕ)
    [Subsingleton (continuousCohomology n S.X₃)] :
    Submodule.torsion ℤ_[p] (continuousCohomology (n + 1) S.X₁) = ⊥ :=
  (torsion_eq_bot_iff_surjective hS hι n).2 fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

end TauCeti.ContinuousCohomology
