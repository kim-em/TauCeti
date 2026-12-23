/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Shriek.Lefschetz
public import TauCeti.Geometry.Manifold.Morse.Deformation.Collar
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Shriek maps of regular sublevels

Let $`f` be a smooth real function on a boundaryless manifold $`M` of dimension $`n + 1`, $`c` a
regular value of $`f` and $`X = \{f \le c\}` compact, such as the closure of the domain $`\{F < c\}`
in a cotangent bundle bounded by a regular level $`F^{-1}(c)`. Then $`X` is a compact space with
collared boundary and manifold interior: its interior is the open sublevel $`U = \{f < c\}`, an open
subset of $`M` ({name}`TauCeti.range_inclusion_eq_compl_range_levelInclusion`), and its boundary
$`f^{-1}(c)` is collared ({name}`TauCeti.isCollared_levelInclusion_of_compactSpace`) and is a
manifold of dimension $`n` ({name}`TauCeti.regularLevelChartedSpace`). So for an orientation of $`U`
and a continuous map $`\pi : M \to Q` to a closed oriented manifold, the shriek map

$`\pi_! = D_X \circ \pi^* \circ D_Q^{-1} : H_q(Q; L) \to H_{q'}(X, \partial X; L)`

of the restriction of $`\pi` to $`X` is defined through Lefschetz duality of $`X`
({name}`TauCeti.HomologicalOrientation.shriekIntoRel`), and Proposition 5.13 of Barraud, Damian,
Humilière and Oancea holds for it
({forward}`TauCeti.HomologicalOrientation.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`): if
$`\varphi : S \to M` maps a closed oriented manifold of the dimension of $`Q` into $`X` and
$`(\pi \circ \varphi)_*[S] = d \cdot [Q]`, then every class killed by $`\pi_!` is killed by $`d`.

For the projection $`\pi : T\cdot Q \to Q` of a cotangent bundle, with $`U` oriented by the
symplectic form, this is the $`d`-torsion of the kernel of the map $`\pi_{U!}` of the cotangent
criterion for the domain $`\{F < c\}` bounded by a regular level $`F^{-1}(c)` of a smooth
$`F : T\cdot Q \to \mathbb{R}` with compact sublevel $`\{F \le c\}` and $`F \le c` on $`\varphi(S)`
({name (scope := "TauCeti.Geometry.Symplectic.Cotangent.Bundle.Shriek")}`TauCeti.CotangentBundle.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`).
When $`\{F \le c\}` lies in the interior of a codisc bundle $`W`, this $`\pi_{U!}` is the Thom
isomorphism of $`W` followed by the excision shriek map $`j_{U!}`
({name (scope := "TauCeti.AlgebraicTopology.Cohomology.Shriek.Relative")}`TauCeti.HomologicalOrientation.subdomainShriek_shriekIntoRel`).

## Main results

* {forward}`TauCeti.HomologicalOrientation.zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero`: the
  kernel of the shriek map $`\pi_! : H_q(Q; L) \to H_{q'}(\{f \le c\}, f^{-1}(c); L)` is
  $`d`-torsion.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Proposition 5.13 and its proof.
* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3, Theorem 3.43 (Lefschetz duality).
-/

public section

noncomputable section

open AlgebraicTopology Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

namespace HomologicalOrientation

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {c : ℝ}
  [CompactSpace {x | f x ≤ c}] {U : TopologicalSpace.Opens M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [ChartedSpace E' U] {n : ℕ}
  {Q S : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [TopologicalSpace S] [T2Space S]
  [CompactSpace S] {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F Q] [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [ChartedSpace G S] {k : ℕ}

/-- *The kernel of the shriek map of a regular sublevel is {lean}`d`-torsion* (Barraud–Damian–
Humilière–Oancea, Proposition 5.13). Let {lean}`f` be a smooth function on a boundaryless manifold
{lean}`M` of dimension $`n + 1`, {lean}`c` a regular value of {lean}`f` with compact sublevel
$`X = \{f \le c\}`, and {lean}`o` an orientation of the open sublevel $`U = \{f < c\}`. Let
$`\pi : M \to Q` and $`\varphi : S \to M` be continuous, with {lean}`S` and {lean}`Q` closed
oriented manifolds of dimension {lean}`k`, $`f \le c` on $`\varphi(S)`, and
$`(\pi \circ \varphi)_*[S] = d \cdot [Q]`. Then every class $`y \in H_q(Q; L)` killed by the shriek
map $`\pi_! : H_q(Q; L) \to H_{q'}(X, f^{-1}(c); L)` of the restriction of {lean}`π` to $`X`
satisfies $`d \cdot y = 0`. -/
theorem zsmul_eq_zero_of_shriekIntoRel_sublevel_eq_zero (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hc : IsRegularValue I 𝓘(ℝ) f c) (hU : ∀ x, x ∈ U ↔ f x < c)
    (o : HomologicalOrientation U E' (n + 1)) (hn : finrank ℝ E' = n + 1)
    (hE : finrank ℝ E = n + 1) (oQ : HomologicalOrientation Q F k) (hk : finrank ℝ F = k)
    (oS : HomologicalOrientation S G k) (hl : finrank ℝ G = k) (L : ModuleCat.{0} ℤ)
    {p q q' : ℕ} (π : C(M, Q)) (φ : C(S, M)) (hφ : ∀ s, f (φ s) ≤ c) (hq : p + q = k)
    (hq' : p + q' = n + 1) {d : ℤ}
    (hd : oS.mapFundamentalClass hl (π.comp φ) = d • oQ.fundamentalClass hk)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj (TopCat.of Q)}
    (hy : o.shriekIntoRel hn
      (.inclusion (fun x hx ↦ ((hU x).1 hx).le) (U.isOpen.preimage continuous_subtypeVal))
      (range_inclusion_eq_compl_range_levelInclusion hU _)
      (isCollared_levelInclusion_of_compactSpace hf hc)
      oQ hk L (π.restrict {x | f x ≤ c}) hq hq' y = 0) :
    d • y = 0 := by
  -- The boundary `f⁻¹(c)` is a manifold of dimension `n`, as Lefschetz duality of `X` requires.
  let := regularLevelChartedSpace (fun _ _ ↦ hf.contMDiffAt.of_le (by simp)) hc
    (by rw [hE, finrank_self, Nat.add_sub_cancel] : finrank ℝ E - finrank ℝ ℝ = n)
  have hcomp : (π.restrict {x | f x ≤ c}).comp (φ.codRestrict _ hφ) = π.comp φ := by
    ext
    simp
  rw [← hcomp] at hd
  exact o.zsmul_eq_zero_of_shriekIntoRel_eq_zero hn _ _ _ oQ hk L (G := Fin n → ℝ)
    (by rw [finrank_fin_fun]) oS hl (π.restrict {x | f x ≤ c}) (φ.codRestrict _ hφ) hq hq' hd hy

end HomologicalOrientation

end TauCeti
