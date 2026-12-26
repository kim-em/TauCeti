/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Cover.Associated
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup.ULift
public import TauCeti.Topology.Algebra.GroupAction.CharacterAverage
public import TauCeti.Topology.VectorBundle.Associated.Circle.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of lines of characters killed by equivariant functions without common zeros

Let $`P \to B` be a principal $`G`-bundle, let $`X` be a space with a continuous action of $`G`, and
let $`\pi : P \times_G X \to B` be the associated bundle with fibre $`X`, such as a Borel
construction. A continuous character $`\chi : G \to U(1)` has the line $`P \times_\chi \mathbb{C}`
over $`B`, with first Chern class $`c_1(\chi) \in H^2(B; \mathbb{Z})`
({name}`TauCeti.PrincipalBundle.characterFirstChernClass`).

Suppose that finitely many continuous functions $`F_j : X \to \mathbb{C}`, $`j \in l`, have weights
$`\chi_j`, that is $`F_j (g \cdot x) = \chi_j(g) F_j(x)`, and have no common zero on $`X`. Then in
the integral cohomology ring of $`P \times_G X`,

$`\pi^* (c_1(\chi_{j_1}) \cdots c_1(\chi_{j_r})) = 0`,

the product taken in the order of $`l`
({forward (full := TauCeti.PrincipalBundle.singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero)}`singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero`,
in the namespace {name}`TauCeti.PrincipalBundle`). So this product of classes of $`B` annihilates
the cohomology of $`P \times_G X`, which is a module over that of $`B` through $`\pi^*` and cup
product.

The sets $`U_j = \{F_j \ne 0\}` are invariant open sets covering $`X`, and on each of them the phase
$`F_j / \|F_j\|` is a continuous circle-valued map of weight $`\chi_j`
({name}`TauCeti.exists_continuousOn_phase_smul_eq_mul`). It gives a nowhere-vanishing section of the
pullback of the line of $`\chi_j` to $`P \times_G U_j`, so $`c_1(\chi_j)` pulls back to zero there
({name}`TauCeti.PrincipalBundle.singularCohomologyMap_projHom_characterFirstChernClass_eq_zero`).
The open embeddings $`P \times_G U_j \to P \times_G X` cover the associated bundle, and a product of
classes that vanish on the members of a finite open cover vanishes
({name}`TauCeti.AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero`).

The Chern classes are formed with values in {lean}`ULift ℤ`; they are read in the cohomology ring
with unit coefficients through {name}`TopCat.uliftIntegralCohomologyEquiv`, which commutes with
pullbacks.

For a compact group $`G` acting on a compact Hausdorff space, such functions exist as soon as every
point $`x` carries a continuous character trivial on its stabilizer
({name}`IsCompact.exists_finset_smul_eq_mul_ne_zero`). For a torus acting without fixed points, this
is the statement that the equivariant cohomology is killed by a product of nonzero weights, the
vanishing on which the localization theorem rests; see
{module -checked}`TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.FixedPointFree`.

## Main results

* {forward (full := TauCeti.PrincipalBundle.singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero)}`singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero`,
  in the namespace {name}`TauCeti.PrincipalBundle`: the product of the first Chern classes of the
  weights of finitely many equivariant functions without common zero pulls back to zero on the
  associated bundle.

## References

* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, _The spectrum of an equivariant cohomology ring: I_, Annals of Mathematics 94
  (1971), 549–572, §2.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.PrincipalBundle

variable {G : Type} [Group G] [TopologicalSpace G] {B : Type} [TopologicalSpace B]
  (P : B → Type) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- *A product of lines of characters killed by equivariant functions without common zero.* Let
{lean}`P` be a principal {lean}`G`-bundle over {lean}`B`, let {lean}`X` carry a continuous action of
{lean}`G`, and let $`F_j : X \to \mathbb{C}`, $`j \in l`, be continuous functions of weights
$`\chi_j`, $`F_j (g \cdot x) = \chi_j(g) F_j(x)`, with no common zero on {lean}`X`. Then the product
of the first Chern classes $`c_1(P \times_{\chi_j} \mathbb{C})`, read in the integral cohomology
ring of {lean}`B` and taken in the order of {lean}`l`, pulls back to zero along the projection
$`P \times_G X \to B`. -/
theorem singularCohomologyAlgHom_projHom_list_prod_characterFirstChernClass_eq_zero {ι : Type*}
    (χ : ι → G →ₜ* Circle) {F : ι → X → ℂ} {l : List ι} (hF : ∀ j ∈ l, Continuous (F j))
    (hFχ : ∀ j ∈ l, ∀ (g : G) (x : X), F j (g • x) = χ j g * F j x)
    (hl : ∀ x, ∃ j ∈ l, F j x ≠ 0) :
    TopCat.singularCohomologyAlgHom (AssociatedBundle.projHom G P X)
      (l.map fun j ↦ DirectSum.of _ 2
        ((TopCat.of B).uliftIntegralCohomologyEquiv 2 (characterFirstChernClass P (χ j)))).prod =
      0 := by
  classical
  -- Off `l` the pieces are irrelevant; take the whole space there.
  let U (j : ι) : SubMulAction G X :=
    if hj : j ∈ l then nonvanishingSubMulAction (χ := χ j) (hFχ j hj) else ⊤
  have hU (j : ι) (hj : j ∈ l) : (U j : Set X) = {x | F j x ≠ 0} := by
    simp [U, hj]
  refine AssociatedBundle.singularCohomologyAlgHom_projHom_list_prod_eq_zero
    (F' := fun j ↦ U j) (fun j ↦ (U j).subtype) (fun j hj ↦ ?_) (fun x ↦ ?_) (fun j hj ↦ ?_)
  · -- Each piece is an open subset.
    refine IsOpen.isOpenEmbedding_subtypeVal ?_
    rw [hU j hj]
    exact isOpen_ne_fun (hF j hj) continuous_const
  · obtain ⟨j, hj, hx⟩ := hl x
    exact ⟨j, hj, ⟨x, by rw [SetLike.mem_coe.symm, hU j hj]; exact hx⟩, rfl⟩
  · -- On the piece of `j`, the phase of `F j` is a circle-valued map of weight `χ j`.
    obtain ⟨u, hu, -, huχ⟩ :=
      exists_continuousOn_phase_smul_eq_mul (χ := (χ j : G →* Circle)) (hF j hj) (hFχ j hj)
    have hmem (x : U j) : F j x ≠ 0 := by
      have := x.property
      rwa [← SetLike.mem_coe, hU j hj] at this
    have hzero := singularCohomologyMap_projHom_characterFirstChernClass_eq_zero P (χ j)
      (s := fun x : U j ↦ u x)
      (hu.comp_continuous continuous_subtypeVal hmem) fun g x ↦ huχ g x (hmem x)
    rw [TopCat.singularCohomologyAlgHom_of, ← TopCat.uliftIntegralCohomologyEquiv_naturality,
      hzero, map_zero, map_zero]

end TauCeti.PrincipalBundle
