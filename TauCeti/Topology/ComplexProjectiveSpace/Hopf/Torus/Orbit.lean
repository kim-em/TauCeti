/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.VectorBundle.Associated.Circle.Section
import scripts.DocRoles

set_option doc.verso true

/-!
# Weights trivial on a stabilizer vanish on the Borel construction of its orbits

Let $`T = (S^1)^{\iota}` be the torus of a finite type $`\iota`, and let
$`ET_n = (S^{2n+1})^{\iota} \to (\mathrm{CP}^n)^{\iota}` be its $`n`-th finite model. Write
$`p_i : (\mathrm{CP}^n)^{\iota} \to \mathrm{CP}^n` for the projections and
$`c \in H^2(\mathrm{CP}^n; \mathbb{Z})` for the first Chern class of the Hopf line
({name}`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`), so that the weight
$`a \in \mathbb{Z}^{\iota}` has the class
$`\sum_i a_i p_i^* c \in H^2((\mathrm{CP}^n)^{\iota}; \mathbb{Z})`, the first Chern class of the
line of the character $`t \mapsto \prod_i t_i^{a_i}`
({name}`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow`).

Let $`H` be a subgroup of $`T`, and let $`M` be a space with a continuous action of $`T` and a
continuous $`T`-equivariant map $`f : M \to T / H`: the orbit $`T / H` itself, or a tube
$`T \times_H V` around an orbit with stabilizer $`H`. If the character of $`a` is trivial on $`H`,
the class of $`a` pulls back to zero along the projection
$`\pi : ET_n \times_T M \to (\mathrm{CP}^n)^{\iota}` of the finite Borel construction

$`\pi^* \left(\sum_i a_i p_i^* c\right) = 0` in $`H^2(ET_n \times_T M; \mathbb{Z})`

({forward (full := TauCeti.ComplexProjectiveSpace.singularCohomologyMap_projHom_sum_zsmul_hopfLineFirstChernClass_eq_zero)}`singularCohomologyMap_projHom_sum_zsmul_hopfLineFirstChernClass_eq_zero`,
in the namespace {name}`TauCeti.ComplexProjectiveSpace`). The map $`[x, v] \mapsto [x, \chi(f v)]`,
with $`\chi` the character of $`a` read on $`T / H`, is a nowhere-vanishing section of the pulled
back line of $`a`
({name (full := TauCeti.PrincipalBundle.singularCohomologyMap_projHom_characterFirstChernClass_eq_zero_of_quotient)}`singularCohomologyMap_projHom_characterFirstChernClass_eq_zero_of_quotient`,
in the namespace {name}`TauCeti.PrincipalBundle`).

Since the equivariant cohomology of $`M` is a module over the cohomology of
$`(\mathrm{CP}^n)^{\iota}` through $`\pi^*` and cup product, this says that the weights trivial on
$`H` act by zero on the equivariant cohomology of the spaces over $`T / H`. For a closed subgroup
$`H \ne T` such nonzero weights exist, so the equivariant cohomology of an orbit that is not a fixed
point is torsion. For instance, for the circle acting on itself by translation ($`H` trivial) every
weight vanishes on $`ET_n \times_T S^1`, which is the $`2n`-connected sphere $`S^{2n+1}`; for the
circle acting on $`S^1 / \mu_k`, the $`k`-th roots of unity, the weight $`k` vanishes on the lens
space $`ET_n \times_T (S^1 / \mu_k)`. These are the vanishing statements on orbits on which the
localization theorem for torus actions rests: away from the fixed points, the equivariant cohomology
is killed by a product of nonzero weights.

## Main results

* {forward (full := TauCeti.ComplexProjectiveSpace.singularCohomologyMap_projHom_sum_zsmul_hopfLineFirstChernClass_eq_zero)}`singularCohomologyMap_projHom_sum_zsmul_hopfLineFirstChernClass_eq_zero`,
  in the namespace {name}`TauCeti.ComplexProjectiveSpace`: a weight whose character is trivial on
  $`H` has class zero on the Borel construction of a torus space over $`T / H`.

## References

* M. F. Atiyah and R. Bott, _The moment map and equivariant cohomology_, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, _The spectrum of an equivariant cohomology ring: I_, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
-/

public section

noncomputable section

open Metric

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι] {n : ℕ} {M : Type} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- *A weight trivial on a stabilizer vanishes on the Borel construction over its orbit.* Let
{lean}`H` be a subgroup of the torus $`T = (S^1)^{\iota}` and let {lean}`M` be a space with a
continuous action of $`T` and a continuous equivariant map $`f : M \to T / H`. If the character
$`t \mapsto \prod_i t_i^{a_i}` of the weight {lean}`a` is trivial on {lean}`H`, then the class
$`\sum_i a_i p_i^* c` of {lean}`a` pulls back to zero along the projection
$`ET_n \times_T M \to (\mathrm{CP}^n)^{\iota}` of the {lean}`n`-th finite Borel construction. -/
theorem singularCohomologyMap_projHom_sum_zsmul_hopfLineFirstChernClass_eq_zero (a : ι → ℤ)
    {H : Subgroup (ι → sphere (0 : ℂ) 1)} (ha : ∀ t ∈ H, ∏ i, torusCoordinate i t ^ a i = 1)
    {f : M → (ι → sphere (0 : ℂ) 1) ⧸ H} (hf : Continuous f)
    (hfT : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), f (t • v) = t • f v) :
    TopCat.singularCohomologyMap
        (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) 2
        (∑ i, a i • TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
          (hopfLineFirstChernClass n)) = 0 := by
  rw [← characterFirstChernClass_torusModel_prod_zpow]
  refine PrincipalBundle.singularCohomologyMap_projHom_characterFirstChernClass_eq_zero_of_quotient
    _ _ (fun t ht ↦ ?_) hf hfT
  -- Evaluation at `t` is a homomorphism on characters, so the product character takes the value
  -- `∏ᵢ tᵢ ^ aᵢ` at `t`.
  let eval := FunLike.evalMonoidHom ((ι → sphere (0 : ℂ) 1) →ₜ* Circle) t
  rw [← ha t ht]
  exact (map_prod eval _ _).trans (Finset.prod_congr rfl fun i _ ↦ map_zpow eval _ _)

end TauCeti.ComplexProjectiveSpace
