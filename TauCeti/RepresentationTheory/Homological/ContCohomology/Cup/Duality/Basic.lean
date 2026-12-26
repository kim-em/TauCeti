/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.ConnectingMap.Basic
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.DoubleDual

import Mathlib.Data.FunLike.Fintype
import TauCeti.Algebra.Group.Hom.Instances
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product.Comm
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluation cups for finite discrete modules

For a finite discrete $`G`-module $`M` and a discrete module $`N`, evaluation is an equivariant
biadditive pairing from $`\operatorname{InternalHom}(G, M, N)` and $`M` to $`N`. The three
low-degree cup shapes of total degree two give pairings from
$`H^i(G, \operatorname{InternalHom}(G, M, N))` and $`H^{2-i}(G, M)` to $`H^2(G, N)`. These are the
underlying cohomological pairings used in duality statements.

The cochain formulas below fix the order of the two inputs: the internal hom is always the first
factor, so in degree $`(1,1)` the evaluation is $`a(g) (g \cdot b(h))`.

The three pairings are compatible with the maps of coefficients in two ways (Serre, exposé 252,
§9.1, following Tate). First, they are *natural in the module*: a $`G`-map $`f` from $`M` to $`M'`
and its dual {name}`TauCeti.InternalHom.precomp` applied to $`G` and $`f` are adjoint,
$`\langle \varphi, f_* b\rangle = \langle f^* \varphi, b\rangle` in each of the three shapes.
Second, they are *compatible with the connecting maps* of a short exact sequence
$`0 \to A \to B \to C \to 0` and of its dual sequence $`0 \to C' \to B' \to A' \to 0`, whenever the
latter exists
({name (full := TauCeti.ContCohomology.DiscreteShortExact.dual)}`DiscreteShortExact.dual`, for
instance for modules killed by a prime): in the two shapes of total degree two that involve a
connecting map, the connecting map of the dual sequence, paired against a class of the original one,
is the connecting map of the original sequence paired against the dual class, with the Leibniz sign
$`(-1)^{p+1}` of the degree $`p` of the dual class. These are the low-degree identities needed to
compare the duality maps $`H^i(G, M) \to \operatorname{Hom}(H^{2-i}(G, M'), H^2(G, N))`,
$`i = 0, 1, 2`, along the segment

```
H⁰(G, A) → H⁰(G, B) → H⁰(G, C) → H¹(G, A) → H¹(G, B) → H¹(G, C) → H²(G, A) → H²(G, B) → H²(G, C)
```

of the long exact sequence of a short exact sequence and the corresponding segment for its dual.

Read with the module first, the same cups give *Tate's duality maps*
$`\alpha_i : H^i(G, M) \to \operatorname{Hom}(H^{2-i}(G, \operatorname{InternalHom}(G, M, N)), H^2(G, N))`,
$`x \mapsto \langle x, -\rangle`, for $`i = 0, 1, 2` (Serre, _Structure de certains pro-p-groupes_,
§9.1): {forward}`TauCeti.ContCohomology.dualityMap0`,
{forward (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1` and
{forward (full := TauCeti.ContCohomology.dualityMap2)}`dualityMap2`. They are the explicit cups
along the opposite evaluation pairing $`(m, \varphi) \mapsto \varphi m`, so graded commutativity
relates them to the evaluation cups: $`\alpha_0` and $`\alpha_2` are the $`(2,0)` and $`(0,2)`
evaluation cups with their arguments swapped, and $`\alpha_1` is the negative of the swapped
$`(1,1)` evaluation cup.

Read through the duality maps, naturality in the module says
$`\alpha_i(f_* x)(b) = \alpha_i(x)(f^* b)`, so for a bijective $`f` the square formed by $`\alpha_i`
on $`M`, $`\alpha_i` on $`M'`, $`f_*` on cohomology and $`f^*` on the targets commutes, and
bijectivity of each $`\alpha_i` transports from $`M'` to $`M`. This is how a base case stated for
{forward_lean}`ZMod p` applies to every trivial module of order $`p`.

Finally, when $`N \simeq_{+} \operatorname{ZMod}(n)` and
$`H^2(G, N) \simeq_{+} \operatorname{ZMod}(n)`, injectivity of $`\alpha_i` on a finite module $`M`
killed by $`n` upgrades to bijectivity by counting
({forward}`TauCeti.ContCohomology.dualityMap0_bijective_of_injective_of_addEquiv_zmod` and its
companions in degrees $`1` and $`2`), once $`\alpha_{2-i}` is known to be injective on the dual
$`M' = \operatorname{InternalHom}(G, M, N)`, and, in degree $`1`, $`H^1(G, M')` is known to be
finite: $`\operatorname{Hom}(-, H^2(G, N))` preserves the order of a finite group killed by $`n`,
and $`M` is its own double dual with values in $`N`
({name}`TauCeti.InternalHom.eval_bijective_of_addEquiv_zmod`), so the two injections
$`H^i(G, M) \hookrightarrow \operatorname{Hom}(H^{2-i}(G, M'), H^2(G, N))` and
$`H^{2-i}(G, M') \hookrightarrow \operatorname{Hom}(H^i(G, M''), H^2(G, N))` force
$`|H^i(G, M)| = |H^{2-i}(G, M')|`. This is the last step of Tate's duality for the coefficient
systems $`\mathbb{F}_p` and $`\mathbb{Z}/p^i` of a Demushkin group.

## Main statements

* {forward}`TauCeti.ContCohomology.explicitDualityPairing02`,
  {forward (full := TauCeti.ContCohomology.explicitDualityPairing11)}`explicitDualityPairing11` and
  {forward (full := TauCeti.ContCohomology.explicitDualityPairing20)}`explicitDualityPairing20`,
  with their cochain formulas
  {forward (full := TauCeti.ContCohomology.explicitDualityPairing02_mk)}`explicitDualityPairing02_mk`,
  {forward (full := TauCeti.ContCohomology.explicitDualityPairing11_mk)}`explicitDualityPairing11_mk`
  and
  {forward (full := TauCeti.ContCohomology.explicitDualityPairing20_mk)}`explicitDualityPairing20_mk`.
* {forward}`TauCeti.ContCohomology.explicitDualityPairing02_explicitCoeff2`,
  {forward (full := TauCeti.ContCohomology.explicitDualityPairing11_explicitCoeff1)}`explicitDualityPairing11_explicitCoeff1`
  and
  {forward (full := TauCeti.ContCohomology.explicitDualityPairing20_explicitCoeff0)}`explicitDualityPairing20_explicitCoeff0`:
  *naturality in the module*, $`\langle \varphi, f_* b\rangle = \langle f^* \varphi, b\rangle`, one
  identity per shape.
* {forward (full := TauCeti.ContCohomology.explicitDualityPairing11_explicitDelta0_dual_eq_neg_explicitDualityPairing02_explicitDelta1)}`explicitDualityPairing11_explicitDelta0_dual_eq_neg_explicitDualityPairing02_explicitDelta1`
  and
  {forward (full := TauCeti.ContCohomology.explicitDualityPairing20_explicitDelta1_dual_eq_explicitDualityPairing11_explicitDelta0)}`explicitDualityPairing20_explicitDelta1_dual_eq_explicitDualityPairing11_explicitDelta0`:
  *compatibility with the connecting maps* of a short exact sequence and of its dual sequence,
  $`\langle\delta x, y\rangle = (-1)^{p+1} \langle x, \delta y\rangle`, in the two shapes of total
  degree two that involve a connecting map.
* {forward}`TauCeti.ContCohomology.dualityMap0`,
  {forward (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1` and
  {forward (full := TauCeti.ContCohomology.dualityMap2)}`dualityMap2`: Tate's duality maps, with
  their cochain formulas {forward (full := TauCeti.ContCohomology.dualityMap0_mk)}`dualityMap0_mk`,
  {forward (full := TauCeti.ContCohomology.dualityMap1_mk)}`dualityMap1_mk`,
  {forward (full := TauCeti.ContCohomology.dualityMap2_mk)}`dualityMap2_mk` and their comparison
  with the evaluation cups
  {forward (full := TauCeti.ContCohomology.dualityMap0_eq_explicitDualityPairing20)}`dualityMap0_eq_explicitDualityPairing20`,
  {forward (full := TauCeti.ContCohomology.dualityMap1_eq_neg_explicitDualityPairing11)}`dualityMap1_eq_neg_explicitDualityPairing11`
  and
  {forward (full := TauCeti.ContCohomology.dualityMap2_eq_explicitDualityPairing02)}`dualityMap2_eq_explicitDualityPairing02`.
* {forward}`TauCeti.ContCohomology.dualityMap0_explicitCoeff0`,
  {forward (full := TauCeti.ContCohomology.dualityMap1_explicitCoeff1)}`dualityMap1_explicitCoeff1`
  and
  {forward (full := TauCeti.ContCohomology.dualityMap2_explicitCoeff2)}`dualityMap2_explicitCoeff2`:
  *naturality of the duality maps in the module*, $`\alpha_i(f_* x)(b) = \alpha_i(x)(f^* b)`;
  {forward (full := TauCeti.ContCohomology.explicitCoeff2_injective_of_dualityMap2_injective)}`explicitCoeff2_injective_of_dualityMap2_injective`:
  when $`\alpha_2` is injective on $`M` and $`f^*` is surjective on the invariants, $`f_*` is
  injective on $`H^2`; and
  {forward (full := TauCeti.ContCohomology.dualityMap0_injective_of_injective)}`dualityMap0_injective_of_injective`:
  injectivity of $`\alpha_0` descends along an injection of modules.
* {forward}`TauCeti.ContCohomology.dualityMap0_bijective_of_bijective`,
  {forward (full := TauCeti.ContCohomology.dualityMap1_bijective_of_bijective)}`dualityMap1_bijective_of_bijective`
  and
  {forward (full := TauCeti.ContCohomology.dualityMap2_bijective_of_bijective)}`dualityMap2_bijective_of_bijective`:
  bijectivity of each duality map transports along an isomorphism of modules.
* {forward}`TauCeti.ContCohomology.explicitCoeff2_dualityMap0`,
  {forward (full := TauCeti.ContCohomology.explicitCoeff2_dualityMap1)}`explicitCoeff2_dualityMap1`
  and
  {forward (full := TauCeti.ContCohomology.explicitCoeff2_dualityMap2)}`explicitCoeff2_dualityMap2`:
  *naturality of the duality maps in the coefficients*,
  $`f_*(\alpha_i(x)(b)) = \alpha_i(x)((f \circ -)_* b)` for a $`G`-map $`f` from $`N` to $`N'`.
* {forward}`TauCeti.ContCohomology.dualityMap0_bijective_of_injective_of_forall_nsmul_eq_zero`,
  {forward (full := TauCeti.ContCohomology.dualityMap1_bijective_of_injective_of_forall_nsmul_eq_zero)}`dualityMap1_bijective_of_injective_of_forall_nsmul_eq_zero`
  and
  {forward (full := TauCeti.ContCohomology.dualityMap2_bijective_of_injective_of_forall_nsmul_eq_zero)}`dualityMap2_bijective_of_injective_of_forall_nsmul_eq_zero`:
  on a module killed by $`n`, bijectivity of each duality map transports along an injection of
  coefficients from $`N` to $`N'` whose range is the $`n`-torsion, on the modules and on $`H^2`.
* {forward}`TauCeti.ContCohomology.dualityMap0_injective_iff_of_bijective`,
  {forward (full := TauCeti.ContCohomology.dualityMap0_surjective_iff_of_bijective)}`dualityMap0_surjective_iff_of_bijective`,
  {forward (full := TauCeti.ContCohomology.dualityMap0_bijective_iff_of_bijective)}`dualityMap0_bijective_iff_of_bijective`
  and their analogues in degrees $`1` and $`2`: injectivity, surjectivity and bijectivity of each
  duality map transport along an isomorphism of coefficients from $`N` to $`N'`.
* {forward}`TauCeti.ContCohomology.dualityMap0_bijective_of_injective_of_addEquiv_zmod`,
  {forward (full := TauCeti.ContCohomology.dualityMap1_bijective_of_injective_of_addEquiv_zmod)}`dualityMap1_bijective_of_injective_of_addEquiv_zmod`
  and
  {forward (full := TauCeti.ContCohomology.dualityMap2_bijective_of_injective_of_addEquiv_zmod)}`dualityMap2_bijective_of_injective_of_addEquiv_zmod`:
  for $`N \simeq_{+} \operatorname{ZMod}(n)` and $`H^2(G, N) \simeq_{+} \operatorname{ZMod}(n)`, if
  $`\alpha_i` is injective on $`M` and $`\alpha_{2-i}` is injective on its dual $`M'` (and, for
  $`i = 1`, $`H^1(G, M')` is finite), then $`\alpha_i` is bijective on $`M`, by counting.
* {forward}`TauCeti.ContCohomology.natCard_sq_mul_natCard_H1_of_subsingleton`,
  {forward (full := TauCeti.ContCohomology.compHom_comp_dualityMap1_bijective_of_subsingleton)}`compHom_comp_dualityMap1_bijective_of_subsingleton`
  and
  {forward (full := TauCeti.ContCohomology.dualityMap1_bijective_of_subsingleton)}`dualityMap1_bijective_of_subsingleton`:
  the degree-one Euler characteristic and evaluation duality for a subsingleton group $`G`.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.1: Tate's duality argument, in which the evaluation pairings are
  compared along the long exact sequences of a finite module and of its dual.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (1.4.2), (1.4.3)
  and (1.4.5): naturality of the cup product in the coefficients and its compatibility with the
  connecting homomorphisms.
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., I §0, the cup-product properties
  (0.1.1)-(0.1.6).
-/

public section

namespace TauCeti.ContCohomology

universe uG uM uM' uN uN' uA uB uC

section ZeroTwo

variable (G : Type uG) [Group G] [TopologicalSpace G] [ContinuousMul G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]

/-- Evaluation on $`H^0(G, \operatorname{InternalHom}(G, M, N)) \times H^2(G, M)`. -/
noncomputable def explicitDualityPairing02 :
    H0 G (InternalHom G M N) →+ H2 G M →+ H2 G N :=
  explicitCup02 G (InternalHom G M N) M N (InternalHom.evalPairing G)
    continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G))

/-- The $`(0,2)` evaluation pairing is the explicit $`(0,2)` cup along the evaluation pairing. -/
theorem explicitDualityPairing02_def :
    explicitDualityPairing02 G M N =
      explicitCup02 G (InternalHom G M N) M N (InternalHom.evalPairing G)
        continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G)) :=
  (rfl)

/-- On cocycles, the $`(0,2)` evaluation cup evaluates the invariant homomorphism pointwise. -/
@[simp]
theorem explicitDualityPairing02_mk (a : H0 G (InternalHom G M N)) (b : Z2 G M) :
    explicitDualityPairing02 G M N a (b : H2 G M) =
      ((⟨fun q : G × G => InternalHom.evalPairing G (a : InternalHom G M N) ((b : G × G → M) q),
        cup02_mem_Z2 G (InternalHom G M N) M N (InternalHom.evalPairing G)
          (InternalHom.evalPairing_equivariant (G := G)) a continuous_of_discreteTopology
          b.property⟩ :
        Z2 G N) : H2 G N) := by
  simpa only [explicitDualityPairing02] using
    explicitCup02_mk G (InternalHom G M N) M N (InternalHom.evalPairing G)
      continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G)) a b

end ZeroTwo

section OneOneAndTwoZero

variable (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]

/-- Evaluation on $`H^1(G, \operatorname{InternalHom}(G, M, N)) \times H^1(G, M)`. -/
noncomputable def explicitDualityPairing11 :
    H1 G (InternalHom G M N) →+ H1 G M →+ H2 G N :=
  explicitCup11 G (InternalHom G M N) M N (InternalHom.evalPairing G)
    continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G))

/-- The $`(1,1)` evaluation pairing is the explicit $`(1,1)` cup along the evaluation pairing. -/
theorem explicitDualityPairing11_def :
    explicitDualityPairing11 G M N =
      explicitCup11 G (InternalHom G M N) M N (InternalHom.evalPairing G)
        continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G)) :=
  (rfl)

/-- Evaluation on $`H^2(G, \operatorname{InternalHom}(G, M, N)) \times H^0(G, M)`. -/
noncomputable def explicitDualityPairing20 :
    H2 G (InternalHom G M N) →+ H0 G M →+ H2 G N :=
  explicitCup20 G (InternalHom G M N) M N (InternalHom.evalPairing G)
    continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G))

/-- The $`(2,0)` evaluation pairing is the explicit $`(2,0)` cup along the evaluation pairing. -/
theorem explicitDualityPairing20_def :
    explicitDualityPairing20 G M N =
      explicitCup20 G (InternalHom G M N) M N (InternalHom.evalPairing G)
        continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G)) :=
  (rfl)

/-- On cocycles, the $`(1,1)` evaluation cup applies the first cocycle to the translate of the
second. -/
@[simp]
theorem explicitDualityPairing11_mk (a : Z1 G (InternalHom G M N)) (b : Z1 G M) :
    explicitDualityPairing11 G M N (a : H1 G (InternalHom G M N)) (b : H1 G M) =
      ((⟨fun q : G × G => InternalHom.evalPairing G ((a : G → InternalHom G M N) q.1)
          (q.1 • (b : G → M) q.2),
        cup11_mem_Z2 G (InternalHom G M N) M N (InternalHom.evalPairing G)
          continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G
              := G)) a.property b.property⟩ :
        Z2 G N) : H2 G N) := by
  simpa only [explicitDualityPairing11] using
    explicitCup11_mk G (InternalHom G M N) M N (InternalHom.evalPairing G)
      continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G)) a b

/-- On cocycles, the $`(2,0)` evaluation cup evaluates at an invariant element of {lean}`M`. -/
@[simp]
theorem explicitDualityPairing20_mk (a : Z2 G (InternalHom G M N)) (b : H0 G M) :
    explicitDualityPairing20 G M N (a : H2 G (InternalHom G M N)) b =
      ((⟨fun q : G × G => InternalHom.evalPairing G ((a : G × G → InternalHom G M N) q)
          ((q.1 * q.2) • (b : M)),
        cup20_mem_Z2 G (InternalHom G M N) M N (InternalHom.evalPairing G)
          (InternalHom.evalPairing_equivariant (G := G)) a.property b
          continuous_of_discreteTopology⟩ :
        Z2 G N) : H2 G N) := by
  simpa only [explicitDualityPairing20] using
    explicitCup20_mk G (InternalHom G M N) M N (InternalHom.evalPairing G)
      continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G)) a b

end OneOneAndTwoZero

/-! ### Naturality in the module

For a $`G`-map $`f` from $`M` to $`M'` the dual map is precomposition,
$`f^* = \operatorname{precomp}(G, f)`, an equivariant map from
$`\operatorname{InternalHom}(G, M', N)` to $`\operatorname{InternalHom}(G, M, N)`, and the
evaluation pairings of $`M` and of $`M'` are intertwined by $`(f^* \varphi)(m) = \varphi(f(m))`. On
cohomology this is the adjunction $`\langle \varphi, f_* b\rangle = \langle f^* \varphi, b\rangle`,
one identity for each of the three shapes $`(0, 2)`, $`(1, 1)` and $`(2, 0)`. Each follows from the
naturality of the cup product in the pairing, applied twice: once from the mixed pairing
$`(\varphi, m) \mapsto \varphi(f(m))` of $`\operatorname{InternalHom}(G, M', N)` with $`M` to the
evaluation pairing of $`M'`, along $`(\operatorname{id}, f)`, and once from the mixed pairing to the
evaluation pairing of $`M`, along $`(f^*, \operatorname{id})`. -/

section NaturalityInModule

-- The identities below are deliberately not `simp` lemmas: neither side is a normal form, as each
-- moves the coefficient map from one factor of the pairing to the other.

variable {G : Type uG} [Group G] {M : Type uM} [AddCommGroup M] [DistribMulAction G M]
  {M' : Type uM'} [AddCommGroup M'] [DistribMulAction G M']
  {N : Type uN} [AddCommGroup N] [DistribMulAction G N] (f : M →+[G] M')

/-- The mixed pairing $`(\varphi, m) \mapsto \varphi(f(m))` of {lean}`InternalHom G M' N` with
{lean}`M`, through which the evaluation pairings of {lean}`M` and of {lean}`M'` are compared. -/
private def evalPairingComp : InternalHom G M' N →+ M →+ N :=
  (InternalHom.evalPairing G).comp (InternalHom.precomp G f (N := N)).toAddMonoidHom

private theorem evalPairingComp_apply (φ : InternalHom G M' N) (m : M) :
    evalPairingComp f φ m = InternalHom.evalPairing G φ (f m) :=
  InternalHom.evalPairing_precomp f φ m

private theorem evalPairingComp_eq_evalPairing_precomp (φ : InternalHom G M' N) (m : M) :
    evalPairingComp f φ m = InternalHom.evalPairing G (InternalHom.precomp G f φ) m :=
  (evalPairingComp_apply f φ m).trans (InternalHom.evalPairing_precomp f φ m).symm

private theorem evalPairingComp_equivariant (g : G) (φ : InternalHom G M' N) (m : M) :
    evalPairingComp f (g • φ) (g • m) = g • evalPairingComp f φ m := by
  rw [evalPairingComp_apply, evalPairingComp_apply, map_smul f,
    InternalHom.evalPairing_equivariant]

variable [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace M] [DiscreteTopology M]
  [ContinuousSMul G M] [TopologicalSpace M'] [DiscreteTopology M'] [ContinuousSMul G M']
  [TopologicalSpace N] [DiscreteTopology N] [ContinuousSMul G N]

/-- *Naturality of the $`(0,2)` evaluation pairing in the module.* For a {lean}`G`-map
{lean}`f : M →+[G] M'`, an invariant {lean}`φ` of {lean}`InternalHom G M' N` and a class
$`b \in H^2(G, M)`, pairing {lean}`φ` with $`f_* b` is pairing the precomposed invariant
$`f^* \varphi` with {lean}`b`. -/
theorem explicitDualityPairing02_explicitCoeff2 (φ : H0 G (InternalHom G M' N)) (b : H2 G M) :
    explicitDualityPairing02 G M' N φ (explicitCoeff2 G M f continuous_of_discreteTopology b) =
      explicitDualityPairing02 G M N
        (explicitCoeff0 G (InternalHom G M' N) (InternalHom.precomp G f) φ) b := by
  have h₁ := explicitCoeff2_explicitCup02 G (InternalHom G M' N) M N (InternalHom G M' N) M' N
    (evalPairingComp f) continuous_of_discreteTopology (evalPairingComp_equivariant f)
    (InternalHom.evalPairing G) continuous_of_discreteTopology
    (InternalHom.evalPairing_equivariant (G := G)) (DistribMulActionHom.id G) f
    (DistribMulActionHom.id G) continuous_of_discreteTopology continuous_id
    (evalPairingComp_apply f) φ b
  have h₂ := explicitCoeff2_explicitCup02 G (InternalHom G M' N) M N (InternalHom G M N) M N
    (evalPairingComp f) continuous_of_discreteTopology (evalPairingComp_equivariant f)
    (InternalHom.evalPairing G) continuous_of_discreteTopology
    (InternalHom.evalPairing_equivariant (G := G)) (InternalHom.precomp G f)
    (DistribMulActionHom.id G) (DistribMulActionHom.id G) continuous_id continuous_id
    (evalPairingComp_eq_evalPairing_precomp f) φ b
  simp only [explicitCoeff2_id, explicitCoeff0_id, AddMonoidHom.id_apply] at h₁ h₂
  unfold explicitDualityPairing02
  exact h₁.symm.trans h₂

end NaturalityInModule

section NaturalityInModuleFinite

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
  {M' : Type uM'} [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction G M'] [ContinuousSMul G M'] [Finite M']
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  (f : M →+[G] M')

/-- *Naturality of the $`(1,1)` evaluation pairing in the module.* For a {lean}`G`-map
{lean}`f : M →+[G] M'` and classes $`\varphi \in H^1(G, \operatorname{InternalHom}(G, M', N))` and
$`b \in H^1(G, M)`, pairing {lean}`φ` with $`f_* b` is pairing the precomposed class $`f^* \varphi`
with {lean}`b`. -/
theorem explicitDualityPairing11_explicitCoeff1 (φ : H1 G (InternalHom G M' N)) (b : H1 G M) :
    explicitDualityPairing11 G M' N φ (explicitCoeff1 G M f continuous_of_discreteTopology b) =
      explicitDualityPairing11 G M N
        (explicitCoeff1 G (InternalHom G M' N) (InternalHom.precomp G f)
          continuous_of_discreteTopology φ) b := by
  have h₁ := explicitCoeff2_explicitCup11 G (InternalHom G M' N) M N (InternalHom G M' N) M' N
    (evalPairingComp f) continuous_of_discreteTopology (evalPairingComp_equivariant f)
    (InternalHom.evalPairing G) continuous_of_discreteTopology
    (InternalHom.evalPairing_equivariant (G := G)) (DistribMulActionHom.id G) f
    (DistribMulActionHom.id G) continuous_id continuous_of_discreteTopology continuous_id
    (evalPairingComp_apply f) φ b
  have h₂ := explicitCoeff2_explicitCup11 G (InternalHom G M' N) M N (InternalHom G M N) M N
    (evalPairingComp f) continuous_of_discreteTopology (evalPairingComp_equivariant f)
    (InternalHom.evalPairing G) continuous_of_discreteTopology
    (InternalHom.evalPairing_equivariant (G := G)) (InternalHom.precomp G f)
    (DistribMulActionHom.id G) (DistribMulActionHom.id G) continuous_of_discreteTopology
    continuous_id continuous_id (evalPairingComp_eq_evalPairing_precomp f) φ b
  simp only [explicitCoeff2_id, explicitCoeff1_id, AddMonoidHom.id_apply] at h₁ h₂
  unfold explicitDualityPairing11
  exact h₁.symm.trans h₂

/-- *Naturality of the $`(2,0)` evaluation pairing in the module.* For a {lean}`G`-map
{lean}`f : M →+[G] M'`, a class $`\varphi \in H^2(G, \operatorname{InternalHom}(G, M', N))` and an
invariant {lean}`b` of {lean}`M`, pairing {lean}`φ` with {lean}`f b` is pairing the precomposed
class $`f^* \varphi` with {lean}`b`. -/
theorem explicitDualityPairing20_explicitCoeff0 (φ : H2 G (InternalHom G M' N)) (b : H0 G M) :
    explicitDualityPairing20 G M' N φ (explicitCoeff0 G M f b) =
      explicitDualityPairing20 G M N
        (explicitCoeff2 G (InternalHom G M' N) (InternalHom.precomp G f)
          continuous_of_discreteTopology φ) b := by
  have h₁ := explicitCoeff2_explicitCup20 G (InternalHom G M' N) M N (InternalHom G M' N) M' N
    (evalPairingComp f) continuous_of_discreteTopology (evalPairingComp_equivariant f)
    (InternalHom.evalPairing G) continuous_of_discreteTopology
    (InternalHom.evalPairing_equivariant (G := G)) (DistribMulActionHom.id G) f
    (DistribMulActionHom.id G) continuous_id continuous_id (evalPairingComp_apply f) φ b
  have h₂ := explicitCoeff2_explicitCup20 G (InternalHom G M' N) M N (InternalHom G M N) M N
    (evalPairingComp f) continuous_of_discreteTopology (evalPairingComp_equivariant f)
    (InternalHom.evalPairing G) continuous_of_discreteTopology
    (InternalHom.evalPairing_equivariant (G := G)) (InternalHom.precomp G f)
    (DistribMulActionHom.id G) (DistribMulActionHom.id G) continuous_of_discreteTopology
    continuous_id (evalPairingComp_eq_evalPairing_precomp f) φ b
  simp only [explicitCoeff2_id, explicitCoeff0_id, AddMonoidHom.id_apply] at h₁ h₂
  unfold explicitDualityPairing20
  exact h₁.symm.trans h₂

end NaturalityInModuleFinite

/-! ### Compatibility with the connecting maps of a short exact sequence and of its dual

Let $`0 \to A \to B \to C \to 0` be a short exact sequence of finite discrete $`G`-modules and let
$`0 \to C' \to B' \to A' \to 0` be its dual sequence {name}`DiscreteShortExact.dual`, where
$`X' = \operatorname{InternalHom}(G, X, N)`; the dual sequence exists whenever homomorphisms from
$`A` to $`N` extend to $`B`, for instance when $`B` is killed by a prime. The sub-object $`C'` of
the dual sequence pairs with the quotient $`C` of the original one, and the quotient $`A'` pairs
with the sub-object $`A`, so the two sequences are a compatibly paired pair in the sense of
{module}`TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.ConnectingMap.Basic`, and the
adjointness identities there specialize to the evaluation pairings. -/

section ConnectingMaps

-- As in `Cup/ConnectingMap/Basic.lean`, these are not `simp` lemmas: the left-hand sides do not
-- determine the original sequence.
--
-- `[Finite B]` is needed even though `B` appears in neither statement: the connecting maps of the
-- dual sequence need `ContinuousSMul G (InternalHom G B N)` on its middle module, and the
-- conjugation action on an internal hom is continuous only for a finite source.

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type uA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
  {B : Type uB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] [Finite B]
  {C : Type uC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C] [Finite C]
  (S : DiscreteShortExact G A B C)
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  (hsurj : Function.Surjective (InternalHom.precomp G S.inclDistribMulActionHom (N := N)))

omit [Finite A] in
/-- *The connecting maps $`\delta^0` of the dual sequence and $`\delta^1` of the original sequence
are anti-adjoint under the evaluation pairings.* For an invariant {lean}`x` of
$`A' = \operatorname{InternalHom}(G, A, N)` and a class $`y \in H^1(G, C)`, the $`(1,1)` pairing of
$`\delta^0 x \in H^1(G, C')` with {lean}`y` is the negative of the $`(0,2)` pairing of {lean}`x`
with $`\delta^1 y \in H^2(G, A)`. -/
theorem explicitDualityPairing11_explicitDelta0_dual_eq_neg_explicitDualityPairing02_explicitDelta1
    (x : H0 G (InternalHom G A N)) (y : H1 G C) :
    explicitDualityPairing11 G C N ((S.dual N hsurj).explicitDelta0 x) y =
      -explicitDualityPairing02 G A N x (S.explicitDelta1 y) :=
  explicitCup11_explicitDelta0_eq_neg_explicitCup02_explicitDelta1 (S.dual N hsurj) S
    (InternalHom.evalPairing G) (InternalHom.evalPairing G) (InternalHom.evalPairing G)
    (S.evalPairing_dual_incl N hsurj) (fun ψ a => (S.evalPairing_dual_proj N hsurj ψ a).symm)
    (InternalHom.evalPairing_equivariant (G := G)) x y

/-- *The connecting maps $`\delta^1` of the dual sequence and $`\delta^0` of the original sequence
are adjoint under the evaluation pairings.* For a class $`x \in H^1(G, A')`,
$`A' = \operatorname{InternalHom}(G, A, N)`, and an invariant {lean}`y` of {lean}`C`, the $`(2,0)`
pairing of $`\delta^1 x \in H^2(G, C')` with {lean}`y` is the $`(1,1)` pairing of {lean}`x` with
$`\delta^0 y \in H^1(G, A)`; the Leibniz sign is $`1` because {lean}`x` has degree one. -/
theorem explicitDualityPairing20_explicitDelta1_dual_eq_explicitDualityPairing11_explicitDelta0
    (x : H1 G (InternalHom G A N)) (y : H0 G C) :
    explicitDualityPairing20 G C N ((S.dual N hsurj).explicitDelta1 x) y =
      explicitDualityPairing11 G A N x (S.explicitDelta0 y) :=
  explicitCup20_explicitDelta1_eq_explicitCup11_explicitDelta0 (S.dual N hsurj) S
    (InternalHom.evalPairing G) (InternalHom.evalPairing G) (InternalHom.evalPairing G)
    (S.evalPairing_dual_incl N hsurj) (fun ψ a => (S.evalPairing_dual_proj N hsurj ψ a).symm)
    (InternalHom.evalPairing_equivariant (G := G)) x y

end ConnectingMaps

section DualityMap

/-! ### Tate's duality maps

The evaluation cups with the module in the first slot. -/

variable (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]

/-- *Tate's duality map in degree $`0`*,
$`\alpha_0 : H^0(G, M) \to \operatorname{Hom}(H^2(G, \operatorname{InternalHom}(G, M, N)), H^2(G, N))`:
the $`(0,2)` cup along the opposite evaluation pairing, $`\alpha_0 m b = \langle m, b\rangle`, the
class of the cocycle $`(g, h) \mapsto b (g, h) m`. -/
noncomputable def dualityMap0 : H0 G M →+ H2 G (InternalHom G M N) →+ H2 G N :=
  explicitCup02 G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
    continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G))

/-- *Tate's duality map in degree $`1`*,
$`\alpha_1 : H^1(G, M) \to \operatorname{Hom}(H^1(G, \operatorname{InternalHom}(G, M, N)), H^2(G, N))`:
the $`(1,1)` cup along the opposite evaluation pairing, $`\alpha_1 a b = \langle a, b\rangle`, the
class of the cocycle $`(g, h) \mapsto (g \cdot b h) (a g)`. -/
noncomputable def dualityMap1 : H1 G M →+ H1 G (InternalHom G M N) →+ H2 G N :=
  explicitCup11 G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
    continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G))

/-- Tate's degree-one duality map is the explicit cup along the opposite evaluation pairing. -/
theorem dualityMap1_eq_explicitCup11 :
    dualityMap1 G M N =
      explicitCup11 G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
        continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G)) :=
  (rfl)

/-- On cocycles, $`\alpha_0` evaluates the cocycle at the invariant element. -/
@[simp]
theorem dualityMap0_mk (m : H0 G M) (b : Z2 G (InternalHom G M N)) :
    dualityMap0 G M N m (b : H2 G (InternalHom G M N)) =
      ((⟨fun q : G × G =>
          (InternalHom.evalPairing G).flip (m : M) ((b : G × G → InternalHom G M N) q),
        cup02_mem_Z2 G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
          (InternalHom.evalPairing_flip_equivariant (G := G)) m
          continuous_of_discreteTopology b.property⟩ : Z2 G N) : H2 G N) := by
  simpa only [dualityMap0] using
    explicitCup02_mk G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
      continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G)) m b

/-- On cocycles, $`\alpha_1` applies the translate of the second cocycle to the first. -/
@[simp]
theorem dualityMap1_mk (a : Z1 G M) (b : Z1 G (InternalHom G M N)) :
    dualityMap1 G M N (a : H1 G M) (b : H1 G (InternalHom G M N)) =
      ((⟨fun q : G × G => (InternalHom.evalPairing G).flip ((a : G → M) q.1)
          (q.1 • (b : G → InternalHom G M N) q.2),
        cup11_mem_Z2 G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
          continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G))
          a.property b.property⟩ : Z2 G N) : H2 G N) := by
  simpa only [dualityMap1] using
    explicitCup11_mk G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
      continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G)) a b

/-- $`\alpha_0` is the $`(2,0)` evaluation cup with its arguments swapped: graded commutativity in
bidegree $`(0,2)`, where the sign is $`1` ({name}`explicitCup02_eq_cup20_flip` along the opposite
evaluation pairing). -/
theorem dualityMap0_eq_explicitDualityPairing20 (m : H0 G M) (b : H2 G (InternalHom G M N)) :
    dualityMap0 G M N m b = explicitDualityPairing20 G M N b m :=
  explicitCup02_eq_cup20_flip G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
    continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G)) m b

/-- $`\alpha_1` is the negative of the $`(1,1)` evaluation cup with its arguments swapped: graded
commutativity in bidegree $`(1,1)`, where the sign is $`-1` ({name}`explicitCup11_eq_neg_flip` along
the opposite evaluation pairing). -/
theorem dualityMap1_eq_neg_explicitDualityPairing11 (a : H1 G M)
    (b : H1 G (InternalHom G M N)) :
    dualityMap1 G M N a b = -explicitDualityPairing11 G M N b a :=
  explicitCup11_eq_neg_flip G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
    continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G)) a b

end DualityMap

section DualityMapTwo

/-! In degree $`2` the internal hom sits in the degree-zero slot of the cup, whose continuity is
never used, so $`\alpha_2` needs neither continuous inversion on $`G` nor finiteness of $`M`. -/

variable (G : Type uG) [Group G] [TopologicalSpace G] [ContinuousMul G]
  (M : Type uM) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
  (N : Type uN) [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]

/-- *Tate's duality map in degree $`2`*,
$`\alpha_2 : H^2(G, M) \to \operatorname{Hom}(H^0(G, \operatorname{InternalHom}(G, M, N)), H^2(G, N))`:
the $`(2,0)` cup along the opposite evaluation pairing,
$`\alpha_2 b \varphi = \langle b, \varphi\rangle`, the class of the cocycle
$`(g, h) \mapsto \varphi (b (g, h))` for an invariant $`\varphi`. -/
noncomputable def dualityMap2 : H2 G M →+ H0 G (InternalHom G M N) →+ H2 G N :=
  explicitCup20 G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
    continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G))

/-- On cocycles, $`\alpha_2` applies the translate of the invariant homomorphism to the cocycle. -/
@[simp]
theorem dualityMap2_mk (b : Z2 G M) (φ : H0 G (InternalHom G M N)) :
    dualityMap2 G M N (b : H2 G M) φ =
      ((⟨fun q : G × G => (InternalHom.evalPairing G).flip ((b : G × G → M) q)
          ((q.1 * q.2) • (φ : InternalHom G M N)),
        cup20_mem_Z2 G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
          (InternalHom.evalPairing_flip_equivariant (G := G)) b.property φ
          continuous_of_discreteTopology⟩ : Z2 G N) : H2 G N) := by
  simpa only [dualityMap2] using
    explicitCup20_mk G M (InternalHom G M N) N (InternalHom.evalPairing G).flip
      continuous_of_discreteTopology (InternalHom.evalPairing_flip_equivariant (G := G)) b φ

/-- $`\alpha_2` is the $`(0,2)` evaluation cup with its arguments swapped: graded commutativity in
bidegree $`(2,0)`, where the sign is $`1` ({name}`explicitCup02_eq_cup20_flip` along the evaluation
pairing, read backwards). -/
theorem dualityMap2_eq_explicitDualityPairing02 (b : H2 G M) (φ : H0 G (InternalHom G M N)) :
    dualityMap2 G M N b φ = explicitDualityPairing02 G M N φ b :=
  (explicitCup02_eq_cup20_flip G (InternalHom G M N) M N (InternalHom.evalPairing G)
    continuous_of_discreteTopology (InternalHom.evalPairing_equivariant (G := G)) φ b).symm

end DualityMapTwo

/-! ### Naturality of the duality maps in the module

Through the comparison with the evaluation cups, the adjunction
$`\langle \varphi, f_* b\rangle = \langle f^* \varphi, b\rangle` reads
$`\alpha_i(f_* x)(b) = \alpha_i(x)(f^* b)` for each of the three duality maps. As for the evaluation
cups, these are not {tactic}`simp` lemmas: neither side is a normal form. -/

section DualityMapNaturality

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
  {M' : Type uM'} [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction G M'] [ContinuousSMul G M'] [Finite M']
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  (f : M →+[G] M')

/-- *Naturality of $`\alpha_0` in the module*: $`\alpha_0(f_* x)(b) = \alpha_0(x)(f^* b)`. -/
theorem dualityMap0_explicitCoeff0 (x : H0 G M) (b : H2 G (InternalHom G M' N)) :
    dualityMap0 G M' N (explicitCoeff0 G M f x) b =
      dualityMap0 G M N x (explicitCoeff2 G (InternalHom G M' N) (InternalHom.precomp G f)
        continuous_of_discreteTopology b) := by
  rw [dualityMap0_eq_explicitDualityPairing20, dualityMap0_eq_explicitDualityPairing20,
    explicitDualityPairing20_explicitCoeff0]

/-- *Naturality of $`\alpha_1` in the module*: $`\alpha_1(f_* x)(b) = \alpha_1(x)(f^* b)`. -/
theorem dualityMap1_explicitCoeff1 (x : H1 G M) (b : H1 G (InternalHom G M' N)) :
    dualityMap1 G M' N (explicitCoeff1 G M f continuous_of_discreteTopology x) b =
      dualityMap1 G M N x (explicitCoeff1 G (InternalHom G M' N) (InternalHom.precomp G f)
        continuous_of_discreteTopology b) := by
  rw [dualityMap1_eq_neg_explicitDualityPairing11, dualityMap1_eq_neg_explicitDualityPairing11,
    explicitDualityPairing11_explicitCoeff1]

variable {f} in
/-- *Injectivity of $`\alpha_0` descends along an injection of modules*: if {lean}`f : M →+[G] M'`
is injective and $`\alpha_0` is injective at {lean}`M'`, then $`\alpha_0` is injective at {lean}`M`.
An invariant $`x` with $`\alpha_0 x = 0` has $`\alpha_0(f_* x) = \alpha_0(x) \circ f^* = 0`, so
$`f(x) = 0`. -/
theorem dualityMap0_injective_of_injective (hf : Function.Injective f)
    (h : Function.Injective (dualityMap0 G M' N)) : Function.Injective (dualityMap0 G M N) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext (hf ?_)
  have hfx : explicitCoeff0 G M f x = 0 := h <| AddMonoidHom.ext fun b => by
    rw [dualityMap0_explicitCoeff0, hx, map_zero, AddMonoidHom.zero_apply, AddMonoidHom.zero_apply]
  simpa using congrArg Subtype.val hfx

end DualityMapNaturality

section DualityMapTwoNaturality

variable {G : Type uG} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {M' : Type uM'} [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction G M'] [ContinuousSMul G M']
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  (f : M →+[G] M')

/-- *Naturality of $`\alpha_2` in the module*: $`\alpha_2(f_* x)(b) = \alpha_2(x)(f^* b)`. -/
theorem dualityMap2_explicitCoeff2 (x : H2 G M) (b : H0 G (InternalHom G M' N)) :
    dualityMap2 G M' N (explicitCoeff2 G M f continuous_of_discreteTopology x) b =
      dualityMap2 G M N x (explicitCoeff0 G (InternalHom G M' N) (InternalHom.precomp G f) b) := by
  rw [dualityMap2_eq_explicitDualityPairing02, dualityMap2_eq_explicitDualityPairing02,
    explicitDualityPairing02_explicitCoeff2]

/-- *Injectivity of $`f_*` on $`H^2` from injectivity of $`\alpha_2`.* If $`\alpha_2` is injective
at {lean}`M` and every invariant homomorphism $`M \to N` is the restriction along
{lean}`f : M →+[G] M'` of an invariant homomorphism $`M' \to N`, then
$`f_* : H^2(G, M) \to H^2(G, M')` is injective: a class $`x` with {forward_lean}`f_* x = 0` pairs to
zero with every $`f^* b`, hence with every invariant of $`\operatorname{Hom}(M, N)`, so
$`\alpha_2 x = 0`. -/
theorem explicitCoeff2_injective_of_dualityMap2_injective
    (h : Function.Injective (dualityMap2 G M N))
    (hf : Function.Surjective
      (explicitCoeff0 G (InternalHom G M' N) (InternalHom.precomp G f (N := N)))) :
    Function.Injective (explicitCoeff2 G M f continuous_of_discreteTopology) := fun x y hxy ↦ by
  refine h (AddMonoidHom.ext fun b ↦ ?_)
  obtain ⟨b, rfl⟩ := hf b
  rw [← dualityMap2_explicitCoeff2, ← dualityMap2_explicitCoeff2, hxy]

end DualityMapTwoNaturality

/-! ### Transport along an isomorphism of modules

A bijective equivariant homomorphism $`f` from $`M` to $`M'` induces bijections on cohomology and,
through its dual $`f^*`, on the targets of the duality maps; the naturality squares then carry
bijectivity of each duality map from $`M'` to $`M`. -/

section Transport

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {M' : Type uM'} [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction G M'] [ContinuousSMul G M']
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  {f : M →+[G] M'} (hf : Function.Bijective f)

include hf

section ContinuousMul

variable [ContinuousMul G]

/-- *Bijectivity of $`\alpha_2` transports along an isomorphism of modules.* -/
theorem dualityMap2_bijective_of_bijective (h : Function.Bijective (dualityMap2 G M' N)) :
    Function.Bijective (dualityMap2 G M N) := by
  have hu : Function.Bijective (explicitCoeff2 G M f continuous_of_discreteTopology) :=
    explicitCoeff2_bijective G M hf
  have hw : Function.Bijective (explicitCoeff0 G (InternalHom G M' N) (InternalHom.precomp G f)) :=
    explicitCoeff0_bijective G (InternalHom G M' N) (InternalHom.precomp_bijective (N := N) hf)
  have hsq : ⇑(explicitCoeff0 G (InternalHom G M' N) (InternalHom.precomp G f)).compHom' ∘
      ⇑(dualityMap2 G M N) =
      ⇑(dualityMap2 G M' N) ∘ ⇑(explicitCoeff2 G M f continuous_of_discreteTopology) :=
    funext fun x => AddMonoidHom.ext fun b => by
      simp only [Function.comp_apply, AddMonoidHom.compHom'_apply_apply]
      exact (dualityMap2_explicitCoeff2 f x b).symm
  refine (Function.Bijective.of_comp_iff' (AddMonoidHom.compHom'_bijective (P := H2 G N) hw) _).1 ?_
  rw [hsq]
  exact h.comp hu

end ContinuousMul

variable [IsTopologicalGroup G] [Finite M] [Finite M']

/-- *Bijectivity of $`\alpha_0` transports along an isomorphism of modules.* -/
theorem dualityMap0_bijective_of_bijective (h : Function.Bijective (dualityMap0 G M' N)) :
    Function.Bijective (dualityMap0 G M N) := by
  have hu : Function.Bijective (explicitCoeff0 G M f) := explicitCoeff0_bijective G M hf
  have hw : Function.Bijective (explicitCoeff2 G (InternalHom G M' N) (InternalHom.precomp G f)
      continuous_of_discreteTopology) :=
    explicitCoeff2_bijective G (InternalHom G M' N) (InternalHom.precomp_bijective (N := N) hf)
  have hsq : ⇑(explicitCoeff2 G (InternalHom G M' N) (InternalHom.precomp G f)
      continuous_of_discreteTopology).compHom' ∘ ⇑(dualityMap0 G M N) =
      ⇑(dualityMap0 G M' N) ∘ ⇑(explicitCoeff0 G M f) := funext fun x =>
    AddMonoidHom.ext fun b => by
      simp only [Function.comp_apply, AddMonoidHom.compHom'_apply_apply]
      exact (dualityMap0_explicitCoeff0 f x b).symm
  refine (Function.Bijective.of_comp_iff' (AddMonoidHom.compHom'_bijective (P := H2 G N) hw) _).1 ?_
  rw [hsq]
  exact h.comp hu

/-- *Bijectivity of $`\alpha_1` transports along an isomorphism of modules.* -/
theorem dualityMap1_bijective_of_bijective (h : Function.Bijective (dualityMap1 G M' N)) :
    Function.Bijective (dualityMap1 G M N) := by
  have hu : Function.Bijective (explicitCoeff1 G M f continuous_of_discreteTopology) :=
    explicitCoeff1_bijective G M hf
  have hw : Function.Bijective (explicitCoeff1 G (InternalHom G M' N) (InternalHom.precomp G f)
      continuous_of_discreteTopology) :=
    explicitCoeff1_bijective G (InternalHom G M' N) (InternalHom.precomp_bijective (N := N) hf)
  have hsq : ⇑(explicitCoeff1 G (InternalHom G M' N) (InternalHom.precomp G f)
      continuous_of_discreteTopology).compHom' ∘ ⇑(dualityMap1 G M N) =
      ⇑(dualityMap1 G M' N) ∘ ⇑(explicitCoeff1 G M f continuous_of_discreteTopology) :=
    funext fun x => AddMonoidHom.ext fun b => by
      simp only [Function.comp_apply, AddMonoidHom.compHom'_apply_apply]
      exact (dualityMap1_explicitCoeff1 f x b).symm
  refine (Function.Bijective.of_comp_iff' (AddMonoidHom.compHom'_bijective (P := H2 G N) hw) _).1 ?_
  rw [hsq]
  exact h.comp hu

end Transport

/-! ### Naturality of the duality maps in the coefficients

An equivariant homomorphism $`f` from $`N` to $`N'` of coefficient modules induces $`f_*` on
$`H^2(G, -)` and, through postcomposition $`f \circ -` on the internal hom, maps between the sources
of the targets of the duality maps, and the three duality maps are natural in the coefficients:
$`f_*(\alpha_i(x)(b)) = \alpha_i(x)((f \circ -)_* b)`. When $`f` is injective with range the
$`n`-torsion of $`N'`, both on the modules and on $`H^2`, and $`M` is killed by $`n`, bijectivity of
each $`\alpha_i` transports from $`N` to $`N'`: the groups
$`H^{2-i}(G, \operatorname{InternalHom}(G, M, N))` are killed by $`n`, so postcomposition with
$`f_*` is a bijection onto the homomorphisms into $`H^2(G, N')`. This is how the duality at
$`\mathbb{F}_p` coefficients is read at the coefficients $`\mathbb{Z}/p^i`, on a module killed by
$`p`. -/

section NaturalityInCoefficients

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  {N' : Type uN'} [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
    [DistribMulAction G N'] [ContinuousSMul G N']
  (f : N →+[G] N')

section DegreeTwo

variable [ContinuousMul G]

/-- *Naturality of $`\alpha_2` in the coefficients*:
$`f_*(\alpha_2(x)(b)) = \alpha_2(x)((f \circ -)_* b)`. -/
theorem explicitCoeff2_dualityMap2 (x : H2 G M) (b : H0 G (InternalHom G M N)) :
    explicitCoeff2 G N f continuous_of_discreteTopology (dualityMap2 G M N x b) =
      dualityMap2 G M N' x (explicitCoeff0 G (InternalHom G M N) (InternalHom.postcomp G f) b) := by
  have h := explicitCoeff2_explicitCup20 G M (InternalHom G M N) N M (InternalHom G M N') N'
    (InternalHom.evalPairing G).flip continuous_of_discreteTopology
    (InternalHom.evalPairing_flip_equivariant (G := G))
    (InternalHom.evalPairing G).flip continuous_of_discreteTopology
    (InternalHom.evalPairing_flip_equivariant (G := G))
    (DistribMulActionHom.id G) (InternalHom.postcomp G f) f continuous_id
    continuous_of_discreteTopology (fun m φ => (InternalHom.evalPairing_postcomp f φ m).symm) x b
  simpa only [explicitCoeff2_id, AddMonoidHom.id_apply, dualityMap2] using h

/-- *Bijectivity of $`\alpha_2` transports along an injection of coefficients onto the
{lean}`n`-torsion*, on a module {lean}`M` killed by {lean}`n`: if {lean}`f : N →+[G] N'` is
injective with range the {lean}`n`-torsion of {lean}`N'`, and $`f_*` is injective on $`H^2` with
range the {lean}`n`-torsion of $`H^2(G, N')`, then $`\alpha_2` at the coefficients {lean}`N'` is
bijective as soon as it is at the coefficients {lean}`N`. -/
theorem dualityMap2_bijective_of_injective_of_forall_nsmul_eq_zero {n : ℕ}
    (hM : ∀ x : M, n • x = 0) (hf : Function.Injective f)
    (hN' : ∀ y : N', n • y = 0 → ∃ x, f x = y)
    (hH : Function.Injective (explicitCoeff2 G N f continuous_of_discreteTopology))
    (hH' : ∀ y : H2 G N', n • y = 0 →
      ∃ x, explicitCoeff2 G N f continuous_of_discreteTopology x = y)
    (h : Function.Bijective (dualityMap2 G M N)) : Function.Bijective (dualityMap2 G M N') := by
  have hw : Function.Bijective (explicitCoeff0 G (InternalHom G M N) (InternalHom.postcomp G f)) :=
    explicitCoeff0_bijective G (InternalHom G M N)
      (InternalHom.postcomp_bijective_of_forall_nsmul_eq_zero hf hM hN')
  have hΨ : Function.Bijective (AddMonoidHom.compHom
      (explicitCoeff2 G N f continuous_of_discreteTopology) :
        (H0 G (InternalHom G M N) →+ H2 G N) →+ H0 G (InternalHom G M N) →+ H2 G N') :=
    AddMonoidHom.compHom_bijective_of_forall_nsmul_eq_zero hH
      (fun v => Subtype.ext (by simpa using InternalHom.nsmul_eq_zero_of_domain hM v.val)) hH'
  have hsq : ⇑(AddMonoidHom.compHom' (explicitCoeff0 G (InternalHom G M N)
      (InternalHom.postcomp G f))) ∘ ⇑(dualityMap2 G M N') =
      ⇑(AddMonoidHom.compHom (explicitCoeff2 G N f continuous_of_discreteTopology)) ∘
        ⇑(dualityMap2 G M N) :=
    funext fun x => AddMonoidHom.ext fun b => by
      simp only [Function.comp_apply, AddMonoidHom.compHom'_apply_apply,
        AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply]
      exact (explicitCoeff2_dualityMap2 f x b).symm
  refine (Function.Bijective.of_comp_iff'
    (AddMonoidHom.compHom'_bijective (P := H2 G N') hw) _).1 ?_
  rw [hsq]
  exact hΨ.comp h

end DegreeTwo

variable [IsTopologicalGroup G] [Finite M]

/-- *Naturality of $`\alpha_0` in the coefficients*:
$`f_*(\alpha_0(x)(b)) = \alpha_0(x)((f \circ -)_* b)`. -/
theorem explicitCoeff2_dualityMap0 (x : H0 G M) (b : H2 G (InternalHom G M N)) :
    explicitCoeff2 G N f continuous_of_discreteTopology (dualityMap0 G M N x b) =
      dualityMap0 G M N' x (explicitCoeff2 G (InternalHom G M N) (InternalHom.postcomp G f)
        continuous_of_discreteTopology b) := by
  have h := explicitCoeff2_explicitCup02 G M (InternalHom G M N) N M (InternalHom G M N') N'
    (InternalHom.evalPairing G).flip continuous_of_discreteTopology
    (InternalHom.evalPairing_flip_equivariant (G := G))
    (InternalHom.evalPairing G).flip continuous_of_discreteTopology
    (InternalHom.evalPairing_flip_equivariant (G := G))
    (DistribMulActionHom.id G) (InternalHom.postcomp G f) f continuous_of_discreteTopology
    continuous_of_discreteTopology (fun m φ => (InternalHom.evalPairing_postcomp f φ m).symm) x b
  simpa only [explicitCoeff0_id, AddMonoidHom.id_apply, dualityMap0] using h

/-- *Naturality of $`\alpha_1` in the coefficients*:
$`f_*(\alpha_1(x)(b)) = \alpha_1(x)((f \circ -)_* b)`. -/
theorem explicitCoeff2_dualityMap1 (x : H1 G M) (b : H1 G (InternalHom G M N)) :
    explicitCoeff2 G N f continuous_of_discreteTopology (dualityMap1 G M N x b) =
      dualityMap1 G M N' x (explicitCoeff1 G (InternalHom G M N) (InternalHom.postcomp G f)
        continuous_of_discreteTopology b) := by
  have h := explicitCoeff2_explicitCup11 G M (InternalHom G M N) N M (InternalHom G M N') N'
    (InternalHom.evalPairing G).flip continuous_of_discreteTopology
    (InternalHom.evalPairing_flip_equivariant (G := G))
    (InternalHom.evalPairing G).flip continuous_of_discreteTopology
    (InternalHom.evalPairing_flip_equivariant (G := G))
    (DistribMulActionHom.id G) (InternalHom.postcomp G f) f continuous_id
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun m φ => (InternalHom.evalPairing_postcomp f φ m).symm) x b
  simpa only [explicitCoeff1_id, AddMonoidHom.id_apply, dualityMap1] using h

/-- *Bijectivity of $`\alpha_0` transports along an injection of coefficients onto the
{lean}`n`-torsion*, on a finite module {lean}`M` killed by {lean}`n`; the hypotheses are those of
{name}`dualityMap2_bijective_of_injective_of_forall_nsmul_eq_zero`. -/
theorem dualityMap0_bijective_of_injective_of_forall_nsmul_eq_zero {n : ℕ}
    (hM : ∀ x : M, n • x = 0) (hf : Function.Injective f)
    (hN' : ∀ y : N', n • y = 0 → ∃ x, f x = y)
    (hH : Function.Injective (explicitCoeff2 G N f continuous_of_discreteTopology))
    (hH' : ∀ y : H2 G N', n • y = 0 →
      ∃ x, explicitCoeff2 G N f continuous_of_discreteTopology x = y)
    (h : Function.Bijective (dualityMap0 G M N)) : Function.Bijective (dualityMap0 G M N') := by
  have hw : Function.Bijective (explicitCoeff2 G (InternalHom G M N) (InternalHom.postcomp G f)
      continuous_of_discreteTopology) :=
    explicitCoeff2_bijective G (InternalHom G M N)
      (InternalHom.postcomp_bijective_of_forall_nsmul_eq_zero hf hM hN')
  have hΨ : Function.Bijective (AddMonoidHom.compHom
      (explicitCoeff2 G N f continuous_of_discreteTopology) :
        (H2 G (InternalHom G M N) →+ H2 G N) →+ H2 G (InternalHom G M N) →+ H2 G N') :=
    AddMonoidHom.compHom_bijective_of_forall_nsmul_eq_zero hH
      (nsmul_H2_eq_zero (InternalHom.nsmul_eq_zero_of_domain hM)) hH'
  have hsq : ⇑(AddMonoidHom.compHom' (explicitCoeff2 G (InternalHom G M N)
      (InternalHom.postcomp G f) continuous_of_discreteTopology)) ∘ ⇑(dualityMap0 G M N') =
      ⇑(AddMonoidHom.compHom (explicitCoeff2 G N f continuous_of_discreteTopology)) ∘
        ⇑(dualityMap0 G M N) :=
    funext fun x => AddMonoidHom.ext fun b => by
      simp only [Function.comp_apply, AddMonoidHom.compHom'_apply_apply,
        AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply]
      exact (explicitCoeff2_dualityMap0 f x b).symm
  refine (Function.Bijective.of_comp_iff'
    (AddMonoidHom.compHom'_bijective (P := H2 G N') hw) _).1 ?_
  rw [hsq]
  exact hΨ.comp h

/-- *Bijectivity of $`\alpha_1` transports along an injection of coefficients onto the
{lean}`n`-torsion*, on a finite module {lean}`M` killed by {lean}`n`; the hypotheses are those of
{name}`dualityMap2_bijective_of_injective_of_forall_nsmul_eq_zero`. -/
theorem dualityMap1_bijective_of_injective_of_forall_nsmul_eq_zero {n : ℕ}
    (hM : ∀ x : M, n • x = 0) (hf : Function.Injective f)
    (hN' : ∀ y : N', n • y = 0 → ∃ x, f x = y)
    (hH : Function.Injective (explicitCoeff2 G N f continuous_of_discreteTopology))
    (hH' : ∀ y : H2 G N', n • y = 0 →
      ∃ x, explicitCoeff2 G N f continuous_of_discreteTopology x = y)
    (h : Function.Bijective (dualityMap1 G M N)) : Function.Bijective (dualityMap1 G M N') := by
  have hw : Function.Bijective (explicitCoeff1 G (InternalHom G M N) (InternalHom.postcomp G f)
      continuous_of_discreteTopology) :=
    explicitCoeff1_bijective G (InternalHom G M N)
      (InternalHom.postcomp_bijective_of_forall_nsmul_eq_zero hf hM hN')
  have hΨ : Function.Bijective (AddMonoidHom.compHom
      (explicitCoeff2 G N f continuous_of_discreteTopology) :
        (H1 G (InternalHom G M N) →+ H2 G N) →+ H1 G (InternalHom G M N) →+ H2 G N') :=
    AddMonoidHom.compHom_bijective_of_forall_nsmul_eq_zero hH
      (nsmul_H1_eq_zero (InternalHom.nsmul_eq_zero_of_domain hM)) hH'
  have hsq : ⇑(AddMonoidHom.compHom' (explicitCoeff1 G (InternalHom G M N)
      (InternalHom.postcomp G f) continuous_of_discreteTopology)) ∘ ⇑(dualityMap1 G M N') =
      ⇑(AddMonoidHom.compHom (explicitCoeff2 G N f continuous_of_discreteTopology)) ∘
        ⇑(dualityMap1 G M N) :=
    funext fun x => AddMonoidHom.ext fun b => by
      simp only [Function.comp_apply, AddMonoidHom.compHom'_apply_apply,
        AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply]
      exact (explicitCoeff2_dualityMap1 f x b).symm
  refine (Function.Bijective.of_comp_iff'
    (AddMonoidHom.compHom'_bijective (P := H2 G N') hw) _).1 ?_
  rw [hsq]
  exact hΨ.comp h

end NaturalityInCoefficients

/-! ### Transport of the duality maps along an isomorphism of the coefficients

For a bijective $`f` from $`N` to $`N'`, naturality in the coefficients makes the square formed by
$`\alpha_i` at the coefficients $`N` and $`N'`, postcomposition with $`f_*` on $`H^2(G, -)` and
precomposition with $`(f \circ -)_*` on the sources commute, and the two latter maps are bijections.
Hence $`\alpha_i` is injective, surjective or bijective at $`N` exactly when it is at $`N'`. This is
how a duality statement for a $`G`-module $`N`, read on a subgroup $`U \le G` through the restricted
action, is carried to the $`U`-module canonically attached to $`U`: for a character $`\chi` of $`G`,
from the twisted coefficients $`I(\chi)/p^i` restricted to $`U` to the twisted coefficients
$`I(\chi|_U)/p^i` of the restricted character. -/

section TransportInCoefficients

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N]
  {N' : Type uN'} [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
    [DistribMulAction G N'] [ContinuousSMul G N']
  {f : N →+[G] N'}

section DegreeTwo

variable [ContinuousMul G]

variable (f) in
/-- *The transport square of $`\alpha_2`*: postcomposing $`\alpha_2` at the coefficients {lean}`N`
with $`f_*` is precomposing $`\alpha_2` at the coefficients {lean}`N'` with $`(f \circ -)_*`, the
function form of {name}`explicitCoeff2_dualityMap2`. -/
theorem compHom_explicitCoeff2_comp_dualityMap2 :
    ⇑(AddMonoidHom.compHom (explicitCoeff2 G N f continuous_of_discreteTopology) :
        (H0 G (InternalHom G M N) →+ H2 G N) →+ H0 G (InternalHom G M N) →+ H2 G N') ∘
      ⇑(dualityMap2 G M N) =
    ⇑(AddMonoidHom.compHom' (explicitCoeff0 G (InternalHom G M N) (InternalHom.postcomp G f)) :
        (H0 G (InternalHom G M N') →+ H2 G N') →+ H0 G (InternalHom G M N) →+ H2 G N') ∘
      ⇑(dualityMap2 G M N') :=
  funext fun x => AddMonoidHom.ext fun b => by
    simp only [Function.comp_apply, AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.compHom'_apply_apply]
    exact explicitCoeff2_dualityMap2 f x b

variable (hf : Function.Bijective f)
include hf

/-- *Injectivity of $`\alpha_2` transports along an isomorphism of coefficients.* -/
theorem dualityMap2_injective_iff_of_bijective :
    Function.Injective (dualityMap2 G M N) ↔ Function.Injective (dualityMap2 G M N') := by
  have hv := AddMonoidHom.compHom_bijective (M := H0 G (InternalHom G M N))
    (explicitCoeff2_bijective G N hf)
  have hu := AddMonoidHom.compHom'_bijective (P := H2 G N')
    (explicitCoeff0_bijective G (InternalHom G M N) (InternalHom.postcomp_bijective (M := M) hf))
  rw [← hv.1.of_comp_iff (dualityMap2 G M N), compHom_explicitCoeff2_comp_dualityMap2 f,
    hu.1.of_comp_iff (dualityMap2 G M N')]

/-- *Surjectivity of $`\alpha_2` transports along an isomorphism of coefficients.* -/
theorem dualityMap2_surjective_iff_of_bijective :
    Function.Surjective (dualityMap2 G M N) ↔ Function.Surjective (dualityMap2 G M N') := by
  have hv := AddMonoidHom.compHom_bijective (M := H0 G (InternalHom G M N))
    (explicitCoeff2_bijective G N hf)
  have hu := AddMonoidHom.compHom'_bijective (P := H2 G N')
    (explicitCoeff0_bijective G (InternalHom G M N) (InternalHom.postcomp_bijective (M := M) hf))
  rw [← Function.Surjective.of_comp_iff' hv (dualityMap2 G M N),
    compHom_explicitCoeff2_comp_dualityMap2 f,
    Function.Surjective.of_comp_iff' hu (dualityMap2 G M N')]

/-- *Bijectivity of $`\alpha_2` transports along an isomorphism of coefficients.* -/
theorem dualityMap2_bijective_iff_of_bijective :
    Function.Bijective (dualityMap2 G M N) ↔ Function.Bijective (dualityMap2 G M N') :=
  and_congr (dualityMap2_injective_iff_of_bijective hf) (dualityMap2_surjective_iff_of_bijective hf)

end DegreeTwo

section DegreeZeroOne

variable [IsTopologicalGroup G] [Finite M]

variable (f) in
/-- *The transport square of $`\alpha_0`*: postcomposing $`\alpha_0` at the coefficients {lean}`N`
with $`f_*` is precomposing $`\alpha_0` at the coefficients {lean}`N'` with $`(f \circ -)_*`, the
function form of {name}`explicitCoeff2_dualityMap0`. -/
theorem compHom_explicitCoeff2_comp_dualityMap0 :
    ⇑(AddMonoidHom.compHom (explicitCoeff2 G N f continuous_of_discreteTopology) :
        (H2 G (InternalHom G M N) →+ H2 G N) →+ H2 G (InternalHom G M N) →+ H2 G N') ∘
      ⇑(dualityMap0 G M N) =
    ⇑(AddMonoidHom.compHom' (explicitCoeff2 G (InternalHom G M N) (InternalHom.postcomp G f)
        continuous_of_discreteTopology) :
        (H2 G (InternalHom G M N') →+ H2 G N') →+ H2 G (InternalHom G M N) →+ H2 G N') ∘
      ⇑(dualityMap0 G M N') :=
  funext fun x => AddMonoidHom.ext fun b => by
    simp only [Function.comp_apply, AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.compHom'_apply_apply]
    exact explicitCoeff2_dualityMap0 f x b

variable (f) in
/-- *The transport square of $`\alpha_1`*: postcomposing $`\alpha_1` at the coefficients {lean}`N`
with $`f_*` is precomposing $`\alpha_1` at the coefficients {lean}`N'` with $`(f \circ -)_*`, the
function form of {name}`explicitCoeff2_dualityMap1`. -/
theorem compHom_explicitCoeff2_comp_dualityMap1 :
    ⇑(AddMonoidHom.compHom (explicitCoeff2 G N f continuous_of_discreteTopology) :
        (H1 G (InternalHom G M N) →+ H2 G N) →+ H1 G (InternalHom G M N) →+ H2 G N') ∘
      ⇑(dualityMap1 G M N) =
    ⇑(AddMonoidHom.compHom' (explicitCoeff1 G (InternalHom G M N) (InternalHom.postcomp G f)
        continuous_of_discreteTopology) :
        (H1 G (InternalHom G M N') →+ H2 G N') →+ H1 G (InternalHom G M N) →+ H2 G N') ∘
      ⇑(dualityMap1 G M N') :=
  funext fun x => AddMonoidHom.ext fun b => by
    simp only [Function.comp_apply, AddMonoidHom.compHom_apply_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.compHom'_apply_apply]
    exact explicitCoeff2_dualityMap1 f x b

variable (hf : Function.Bijective f)
include hf

/-- *Injectivity of $`\alpha_0` transports along an isomorphism of coefficients.* -/
theorem dualityMap0_injective_iff_of_bijective :
    Function.Injective (dualityMap0 G M N) ↔ Function.Injective (dualityMap0 G M N') := by
  have hv := AddMonoidHom.compHom_bijective (M := H2 G (InternalHom G M N))
    (explicitCoeff2_bijective G N hf)
  have hu := AddMonoidHom.compHom'_bijective (P := H2 G N')
    (explicitCoeff2_bijective G (InternalHom G M N) (InternalHom.postcomp_bijective (M := M) hf))
  rw [← hv.1.of_comp_iff (dualityMap0 G M N), compHom_explicitCoeff2_comp_dualityMap0 f,
    hu.1.of_comp_iff (dualityMap0 G M N')]

/-- *Surjectivity of $`\alpha_0` transports along an isomorphism of coefficients.* -/
theorem dualityMap0_surjective_iff_of_bijective :
    Function.Surjective (dualityMap0 G M N) ↔ Function.Surjective (dualityMap0 G M N') := by
  have hv := AddMonoidHom.compHom_bijective (M := H2 G (InternalHom G M N))
    (explicitCoeff2_bijective G N hf)
  have hu := AddMonoidHom.compHom'_bijective (P := H2 G N')
    (explicitCoeff2_bijective G (InternalHom G M N) (InternalHom.postcomp_bijective (M := M) hf))
  rw [← Function.Surjective.of_comp_iff' hv (dualityMap0 G M N),
    compHom_explicitCoeff2_comp_dualityMap0 f,
    Function.Surjective.of_comp_iff' hu (dualityMap0 G M N')]

/-- *Bijectivity of $`\alpha_0` transports along an isomorphism of coefficients.* -/
theorem dualityMap0_bijective_iff_of_bijective :
    Function.Bijective (dualityMap0 G M N) ↔ Function.Bijective (dualityMap0 G M N') :=
  and_congr (dualityMap0_injective_iff_of_bijective hf) (dualityMap0_surjective_iff_of_bijective hf)

/-- *Injectivity of $`\alpha_1` transports along an isomorphism of coefficients.* -/
theorem dualityMap1_injective_iff_of_bijective :
    Function.Injective (dualityMap1 G M N) ↔ Function.Injective (dualityMap1 G M N') := by
  have hv := AddMonoidHom.compHom_bijective (M := H1 G (InternalHom G M N))
    (explicitCoeff2_bijective G N hf)
  have hu := AddMonoidHom.compHom'_bijective (P := H2 G N')
    (explicitCoeff1_bijective G (InternalHom G M N) (InternalHom.postcomp_bijective (M := M) hf))
  rw [← hv.1.of_comp_iff (dualityMap1 G M N), compHom_explicitCoeff2_comp_dualityMap1 f,
    hu.1.of_comp_iff (dualityMap1 G M N')]

/-- *Surjectivity of $`\alpha_1` transports along an isomorphism of coefficients.* -/
theorem dualityMap1_surjective_iff_of_bijective :
    Function.Surjective (dualityMap1 G M N) ↔ Function.Surjective (dualityMap1 G M N') := by
  have hv := AddMonoidHom.compHom_bijective (M := H1 G (InternalHom G M N))
    (explicitCoeff2_bijective G N hf)
  have hu := AddMonoidHom.compHom'_bijective (P := H2 G N')
    (explicitCoeff1_bijective G (InternalHom G M N) (InternalHom.postcomp_bijective (M := M) hf))
  rw [← Function.Surjective.of_comp_iff' hv (dualityMap1 G M N),
    compHom_explicitCoeff2_comp_dualityMap1 f,
    Function.Surjective.of_comp_iff' hu (dualityMap1 G M N')]

/-- *Bijectivity of $`\alpha_1` transports along an isomorphism of coefficients.* -/
theorem dualityMap1_bijective_iff_of_bijective :
    Function.Bijective (dualityMap1 G M N) ↔ Function.Bijective (dualityMap1 G M N') :=
  and_congr (dualityMap1_injective_iff_of_bijective hf) (dualityMap1_surjective_iff_of_bijective hf)

end DegreeZeroOne

end TransportInCoefficients

section Counting

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M] [Finite M]
  {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
  [ContinuousSMul G N] {n : ℕ} [NeZero n]

/-- *Bijectivity of $`\alpha_0` by counting.* Let {lean}`N ≃+ ZMod n` and
$`H^2(G, N) \simeq_{+} \operatorname{ZMod}(n)`, and let {lean}`M` be a finite discrete
{lean}`G`-module killed by {lean}`n`, with dual $`M' = \operatorname{InternalHom}(G, M, N)`. If
$`\alpha_0` is injective on {lean}`M` and $`\alpha_2` is injective on $`M'`, then
$`\alpha_0 : H^0(G, M) \to \operatorname{Hom}(H^2(G, M'), H^2(G, N))` is bijective: its target has
the order of $`H^2(G, M')`, which $`\alpha_2` embeds into
$`\operatorname{Hom}(H^0(G, M''), H^2(G, N))`, of the order of $`H^0(G, M'')`, and $`M'' \cong M` by
double duality. -/
theorem dualityMap0_bijective_of_injective_of_addEquiv_zmod (e : N ≃+ ZMod n)
    (e₂ : H2 G N ≃+ ZMod n) (hM : ∀ x : M, n • x = 0)
    (h₂ : Function.Injective (dualityMap2 G (InternalHom G M N) N))
    (h₀ : Function.Injective (dualityMap0 G M N)) : Function.Bijective (dualityMap0 G M N) := by
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  have hM' : ∀ φ : InternalHom G M N, n • φ = 0 := InternalHom.nsmul_eq_zero_of_domain hM
  have : Finite (H2 G N) := Finite.of_equiv _ e₂.symm.toEquiv
  have : Finite (H0 G (InternalHom G (InternalHom G M N) N) →+ H2 G N) := DFunLike.finite _
  have : Finite (H2 G (InternalHom G M N)) := Finite.of_injective _ h₂
  have : Finite (H2 G (InternalHom G M N) →+ H2 G N) := DFunLike.finite _
  refine h₀.bijective_of_nat_card_le ?_
  -- `|Hom(H²(M'), H²(N))| = |H²(M')| ≤ |Hom(H⁰(M''), H²(N))| = |H⁰(M'')| = |H⁰(M)|`
  rw [e₂.natCard_addMonoidHom_zmod (nsmul_H2_eq_zero (G := G) hM')]
  refine (Nat.card_le_card_of_injective _ h₂).trans_eq ?_
  rw [e₂.natCard_addMonoidHom_zmod fun v ↦ Subtype.ext (by
    simpa using InternalHom.nsmul_eq_zero_of_domain hM' v.val)]
  exact Nat.card_congr (Equiv.ofBijective _ (explicitCoeff0_bijective G M
    (InternalHom.eval_bijective_of_addEquiv_zmod e hM))).symm

/-- *Bijectivity of $`\alpha_1` by counting.* Let {lean}`N ≃+ ZMod n` and
$`H^2(G, N) \simeq_{+} \operatorname{ZMod}(n)`, and let {lean}`M` be a finite discrete
{lean}`G`-module killed by {lean}`n` whose dual $`M' = \operatorname{InternalHom}(G, M, N)` has
finite $`H^1(G, M')`. If $`\alpha_1` is injective on {lean}`M` and on $`M'`, then
$`\alpha_1 : H^1(G, M) \to \operatorname{Hom}(H^1(G, M'), H^2(G, N))` is bijective: its target has
the order of $`H^1(G, M')`, which $`\alpha_1` embeds into
$`\operatorname{Hom}(H^1(G, M''), H^2(G, N))`, of the order of $`H^1(G, M'')`, and $`M'' \cong M` by
double duality. -/
theorem dualityMap1_bijective_of_injective_of_addEquiv_zmod (e : N ≃+ ZMod n)
    (e₂ : H2 G N ≃+ ZMod n) (hM : ∀ x : M, n • x = 0) [Finite (H1 G (InternalHom G M N))]
    (h₁' : haveI : Finite N := Finite.of_equiv _ e.symm.toEquiv
      Function.Injective (dualityMap1 G (InternalHom G M N) N))
    (h₁ : Function.Injective (dualityMap1 G M N)) : Function.Bijective (dualityMap1 G M N) := by
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  have hM' : ∀ φ : InternalHom G M N, n • φ = 0 := InternalHom.nsmul_eq_zero_of_domain hM
  have hev := explicitCoeff1_bijective G M (InternalHom.eval_bijective_of_addEquiv_zmod e hM)
  have : Finite (H2 G N) := Finite.of_equiv _ e₂.symm.toEquiv
  have : Finite (H1 G (InternalHom G M N) →+ H2 G N) := DFunLike.finite _
  have : Finite (H1 G M) := Finite.of_injective _ h₁
  have : Finite (H1 G (InternalHom G (InternalHom G M N) N)) :=
    Finite.of_surjective _ hev.2
  have : Finite (H1 G (InternalHom G (InternalHom G M N) N) →+ H2 G N) := DFunLike.finite _
  refine h₁.bijective_of_nat_card_le ?_
  -- `|Hom(H¹(M'), H²(N))| = |H¹(M')| ≤ |Hom(H¹(M''), H²(N))| = |H¹(M'')| = |H¹(M)|`
  rw [e₂.natCard_addMonoidHom_zmod (nsmul_H1_eq_zero (G := G) hM')]
  refine (Nat.card_le_card_of_injective _ h₁').trans_eq ?_
  rw [e₂.natCard_addMonoidHom_zmod
    (nsmul_H1_eq_zero (InternalHom.nsmul_eq_zero_of_domain hM'))]
  exact (Nat.card_congr (Equiv.ofBijective _ hev)).symm

/-- *Bijectivity of $`\alpha_2` by counting.* Let {lean}`N ≃+ ZMod n` and
$`H^2(G, N) \simeq_{+} \operatorname{ZMod}(n)`, and let {lean}`M` be a finite discrete
{lean}`G`-module killed by {lean}`n`, with dual $`M' = \operatorname{InternalHom}(G, M, N)`. If
$`\alpha_2` is injective on {lean}`M` and $`\alpha_0` is injective on $`M'`, then
$`\alpha_2 : H^2(G, M) \to \operatorname{Hom}(H^0(G, M'), H^2(G, N))` is bijective: its target has
the order of $`H^0(G, M')`, which $`\alpha_0` embeds into
$`\operatorname{Hom}(H^2(G, M''), H^2(G, N))`, of the order of $`H^2(G, M'')`, and $`M'' \cong M` by
double duality. The hypothesis $`H^2(G, N) \simeq_{+} \operatorname{ZMod}(n)` is what makes
$`\operatorname{Hom}(-, H^2(G, N))` preserve the order of every finite group killed by {lean}`n`. -/
theorem dualityMap2_bijective_of_injective_of_addEquiv_zmod (e : N ≃+ ZMod n)
    (e₂ : H2 G N ≃+ ZMod n) (hM : ∀ x : M, n • x = 0)
    (h₀ : haveI : Finite N := Finite.of_equiv _ e.symm.toEquiv
      Function.Injective (dualityMap0 G (InternalHom G M N) N))
    (h₂ : Function.Injective (dualityMap2 G M N)) : Function.Bijective (dualityMap2 G M N) := by
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  have hM' : ∀ φ : InternalHom G M N, n • φ = 0 := InternalHom.nsmul_eq_zero_of_domain hM
  have hev := explicitCoeff2_bijective G M (InternalHom.eval_bijective_of_addEquiv_zmod e hM)
  have : Finite (H2 G N) := Finite.of_equiv _ e₂.symm.toEquiv
  have : Finite (H0 G (InternalHom G M N) →+ H2 G N) := DFunLike.finite _
  have : Finite (H2 G M) := Finite.of_injective _ h₂
  have : Finite (H2 G (InternalHom G (InternalHom G M N) N)) :=
    Finite.of_surjective _ hev.2
  have : Finite (H2 G (InternalHom G (InternalHom G M N) N) →+ H2 G N) := DFunLike.finite _
  refine h₂.bijective_of_nat_card_le ?_
  -- `|Hom(H⁰(M'), H²(N))| = |H⁰(M')| ≤ |Hom(H²(M''), H²(N))| = |H²(M'')| = |H²(M)|`
  rw [e₂.natCard_addMonoidHom_zmod fun v ↦ Subtype.ext (by simpa using hM' v)]
  refine (Nat.card_le_card_of_injective _ h₀).trans_eq ?_
  rw [e₂.natCard_addMonoidHom_zmod
    (nsmul_H2_eq_zero (InternalHom.nsmul_eq_zero_of_domain hM'))]
  exact (Nat.card_congr (Equiv.ofBijective _ hev)).symm

end Counting

section SubsingletonGroup

/-- *Euler characteristic for a trivial group*: for a {lean}`G`-module {lean}`M` killed by
$`n \ne 0` and {lean}`N ≃+ ZMod n`,
$`|M|^2 \cdot |H^1(G, M)| = |H^0(G, M)| \cdot |H^0(G, \operatorname{InternalHom}(G, M, N))|`
($`0 = 0` when {lean}`M` is infinite). -/
theorem natCard_sq_mul_natCard_H1_of_subsingleton {G : Type uG} [Group G] [TopologicalSpace G]
    [Subsingleton G] {M : Type uM} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {N : Type uN} [AddCommGroup N]
    [DistribMulAction G N] {n : ℕ} [NeZero n] (e : N ≃+ ZMod n) (hM : ∀ m : M, n • m = 0) :
    Nat.card M ^ 2 * Nat.card (H1 G M) =
      Nat.card (H0 G M) * Nat.card (H0 G (InternalHom G M N)) := by
  have h1 : Nat.card (H1 G M) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨subsingleton_H1_of_subsingleton G M, ⟨0⟩⟩
  have hH0M : H0 G M = ⊤ :=
    H0_eq_top_of_smul_eq_self fun g m => by rw [Subsingleton.elim g 1, one_smul]
  have hH0M' : H0 G (InternalHom G M N) = ⊤ :=
    H0_eq_top_of_smul_eq_self fun g φ => by rw [Subsingleton.elim g 1, one_smul]
  rw [h1, mul_one, sq, hH0M, hH0M', Nat.card_congr (AddSubgroup.topEquiv (G := M)).toEquiv,
    Nat.card_congr (AddSubgroup.topEquiv (G := InternalHom G M N)).toEquiv,
    InternalHom.natCard_of_addEquiv_zmod e hM]

/-- *Postcomposing {name}`dualityMap1` with any homomorphism out of $`H^2(G, N)` is bijective* when
{lean}`G` is a subsingleton, for a finite discrete {lean}`G`-module {lean}`M` and discrete
{lean}`N`. -/
theorem compHom_comp_dualityMap1_bijective_of_subsingleton {G : Type uG} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G] {M : Type uM} [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
    [Finite M] {N : Type uN} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction G N] [ContinuousSMul G N] {P : Type*} [AddCommMonoid P]
    (ι : H2 G N →+ P) :
    Function.Bijective
      ((AddMonoidHom.compHom ι :
          (H1 G (InternalHom G M N) →+ H2 G N) →+ (H1 G (InternalHom G M N) →+ P)).comp
        (dualityMap1 G M N)) := by
  have := subsingleton_H1_of_subsingleton G M
  have := subsingleton_H1_of_subsingleton G (InternalHom G M N)
  exact ⟨fun x y _ => Subsingleton.elim x y,
    fun _ => ⟨0, AddMonoidHom.ext fun b => by simp [Subsingleton.elim b 0]⟩⟩

/-- *Degree-one evaluation duality for a trivial group*, for a finite discrete {lean}`G`-module
{lean}`M` and discrete {lean}`N`. -/
theorem dualityMap1_bijective_of_subsingleton {G : Type uG} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Subsingleton G] {M : Type uM} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] [Finite M] {N : Type uN}
    [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [DistribMulAction G N]
    [ContinuousSMul G N] : Function.Bijective (dualityMap1 G M N) := by
  convert compHom_comp_dualityMap1_bijective_of_subsingleton (M := M)
    (AddMonoidHom.id (H2 G N)) using 1
  ext a b
  simp

end SubsingletonGroup

end TauCeti.ContCohomology
