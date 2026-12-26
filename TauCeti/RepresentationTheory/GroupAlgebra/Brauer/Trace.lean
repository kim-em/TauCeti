/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Projection
public import TauCeti.GroupTheory.PGroup.FixedPointSum
public import TauCeti.GroupTheory.Subgroup.FixedCoset
import scripts.DocRoles

set_option doc.verso true

/-!
# The Brauer projection of a relative trace

Let $`P` be a $`p`-subgroup of a finite group $`G`, $`R` a commutative semiring of characteristic
$`p` and $`P \le H \le G`. For $`a \in R[G]^P`, the Brauer projection of the relative trace
$`\operatorname{Tr}_P^H(a)` only sees the part of the trace over the normalizer:
$`\operatorname{Br}_P(\operatorname{Tr}_P^H(a)) = \operatorname{Br}_P(\operatorname{Tr}_P^{N_H(P)}(a))`,
where $`N_H(P) = H \cap N_G(P)` ({forward}`TauCeti.brauerProjection_relTrace_eq_inf_normalizer`).
For $`H = G` this is the step of Brauer's first main theorem that compares traces in $`R[G]` and in
$`R[N_G(P)]`.

The proof is a fixed-point count. The coefficient of $`\operatorname{Tr}_P^H(a)` at $`c \in C_G(P)`
is $`\sum_{hP \in H/P} a(h^{-1} c h)`. Since $`c` centralizes $`P`, the summand is constant on the
orbits of $`P` acting on $`H/P` by left multiplication, so in characteristic $`p` the sum is the sum
over the fixed points ({name}`IsPGroup.sum_eq_sum_fixedPoints`). A coset $`hP` is fixed by $`P`
exactly when $`h` normalizes $`P`, so the fixed points are the cosets $`N_H(P)/P`
({name}`Subgroup.range_quotientSubgroupOfEmbeddingOfLE_inf_normalizer`), and the sum is the
coefficient of $`\operatorname{Tr}_P^{N_H(P)}(a)` at $`c`.

## Main results

* {forward}`TauCeti.brauerProjection_relTrace_eq_inf_normalizer`:
  $`\operatorname{Br}_P(\operatorname{Tr}_P^H(a)) = \operatorname{Br}_P(\operatorname{Tr}_P^{N_H(P)}(a))`.
* {forward}`TauCeti.brauerProjection_relTrace_top_eq_normalizer`: the case $`H = G`.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, proof of Theorem 12.6.4, p. 250.
* A. Martínez, _Modular representation theory of finite groups_, proof of Theorem 4.10, p. 27.
-/

public section

namespace TauCeti

open MonoidAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

variable [Finite G] {p : ℕ} [Fact p.Prime] [CharP R p] {P H : Subgroup G}

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The coefficient of $`\operatorname{Tr}_P^H(a)` at $`c \in C_G(P)` is that of
$`\operatorname{Tr}_P^{N_H(P)}(a)`, for a {lean}`p`-subgroup $`P \le H` in characteristic {lean}`p`.
-/
theorem coeff_relTrace_eq_inf_normalizer_of_mem_centralizer (hP : IsPGroup p P) (hPH : P ≤ H)
    (a : conjInvariants R P) {c : G} (hc : c ∈ Subgroup.centralizer (P : Set G)) :
    (relTrace R P H a : MonoidAlgebra R G).coeff c =
      (relTrace R P (H ⊓ Subgroup.normalizer (P : Set G)) a : MonoidAlgebra R G).coeff c := by
  classical
  -- The summand `a(k⁻¹ c k)` of `coeff_relTrace`, as a function of the coset `kP`.
  let f (K : Subgroup G) (q : K ⧸ P.subgroupOf K) : R :=
    (a : MonoidAlgebra R G).coeff ((q.out : G)⁻¹ * c * q.out)
  have hf (K : Subgroup G) (k : K) :
      f K k = (a : MonoidAlgebra R G).coeff ((k : G)⁻¹ * c * k) :=
    coeff_inv_mul_mul_eq_of_inv_mul_mem a c <| Subgroup.mem_subgroupOf.1 <|
      QuotientGroup.eq.1 (QuotientGroup.out_eq' (k : K ⧸ P.subgroupOf K))
  rw [coeff_relTrace, coeff_relTrace]
  -- `P` acts on `H/P` by left multiplication, and the summand is invariant since `c ∈ C_G(P)`.
  have hinv (u : P.subgroupOf H) (q : H ⧸ P.subgroupOf H) : f H (u • q) = f H q := by
    induction q using QuotientGroup.induction_on with
    | H h =>
      have hcu : Commute c ((u : H) : G) :=
        (Subgroup.mem_centralizer_iff.1 hc _ (Subgroup.mem_subgroupOf.1 u.property)).symm
      simp only [Subgroup.smul_def, MulAction.Quotient.smul_mk, smul_eq_mul, hf, Subgroup.coe_mul,
        mul_inv_rev, mul_assoc, hcu.left_comm, inv_mul_cancel_left]
  rw [(hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPH).symm).sum_eq_sum_fixedPoints (f H) hinv]
  -- The fixed cosets are those of `N_H(P)`.
  have hfix : Finset.univ.filter (· ∈ MulAction.fixedPoints (P.subgroupOf H) (H ⧸ P.subgroupOf H)) =
      Finset.univ.map (Subgroup.quotientSubgroupOfEmbeddingOfLE P
        (inf_le_left : H ⊓ Subgroup.normalizer (P : Set G) ≤ H)) := by
    ext q
    simp [← Subgroup.range_quotientSubgroupOfEmbeddingOfLE_inf_normalizer hPH]
  rw [hfix, Finset.sum_map]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H n =>
    rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, hf, Subgroup.coe_inclusion]
    exact (hf _ n).symm

/-- *The Brauer projection of a relative trace only sees the normalizer.* For a {lean}`p`-subgroup
$`P \le H` of a finite group {lean}`G`, {lean}`R` of characteristic {lean}`p` and $`a \in R[G]^P`,
$`\operatorname{Br}_P(\operatorname{Tr}_P^H(a)) = \operatorname{Br}_P(\operatorname{Tr}_P^{N_H(P)}(a))`
with $`N_H(P) = H \cap N_G(P)`. -/
theorem brauerProjection_relTrace_eq_inf_normalizer (hP : IsPGroup p P) (hPH : P ≤ H)
    (a : conjInvariants R P) :
    brauerProjection P (relTrace R P H a : MonoidAlgebra R G) =
      brauerProjection P
        (relTrace R P (H ⊓ Subgroup.normalizer (P : Set G)) a : MonoidAlgebra R G) := by
  ext c
  rw [coeff_brauerProjection, coeff_brauerProjection,
    coeff_relTrace_eq_inf_normalizer_of_mem_centralizer hP hPH a c.property]

/-- *The Brauer projection of a trace from {lean}`P` to {lean}`G`.* For a {lean}`p`-subgroup
{lean}`P` of a finite group {lean}`G`, {lean}`R` of characteristic {lean}`p` and $`a \in R[G]^P`,
$`\operatorname{Br}_P(\operatorname{Tr}_P^G(a)) = \operatorname{Br}_P(\operatorname{Tr}_P^{N_G(P)}(a))`.
-/
theorem brauerProjection_relTrace_top_eq_normalizer (hP : IsPGroup p P)
    (a : conjInvariants R P) :
    brauerProjection P (relTrace R P ⊤ a : MonoidAlgebra R G) =
      brauerProjection P
        (relTrace R P (Subgroup.normalizer (P : Set G)) a : MonoidAlgebra R G) := by
  rw [brauerProjection_relTrace_eq_inf_normalizer hP le_top a, coe_relTrace_of_eq (top_inf_eq _)]

end TauCeti
