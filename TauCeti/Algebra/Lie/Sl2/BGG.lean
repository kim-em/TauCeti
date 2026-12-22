/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.HighestWeight.Presentation
public import TauCeti.Algebra.Lie.HighestWeight.Verma.BGG
public import TauCeti.Algebra.Lie.Sl2.DiagonalCartan
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bernstein–Gelfand–Gelfand resolution for $`sl_2`

Let $`L = \operatorname{sl}(\operatorname{Fin}(2), K)` over a field of characteristic zero, with the
diagonal Cartan subalgebra and the base {name}`TauCeti.slTwoPositiveBase` applied to $`K`, which
selects $`e = E_{01}` as positive; weights are read in the coordinate $`t = \lambda(h)` through
{name}`TauCeti.slTwoWeight`. The Weyl group is $`\{1, s\}`, and the dot action of $`s` is
$`t \mapsto s(t + 1) - 1 = -t - 2`
({name (scope := "TauCeti.Algebra.Lie.Sl2.Center")}`TauCeti.dotAction_ofIdx_slTwoWeight`).

For a natural number $`n`, the Bernstein–Gelfand–Gelfand resolution of the irreducible module
$`L(n)`, of dimension $`n + 1`
({name (scope := "TauCeti.Algebra.Lie.Sl2.HighestWeight")}`TauCeti.finrank_irreducibleQuotient_slTwoWeight`),
is the short exact sequence

$`0 \to M(-n - 2) \to M(n) \to L(n) \to 0`,

whose first map is the embedding $`M(s \cdot n) \hookrightarrow M(n)` of
{name}`TauCeti.simpleRootVermaHom` carrying the canonical generator to $`f^{n+1} \cdot v_n`, for
$`f = E_{10}`, and whose second map is the projection carrying the canonical generator to a highest
weight vector. For $`n = 1` it is the resolution $`0 \to M(-3) \to M(1) \to V_1 \to 0` of the
two-dimensional representation, the first map carrying the generator to $`f^2 \cdot v_1`.

The same sequence is the augmented Bernstein–Gelfand–Gelfand complex of $`L(1)`, the complex
{name}`TauCeti.IsDominantIntegral.bggComplex` followed by the augmentation
{name}`TauCeti.IsDominantIntegral.bggAugmentation`: its terms are indexed by the Weyl group
$`\{1, s\}`, and its differential carries the generator of $`M(s\cdot1) = M(-3)` to an element that
the chosen embedding of $`M(1\cdot1)` in $`M(1)` carries to a nonzero multiple of $`f^2 \cdot v_1`.
With the linear action $`s(1) = -1` in place of the dot action there is no such sequence: over a
field of characteristic zero every homomorphism $`M(-1) \to M(1)` is zero
({name (scope := "TauCeti.Algebra.Lie.Sl2.Center")}`TauCeti.subsingleton_vermaModuleHom_slTwo_of_ne`,
since $`-1` is neither $`1` nor $`-1 - 2 = -3`).

## Main results

* {forward}`TauCeti.injective_simpleRootVermaHom_slTwo`: the embedding
  $`M(-n - 2) \hookrightarrow M(n)`.
* {forward}`TauCeti.exact_simpleRootVermaHom_slTwo`: *the exactness of
  $`M(-n - 2) \to M(n) \to L(n)`*.
* {forward}`TauCeti.exists_dotHom_bggDifferential_slTwo_one_eq_smul`: the differential of the BGG
  complex of $`L(1)` on the generator of $`M(-3)`.

## References

* J. E. Humphreys, _Representations of Semisimple Lie Algebras in the BGG Category $`O`_, GSM 94,
  §§6.1–6.3.
-/

public section

open LieAlgebra LieModule

namespace TauCeti

variable {K : Type*} [Field K] [CharZero K]

variable (K) in
/-- *The Verma embedding $`M(-n - 2) \hookrightarrow M(n)` for $`sl_2`*: the map
$`M(s \cdot n) \to M(n)` carrying the canonical generator to $`f^{n+1} \cdot v_n`, for
$`f = E_{10}`, is injective. Its domain is the Verma module of weight $`s \cdot n = -n - 2`
({name (scope := "TauCeti.Algebra.Lie.Sl2.Center")}`TauCeti.dotAction_ofIdx_slTwoWeight`). -/
theorem injective_simpleRootVermaHom_slTwo (n : ℕ) :
    Function.Injective (simpleRootVermaHom (lam := slTwoWeight (n : K)) (n := n)
      slTwoRootIndex_mem_support (by simp) (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K))
      (by simpa only [Weight.coe_neg, coe_slTwoRootIndex] using
        single_one_zero_mem_rootSpace_neg_slTwoRoot (1 : K))) :=
  injective_simpleRootVermaHom _ _ _ _ (isSl2Triple_single (zero_ne_one' (Fin 2))).f_ne_zero

variable (K) in
/-- *The Bernstein–Gelfand–Gelfand resolution of $`L(n)` for $`sl_2`.* The image of the embedding
$`M(-n - 2) \hookrightarrow M(n)`, which carries the canonical generator to $`f^{n+1} \cdot v_n` for
$`f = E_{10}`, is the kernel of the projection $`M(n) \to L(n)`. With
{name}`TauCeti.injective_simpleRootVermaHom_slTwo` and
{name}`TauCeti.irreducibleQuotientMk_surjective`, the sequence
$`0 \to M(-n - 2) \to M(n) \to L(n) \to 0` is exact; for $`n = 1` it is
$`0 \to M(-3) \to M(1) \to V_1 \to 0`. -/
theorem exact_simpleRootVermaHom_slTwo (n : ℕ) :
    Function.Exact (simpleRootVermaHom (lam := slTwoWeight (n : K)) (n := n)
        slTwoRootIndex_mem_support (by simp)
        (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K))
        (by simpa only [Weight.coe_neg, coe_slTwoRootIndex] using
          single_one_zero_mem_rootSpace_neg_slTwoRoot (1 : K)))
      (irreducibleQuotientMk (slTwoPositiveBase K) (slTwoWeight (n : K))) :=
  exact_simpleRootVermaHom_irreducibleQuotientMk _
    (fun _ hj ↦ Finset.mem_singleton.mp (slTwoPositiveBase_support (K := K) ▸ hj)) _ _
    (isSl2Triple_single (zero_ne_one' (Fin 2))).f_ne_zero

/-! ### The BGG complex of $`L(1)` -/

variable (K) in
/-- *The BGG differential of $`L(1)` for $`sl_2`.* The Weyl group is $`\{1, s\}`
({name}`CoxeterSystem.univ_eq_pair_of_unique_index`), and the dot action sends $`1` to
$`s\cdot1 = s(1 + 1) - 1 = -3`
({name (scope := "TauCeti.Algebra.Lie.Sl2.Center")}`TauCeti.dotAction_ofIdx_slTwoWeight`). For any
signs, the BGG differential sends the generator of $`M(s\cdot1)` to an element of $`M(1\cdot1)` that
the chosen embedding in $`M(1)` carries to a nonzero multiple of $`f^2 \cdot v_1`, for
$`f = E_{10}`. So the augmented BGG complex is $`0 \to M(-3) \to M(1) \to L(1) \to 0`, which is
exact by {name}`TauCeti.IsDominantIntegral.injective_bggDifferential_zero_of_subsingleton`,
{name}`TauCeti.IsDominantIntegral.exact_bggComplex_d_bggAugmentation` and
{name}`TauCeti.IsDominantIntegral.surjective_bggAugmentation`. -/
theorem exists_dotHom_bggDifferential_slTwo_one_eq_smul
    [DecidableEq (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup]
    (ε : (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup →
      (IsKilling.rootSystem (slTwoDiagonalCartan K)).weylGroup → ℤˣ) :
    ∃ c : K, c ≠ 0 ∧ VermaModule.dotHom (slTwoPositiveBase K) (slTwoWeight 1) 1
      (DirectSum.component (_root_.UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)) _ _
        ⟨1, CoxeterSystem.length_one _⟩ (bggDifferential (slTwoPositiveBase K) (slTwoWeight 1) ε 0
          (DirectSum.lof (_root_.UniversalEnvelopingAlgebra K (SpecialLinear.sl (Fin 2) K)) _ _
            ⟨RootPairing.weylGroup.ofIdx _ (slTwoRootIndex K),
              length_weylCoxeterSystem_ofIdx _ _ slTwoRootIndex_mem_support⟩
            (vermaGenerator (slTwoPositiveBase K) _)))) =
      c • ((toEnd K (SpecialLinear.sl (Fin 2) K)
        (VermaModule (slTwoPositiveBase K) (slTwoWeight 1))
          (SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : K))) ^ 2)
        (vermaGenerator (slTwoPositiveBase K) (slTwoWeight 1)) := by
  obtain ⟨c, hc, h⟩ := exists_dotHom_component_bggDifferential_zero_lof_eq_smul
    (lam := slTwoWeight (1 : K)) slTwoRootIndex_mem_support (n := 1) (by simp)
    (by simpa only [Weight.coe_neg, coe_slTwoRootIndex] using
      single_one_zero_mem_rootSpace_neg_slTwoRoot (1 : K))
    (isSl2Triple_single (zero_ne_one' (Fin 2))).f_ne_zero ε
  exact ⟨c, hc, by rw [h, simpleRootVermaHom_apply_vermaGenerator]⟩

end TauCeti
