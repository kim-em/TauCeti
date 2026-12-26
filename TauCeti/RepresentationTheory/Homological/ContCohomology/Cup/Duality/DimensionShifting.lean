/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.Injective
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.FiniteIndex
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Quotient
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.FourLemma
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate's duality maps through a normal subgroup of finite index, by dimension shifting

Let $`G` be a compact topological group, $`V` a normal subgroup of finite index, and $`N` a discrete
$`G`-module with $`N \simeq_{+} \operatorname{ZMod}(n)` and
$`H^2(G, N) \simeq_{+} \operatorname{ZMod}(n)`, on which $`V` acts trivially. For a finite discrete
$`G`-module $`M` write $`M' = \operatorname{InternalHom}(G, M, N)` for its dual and
$`\alpha_i : H^i(G, M) \to \operatorname{Hom}(H^{2-i}(G, M'), H^2(G, N))`, $`i = 0, 1, 2`, for
Tate's duality maps ({name}`TauCeti.ContCohomology.dualityMap0`,
{forward_lean (ns := TauCeti.ContCohomology)}`dualityMap1`,
{forward_lean (ns := TauCeti.ContCohomology)}`dualityMap2`).

This file proves that *Tate's duality on the coinduced modules gives Tate's duality on every finite
module killed by $`n` on which $`V` acts trivially*
({forward}`TauCeti.ContCohomology.dualityMap0_bijective_of_bijective_discreteCoind`,
{forward (full := TauCeti.ContCohomology.dualityMap1_bijective_of_injective_discreteCoind)}`dualityMap1_bijective_of_injective_discreteCoind`,
{forward (full := TauCeti.ContCohomology.dualityMap2_bijective_of_bijective_discreteCoind)}`dualityMap2_bijective_of_bijective_discreteCoind`):
if $`\alpha_0`, $`\alpha_1` are bijective and $`\alpha_2` is injective on
$`\operatorname{Coind}_V^G A` for every such $`A`, then $`\alpha_0` and $`\alpha_2` are bijective on
every such $`A`; and if $`\alpha_0` is bijective and $`\alpha_1` injective on
$`\operatorname{Coind}_V^G A` for every such $`A`, then so is $`\alpha_1` on every such $`A` once
$`H^1(G, A')` is finite. Over a local field $`K`, with $`V = G_L` for a finite Galois extension
$`L/K` containing the $`n`-th roots of unity and $`N = \mu_n`, this is the step of local Tate
duality that passes from the coinduced modules, whose duality is that of $`G_L` by Shapiro's lemma,
to all finite Galois modules killed by $`n` that become trivial over $`L`.

The class $`\mathcal{C}` of finite discrete $`G`-modules killed by $`n` on which $`V` acts trivially
is closed under the two operations the argument needs: the cokernel
$`\operatorname{Coind}_V^G A / A` of the unit of coinduction
({name}`TauCeti.ContCohomology.CoindQuotient.smul_eq_self_of_forall_smul_eq_self`, using normality
of $`V`), and the dual $`A'`, since $`V` acts trivially on $`N`. The argument runs in two passes
over $`\mathcal{C}`, along the short exact sequence
$`0 \to A \to \operatorname{Coind}_V^G A \to C \to 0` of the unit
({name}`TauCeti.ContCohomology.coindShortExact`), whose dual sequence exists for all coefficients
({name}`TauCeti.ContCohomology.precomp_coindShortExact_inclDistribMulActionHom_surjective`).

* *Injectivity, degree by degree.* $`\alpha_0` is injective on $`A` because it is on
  $`\operatorname{Coind}_V^G A` and $`H^0` is left exact
  ({name}`TauCeti.ContCohomology.dualityMap0_injective_of_injective`). Injectivity of $`\alpha_i` on
  the cokernel $`C`, which lies in $`\mathcal{C}`, then gives injectivity of $`\alpha_{i+1}` on $`A`
  by the four lemma along the ladder of the sequence
  ({name}`TauCeti.ContCohomology.DiscreteShortExact.dualityMap1_injective_left`,
  {name (full := TauCeti.ContCohomology.DiscreteShortExact.dualityMap2_injective_left)}`DiscreteShortExact.dualityMap2_injective_left`);
  the Baer hypothesis on $`H^2(G, N)` holds since $`\mathbb{Z}/n\mathbb{Z}` is self-injective.
* *Bijectivity, by counting.* On $`A \in \mathcal{C}` with dual $`A' \in \mathcal{C}`, injectivity
  of $`\alpha_i` on $`A` and of $`\alpha_{2-i}` on $`A'` forces $`|H^i(G, A)| = |H^{2-i}(G, A')|`,
  so that $`\alpha_i` is bijective
  ({name}`TauCeti.ContCohomology.dualityMap0_bijective_of_injective_of_addEquiv_zmod` and its
  companions). Finiteness of $`H^1(G, A')` is the one input of the count not supplied by the
  argument itself: $`H^0` is a subgroup of a finite module, and $`H^2(G, A')` embeds by $`\alpha_2`
  into the finite group $`\operatorname{Hom}(H^0(G, A''), H^2(G, N))`.

## Main results

* {forward}`TauCeti.ContCohomology.dualityMap0_bijective_of_bijective_discreteCoind`,
  {forward (full := TauCeti.ContCohomology.dualityMap1_bijective_of_injective_discreteCoind)}`dualityMap1_bijective_of_injective_discreteCoind`
  and
  {forward (full := TauCeti.ContCohomology.dualityMap2_bijective_of_bijective_discreteCoind)}`dualityMap2_bijective_of_bijective_discreteCoind`:
  Tate's duality on the finite modules killed by $`n` on which $`V` acts trivially, from Tate's
  duality on their coinduced modules (in degree $`1`, only $`\alpha_0` bijective and $`\alpha_1`
  injective there, together with the finiteness of $`H^1` of the dual).

## References

* J.-P. Serre, _Galois Cohomology_, Ch. II, §5.2, proof of Theorem 2.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (7.2.6).
-/

public section

namespace TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {V : Subgroup G} [V.Normal] [V.FiniteIndex]
  {N : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
  [DistribMulAction G N] [ContinuousSMul G N] {n : ℕ} [NeZero n]

section

variable (e : N ≃+ ZMod n) (e₂ : H2 G N ≃+ ZMod n) (hN : ∀ v ∈ V, ∀ y : N, v • y = y)
  (hcoind₁ : ∀ (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A], (∀ a : A, n • a = 0) →
    (∀ v ∈ V, ∀ a : A, v • a = a) →
    Function.Bijective (dualityMap0 G (DiscreteCoind G V A) N) ∧
      Function.Injective (dualityMap1 G (DiscreteCoind G V A) N))
  (hcoind : ∀ (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A], (∀ a : A, n • a = 0) →
    (∀ v ∈ V, ∀ a : A, v • a = a) →
    Function.Bijective (dualityMap0 G (DiscreteCoind G V A) N) ∧
      Function.Bijective (dualityMap1 G (DiscreteCoind G V A) N) ∧
        Function.Injective (dualityMap2 G (DiscreteCoind G V A) N))
  (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] [Finite A] (hA : ∀ a : A, n • a = 0)
  (hAV : ∀ v ∈ V, ∀ a : A, v • a = a)

omit [CompactSpace G] [V.FiniteIndex] [NeZero n] [Finite A] in
include hA hAV in
/-- The class of finite modules killed by {lean}`n` on which {lean}`V` acts trivially is closed
under the cokernel $`\operatorname{Coind}_V^G A / A` of the unit of coinduction. -/
private theorem nsmul_eq_zero_and_smul_eq_self_coindQuotient :
    (∀ c : CoindQuotient G V A, n • c = 0) ∧ ∀ v ∈ V, ∀ c : CoindQuotient G V A, v • c = c :=
  ⟨(coindShortExact G V A).nsmul_eq_zero_right (DiscreteCoind.nsmul_eq_zero hA),
    fun _ hv ↦ CoindQuotient.smul_eq_self_of_forall_smul_eq_self (fun u a ↦ hAV u u.property a) hv⟩

include e₂ hcoind₁ hA hAV in
/-- Injectivity of $`\alpha_0` and $`\alpha_1`, which needs only $`\alpha_0` bijective and
$`\alpha_1` injective on the coinduced modules; the proof runs over the whole class of finite
modules killed by {lean}`n` on which {lean}`V` acts trivially, since the cokernel of the unit is
used. -/
private theorem dualityMap_injective_le_one_of_injective_discreteCoind :
    Function.Injective (dualityMap0 G A N) ∧ Function.Injective (dualityMap1 G A N) := by
  obtain ⟨_, hH2⟩ := Module.Baer.exists_module_of_addEquiv_zmod e₂
  -- injectivity of `α₀` on `𝒞`, from `A ↪ Coind_V^G A`
  have h₀ : ∀ (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A] [Finite A], (∀ a : A, n • a = 0) →
      (∀ v ∈ V, ∀ a : A, v • a = a) → Function.Injective (dualityMap0 G A N) :=
    fun A _ _ _ _ _ _ hA hAV ↦
      dualityMap0_injective_of_injective DiscreteCoind.unit_injective (hcoind₁ A hA hAV).1.1
  -- injectivity of `α₁` on `A`, by the four lemma along `0 → A → Coind_V^G A → C → 0`
  exact ⟨h₀ A hA hAV,
    (coindShortExact G V A).dualityMap1_injective_left
      (precomp_coindShortExact_inclDistribMulActionHom_surjective G V A)
      (DiscreteCoind.nsmul_eq_zero hA) hH2 (hcoind₁ A hA hAV).1.2
      (h₀ _ (nsmul_eq_zero_and_smul_eq_self_coindQuotient A hA hAV).1
        (nsmul_eq_zero_and_smul_eq_self_coindQuotient A hA hAV).2) (hcoind₁ A hA hAV).2⟩

include e₂ hcoind hA hAV in
/-- Injectivity of the three duality maps at once. -/
private theorem dualityMap_injective_of_bijective_discreteCoind :
    Function.Injective (dualityMap0 G A N) ∧ Function.Injective (dualityMap1 G A N) ∧
      Function.Injective (dualityMap2 G A N) := by
  obtain ⟨_, hH2⟩ := Module.Baer.exists_module_of_addEquiv_zmod e₂
  have hcoind₁ := fun (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A] [Finite A] (hA : ∀ a : A, n • a = 0)
      (hAV : ∀ v ∈ V, ∀ a : A, v • a = a) ↦
    And.intro (hcoind A hA hAV).1 (hcoind A hA hAV).2.1.1
  -- injectivity of `α₂` on `A`, by the four lemma along `0 → A → Coind_V^G A → C → 0`
  exact ⟨(dualityMap_injective_le_one_of_injective_discreteCoind e₂ hcoind₁ A hA hAV).1,
    (dualityMap_injective_le_one_of_injective_discreteCoind e₂ hcoind₁ A hA hAV).2,
    (coindShortExact G V A).dualityMap2_injective_left
      (precomp_coindShortExact_inclDistribMulActionHom_surjective G V A)
      (DiscreteCoind.nsmul_eq_zero hA) hH2 (hcoind A hA hAV).2.1.2
      (dualityMap_injective_le_one_of_injective_discreteCoind e₂ hcoind₁ _
        (nsmul_eq_zero_and_smul_eq_self_coindQuotient A hA hAV).1
        (nsmul_eq_zero_and_smul_eq_self_coindQuotient A hA hAV).2).2
      (hcoind A hA hAV).2.2⟩

include e₂ hN hcoind hA hAV in
/-- Injectivity of the three duality maps on the dual $`A' =` {lean}`InternalHom G A N`, which lies
in the same class as {lean}`A` since {lean}`V` acts trivially on {lean}`N`. -/
private theorem dualityMap_injective_internalHom_of_bijective_discreteCoind [Finite N] :
    Function.Injective (dualityMap0 G (InternalHom G A N) N) ∧
      Function.Injective (dualityMap1 G (InternalHom G A N) N) ∧
        Function.Injective (dualityMap2 G (InternalHom G A N) N) :=
  dualityMap_injective_of_bijective_discreteCoind e₂ hcoind _
    (InternalHom.nsmul_eq_zero_of_domain hA)
    fun v hv φ ↦ InternalHom.smul_eq_self_iff.2 fun a ↦ by rw [hAV v hv, hN v hv]

include e e₂ hN hA hAV

include hcoind in
/-- *Tate's duality map $`\alpha_0` through a normal subgroup of finite index.* Let {lean}`G` be a
compact group, {lean}`V` a normal subgroup of finite index, and {lean}`N` a discrete
{lean}`G`-module on which {lean}`V` acts trivially, with {lean}`N ≃+ ZMod n` and
$`H^2(G, N) \simeq_{+} \operatorname{ZMod}(n)`. Suppose that for every finite discrete
{lean}`G`-module {lean}`A` killed by {lean}`n` on which {lean}`V` acts trivially, Tate's duality
maps $`\alpha_0`, $`\alpha_1` are bijective and $`\alpha_2` is injective on the coinduced module
$`\operatorname{Coind}_V^G A`. Then
$`\alpha_0 : H^0(G, A) \to \operatorname{Hom}(H^2(G, A'), H^2(G, N))` is bijective on every such
{lean}`A`. -/
theorem dualityMap0_bijective_of_bijective_discreteCoind :
    Function.Bijective (dualityMap0 G A N) := by
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  exact dualityMap0_bijective_of_injective_of_addEquiv_zmod e e₂ hA
    (dualityMap_injective_internalHom_of_bijective_discreteCoind e₂ hN hcoind A hA hAV).2.2
    (dualityMap_injective_of_bijective_discreteCoind e₂ hcoind A hA hAV).1

include hcoind₁ in
/-- *Tate's duality map $`\alpha_1` through a normal subgroup of finite index.* With {lean}`G`,
{lean}`V`, {lean}`N` as in
{name}`TauCeti.ContCohomology.dualityMap0_bijective_of_bijective_discreteCoind`, suppose that for
every finite discrete {lean}`G`-module {lean}`A` killed by {lean}`n` on which {lean}`V` acts
trivially, $`\alpha_0` is bijective and $`\alpha_1` is injective on the coinduced module
$`\operatorname{Coind}_V^G A`. If moreover $`H^1(G, A')` is finite, then
$`\alpha_1 : H^1(G, A) \to \operatorname{Hom}(H^1(G, A'), H^2(G, N))` is bijective on every such
{lean}`A`. -/
theorem dualityMap1_bijective_of_injective_discreteCoind [Finite (H1 G (InternalHom G A N))] :
    Function.Bijective (dualityMap1 G A N) := by
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  exact dualityMap1_bijective_of_injective_of_addEquiv_zmod e e₂ hA
    (dualityMap_injective_le_one_of_injective_discreteCoind e₂ hcoind₁ _
      (InternalHom.nsmul_eq_zero_of_domain hA)
      fun v hv φ ↦ InternalHom.smul_eq_self_iff.2 fun a ↦ by rw [hAV v hv, hN v hv]).2
    (dualityMap_injective_le_one_of_injective_discreteCoind e₂ hcoind₁ A hA hAV).2

include hcoind in
/-- *Tate's duality map $`\alpha_2` through a normal subgroup of finite index*: under the hypotheses
of {name}`TauCeti.ContCohomology.dualityMap0_bijective_of_bijective_discreteCoind`,
$`\alpha_2 : H^2(G, A) \to \operatorname{Hom}(H^0(G, A'), H^2(G, N))` is bijective. -/
theorem dualityMap2_bijective_of_bijective_discreteCoind :
    Function.Bijective (dualityMap2 G A N) := by
  have : Finite N := Finite.of_equiv _ e.symm.toEquiv
  exact dualityMap2_bijective_of_injective_of_addEquiv_zmod e e₂ hA
    (dualityMap_injective_internalHom_of_bijective_discreteCoind e₂ hN hcoind A hA hAV).1
    (dualityMap_injective_of_bijective_discreteCoind e₂ hcoind A hA hAV).2.2

end

end TauCeti.ContCohomology
