/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.NumberTheory.HeckeRing.InvariantsAction
public import TauCeti.RepresentationTheory.Level.Algebra
import TauCeti.Algebra.MonoidAlgebra.Adjoin
import TauCeti.Algebra.MonoidAlgebra.LeftCoset
import TauCeti.NumberTheory.HeckeRing.Associativity
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
import scripts.DocRoles

set_option doc.verso true

/-!
# Representatives of the Hecke ring in the group ring

Let $`(K, \Delta)` be a Hecke pair in a group $`G` ($`\operatorname{IsHeckeTriple}(\Delta, K, K)`)
and $`A` a commutative semiring. An element $`a = \sum_b c_b b` of the group ring $`A[G]` acts on
every representation of $`G`; its *coset function* is $`a \star 1_K = \sum_b c_b 1_{bK}`, the
function
{lean}`fun {G : Type} [Group G] {K : Subgroup G} {A : Type} [CommSemiring A] (a : MonoidAlgebra A G) => Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff`
on $`G / K`. On a $`K`-fixed vector $`v`, $`\rho(a) v = \sum_{gK} (a \star 1_K)(gK) \rho(g) v`
depends only on the coset function ({name}`Representation.asAlgebraHom_apply_eq_heckeOperator`), and
$`a` maps $`K`-fixed vectors to $`K`-fixed vectors in every representation if and only if its coset
function is left $`K`-invariant
({name}`Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain`).

* The elements with this property and supported on $`\Delta` form a subalgebra
  $`\mathfrak{A}(\Delta, K)` of $`A[G]` ({forward}`Submonoid.heckeRepresentatives`). Reading the
  coset function of such an $`a` on the double cosets $`K g K \subseteq \Delta` gives an element of
  the Hecke ring $`\mathbb{T} \Delta K A` ({forward}`Submonoid.cosetFunctionHom_apply_mk`), and this
  is a surjective $`A`-algebra homomorphism from $`\mathfrak{A}(\Delta, K)` to
  $`\mathbb{T} \Delta K A` ({forward}`Submonoid.cosetFunctionHom`,
  {forward}`Submonoid.cosetFunctionHom_surjective`).
* Two elements of $`\mathfrak{A}(\Delta, K)` have the same image exactly when they have the same
  coset function ({forward}`Submonoid.cosetFunctionHom_eq_cosetFunctionHom_iff`), so the kernel
  consists of the elements of coset function $`0`
  ({forward}`Submonoid.cosetFunctionHom_eq_zero_iff`), that is,
  $`\mathfrak{A}(\Delta, K) \cap \mathfrak{J}_K` for the left ideal $`\mathfrak{J}_K`, namely
  {name}`Subgroup.cosetFunctionKer` of $`K` and $`A` ({forward}`Submonoid.ker_cosetFunctionHom`).
  Over a commutative ring, the Hecke ring is the quotient of $`\mathfrak{A}(\Delta, K)` by this
  kernel ({forward}`Submonoid.quotientKerCosetFunctionHomEquiv`).
* For $`a \in A[G]` and $`a' \in \mathfrak{A}(\Delta, K)` with image $`f`, the coset function of
  $`a a'` is the right action $`(a \star 1_K) \ast f` of $`f` on the coset function of $`a`
  ({forward}`MonoidAlgebra.mapDomain_coeff_mul_apply_cosetFunctionHom`).
* On $`K`-fixed vectors, $`a \in \mathfrak{A}(\Delta, K)` acts as the Hecke operator of the function
  $`\sum_D f(D) 1_D` of its image $`f`
  ({forward}`Representation.asAlgebraHom_apply_eq_heckeOperator_cosetFunctionHom`); over a
  commutative ring, this is the action of $`f` on the $`K`-invariants
  ({forward}`Representation.coe_invariantsAction_cosetFunctionHom_apply`).

So an element of $`\mathfrak{A}(\Delta, K)` is an element of the Hecke ring written as a combination
of elements of $`\Delta`. The comparison is multiplicative because the coset function of a product
of the representatives {forward}`HeckeCosetModule.toMonoidAlgebra` counts the left cosets in a
product of double cosets, which is Shimura's multiplicity ({name}`HeckeCoset.sum_indicator_mul`).

## Main definitions

* {forward}`Submonoid.heckeRepresentatives` Δ K A: the subalgebra $`\mathfrak{A}(\Delta, K)` of
  $`A[G]`.
* {forward}`HeckeCosetModule.toMonoidAlgebra` $`A`: the $`A`-linear map sending $`f` in
  {name}`HeckeCosetModule` Δ H₁ H₂ A to the element $`\sum_D f(D) \sum_i b_i` of the group ring
  $`A[G]`, over decompositions $`D = \bigsqcup_i b_i H_2`.
* {forward}`Submonoid.cosetFunctionHom` Δ K A: the $`A`-algebra homomorphism from
  $`\mathfrak{A}(\Delta, K)` to $`\mathbb{T} \Delta K A` reading $`a \star 1_K` on the double
  cosets.
* {forward}`Submonoid.quotientKerCosetFunctionHomEquiv` Δ K A: over a commutative ring, the
  $`A`-algebra equivalence between the quotient of $`\mathfrak{A}(\Delta, K)` by the kernel of
  {forward}`Submonoid.cosetFunctionHom` and the Hecke ring.

## Main results

* {forward}`HeckeCosetModule.mapDomain_coeff_toMonoidAlgebra_apply`: the coset function of
  {forward}`HeckeCosetModule.toMonoidAlgebra` $`A` $`f` at $`x H_2` is $`\sum_D f(D) 1_D(x)`, and
  {forward}`HeckeCosetModule.asAlgebraHom_toMonoidAlgebra_apply_eq_heckeOperator`: on $`H_2`-fixed
  vectors it acts as the Hecke operator of this function.
* {forward}`HeckeCosetModule.toMonoidAlgebra_mem_heckeRepresentatives`,
  {forward}`Submonoid.cosetFunctionHom_toMonoidAlgebra`: for $`f \in \mathbb{T} \Delta K A`, the
  group-ring element {forward}`HeckeCosetModule.toMonoidAlgebra` $`A` $`f` lies in
  $`\mathfrak{A}(\Delta, K)`, and
  $`f \mapsto \langle \operatorname{toMonoidAlgebra}(A, f), \operatorname{toMonoidAlgebra\_mem\_heckeRepresentatives}(f) \rangle`
  is a section of {forward}`Submonoid.cosetFunctionHom`.
* {forward}`Submonoid.cosetFunctionHom_apply_mk`: the image of $`a` takes the value
  $`(a \star 1_K)(g K)` at $`K g K`.
* {forward}`Submonoid.sum_mul_indicator_cosetFunctionHom_apply`: the function $`\sum_D f(D) 1_D` on
  $`G` of the image $`f` of $`a` is the coset function $`x \mapsto (a \star 1_K)(x K)`.
* {forward}`Submonoid.cosetFunctionHom_surjective`,
  {forward}`Submonoid.cosetFunctionHom_eq_cosetFunctionHom_iff`,
  {forward}`Submonoid.cosetFunctionHom_eq_zero_iff`: the homomorphism is onto, and its fibres are
  the elements with a given coset function.
* {forward}`Submonoid.ker_cosetFunctionHom`: the kernel is
  $`\mathfrak{A}(\Delta, K) \cap \mathfrak{J}_K`.
* {forward}`MonoidAlgebra.mapDomain_coeff_mul_apply_cosetFunctionHom`: the product formula
  $`(a a') \star 1_K = (a \star 1_K) \ast f` for $`a' \in \mathfrak{A}(\Delta, K)` with image $`f`.
* {forward}`Representation.asAlgebraHom_apply_eq_heckeOperator_cosetFunctionHom`,
  {forward}`Representation.coe_invariantsAction_cosetFunctionHom_apply`: on $`K`-fixed vectors, $`a`
  acts as its image in $`\mathbb{T} \Delta K A`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.1.

## Attribution

The subalgebra $`\mathfrak{A}(\Delta, K)` is the generalisation to any Hecke pair of the source's
definition New.Variety.heckeAlgebra ([src/Lib/Shimura/HeckeTower/HeckeData.lean][HeckeData]), the
elements of the group ring supported on $`GU^+` that preserve the $`K(\mathfrak{N})`-fixed vectors;
the coset function $`a \star 1_K` is the coset projection the source's definition
New.Variety.cosetFn of the same file, and the action through cosets is the source's definition
New.heckeFun ([src/Lib/Adelic/Hecke/Basic.lean][Basic]), in the Riemann Hypothesis project of the
Lean community (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a]), which descends from grh-lean
(https://github.com/lsernau/grh-lean). That project does not compare these elements with the
double-coset ring; the comparison is new here.

[HeckeData]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Shimura/HeckeTower/HeckeData.lean
[Basic]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Adelic/Hecke/Basic.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section
noncomputable section

open DoubleCoset Representation HeckeCosetModule

open scoped HeckeCosetModule

variable {G : Type*} [Group G]

/-! ### The subalgebra $`\mathfrak{A}(\Delta, K)` -/

namespace Submonoid

section CommSemiring

variable (Δ : Submonoid G) (K : Subgroup G) (A : Type*) [CommSemiring A]

/-- *The representatives $`\mathfrak{A}(\Delta, K)` of the Hecke ring in the group ring*: the
elements of $`A[G]` supported on {lean}`Δ` that map the {lean}`K`-fixed vectors to {lean}`K`-fixed
vectors in every representation of {lean}`G` over {lean}`A`. -/
def heckeRepresentatives : Subalgebra A (MonoidAlgebra A G) :=
  K.toSubmonoid.universalLevelAlgebra A ⊓ Algebra.adjoin A (MonoidAlgebra.of A G '' (Δ : Set G))

variable {Δ K A}

/-- Membership in $`\mathfrak{A}(\Delta, K)`: preserving {lean}`K`-fixed vectors in every
representation, and being supported on {lean}`Δ`. -/
theorem mem_heckeRepresentatives {a : MonoidAlgebra A G} :
    a ∈ Δ.heckeRepresentatives K A ↔
      a ∈ K.toSubmonoid.universalLevelAlgebra A ∧ ↑a.coeff.support ⊆ (Δ : Set G) := by
  rw [heckeRepresentatives, Algebra.mem_inf, MonoidAlgebra.mem_adjoin_image_of_iff,
    Submonoid.closure_eq]

end CommSemiring

end Submonoid

/-! ### A representative of each element of the Hecke ring -/

namespace HeckeCosetModule

section Semiring

variable {Δ : Submonoid G} {H₁ H₂ : Subgroup G} (A : Type*) [Semiring A]

/-- *Representatives in the group ring.* The {lean}`A`-linear map sending $`f` to the element
$`\sum_D f(D) \sum_i b_i` of $`A[G]`. For the representative $`g` of a double coset
$`D = H_1 g H_2`, the $`\sigma_i` run over the chosen representatives of
$`H_1 / (H_1 \cap g H_2 g^{-1})` and $`b_i = \sigma_i g`, so that $`D = \bigsqcup_i b_i H_2`. A
double coset that is an infinite union of left cosets of {lean}`H₂` contributes $`0`. -/
def toMonoidAlgebra : HeckeCosetModule Δ H₁ H₂ A →ₗ[A] MonoidAlgebra A G :=
  Finsupp.linearCombination A fun D : HeckeCoset Δ H₁ H₂ ↦
    ∑ᶠ i : DecompQuotient H₁ H₂ (D.rep : G), MonoidAlgebra.single ((i.out : G) * D.rep) (1 : A)

variable {A}

private theorem toMonoidAlgebra_apply (f : HeckeCosetModule Δ H₁ H₂ A) :
    toMonoidAlgebra A f = f.sum fun D c ↦
      c • ∑ᶠ i : DecompQuotient H₁ H₂ (D.rep : G), MonoidAlgebra.single ((i.out : G) * D.rep) 1 :=
  Finsupp.linearCombination_apply A f

/-- The representative of $`c\,[D]` is $`c \sum_i b_i`, over the decomposition
$`D = \bigsqcup_i b_i H_2`. -/
@[simp]
theorem toMonoidAlgebra_single (D : HeckeCoset Δ H₁ H₂) (c : A) :
    toMonoidAlgebra A (single A D c) =
      c • ∑ᶠ i : DecompQuotient H₁ H₂ (D.rep : G), MonoidAlgebra.single ((i.out : G) * D.rep) 1 :=
  sum_single_index A (zero_smul A _)

/-- *The coset function of a representative.* If every double coset in the support of {lean}`f` is a
finite union of left cosets of {lean}`H₂`, the coset function of {lean}`toMonoidAlgebra A f` takes
the value $`\sum_D f(D) 1_D(x)` at $`x H_2`. -/
theorem mapDomain_coeff_toMonoidAlgebra_apply (f : HeckeCosetModule Δ H₁ H₂ A)
    (hf : ∀ D ∈ f.support, Finite (DecompQuotient H₁ H₂ (D.rep : G))) (x : G) :
    Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ H₂) (toMonoidAlgebra A f).coeff (x : G ⧸ H₂) =
      ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 x := by
  classical
  rw [toMonoidAlgebra_apply, sum_def, MonoidAlgebra.coeff_sum,
    Finsupp.mapDomain_finsetSum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have := hf D hD
  have := Fintype.ofFinite (DecompQuotient H₁ H₂ (D.rep : G))
  have hb := Subgroup.isCosetSystem_out_mul H₁ H₂ (D.rep : G)
  rw [finsum_eq_sum_of_fintype, MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul,
    _root_.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sum]
  simp only [MonoidAlgebra.coeff_single]
  rw [hb.coe_mapDomain_sum_single]
  congr 1
  by_cases hx : x ∈ doubleCoset (D.rep : G) H₁ H₂
  · rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hx), Set.indicator_of_mem hx, Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem]
    rintro ⟨y, hy, hyx⟩
    exact hx (doubleCoset_eq_of_mem hy ▸
      mem_doubleCoset_of_quotient_eq H₁.one_mem (by rw [_root_.one_mul, hyx]))

/-- On the diagonal, the representative of $`f \in \mathbb{T} \Delta K A` as a finite sum. -/
private theorem toMonoidAlgebra_eq_sum {K : Subgroup G} [IsHeckeTriple Δ K K] (f : 𝕋 Δ K A) :
    toMonoidAlgebra A f = ∑ D ∈ f.support, f D •
      ∑ i : DecompQuotient K K (D.rep : G), MonoidAlgebra.single ((i.out : G) * D.rep) (1 : A) := by
  rw [toMonoidAlgebra_apply, sum_def]
  simp only [finsum_eq_sum_of_fintype]

end Semiring

section CommSemiring

variable {Δ : Submonoid G} {H₁ H₂ : Subgroup G} {A : Type*} [CommSemiring A]

/-- *The action of a representative on fixed vectors.* If every double coset in the support of
{lean}`f` is a finite union of left cosets of {lean}`H₂`, then on an {lean}`H₂`-fixed vector
{lean}`v`, {lean}`toMonoidAlgebra A f` acts as the Hecke operator of the function $`\sum_D f(D) 1_D`
on {lean}`G`. -/
theorem asAlgebraHom_toMonoidAlgebra_apply_eq_heckeOperator (f : HeckeCosetModule Δ H₁ H₂ A)
    (hf : ∀ D ∈ f.support, Finite (DecompQuotient H₁ H₂ (D.rep : G))) {V : Type*}
    [AddCommMonoid V] [Module A V] (ρ : Representation A G V)
    (v : weightSpace (ρ.comp H₂.subtype) 1) :
    ρ.asAlgebraHom (toMonoidAlgebra A f) v = ρ.heckeOperator H₂
      (fun g ↦ ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) H₁ H₂).indicator 1 g) v := by
  rw [asAlgebraHom_apply_eq_heckeOperator ρ H₂ _ v]
  simp only [mapDomain_coeff_toMonoidAlgebra_apply f hf]

/-- The representative {lean}`toMonoidAlgebra A f` of $`f \in \mathbb{T} \Delta K A` lies in
$`\mathfrak{A}(\Delta, K)`. -/
theorem toMonoidAlgebra_mem_heckeRepresentatives {K : Subgroup G} [IsHeckeTriple Δ K K]
    (f : 𝕋 Δ K A) : toMonoidAlgebra A f ∈ Δ.heckeRepresentatives K A := by
  refine Submonoid.mem_heckeRepresentatives.mpr
    ⟨Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain.mpr fun k hk g ↦ ?_, ?_⟩
  · rw [mapDomain_coeff_toMonoidAlgebra_apply f (fun _ _ ↦ inferInstance),
      mapDomain_coeff_toMonoidAlgebra_apply f (fun _ _ ↦ inferInstance)]
    exact Finset.sum_congr rfl fun D _ ↦ by rw [indicator_doubleCoset_mul_left _ _ hk]
  · rw [toMonoidAlgebra_eq_sum]
    refine (MonoidAlgebra.mem_supported (R := A)).mp (Submodule.sum_mem _ fun D _ ↦
      Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        (MonoidAlgebra.mem_supported (R := A)).mpr ?_))
    rw [MonoidAlgebra.coeff_single]
    exact (Finsupp.mem_supported A _).mp (Finsupp.single_mem_supported A (1 : A)
      (IsHeckeTriple.mem_of_mem_doubleCoset D.rep.property
        ((Subgroup.isCosetSystem_out_mul K K (D.rep : G)).mem_doubleCoset i)))

end CommSemiring

end HeckeCosetModule

/-! ### The homomorphism to the Hecke ring -/

namespace Submonoid

variable {Δ : Submonoid G} {K : Subgroup G} {A : Type*}

variable (Δ K A) in
/-- The element of the Hecke ring whose value at a double coset $`D \subseteq \Delta` is the value
of the coset function $`a \star 1_K` at the coset of the representative of $`D`. For
$`a \in \mathfrak{A}(\Delta, K)` the coset function is constant on $`D`; in general the value
depends on the chosen representative. -/
private def heckeRingOfMonoidAlgebra [Semiring A] : MonoidAlgebra A G →ₗ[A] 𝕋 Δ K A :=
  Finsupp.lcomapDomain _ HeckeCoset.rep_coe_injective ∘ₗ
    Finsupp.lmapDomain A A (QuotientGroup.mk : G → G ⧸ K) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv A).toLinearMap

private theorem heckeRingOfMonoidAlgebra_apply [Semiring A] (a : MonoidAlgebra A G)
    (D : HeckeCoset Δ K K) :
    heckeRingOfMonoidAlgebra Δ K A a D =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff ((D.rep : G) : G ⧸ K) :=
  (rfl)

/-- An element of $`A[G]` whose coset function at each $`x K` is the value at $`x` of the function
$`\sum_D f(D) 1_D` of an element {lean}`f` of the Hecke ring maps to {lean}`f`. -/
private theorem heckeRingOfMonoidAlgebra_eq_of_forall [Semiring A] {a : MonoidAlgebra A G}
    {f : 𝕋 Δ K A}
    (h : ∀ x : G, Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff (x : G ⧸ K) =
      ∑ D ∈ f.support, f D * (doubleCoset (D.rep : G) K K).indicator 1 x) :
    heckeRingOfMonoidAlgebra Δ K A a = f :=
  HeckeCosetModule.ext fun D ↦ by
    rw [heckeRingOfMonoidAlgebra_apply, h,
      sum_mul_indicator_doubleCoset_apply_of_mem f (mem_doubleCoset_self K K (D.rep : G))]

/-- For $`a \in \mathfrak{A}(\Delta, K)`, the function $`\sum_D f(D) 1_D` on {lean}`G` of its image
$`f` in the Hecke ring is its coset function $`g \mapsto (a \star 1_K)(g K)`. -/
private theorem sum_mul_indicator_heckeRingOfMonoidAlgebra_apply [CommSemiring A]
    (hK : K.toSubmonoid ≤ Δ) {a : MonoidAlgebra A G} (ha : a ∈ Δ.heckeRepresentatives K A)
    (x : G) :
    ∑ D ∈ (heckeRingOfMonoidAlgebra Δ K A a).support,
        heckeRingOfMonoidAlgebra Δ K A a D * (doubleCoset (D.rep : G) K K).indicator 1 x =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff (x : G ⧸ K) := by
  classical
  obtain ⟨ha₁, ha₂⟩ := mem_heckeRepresentatives.mp ha
  by_cases hx : x ∈ Δ
  · rw [sum_mul_indicator_doubleCoset_apply_of_mem _ (HeckeCoset.mem_doubleCoset_rep_mk ⟨x, hx⟩),
      heckeRingOfMonoidAlgebra_apply]
    obtain ⟨k, hk, k', hk', hrep⟩ :=
      mem_doubleCoset.mp (HeckeCoset.rep_mk_mem_doubleCoset (H₁ := K) (H₂ := K) ⟨x, hx⟩)
    rw [hrep, QuotientGroup.mk_mul_of_mem _ hk',
      Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff_mapDomain.mp ha₁ k hk]
  · rw [sum_mul_indicator_doubleCoset_apply_of_notMem hK hK _ hx, eq_comm,
      ← Finsupp.notMem_support_iff]
    intro hq
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hq)
    exact hx (Submonoid.mem_of_mem_doubleCoset hK hK (ha₂ hb)
      (mem_doubleCoset_of_quotient_eq K.one_mem (by rw [_root_.one_mul, hbx])))

/-- The image of the representative of {lean}`f` is {lean}`f`. -/
private theorem heckeRingOfMonoidAlgebra_toMonoidAlgebra [Semiring A] [IsHeckeTriple Δ K K]
    (f : 𝕋 Δ K A) : heckeRingOfMonoidAlgebra Δ K A (toMonoidAlgebra A f) = f :=
  heckeRingOfMonoidAlgebra_eq_of_forall
    (mapDomain_coeff_toMonoidAlgebra_apply f fun _ _ ↦ inferInstance)

section Mul

variable [CommSemiring A] [IsHeckeTriple Δ K K]

/-- The coset function of the product of the representatives of {lean}`f₁` and {lean}`f₂` at the
representative of a double coset {lean}`E` is the value of $`f_1 f_2` at {lean}`E`: the left cosets
of the product of double cosets are counted by Shimura's multiplicities. -/
private theorem mapDomain_coeff_toMonoidAlgebra_mul_apply_rep (f₁ f₂ : 𝕋 Δ K A)
    (E : HeckeCoset Δ K K) :
    Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K)
        (toMonoidAlgebra A f₁ * toMonoidAlgebra A f₂).coeff ((E.rep : G) : G ⧸ K) =
      (f₁ * f₂) E := by
  classical
  -- the left cosets of `D₁ D₂` meeting `K E.rep` are counted by the structure constants
  have h_count (D₁ D₂ : HeckeCoset Δ K K) :
      ∑ i : DecompQuotient K K (D₁.rep : G), (doubleCoset (D₂.rep : G) K K).indicator (1 : G → A)
          (((i.out : G) * D₁.rep)⁻¹ * E.rep) =
        HeckeCosetModule.structureConstants A K K K D₁.rep D₂.rep E := by
    rw [HeckeCoset.sum_indicator_mul, HeckeCosetModule.sum_def,
      sum_mul_indicator_doubleCoset_apply_of_mem _ (mem_doubleCoset_self K K (E.rep : G)),
      HeckeCosetModule.mul_single_single, one_smul, one_smul]
  rw [HeckeCosetModule.mul_def, HeckeCosetModule.mul_eq_sum]
  simp only [HeckeCosetModule.sum_apply, HeckeCosetModule.smul_apply]
  rw [toMonoidAlgebra_eq_sum f₁]
  simp only [Finset.sum_mul, smul_mul_assoc, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
    Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, MonoidAlgebra.mapDomain_coeff_single_mul_apply,
    _root_.one_mul, mapDomain_coeff_toMonoidAlgebra_apply f₂ fun _ _ ↦ inferInstance,
    HeckeCosetModule.sum_def]
  refine Finset.sum_congr rfl fun D₁ _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D₂ _ ↦ ?_
  rw [← h_count D₁ D₂]
  simp only [Finset.mul_sum]

/-- For $`a, b \in \mathfrak{A}(\Delta, K)`, the image of {lean}`a * b` is the product of the
images. -/
private theorem heckeRingOfMonoidAlgebra_mul {a b : MonoidAlgebra A G}
    (ha : a ∈ Δ.heckeRepresentatives K A) (hb : b ∈ Δ.heckeRepresentatives K A) :
    heckeRingOfMonoidAlgebra Δ K A (a * b) =
      heckeRingOfMonoidAlgebra Δ K A a * heckeRingOfMonoidAlgebra Δ K A b := by
  have hK : K.toSubmonoid ≤ Δ := fun _ hk ↦ IsHeckeTriple.mem_of_mem_left K hk
  -- on `K`-fixed vectors, an element of `𝔄(Δ, K)` acts as the representative of its image
  have hact {c : MonoidAlgebra A G} (hc : c ∈ Δ.heckeRepresentatives K A)
      (w : MonoidAlgebra A (G ⧸ K))
      (hw : w ∈ weightSpace ((ofMulAction A G (G ⧸ K)).comp K.subtype) 1) :
      (ofMulAction A G (G ⧸ K)).asAlgebraHom c w =
        (ofMulAction A G (G ⧸ K)).asAlgebraHom
          (toMonoidAlgebra A (heckeRingOfMonoidAlgebra Δ K A c)) w := by
    have h₁ := asAlgebraHom_apply_eq_heckeOperator (ofMulAction A G (G ⧸ K)) K c ⟨w, hw⟩
    have h₂ := asAlgebraHom_toMonoidAlgebra_apply_eq_heckeOperator
      (heckeRingOfMonoidAlgebra Δ K A c) (fun _ _ ↦ inferInstance) (ofMulAction A G (G ⧸ K))
      ⟨w, hw⟩
    simp only [← sum_mul_indicator_heckeRingOfMonoidAlgebra_apply hK hc] at h₁
    exact h₁.trans h₂.symm
  have hbe : (ofMulAction A G (G ⧸ K)).asAlgebraHom b (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) ∈
      weightSpace ((ofMulAction A G (G ⧸ K)).comp K.subtype) 1 :=
    Subgroup.mem_universalLevelAlgebra_toSubmonoid_iff.mp (mem_heckeRepresentatives.mp hb).1
  have key : (ofMulAction A G (G ⧸ K)).asAlgebraHom (a * b)
        (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) =
      (ofMulAction A G (G ⧸ K)).asAlgebraHom (toMonoidAlgebra A (heckeRingOfMonoidAlgebra Δ K A a) *
        toMonoidAlgebra A (heckeRingOfMonoidAlgebra Δ K A b))
        (MonoidAlgebra.single ((1 : G) : G ⧸ K) 1) := by
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hact ha _ hbe,
      hact hb _ (single_one_mem_weightSpace_ofMulAction A K)]
  refine HeckeCosetModule.ext fun E ↦ ?_
  rw [heckeRingOfMonoidAlgebra_apply, ← MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single_one,
    key, MonoidAlgebra.coeff_asAlgebraHom_ofMulAction_single_one,
    mapDomain_coeff_toMonoidAlgebra_mul_apply_rep]

/-- The image of $`1` is $`1`: $`1` is the product of $`1` with the representative of $`1`. -/
private theorem heckeRingOfMonoidAlgebra_one : heckeRingOfMonoidAlgebra Δ K A 1 = 1 := by
  have h := heckeRingOfMonoidAlgebra_mul (Δ.heckeRepresentatives K A).one_mem
    (HeckeCosetModule.toMonoidAlgebra_mem_heckeRepresentatives (1 : 𝕋 Δ K A))
  rwa [_root_.one_mul, heckeRingOfMonoidAlgebra_toMonoidAlgebra, _root_.mul_one, eq_comm] at h

end Mul

section CommSemiring

variable [CommSemiring A] [IsHeckeTriple Δ K K]

variable (Δ K A) in
/-- *The representatives $`\mathfrak{A}(\Delta, K)` map onto the Hecke ring.* The {lean}`A`-algebra
homomorphism $`\mathfrak{A}(\Delta, K) \to \mathbb{T} \Delta K A` reading the coset function
$`a \star 1_K` of $`a` on the double cosets $`K g K \subseteq \Delta`. -/
def cosetFunctionHom : Δ.heckeRepresentatives K A →ₐ[A] 𝕋 Δ K A :=
  AlgHom.ofLinearMap
    (heckeRingOfMonoidAlgebra Δ K A ∘ₗ (Δ.heckeRepresentatives K A).val.toLinearMap)
    heckeRingOfMonoidAlgebra_one fun a b ↦ heckeRingOfMonoidAlgebra_mul a.property b.property

private theorem cosetFunctionHom_apply (a : Δ.heckeRepresentatives K A) :
    cosetFunctionHom Δ K A a = heckeRingOfMonoidAlgebra Δ K A a :=
  (rfl)

/-- *The image of $`a \in \mathfrak{A}(\Delta, K)` as a function on {lean}`G`.* The function
$`\sum_D f(D) 1_D` on {lean}`G` of the image $`f` of {lean}`a` in the Hecke ring is the coset
function $`x \mapsto (a \star 1_K)(x K)` of {lean}`a`; in particular this coset function vanishes
outside {lean}`Δ`. -/
theorem sum_mul_indicator_cosetFunctionHom_apply (a : Δ.heckeRepresentatives K A) (x : G) :
    ∑ D ∈ (cosetFunctionHom Δ K A a).support,
        cosetFunctionHom Δ K A a D * (doubleCoset (D.rep : G) K K).indicator 1 x =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a : MonoidAlgebra A G).coeff
        (x : G ⧸ K) :=
  sum_mul_indicator_heckeRingOfMonoidAlgebra_apply
    (fun _ hk ↦ IsHeckeTriple.mem_of_mem_left K hk) a.property x

/-- *The image of $`a \in \mathfrak{A}(\Delta, K)` in the Hecke ring* takes the value
$`(a \star 1_K)(g K)` of the coset function at the double coset $`K g K`. -/
@[simp]
theorem cosetFunctionHom_apply_mk (a : Δ.heckeRepresentatives K A) (g : Δ) :
    cosetFunctionHom Δ K A a (HeckeCoset.mk K K g) =
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a : MonoidAlgebra A G).coeff
        ((g : G) : G ⧸ K) := by
  rw [← sum_mul_indicator_cosetFunctionHom_apply,
    sum_mul_indicator_doubleCoset_apply_of_mem _ (HeckeCoset.mem_doubleCoset_rep_mk g)]

/-- *An element of $`\mathfrak{A}(\Delta, K)` acts on {lean}`K`-fixed vectors through its image in
the Hecke ring.* For $`a \in \mathfrak{A}(\Delta, K)` and a {lean}`K`-fixed vector {lean}`v` of a
representation {lean}`ρ` of {lean}`G`, $`\rho(a) v` is the Hecke operator of the function
$`\sum_D f(D) 1_D` of the image $`f` of {lean}`a`, applied to {lean}`v`. -/
theorem _root_.Representation.asAlgebraHom_apply_eq_heckeOperator_cosetFunctionHom {V : Type*}
    [AddCommMonoid V] [Module A V] (ρ : Representation A G V) (a : Δ.heckeRepresentatives K A)
    (v : weightSpace (ρ.comp K.subtype) 1) :
    ρ.asAlgebraHom a v = ρ.heckeOperator K (fun g ↦ ∑ D ∈ (cosetFunctionHom Δ K A a).support,
      cosetFunctionHom Δ K A a D * (doubleCoset (D.rep : G) K K).indicator 1 g) v := by
  simp only [asAlgebraHom_apply_eq_heckeOperator ρ K a v, sum_mul_indicator_cosetFunctionHom_apply]

/-- The representative {lean}`HeckeCosetModule.toMonoidAlgebra A f` of {lean}`f` maps to {lean}`f`
in the Hecke ring. -/
@[simp]
theorem cosetFunctionHom_toMonoidAlgebra (f : 𝕋 Δ K A) :
    cosetFunctionHom Δ K A ⟨toMonoidAlgebra A f, toMonoidAlgebra_mem_heckeRepresentatives f⟩ = f :=
  heckeRingOfMonoidAlgebra_toMonoidAlgebra f

variable (Δ K A) in
/-- *Every element of the Hecke ring is the image of an element of $`\mathfrak{A}(\Delta, K)`.* -/
theorem cosetFunctionHom_surjective : Function.Surjective (cosetFunctionHom Δ K A) := fun f ↦
  ⟨_, cosetFunctionHom_toMonoidAlgebra f⟩

/-- *The fibres of $`\mathfrak{A}(\Delta, K) \to \mathbb{T} \Delta K A`.* Two elements of
$`\mathfrak{A}(\Delta, K)` have the same image in the Hecke ring if and only if they have the same
coset function. -/
theorem cosetFunctionHom_eq_cosetFunctionHom_iff {a b : Δ.heckeRepresentatives K A} :
    cosetFunctionHom Δ K A a = cosetFunctionHom Δ K A b ↔
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a : MonoidAlgebra A G).coeff =
        Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (b : MonoidAlgebra A G).coeff := by
  refine ⟨fun h ↦ Finsupp.ext fun q ↦ ?_, fun h ↦ HeckeCosetModule.ext fun D ↦ ?_⟩
  · induction q using QuotientGroup.induction_on with
    | H x =>
      rw [← sum_mul_indicator_cosetFunctionHom_apply, ← sum_mul_indicator_cosetFunctionHom_apply, h]
  · rw [cosetFunctionHom_apply, cosetFunctionHom_apply, heckeRingOfMonoidAlgebra_apply,
      heckeRingOfMonoidAlgebra_apply, h]

/-- *The kernel of $`\mathfrak{A}(\Delta, K) \to \mathbb{T} \Delta K A`.* An element of
$`\mathfrak{A}(\Delta, K)` maps to $`0` in the Hecke ring if and only if its coset function
$`a \star 1_K` is $`0`. -/
theorem cosetFunctionHom_eq_zero_iff (a : Δ.heckeRepresentatives K A) :
    cosetFunctionHom Δ K A a = 0 ↔
      Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a : MonoidAlgebra A G).coeff = 0 := by
  simpa using cosetFunctionHom_eq_cosetFunctionHom_iff (a := a) (b := 0)

/-- *The kernel of $`\mathfrak{A}(\Delta, K) \to \mathbb{T} \Delta K A` is
$`\mathfrak{A}(\Delta, K) \cap \mathfrak{J}_K`*, the elements of $`\mathfrak{A}(\Delta, K)` lying in
the left ideal $`\mathfrak{J}_K` of elements of coset function $`0`
({name}`Subgroup.cosetFunctionKer`). -/
theorem ker_cosetFunctionHom :
    RingHom.ker (cosetFunctionHom Δ K A : Δ.heckeRepresentatives K A →+* 𝕋 Δ K A) =
      (K.cosetFunctionKer A).comap (Δ.heckeRepresentatives K A).val := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_comap, Subgroup.mem_cosetFunctionKer]
  exact cosetFunctionHom_eq_zero_iff a

/-- *The product formula $`(a a') \star 1_K = (a \star 1_K) \ast f`.* For $`a \in A[G]` and
$`a' \in \mathfrak{A}(\Delta, K)` with image $`f` in the Hecke ring, the coset function of $`a a'`
is the right action of $`f` on the coset function $`m` of {lean}`a`: its value at $`x K` is
$`\sum_{z K} m(z K) F(z^{-1} x)`, where $`F = \sum_D f(D) 1_D` is $`f` as a function on {lean}`G`
and the sum runs over the cosets in the support of $`m`, with any representatives $`z`. -/
theorem _root_.MonoidAlgebra.mapDomain_coeff_mul_apply_cosetFunctionHom (a : MonoidAlgebra A G)
    (a' : Δ.heckeRepresentatives K A) (x : G) :
    Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) (a * a').coeff (x : G ⧸ K) =
      (Finsupp.mapDomain (QuotientGroup.mk : G → G ⧸ K) a.coeff).sum fun q c ↦
        c * ∑ D ∈ (cosetFunctionHom Δ K A a').support, cosetFunctionHom Δ K A a' D *
          (doubleCoset (D.rep : G) K K).indicator 1 ((q.out : G)⁻¹ * x) := by
  simp only [sum_mul_indicator_cosetFunctionHom_apply,
    MonoidAlgebra.mapDomain_coeff_mul_apply_of_mem_universalLevelAlgebra a
      (mem_heckeRepresentatives.mp a'.property).1]

end CommSemiring

section CommRing

variable [CommRing A] [IsHeckeTriple Δ K K]

/-- *An element of $`\mathfrak{A}(\Delta, K)` acts on {lean}`K`-invariants as its image in the Hecke
ring.* Over a commutative ring, for $`a \in \mathfrak{A}(\Delta, K)` and a {lean}`K`-invariant
vector {lean}`v` of a representation {lean}`ρ` of {lean}`G`, $`\rho(a) v` is the action of
{lean}`Submonoid.cosetFunctionHom Δ K A a` on {lean}`v`. -/
theorem _root_.Representation.coe_invariantsAction_cosetFunctionHom_apply {V : Type*}
    [AddCommGroup V] [Module A V] (ρ : Representation A G V) (a : Δ.heckeRepresentatives K A)
    (v : invariants (ρ.comp K.subtype)) :
    (invariantsAction ρ (cosetFunctionHom Δ K A a) v : V) = ρ.asAlgebraHom a v := by
  rw [coe_invariantsAction_apply,
    ρ.asAlgebraHom_apply_eq_heckeOperator_cosetFunctionHom a ⟨v, by simp⟩]

/-- Over a commutative ring, on {lean}`K`-invariant vectors the representative
{lean}`HeckeCosetModule.toMonoidAlgebra A f` acts as {lean}`f`. -/
theorem _root_.HeckeCosetModule.asAlgebraHom_toMonoidAlgebra_apply (f : 𝕋 Δ K A) {V : Type*}
    [AddCommGroup V] [Module A V] (ρ : Representation A G V) (v : invariants (ρ.comp K.subtype)) :
    ρ.asAlgebraHom (toMonoidAlgebra A f) v = invariantsAction ρ f v := by
  rw [coe_invariantsAction_apply, asAlgebraHom_toMonoidAlgebra_apply_eq_heckeOperator f
    (fun _ _ ↦ inferInstance) ρ ⟨v, by simp⟩]

variable (Δ K A) in
/-- *The Hecke ring as a quotient of $`\mathfrak{A}(\Delta, K)`.* Over a commutative ring, the
{lean}`A`-algebra equivalence between the quotient of $`\mathfrak{A}(\Delta, K)` by the kernel of
{name}`Submonoid.cosetFunctionHom`, the elements of coset function $`0`
({name}`Submonoid.cosetFunctionHom_eq_zero_iff`), and {lean}`𝕋 Δ K A`. -/
def quotientKerCosetFunctionHomEquiv :
    (Δ.heckeRepresentatives K A ⧸
      RingHom.ker (cosetFunctionHom Δ K A : Δ.heckeRepresentatives K A →+* 𝕋 Δ K A)) ≃ₐ[A]
        𝕋 Δ K A :=
  Ideal.quotientKerAlgEquivOfSurjective (cosetFunctionHom_surjective Δ K A)

/-- {name}`Submonoid.quotientKerCosetFunctionHomEquiv` sends the class of {lean}`a` to the image of
{lean}`a`. -/
@[simp]
theorem quotientKerCosetFunctionHomEquiv_mk (a : Δ.heckeRepresentatives K A) :
    quotientKerCosetFunctionHomEquiv Δ K A (Ideal.Quotient.mk _ a) = cosetFunctionHom Δ K A a :=
  Ideal.quotientKerAlgEquivOfSurjective_mk _ a

end CommRing

end Submonoid
