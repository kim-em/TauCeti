/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Order
public import TauCeti.AlgebraicTopology.Cohomology.Local.ZeroClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Disc
public import TauCeti.Geometry.Manifold.Complex.FundamentalClass
public import TauCeti.Geometry.Symplectic.Manifold.PositiveCohomologyAssignment
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Analysis.Complex.UnitDisc.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.NearlyHolomorphic
import TauCeti.Analysis.Complex.CauchyRiemann.Similarity
import TauCeti.Analysis.Complex.Conformal.LocalIndex
import TauCeti.Analysis.Complex.UnitDisc.Retraction
import TauCeti.Topology.Circle.FreeLoop
import TauCeti.Topology.Circle.Normalize
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero charges of discs and the zero set of a pseudoholomorphic function

Let $`f : Y \to \mathbb{C}` be a continuous function on a space $`Y`. A continuous disc
$`\sigma : \mathbb{D} \to Y` meets the zero set $`Z = f^{-1}(0)` in $`\sigma^{-1}(Z)`, the zero set
of $`f \circ \sigma`. Its *zero charge* {forward_lean}`ContinuousMap.zeroCharge f σ`
is the local degree of $`f \circ \sigma : \mathbb{D} \to \mathbb{C}` at $`0`
({name}`TauCeti.HomologicalOrientation.localDegree`): the number of zeros of $`f \circ \sigma`,
counted with their topological multiplicities. It is defined with the canonical orientation of
$`\mathbb{C}` on the target and its restriction to $`\mathbb{D}` on the source, and does not depend
on that choice ({forward}`ContinuousMap.zeroCharge_eq_localDegree`). On open subsets of
$`\mathbb{C}`, local degrees at $`0` are winding numbers along circles enclosing the zeros
({name}`TauCeti.HomologicalOrientation.localDegree_comap_eq_degree_toBasedLoop`). So the zero charge
is the winding number of $`f \circ \sigma` along any circle in $`\mathbb{D}` enclosing its zeros
({forward}`ContinuousMap.zeroCharge_eq_degree_toBasedLoop`), and when $`f` is the framing section of
a trivialized line it is the framed charge of $`\sigma`. It only depends on $`\sigma` near the zeros
of $`f \circ \sigma` ({forward}`ContinuousMap.zeroCharge_congr`), and it does not change when $`f`
is multiplied by a function vanishing nowhere along $`\sigma`
({forward}`ContinuousMap.zeroCharge_mul_left`), since on the contractible disc such a function is
homotopic to $`1` through nonvanishing functions. So the framed charge does not depend on the
trivialization of the line.

When $`\sigma^{-1}(Z)` is compact, the zero charge obeys the laws of a positive cohomology
assignment ({name}`TauCeti.PositiveCohomologyAssignment`) other than positivity, for every
continuous $`f`:

* *vacuum*: it vanishes when $`\sigma` misses $`Z`
  ({forward}`ContinuousMap.zeroCharge_eq_zero_of_forall_ne_zero`);
* *homotopy*: it is constant along a homotopy whose total preimage of $`Z` is compact
  ({forward}`ContinuousMap.zeroCharge_eq_of_homotopy`);
* *degree*: it multiplies by the degree of a proper reparametrization
  $`\theta : \mathbb{D} \to \mathbb{D}` ({forward}`ContinuousMap.zeroCharge_comp`);
* *additivity*: it is the sum of the zero charges of finitely many disjoint subdiscs containing
  $`\sigma^{-1}(Z)`, parametrized by orientation-preserving open embeddings
  $`\mathbb{D} \to \mathbb{D}` ({forward}`ContinuousMap.zeroCharge_eq_sum_of_isOpenEmbedding`), in
  particular of round subdiscs ({forward}`ContinuousMap.zeroCharge_eq_sum`).

These are the local degree's naturality under proper maps, invariance under homotopies with compact
fibre, and additivity over disjoint open sets. The zero charge is moreover the relative Euler degree
of $`f \circ \sigma`: the Kronecker pairing of its zero class
$`(f \circ \sigma)^* \gamma \in H^2(\mathbb{D}, \mathbb{D} \setminus A; \mathbb{Z})`
({name}`ContinuousMap.zeroClass`), the relative Euler class of $`f \circ \sigma` read as a section
of the trivial line, with the fundamental class $`[\mathbb{D}]_A` of the disc along
$`A = \sigma^{-1}(Z)` ({forward}`ContinuousMap.zeroCharge_eq_kronecker_zeroClass`). For additivity,
an embedding $`e : \mathbb{D} \to \mathbb{D}` is a homeomorphism onto its open image, and it
preserves the orientation when $`e`, read in $`\mathbb{C}`, pulls the canonical orientation of
$`\mathbb{C}` back to its restriction to $`\mathbb{D}`. The round subdisc maps $`z \mapsto c + r z`
with $`r > 0` do, being holomorphic
({name}`TauCeti.comap_coe_comp_subdisc_complexHomologicalOrientation`).

The zero charge is additive under products: if the zeros of $`f \circ \sigma` and of
$`g \circ \sigma` form compact sets, the zero charge for $`f \cdot g` is the sum of those for $`f`
and for $`g` ({forward}`ContinuousMap.zeroCharge_mul`). Along a circle in $`\mathbb{D}` enclosing
all these zeros, the direction of $`(f \cdot g) \circ \sigma` is the product of the directions of
$`f \circ \sigma` and of $`g \circ \sigma`, and degrees of circle maps add under products
({name}`ContinuousMap.circleDegree_mul`). Hence the zero charge for $`f^n` is $`n` times that for
$`f` ({forward}`ContinuousMap.zeroCharge_pow`, with no compactness hypothesis), and that for a
finite product is the sum over the factors ({forward}`ContinuousMap.zeroCharge_prod`).

If $`f \circ \sigma` extends to a function $`\varphi` holomorphic on the unit disc, a compact
$`\sigma^{-1}(Z)` is finite ({forward}`TauCeti.finite_preimage_preimage_zero`). The zero charge is
then the sum of the orders of vanishing of $`\varphi` at the points of $`\sigma^{-1}(Z)`
({forward}`ContinuousMap.zeroCharge_eq_sum_analyticOrderNatAt`), which are the local intersection
multiplicities of the disc with $`Z`, and it is positive as soon as $`\sigma` meets $`Z`
({forward}`ContinuousMap.zeroCharge_pos`). For instance, if $`f \circ \sigma` is
$`z \mapsto \prod_{a \in S} (c + r z - a)` with $`r > 0`, the zero charge is the number of points of
the multiset $`S`, counted with multiplicity, in the open disc of centre $`c` and radius $`r`
({forward}`ContinuousMap.zeroCharge_eq_card_filter_norm_sub_lt`).

The same positivity holds when $`f \circ \sigma` only extends to a $`C^1` function $`b` satisfying a
Cauchy–Riemann inequality $`\|\partial_s b + i\, \partial_t b\| \le M \|b\|` with $`M` locally
bounded ({forward}`ContinuousMap.zeroCharge_pos_of_norm_le`). By the similarity principle
({name}`TauCeti.exists_eventually_eq_mul_of_norm_le`) such a $`b` is, near each of its zeros, a
continuous nonvanishing function times a holomorphic one, so its zeros are isolated unless it
vanishes identically, and each has positive local index. This is the case of the normal coordinate
of a pseudoholomorphic disc in coordinates adapted to another, immersed, pseudoholomorphic disc, for
an almost complex structure that need not be integrable
({name (scope := "TauCeti.Geometry.Symplectic.JHolomorphic.IntersectionPositivity")}`TauCeti.zeroCharge_pos_of_cauchyRiemann`).

Now let $`Y` carry an almost complex structure $`J` and let $`f` be $`J`-holomorphic. If $`\sigma`
is the restriction of a map $`u` that is $`J`-holomorphic on the unit disc, then $`f \circ u` is
holomorphic ({name}`TauCeti.IsPseudoholomorphicOn.differentiableOn_comp`). Hence the zero charges
form a positive cohomology assignment to the zero set of $`f`
({forward}`TauCeti.PositiveCohomologyAssignment.zeroSet`), whose integer of a holomorphic disc is
the sum of the orders of vanishing of $`f` along it. No hypothesis that $`\sigma` is nonconstant is
needed.

By the product law, the sum of the assignments of the zero sets of $`J`-holomorphic $`f` and $`g`
gives a disc its zero charge for $`f \cdot g`
({forward}`TauCeti.PositiveCohomologyAssignment.charge_add_zeroSet`). For $`J`-holomorphic $`f(i)`
and positive integers $`m(i)`, the weighted sum $`\sum_i m(i) \cdot A_i` of the assignments $`A_i`
of the zero sets of the $`f(i)` gives a disc its zero charge for $`\prod_i f(i)^{m(i)}`
({forward}`TauCeti.PositiveCohomologyAssignment.charge_sum_smul_zeroSet`).

## Main definitions

* {forward_lean}`ContinuousMap.zeroCharge f σ`: the local degree of $`f \circ \sigma` at $`0`.
* {forward}`TauCeti.PositiveCohomologyAssignment.zeroSet`: the positive cohomology assignment to the
  zero set of a $`J`-holomorphic function.

## Main results

* {forward}`ContinuousMap.zeroCharge_eq_kronecker_zeroClass`: the zero charge is the relative Euler
  degree, the pairing of the zero class with the fundamental class of the disc along the zeros.
* {forward}`ContinuousMap.zeroCharge_comp`, {forward}`ContinuousMap.zeroCharge_eq_of_homotopy`,
  {forward}`ContinuousMap.zeroCharge_eq_sum_of_isOpenEmbedding`: the degree, homotopy and additivity
  laws; {forward}`ContinuousMap.zeroCharge_eq_sum` is additivity over round subdiscs.
* {forward}`ContinuousMap.zeroCharge_congr`: discs agreeing near the zeros of both have the same
  zero charge.
* {forward}`ContinuousMap.zeroCharge_mul_left`: gauge invariance under nonvanishing multipliers.
* {forward}`ContinuousMap.zeroCharge_one`: the constant function $`1` has zero charge $`0`.
* {forward}`ContinuousMap.zeroCharge_mul`, {forward}`ContinuousMap.zeroCharge_pow`,
  {forward}`ContinuousMap.zeroCharge_prod`: zero charges add under products of functions.
* {forward}`TauCeti.PositiveCohomologyAssignment.charge_add_zeroSet`,
  {forward}`TauCeti.PositiveCohomologyAssignment.charge_sum_smul_zeroSet`: the sum of the
  assignments of the zero sets of the factors of $`\prod_i f(i)^{m(i)}`, weighted by the $`m(i)`, is
  its zero charge.
* {forward}`ContinuousMap.zeroCharge_eq_degree_toBasedLoop`: the zero charge is the winding number
  along a circle enclosing the zeros.
* {forward}`TauCeti.finite_preimage_preimage_zero`: if $`f \circ \sigma` extends holomorphically, a
  compact $`\sigma^{-1}(Z)` is finite.
* {forward}`ContinuousMap.zeroCharge_eq_sum_analyticOrderNatAt`: if $`f \circ \sigma` extends
  holomorphically, the zero charge is the sum of the orders of vanishing.
* {forward}`ContinuousMap.zeroCharge_eq_card_filter_norm_sub_lt`: the zero charge of a product of
  affine factors $`c + r z - a` counts the points $`a` in the open disc of centre $`c` and radius
  $`r`.
* {forward}`ContinuousMap.zeroCharge_pos`: it is positive on such discs meeting $`Z`.
* {forward}`TauCeti.finite_preimage_preimage_zero_of_norm_le`: if $`f \circ \sigma` extends to a
  function satisfying a Cauchy–Riemann inequality, a compact $`\sigma^{-1}(Z)` is finite.
* {forward}`ContinuousMap.zeroCharge_pos_of_norm_le`: it is positive on discs meeting $`Z` along
  which $`f` satisfies a Cauchy–Riemann inequality.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
* A. Dold, _Lectures on Algebraic Topology_, Springer, 1972, Chapter VIII, §4.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  AMS Colloquium Publications 52, 2012, Section 2.3 (the similarity principle).
-/

public section

noncomputable section

open Filter Metric Set Topology TauCeti
open TauCeti.Complex.UnitDisc
open scoped Complex.UnitDisc Manifold ContDiff

section ZeroCharge

variable {Y : Type*} [TopologicalSpace Y]

/-! ### The zero charge of a disc -/

namespace ContinuousMap

/-- The *zero charge* of a disc $`\sigma : \mathbb{D} \to Y` for a continuous function
$`f : Y \to \mathbb{C}`: the local degree at $`0` of $`f \circ \sigma`, for the canonical
orientation of $`\mathbb{C}` on the target and its restriction to $`\mathbb{D}` on the source. It
counts the zeros of $`f \circ \sigma` with their topological multiplicities, and is $`0` when the
zero set of $`f \circ \sigma` is not compact. -/
def zeroCharge (f : C(Y, ℂ)) (σ : C(𝔻, Y)) : ℤ :=
  ((complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe).localDegree
    (complexHomologicalOrientation ℂ) Complex.finrank_real_complex (f.comp σ) 0

/-- *The zero charge does not depend on the orientation.* It is the local degree of
$`f \circ \sigma` at $`0` for every orientation {lean}`o` of $`\mathbb{C}`, used on the target and
restricted to $`\mathbb{D}` on the source: reversing {lean}`o` reverses both. -/
theorem zeroCharge_eq_localDegree (o : HomologicalOrientation ℂ ℂ 2) (f : C(Y, ℂ))
    (σ : C(𝔻, Y)) :
    zeroCharge f σ = (o.comap Complex.UnitDisc.isOpenEmbedding_coe).localDegree o
      Complex.finrank_real_complex (f.comp σ) 0 :=
  (HomologicalOrientation.localDegree_comap_self_eq _ Complex.finrank_real_complex o _ _ _).symm

/-- *The zero charge is the relative Euler degree.* When the zero set $`A = \sigma^{-1}(f^{-1}(0))`
is compact, the zero charge of {lean}`σ` is the Kronecker pairing of the zero class of
$`f \circ \sigma` ({name}`ContinuousMap.zeroClass`), the relative Euler class in
$`H^2(\mathbb{D}, \mathbb{D} \setminus A; \mathbb{Z})` of $`f \circ \sigma` read as a section of the
trivial complex line, with the fundamental class $`[\mathbb{D}]_A` of the disc along $`A`. -/
theorem zeroCharge_eq_kronecker_zeroClass {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) :
    zeroCharge f σ =
      (((TopPair.ofSubset (((f.comp σ) ⁻¹' {0})ᶜ : Set (TopCat.of 𝔻))).singularKronecker ℤ 2
        ((f.comp σ).zeroClass fun _ hz ↦ hz)).hom
        (((complexHomologicalOrientation ℂ).comap
          Complex.UnitDisc.isOpenEmbedding_coe).fundamentalClassOn
          Complex.finrank_real_complex h)).down :=
  ((f.comp σ).kronecker_zeroClass_fundamentalClassOn _ _ _
    complexHomologicalOrientation_complex_zero h).symm

/-- The zero charge vanishes when the zero set of $`f \circ \sigma` is not compact. -/
@[simp]
theorem zeroCharge_of_not_isCompact {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : ¬IsCompact (σ ⁻¹' (f ⁻¹' {0}))) : zeroCharge f σ = 0 :=
  HomologicalOrientation.localDegree_of_not_isCompact _ _ _ _ h

/-- *Vacuum.* The zero charge of a disc missing the zero set of {lean}`f` vanishes. -/
theorem zeroCharge_eq_zero_of_forall_ne_zero {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : ∀ z, f (σ z) ≠ 0) : zeroCharge f σ = 0 :=
  HomologicalOrientation.localDegree_eq_zero_of_notMem_range _ _ _ Complex.finrank_real_complex _
    fun ⟨z, hz⟩ ↦ h z hz

/-- *Homotopy invariance.* The zero charge is constant along a homotopy of discs whose total
preimage of the zero set of {lean}`f` in $`[0, 1] \times \mathbb{D}` is compact. -/
theorem zeroCharge_eq_of_homotopy (f : C(Y, ℂ)) {σ₀ σ₁ : C(𝔻, Y)} (F : σ₀.Homotopy σ₁)
    (hF : IsCompact ((F : unitInterval × 𝔻 → Y) ⁻¹' (f ⁻¹' {0}))) :
    zeroCharge f σ₀ = zeroCharge f σ₁ :=
  HomologicalOrientation.localDegree_eq_of_homotopy_of_isCompact _ _ _ Complex.finrank_real_complex
    ((ContinuousMap.Homotopy.refl f).comp F) hF

/-- *The degree law.* For a proper reparametrization $`\theta : \mathbb{D} \to \mathbb{D}` of a disc
{lean}`σ` with compact preimage of the zero set of {lean}`f`, the zero charge of
$`\sigma \circ \theta` is $`\deg \theta` times that of {lean}`σ`, the degree being taken for any
orientation {lean}`o` of $`\mathbb{D}` on both sides. -/
theorem zeroCharge_comp (o : HomologicalOrientation 𝔻 ℂ 2) {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) {θ : C(𝔻, 𝔻)} (hθ : IsProperMap θ) :
    zeroCharge f (σ.comp θ) = o.degree o Complex.finrank_real_complex θ * zeroCharge f σ := by
  set O := (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe
  rw [O.degree_self_eq Complex.finrank_real_complex o, zeroCharge, zeroCharge,
    ← ContinuousMap.comp_assoc]
  exact O.localDegree_comp O _ Complex.finrank_real_complex Complex.finrank_real_complex
    Complex.finrank_real_complex h hθ

/-- *Additivity over embedded subdiscs.* Let $`e_i : \mathbb{D} \to \mathbb{D}` be finitely many
open embeddings that preserve the orientation, in the sense that $`e_i` read in $`\mathbb{C}` pulls
the canonical orientation of $`\mathbb{C}` back to its restriction to $`\mathbb{D}`, with pairwise
disjoint images containing the compact preimage $`\sigma^{-1}(f^{-1}(0))`. Then the zero charge of
{lean}`σ` is the sum of the zero charges of its restrictions $`\sigma \circ e_i`. The family may be
empty. -/
theorem zeroCharge_eq_sum_of_isOpenEmbedding {ι : Type} [Fintype ι] {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) (e : ι → C(𝔻, 𝔻)) (he : ∀ i, IsOpenEmbedding (e i))
    (ho : ∀ i, (complexHomologicalOrientation ℂ).comap
      (Complex.UnitDisc.isOpenEmbedding_coe.comp (he i)) =
        (complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hcov : ∀ z, f (σ z) = 0 → ∃ i, z ∈ range (e i)) :
    zeroCharge f σ = ∑ i, zeroCharge f (σ.comp (e i)) := by
  set o := complexHomologicalOrientation ℂ
  set O := o.comap Complex.UnitDisc.isOpenEmbedding_coe
  -- The images of the embeddings, as open subsets of `𝔻`.
  let U (i : ι) : TopologicalSpace.Opens 𝔻 := ⟨range (e i), (he i).isOpen_range⟩
  rw [zeroCharge, O.localDegree_eq_sum o _ Complex.finrank_real_complex (f.comp σ) h (U := U)
    (fun i j hij ↦ (hdisj hij).mono inter_subset_right inter_subset_right)
    fun z hz ↦ mem_iUnion.2 (hcov z hz)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- The embedding `e i`, read as a map onto its image `U i`.
  let e' : C(𝔻, U i) := ⟨fun z ↦ ⟨e i z, mem_range_self z⟩, (e i).continuous.subtype_mk _⟩
  have he' : IsOpenEmbedding e' :=
    (IsOpenEmbedding.of_comp_iff _ (U i).isOpenEmbedding').1 (he i)
  have hsurj : Function.Surjective e' := fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩
  have hO : (O.comap (U i).isOpenEmbedding').comap he' = O := by
    rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap]
    exact ho i
  rw [← O.comap (U i).isOpenEmbedding' |>.localDegree_comap o _ Complex.finrank_real_complex he' _
    fun z _ ↦ hsurj z, hO, zeroCharge]
  -- `Subtype.val ∘ e'` is `e i` by the construction of `e'`.
  congr 1

/-- *Additivity.* If finitely many disjoint round discs $`B(c_i, r_i) \subseteq \mathbb{D}` contain
the compact preimage $`\sigma^{-1}(f^{-1}(0))`, the zero charge of {lean}`σ` is the sum of the zero
charges of its restrictions $`\sigma \circ s_i` to them, where $`s_i` is
{name}`TauCeti.Complex.UnitDisc.subdisc` applied to $`c_i` and $`r_i`. The family may be empty. -/
theorem zeroCharge_eq_sum {ι : Type} [Fintype ι] {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) (c : ι → ℂ) (r : ι → ℝ) (hc : ∀ i, ‖c i‖ + r i ≤ 1)
    (hr : ∀ i, 0 < r i) (hdisj : Pairwise fun i j ↦ Disjoint (ball (c i) (r i)) (ball (c j) (r j)))
    (hcov : ∀ z, f (σ z) = 0 → ∃ i, (z : ℂ) ∈ ball (c i) (r i)) :
    zeroCharge f σ = ∑ i, zeroCharge f (σ.comp (subdisc (c i) (r i) (hc i) (hr i))) :=
  zeroCharge_eq_sum_of_isOpenEmbedding h _ (fun _ ↦ isOpenEmbedding_subdisc)
    (fun _ ↦ comap_coe_comp_subdisc_complexHomologicalOrientation)
    (fun _ _ hij ↦ disjoint_range_subdisc (hdisj hij)) fun z hz ↦
      (hcov z hz).imp fun _ ↦ mem_range_subdisc.2

/-- *The zero charge only depends on the disc near its zeros.* If two discs {lean}`σ` and {lean}`σ'`
agree on an open set $`W \subseteq \mathbb{D}` containing the zeros of both $`f \circ \sigma` and
$`f \circ \sigma'`, they have the same zero charge. -/
theorem zeroCharge_congr {f : C(Y, ℂ)} {σ σ' : C(𝔻, Y)} {W : Set 𝔻} (hW : IsOpen W)
    (hσσ' : ∀ z ∈ W, σ z = σ' z) (hσ : ∀ z, f (σ z) = 0 → z ∈ W)
    (hσ' : ∀ z, f (σ' z) = 0 → z ∈ W) :
    zeroCharge f σ = zeroCharge f σ' := by
  refine HomologicalOrientation.localDegree_congr _ _ _ Complex.finrank_real_complex
    (eventually_nhdsSet_iff_exists.2 ⟨W, hW, fun z hz ↦ hσ z hz, fun z hz ↦ ?_⟩) fun z hz ↦ ?_
  · simp [hσσ' z hz]
  · simp only [Set.mem_preimage, ContinuousMap.comp_apply, Set.mem_singleton_iff] at hz ⊢
    rwa [hσσ' z (hσ' z hz)]

/-- The zero charge of {lean}`σ` for {lean}`f` is the zero charge of the disc $`f \circ \sigma` in
$`\mathbb{C}` for the identity of $`\mathbb{C}`. -/
@[simp]
theorem id_zeroCharge_comp (f : C(Y, ℂ)) (σ : C(𝔻, Y)) :
    (ContinuousMap.id ℂ).zeroCharge (f.comp σ) = f.zeroCharge σ := by
  rw [zeroCharge, zeroCharge, ContinuousMap.id_comp]

/-- *Gauge invariance.* Multiplying {lean}`f` by a function {lean}`u` that vanishes nowhere along
{lean}`σ` does not change the zero charge of {lean}`σ`. In particular the framed charge of a disc
does not depend on the trivialization of the line in which the framing section is read. -/
theorem zeroCharge_mul_left {u : C(Y, ℂ)} (f : C(Y, ℂ)) {σ : C(𝔻, Y)} (hu : ∀ z, u (σ z) ≠ 0) :
    zeroCharge (u * f) σ = zeroCharge f σ := by
  -- On the contractible disc, `u ∘ σ` is homotopic to the constant `1` through nonvanishing
  -- functions, and multiplying `f ∘ σ` by such a homotopy does not move its zeros.
  have hfib : σ ⁻¹' ((u * f) ⁻¹' {0}) = σ ⁻¹' (f ⁻¹' {0}) := by
    ext z
    simp [hu z]
  by_cases hc : IsCompact (σ ⁻¹' (f ⁻¹' {0}))
  swap
  · rw [zeroCharge_of_not_isCompact hc, zeroCharge_of_not_isCompact (hfib ▸ hc)]
  -- The unit `u ∘ σ` is null-homotopic, since `𝔻` is contractible and `ℂˣ` is path connected.
  let v : C(𝔻, ℂˣ) := ⟨fun z ↦ Units.mk0 (u (σ z)) (hu z),
    Units.isEmbedding_val₀.continuous_iff.2 <| by
      simpa [Function.comp_def] using (u.comp σ).continuous⟩
  obtain ⟨w, hw⟩ := (id_nullhomotopic 𝔻).comp_right v
  obtain ⟨G⟩ := hw.trans (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined w 1))
  -- Multiplying `f ∘ σ` by `G` moves `(u * f) ∘ σ` to `f ∘ σ` and keeps the zeros in place.
  let H : ((u * f).comp σ).Homotopy (f.comp σ) :=
    { toFun := fun p ↦ (G p : ℂ) * f (σ p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by simp [v]
      map_one_left := fun z ↦ by simp }
  have hHp (p : unitInterval × 𝔻) : H p = (G p : ℂ) * f (σ p.2) := rfl
  have hH : (H : unitInterval × 𝔻 → ℂ) ⁻¹' {0} = univ ×ˢ (σ ⁻¹' (f ⁻¹' {0})) := by
    ext p
    simp [hHp]
  exact HomologicalOrientation.localDegree_eq_of_homotopy_of_isCompact _ _ _
    Complex.finrank_real_complex H (hH ▸ isCompact_univ.prod hc)

/-- *Gauge invariance for discs in $`\mathbb{C}`.* Multiplying a disc
$`c : \mathbb{D} \to \mathbb{C}` by a function {lean}`u` that vanishes nowhere does not change its
zero charge for the identity of $`\mathbb{C}`. -/
theorem id_zeroCharge_mul_left {u : C(𝔻, ℂ)} (c : C(𝔻, ℂ)) (hu : ∀ z, u z ≠ 0) :
    (ContinuousMap.id ℂ).zeroCharge (u * c) = (ContinuousMap.id ℂ).zeroCharge c := by
  have h := zeroCharge_mul_left c (σ := ContinuousMap.id 𝔻) hu
  rwa [← id_zeroCharge_comp (u * c) (ContinuousMap.id 𝔻), ← id_zeroCharge_comp c,
    ContinuousMap.comp_id, ContinuousMap.comp_id] at h

/-- *The zero charge is a winding number.* If every zero of $`f \circ \sigma` lies in the open disc
of radius $`r > 0` about {lean}`z₀`, whose closure lies in $`\mathbb{D}`, then the zero charge of
{lean}`σ` is the degree of the boundary direction map
$`\zeta \mapsto f(\sigma(z_0 + r \zeta)) / \|f(\sigma(z_0 + r \zeta))\|`: the number of times
{lean}`f` winds around $`0` along the image of the circle. -/
theorem zeroCharge_eq_degree_toBasedLoop {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hz₀ : closedBall z₀ r ⊆ ball 0 1)
    (hzero : ∀ z : 𝔻, f (σ z) = 0 → (z : ℂ) ∈ ball z₀ r) {u : C(Circle, Circle)}
    (hu : ∀ (ζ : Circle) (hζ : ‖z₀ + r * ζ‖ < 1),
      (u ζ : ℂ) = f (σ (Complex.UnitDisc.mk _ hζ)) / ‖f (σ (Complex.UnitDisc.mk _ hζ))‖) :
    zeroCharge f σ = Circle.degree u.toBasedLoop := by
  set o := complexHomologicalOrientation ℂ
  -- The unit disc, as an open subset of `ℂ`, and the identification of `𝔻` with it.
  let U : TopologicalSpace.Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
  let e : C(𝔻, U) := ⟨fun z ↦ ⟨z, mem_ball_zero_iff.2 z.norm_lt_one⟩,
    Complex.UnitDisc.continuous_coe.subtype_mk _⟩
  let e' : C(U, 𝔻) := ⟨fun w ↦ Complex.UnitDisc.mk w (mem_ball_zero_iff.1 w.property),
    Complex.UnitDisc.isEmbedding_coe.continuous_iff.2 continuous_subtypeVal⟩
  have he : IsOpenEmbedding e := (IsOpenEmbedding.of_comp_iff _ U.isOpenEmbedding').1
    Complex.UnitDisc.isOpenEmbedding_coe
  have hcomp : f.comp σ = ((f.comp σ).comp e').comp e := ContinuousMap.ext fun z ↦ by
    simp [e, e', Complex.UnitDisc.mk_coe]
  rw [zeroCharge, hcomp, ← o.comap_comap_of_comp_eq U.isOpenEmbedding' he
      Complex.UnitDisc.isOpenEmbedding_coe rfl,
    (o.comap U.isOpenEmbedding').localDegree_comap o _ Complex.finrank_real_complex he _
      fun w _ ↦ ⟨e' w, rfl⟩]
  refine o.localDegree_comap_eq_degree_toBasedLoop hr hz₀ (fun w hw ↦ ?_) fun ζ hζ ↦ ?_
  · exact hzero (e' w) hw
  · exact hu ζ (mem_ball_zero_iff.1 hζ)

/-! ### Products -/

/-- The constant function $`1` has zero charge $`0` along every disc. -/
@[simp]
theorem zeroCharge_one (σ : C(𝔻, Y)) : zeroCharge 1 σ = 0 :=
  zeroCharge_eq_zero_of_forall_ne_zero fun _ ↦ one_ne_zero

/-- The zero charge of {lean}`σ` is the degree of the direction of $`f \circ \sigma` along the
circle of radius $`r < 1` about $`0`, when every zero of $`f \circ \sigma` has norm less than
{lean}`r`. -/
private theorem zeroCharge_eq_circleDegree {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {r : ℝ} (hr : 0 < r)
    (hr₁ : r < 1) (hzero : ∀ z : 𝔻, f (σ z) = 0 → ‖(z : ℂ)‖ < r)
    (hne : ∀ ζ : Circle, f (σ (radialRetractionToUnitDisc r hr.le hr₁ (r * ζ))) ≠ 0) :
    zeroCharge f σ = (normalizeToCircle ⟨fun ζ : Circle ↦
      f (σ (radialRetractionToUnitDisc r hr.le hr₁ (r * ζ))), by fun_prop⟩ hne).circleDegree := by
  rw [← Circle.degree_toBasedLoop]
  refine zeroCharge_eq_degree_toBasedLoop hr (closedBall_subset_ball hr₁)
    (fun z hz ↦ mem_ball_zero_iff.2 (hzero z hz)) fun ζ hζ ↦ ?_
  -- On the circle of radius `r`, the radial retraction is the identity.
  have hmk : Complex.UnitDisc.mk _ hζ = radialRetractionToUnitDisc r hr.le hr₁ (r * ζ) := by
    rw [← Complex.UnitDisc.coe_inj, Complex.UnitDisc.coe_mk,
      coe_radialRetractionToUnitDisc_apply_of_norm_le (by simp [abs_of_pos hr]), zero_add]
  rw [coe_normalizeToCircle_apply, ContinuousMap.coe_mk, hmk]

/-- *Multiplicativity.* If the zeros of $`f \circ \sigma` and of $`g \circ \sigma` form compact
subsets of the disc, the zero charge of {lean}`σ` for $`f \cdot g` is the sum of its zero charges
for {lean}`f` and for {lean}`g`. -/
theorem zeroCharge_mul {f g : C(Y, ℂ)} {σ : C(𝔻, Y)} (hf : IsCompact (σ ⁻¹' (f ⁻¹' {0})))
    (hg : IsCompact (σ ⁻¹' (g ⁻¹' {0}))) :
    zeroCharge (f * g) σ = zeroCharge f σ + zeroCharge g σ := by
  obtain ⟨ρ₀, r, hρ₀, hρ₀r, hr₁, hK⟩ :=
    Complex.UnitDisc.exists_forall_norm_lt_of_isCompact (hf.union hg)
  have hr : 0 < r := hρ₀.trans_lt hρ₀r
  set R := radialRetractionToUnitDisc r hr.le hr₁
  -- The zeros of `f ∘ σ` and of `g ∘ σ` lie inside the circle of radius `r`, and `R` maps that
  -- circle to itself.
  have hlt {z : 𝔻} (hz : f (σ z) = 0 ∨ g (σ z) = 0) : ‖(z : ℂ)‖ < r := (hK z hz).trans hρ₀r
  have hnorm (ζ : Circle) : ‖(R (r * ζ) : ℂ)‖ = r := by
    rw [norm_coe_radialRetractionToUnitDisc_apply]
    simp [abs_of_pos hr]
  have hfne (ζ : Circle) : f (σ (R (r * ζ))) ≠ 0 := fun h ↦ (hlt (.inl h)).ne (hnorm ζ)
  have hgne (ζ : Circle) : g (σ (R (r * ζ))) ≠ 0 := fun h ↦ (hlt (.inr h)).ne (hnorm ζ)
  rw [zeroCharge_eq_circleDegree hr hr₁ (fun z hz ↦ hlt (by simpa using hz))
      (fun ζ ↦ by simpa using mul_ne_zero (hfne ζ) (hgne ζ)),
    zeroCharge_eq_circleDegree hr hr₁ (fun z hz ↦ hlt (.inl hz)) hfne,
    zeroCharge_eq_circleDegree hr hr₁ (fun z hz ↦ hlt (.inr hz)) hgne, ← circleDegree_mul]
  congr 1
  ext ζ
  simp [mul_div_mul_comm]

/-- The zeros of $`f^n \circ \sigma` form a compact set when those of $`f \circ \sigma` do. -/
private theorem isCompact_preimage_preimage_pow_zero {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (hf : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) (n : ℕ) : IsCompact (σ ⁻¹' ((f ^ n) ⁻¹' {0})) :=
  hf.of_isClosed_subset ((isClosed_singleton.preimage (f ^ n).continuous).preimage σ.continuous)
    fun z hz ↦ eq_zero_of_pow_eq_zero (by simpa using hz)

/-- The zero charge of {lean}`σ` for $`f^n` is {lean}`n` times its zero charge for {lean}`f`. If the
zeros of $`f \circ \sigma` do not form a compact set, neither do those of $`f^n \circ \sigma` for
$`n \ne 0`, and both zero charges vanish. -/
@[simp]
theorem zeroCharge_pow (f : C(Y, ℂ)) (σ : C(𝔻, Y)) (n : ℕ) :
    zeroCharge (f ^ n) σ = n * zeroCharge f σ := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hf : IsCompact (σ ⁻¹' (f ⁻¹' {0}))
    · rw [pow_succ, zeroCharge_mul (isCompact_preimage_preimage_pow_zero hf n) hf, ih]
      push_cast
      ring
    · have hfib : σ ⁻¹' ((f ^ (n + 1)) ⁻¹' {0}) = σ ⁻¹' (f ⁻¹' {0}) := by
        ext z
        simp
      rw [zeroCharge_of_not_isCompact hf, zeroCharge_of_not_isCompact (hfib ▸ hf), mul_zero]

/-- The zero charge of {lean}`σ` for a finite product {lean}`∏ i ∈ s, f i` is the sum of its zero
charges for the factors, when the zeros of each $`f i \circ \sigma` form a compact subset of the
disc. -/
theorem zeroCharge_prod {ι : Type*} (s : Finset ι) {f : ι → C(Y, ℂ)} {σ : C(𝔻, Y)}
    (hf : ∀ i ∈ s, IsCompact (σ ⁻¹' (f i ⁻¹' {0}))) :
    zeroCharge (∏ i ∈ s, f i) σ = ∑ i ∈ s, zeroCharge (f i) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, IsCompact (σ ⁻¹' (f j ⁻¹' {0})) := fun j hj ↦ hf j (by simp [hj])
    -- The zeros of the product along `σ` are those of its factors.
    have hprod : IsCompact (σ ⁻¹' (⇑(∏ j ∈ s, f j) ⁻¹' {0})) :=
      (s.isCompact_biUnion hs).of_isClosed_subset
        ((isClosed_singleton.preimage (∏ j ∈ s, f j).continuous).preimage σ.continuous)
        fun z hz ↦ by simpa [Finset.prod_eq_zero_iff] using hz
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zeroCharge_mul (hf i (by simp)) hprod,
      ih hs]

end ContinuousMap

/-! ### Discs along which $`f` is holomorphic -/

namespace TauCeti

/-- If $`\sigma^{-1}(f^{-1}(0))` is compact, an extension {lean}`φ` of $`f \circ \sigma` to
$`\mathbb{C}` does not vanish identically on the unit disc: otherwise the whole disc, which is not
compact, would be that preimage. -/
private theorem exists_mem_ball_ne_zero {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) {φ : ℂ → ℂ} (hφ : ∀ z : 𝔻, φ z = f (σ z)) :
    ∃ w ∈ ball (0 : ℂ) 1, φ w ≠ 0 := by
  by_contra! hzero
  have huniv : σ ⁻¹' (f ⁻¹' {0}) = univ := eq_univ_of_forall fun z ↦ by
    simpa [hφ z] using hzero z (mem_ball_zero_iff.2 z.norm_lt_one)
  exact noncompact_univ 𝔻 (huniv ▸ h)

/-- If $`f \circ \sigma` extends to a $`C^1` function {lean}`b` on the unit disc satisfying the
Cauchy–Riemann inequality $`\|\partial_s b + i\, \partial_t b\| \le M \|b\|` and
$`\sigma^{-1}(f^{-1}(0))` is compact, the zeros of {lean}`b` do not accumulate at any point of the
disc: otherwise {lean}`b` would vanish on it. -/
private theorem eventually_ne_zero_of_norm_le {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) {b : ℂ → ℂ} (hb : ∀ z : 𝔻, b z = f (σ z))
    (hbC : ContDiffOn ℝ 1 b (ball 0 1)) {M : ℂ → ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ b z 1 + Complex.I • fderiv ℝ b z Complex.I‖ ≤
      M z * ‖b z‖) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∀ᶠ w in 𝓝[≠] z, b w ≠ 0 := by
  obtain ⟨w₀, hw₀, hbw₀⟩ := exists_mem_ball_ne_zero h hb
  by_contra hfreq
  have h0 := eqOn_zero_of_frequently_eq_zero_of_norm_add_I_smul_le isOpen_ball
    (convex_ball _ _).isPreconnected hbC hM hle hz (by simpa using hfreq)
  exact hbw₀ (h0 hw₀)

/-- *Finiteness for nearly holomorphic discs.* If $`f \circ \sigma` extends to a $`C^1` function
{lean}`b` on the unit disc satisfying the Cauchy–Riemann inequality
$`\|\partial_s b + i\, \partial_t b\| \le M \|b\|`, for a function {lean}`M` bounded above near
every point of the disc, a compact preimage $`\sigma^{-1}(f^{-1}(0))` is finite: by the similarity
principle the zeros of {lean}`b` are isolated. For $`M = 0` this is
{forward}`TauCeti.finite_preimage_preimage_zero`. -/
theorem finite_preimage_preimage_zero_of_norm_le {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) {b : ℂ → ℂ} (hb : ∀ z : 𝔻, b z = f (σ z))
    (hbC : ContDiffOn ℝ 1 b (ball 0 1)) {M : ℂ → ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ b z 1 + Complex.I • fderiv ℝ b z Complex.I‖ ≤
      M z * ‖b z‖) :
    (σ ⁻¹' (f ⁻¹' {0})).Finite := by
  -- The image of the preimage in `ℂ` is compact and discrete, so finite.
  have himg : IsDiscrete (((↑) : 𝔻 → ℂ) '' (σ ⁻¹' (f ⁻¹' {0}))) := by
    refine isDiscrete_iff_nhdsNE.2 fun _ ⟨z, _, hzx⟩ ↦ inf_principal_eq_bot.2 ?_
    subst hzx
    filter_upwards [eventually_ne_zero_of_norm_le h hb hbC hM hle
      (mem_ball_zero_iff.2 z.norm_lt_one)] with w hw ⟨w', hw', hww'⟩
    subst hww'
    exact hw (by simpa [hb w'] using hw')
  exact ((h.image Complex.UnitDisc.continuous_coe).finite himg).of_finite_image
    Complex.UnitDisc.coe_injective.injOn

/-- A function holomorphic on the unit disc is of class $`C^1` there and satisfies the
Cauchy–Riemann equation $`\partial_s \varphi + i\, \partial_t \varphi = 0`, the Cauchy–Riemann
inequality with $`M = 0`. -/
private theorem contDiffOn_and_norm_add_I_smul_le_zero {φ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ (ball 0 1)) :
    ContDiffOn ℝ 1 φ (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      ‖fderiv ℝ φ z 1 + Complex.I • fderiv ℝ φ z Complex.I‖ ≤ (0 : ℂ → ℝ) z * ‖φ z‖ := by
  refine ⟨(hφd.contDiffOn isOpen_ball).restrict_scalars ℝ, fun z hz ↦ ?_⟩
  rw [(hφd.differentiableAt (isOpen_ball.mem_nhds hz)).fderiv_restrictScalars ℝ]
  simp [← mul_assoc]

/-- *Finiteness.* If $`f \circ \sigma` extends to a function {lean}`φ` holomorphic on the unit disc,
a compact preimage $`\sigma^{-1}(f^{-1}(0))` is finite: the zeros of {lean}`φ` are isolated. This is
the case $`M = 0` of {name}`TauCeti.finite_preimage_preimage_zero_of_norm_le`. -/
theorem finite_preimage_preimage_zero {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) {φ : ℂ → ℂ} (hφ : ∀ z : 𝔻, φ z = f (σ z))
    (hφd : DifferentiableOn ℂ φ (ball 0 1)) :
    (σ ⁻¹' (f ⁻¹' {0})).Finite :=
  finite_preimage_preimage_zero_of_norm_le h hφ (contDiffOn_and_norm_add_I_smul_le_zero hφd).1
    (fun _ _ ↦ ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩)
    (contDiffOn_and_norm_add_I_smul_le_zero hφd).2

/-- The local index of $`f \circ \sigma` at a zero {lean}`z` is the order of vanishing at {lean}`z`
of a holomorphic extension {lean}`φ` of $`f \circ \sigma`. -/
private theorem localIndex_eq_analyticOrderNatAt {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {φ : ℂ → ℂ}
    (hφ : ∀ z : 𝔻, φ z = f (σ z)) (hφd : DifferentiableOn ℂ φ (ball 0 1)) {z : 𝔻}
    (hz : f (σ z) = 0) :
    ((complexHomologicalOrientation ℂ).comap Complex.UnitDisc.isOpenEmbedding_coe).localIndex
      (complexHomologicalOrientation ℂ) (f.comp σ) z = analyticOrderNatAt φ z := by
  have key := HomologicalOrientation.localIndex_comap_eq_analyticOrderNatAt_sub
    (complexHomologicalOrientation ℂ) Complex.UnitDisc.isOpenEmbedding_coe IsOpenEmbedding.id
    (f := f.comp σ) (φ := φ) (x := z) (Eventually.of_forall fun w ↦ hφ w)
    (hφd.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 z.norm_lt_one)))
  rw [HomologicalOrientation.comap_id] at key
  rw [key, hφ z, hz]
  simp only [sub_zero]

end TauCeti

namespace ContinuousMap

/-- *The zero charge counts orders of vanishing.* If $`f \circ \sigma` extends to a function
{lean}`φ` holomorphic on the unit disc, and $`\sigma^{-1}(f^{-1}(0))` is the finite set {lean}`s`,
then the zero charge of {lean}`σ` is the sum over {lean}`s` of the orders of vanishing of {lean}`φ`:
the local intersection multiplicities of the disc with $`f^{-1}(0)`. -/
theorem zeroCharge_eq_sum_analyticOrderNatAt {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {φ : ℂ → ℂ}
    (hφ : ∀ z : 𝔻, φ z = f (σ z)) (hφd : DifferentiableOn ℂ φ (ball 0 1)) (s : Finset 𝔻)
    (hs : ∀ z, f (σ z) = 0 ↔ z ∈ s) :
    zeroCharge f σ = ∑ z ∈ s, (analyticOrderNatAt φ z : ℤ) := by
  have hfib : (f.comp σ) ⁻¹' {0} = s := by
    ext z
    simp [hs z]
  have hfin : ((f.comp σ) ⁻¹' {0}).Finite := hfib ▸ s.finite_toSet
  have hs' : hfin.toFinset = s := by
    ext z
    simp [hs z]
  rw [zeroCharge, HomologicalOrientation.localDegree_eq_sum_localIndex _ _ _
    Complex.finrank_real_complex _ hfin, hs']
  exact Finset.sum_congr rfl fun z hz ↦
    TauCeti.localIndex_eq_analyticOrderNatAt hφ hφd ((hs z).2 hz)

/-- If $`f \circ \sigma` is $`z \mapsto \prod_{a \in S} (c + r z - a)` with $`r \ne 0`, the zeros of
$`f \circ \sigma` form a finite, hence compact, subset of the disc. -/
theorem isCompact_preimage_preimage_zero_of_eq_multisetProd {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {c : ℂ}
    {r : ℝ} (hr : r ≠ 0) {S : Multiset ℂ}
    (hf : ∀ z : 𝔻, f (σ z) = (S.map fun a ↦ c + r * (z : ℂ) - a).prod) :
    IsCompact (σ ⁻¹' (f ⁻¹' {0})) := by
  refine Set.Finite.isCompact (((S.map fun a ↦ (a - c) / r).toFinset.finite_toSet.preimage
    Complex.UnitDisc.coe_injective.injOn).subset fun z hz ↦ ?_)
  obtain ⟨a, ha, hz⟩ : ∃ a ∈ S, c + r * (z : ℂ) - a = 0 := by
    simpa [hf, Multiset.prod_eq_zero_iff] using hz
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  simp only [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_map]
  exact ⟨a, ha, by field_simp; linear_combination -hz⟩

/-- Along a section {lean}`σ` of {lean}`f`, {lean}`∀ z : 𝔻, f (σ z) = z`, the zeros of
$`f \circ \sigma \circ \theta` are the zeros of the reparametrization
$`\theta : \mathbb{D} \to \mathbb{D}`. -/
theorem preimage_comp_preimage_zero_of_apply_eq_coe {f : C(Y, ℂ)} {σ : C(𝔻, Y)}
    (hσ : ∀ z : 𝔻, f (σ z) = z) (θ : C(𝔻, 𝔻)) :
    (σ.comp θ) ⁻¹' (f ⁻¹' {0}) = θ ⁻¹' {0} := by
  ext z
  simp [hσ, Complex.UnitDisc.coe_eq_zero]

/-- A section {lean}`σ` of {lean}`f`, $`f(\sigma(z)) = z`, meets the zero set {lean}`Z` of {lean}`f`
only at the centre of the disc, so its preimage of {lean}`Z` is compact. -/
theorem isCompact_preimage_of_apply_eq_coe {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {Z : Set Y}
    (hZ : ∀ y, y ∈ Z ↔ f y = 0) (hσ : ∀ z : 𝔻, f (σ z) = z) : IsCompact (σ ⁻¹' Z) := by
  have : σ ⁻¹' Z = {0} := by
    ext z
    simp [hZ, hσ, Complex.UnitDisc.coe_eq_zero]
  rw [this]
  exact isCompact_singleton

/-- *The zero charge of an affine disc.* If $`f \circ \sigma` is $`z \mapsto c + r z - a` with
$`r > 0`, the zero charge of {lean}`σ` is $`1` when {lean}`a` lies in the open disc of centre
{lean}`c` and radius {lean}`r`, and $`0` otherwise. -/
theorem zeroCharge_eq_ite_norm_sub_lt {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {c a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ z : 𝔻, f (σ z) = c + r * (z : ℂ) - a) :
    zeroCharge f σ = if ‖a - c‖ < r then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  split_ifs with ha
  · -- The only zero is `z₀ = (a - c) / r`, a simple zero of the affine function.
    have hz₀ : ‖(a - c) / r‖ < 1 := by
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    set z₀ : 𝔻 := Complex.UnitDisc.mk _ hz₀
    have hs (z : 𝔻) : f (σ z) = 0 ↔ z ∈ ({z₀} : Finset 𝔻) := by
      rw [hf, Finset.mem_singleton, ← Complex.UnitDisc.coe_inj, Complex.UnitDisc.coe_mk]
      constructor <;> intro h
      · field_simp
        linear_combination h
      · rw [h]
        field_simp
        ring
    rw [zeroCharge_eq_sum_analyticOrderNatAt (φ := fun w ↦ c + r * w - a)
      (fun z ↦ (hf z).symm) (by fun_prop) _ hs, Finset.sum_singleton]
    have h1 : analyticOrderAt (fun w : ℂ ↦ c + r * w - a) z₀ = 1 := by
      refine AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by fun_prop) ?_ ?_
      · rw [Complex.UnitDisc.coe_mk]
        field_simp
        ring
      · have hd : HasDerivAt (fun w : ℂ ↦ c + r * w - a) r (z₀ : ℂ) := by
          simpa using ((hasDerivAt_id (z₀ : ℂ)).const_mul (r : ℂ)).const_add c |>.sub_const a
        rwa [hd.deriv]
    simp [analyticOrderNatAt, h1]
  · refine zeroCharge_eq_zero_of_forall_ne_zero fun z hz ↦ ha ?_
    rw [hf] at hz
    have hac : a - c = r * (z : ℂ) := by linear_combination -hz
    rw [hac, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr z.norm_lt_one

/-- *The zero charge counts roots in a disc.* If $`f \circ \sigma` is
$`z \mapsto \prod_{a \in S} (c + r z - a)` with $`r > 0`, the zero charge of {lean}`σ` is the number
of points of {lean}`S`, counted with multiplicity, in the open disc of centre {lean}`c` and radius
{lean}`r`. -/
theorem zeroCharge_eq_card_filter_norm_sub_lt {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {c : ℂ} {r : ℝ}
    (hr : 0 < r) {S : Multiset ℂ}
    (hf : ∀ z : 𝔻, f (σ z) = (S.map fun a ↦ c + r * (z : ℂ) - a).prod) :
    zeroCharge f σ = Multiset.card (S.filter fun a ↦ ‖a - c‖ < r) := by
  -- Read the disc in `ℂ`: it is the disc `f ∘ σ` for the identity parametrization of `𝔻`.
  suffices H : ∀ g : C(𝔻, ℂ), (∀ z : 𝔻, g z = (S.map fun a ↦ c + r * (z : ℂ) - a).prod) →
      zeroCharge g (.id 𝔻) = Multiset.card (S.filter fun a ↦ ‖a - c‖ < r) by
    rw [← id_zeroCharge_comp, ← H (f.comp σ) hf, ← id_zeroCharge_comp (f.comp σ), comp_id]
  clear hf
  induction S using Multiset.induction_on with
  | empty =>
    intro g hg
    rw [show g = 1 from ext fun z ↦ by simp [hg]]
    simp
  | cons a S ih =>
    intro g hg
    let g₁ : C(𝔻, ℂ) := ⟨fun z ↦ c + r * (z : ℂ) - a, by fun_prop⟩
    let g₂ : C(𝔻, ℂ) := ⟨fun z ↦ (S.map fun a ↦ c + r * (z : ℂ) - a).prod,
      continuous_multiset_prod _ fun _ _ ↦ by fun_prop⟩
    rw [show g = g₁ * g₂ from ext fun z ↦ by simp [hg, g₁, g₂],
      zeroCharge_mul (isCompact_preimage_preimage_zero_of_eq_multisetProd hr.ne' (c := c) (S := {a})
        fun z ↦ by simp [g₁]) (isCompact_preimage_preimage_zero_of_eq_multisetProd hr.ne'
        fun _ ↦ rfl), zeroCharge_eq_ite_norm_sub_lt hr fun _ ↦ rfl, ih g₂ fun _ ↦ rfl,
      Multiset.filter_cons]
    split_ifs <;> simp [add_comm]

end ContinuousMap

/-! ### Discs along which $`f` satisfies a Cauchy–Riemann inequality -/

namespace ContinuousMap

variable {f : C(Y, ℂ)} {σ : C(𝔻, Y)} {b : ℂ → ℂ} {M : ℂ → ℝ}

/-- *Positivity of the zero charge for nearly holomorphic discs.* Suppose $`f \circ \sigma` extends
to a function {lean}`b` of class $`C^1` on the unit disc satisfying the Cauchy–Riemann inequality
$`\|\partial_s b + i\, \partial_t b\| \le M \|b\|`, for a function {lean}`M` bounded above near
every point of the disc. If $`\sigma^{-1}(f^{-1}(0))` is compact and nonempty, the zero charge of
{lean}`σ` is positive.

By the similarity principle, {lean}`b` is near each of its zeros a continuous nonvanishing function
times a holomorphic one, and its zeros are isolated unless it vanishes identically, which
compactness excludes; so each zero has positive local index. For $`M = 0` this is
{forward}`ContinuousMap.zeroCharge_pos`. The inequality holds for the normal component of a
pseudoholomorphic disc in coordinates adapted to another, immersed, one, and this theorem is then
the positivity of their intersections. -/
theorem zeroCharge_pos_of_norm_le (h : IsCompact (σ ⁻¹' (f ⁻¹' {0})))
    (hb : ∀ z : 𝔻, b z = f (σ z)) (hbC : ContDiffOn ℝ 1 b (ball 0 1))
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ∃ K, ∀ᶠ w in 𝓝 z, M w ≤ K)
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ b z 1 + Complex.I • fderiv ℝ b z Complex.I‖ ≤
      M z * ‖b z‖)
    (hZ : ∃ z, f (σ z) = 0) : 0 < f.zeroCharge σ := by
  have hfin := TauCeti.finite_preimage_preimage_zero_of_norm_le h hb hbC hM hle
  have hfib : (f.comp σ) ⁻¹' {0} = σ ⁻¹' (f ⁻¹' {0}) := by
    rw [ContinuousMap.coe_comp, Set.preimage_comp]
  rw [ContinuousMap.zeroCharge, HomologicalOrientation.localDegree_eq_sum_localIndex _ _ _
    Complex.finrank_real_complex _ (hfib ▸ hfin)]
  obtain ⟨z₀, hz₀⟩ := hZ
  refine Finset.sum_pos (fun z hz ↦ ?_) ⟨z₀, by simpa using hz₀⟩
  have hz' : f (σ z) = 0 := by simpa using hz
  -- Near `z`, `b` is a nonvanishing continuous function times a holomorphic one, and its zeros
  -- do not accumulate at `z`.
  have hz₁ : (z : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 z.norm_lt_one
  obtain ⟨v, s', hv, hv₀, hs', hbvs⟩ :=
    exists_eventually_eq_mul_of_norm_le isOpen_ball hbC hM hle hz₁
  have key := (complexHomologicalOrientation ℂ).localIndex_comap_pos_of_eventually_eq_mul
    Complex.UnitDisc.isOpenEmbedding_coe IsOpenEmbedding.id (f := f.comp σ) (φ := b) (x := z)
    (Eventually.of_forall fun w ↦ hb w) hv hv₀ hs' (by rw [hb z, hz'])
    ((TauCeti.eventually_ne_zero_of_norm_le h hb hbC hM hle hz₁).frequently.filter_mono
      nhdsWithin_le_nhds) hbvs
  rwa [HomologicalOrientation.comap_id] at key

/-- *Positivity.* If $`f \circ \sigma` extends to a function {lean}`φ` holomorphic on the unit disc,
with $`\sigma^{-1}(f^{-1}(0))` compact and nonempty, the zero charge of {lean}`σ` is positive: by
the identity theorem, {lean}`φ` vanishes to finite, positive order at each zero. This is the case
$`M = 0` of {name}`ContinuousMap.zeroCharge_pos_of_norm_le`. -/
theorem zeroCharge_pos (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) {φ : ℂ → ℂ}
    (hφ : ∀ z : 𝔻, φ z = f (σ z)) (hφd : DifferentiableOn ℂ φ (ball 0 1))
    (hZ : ∃ z, f (σ z) = 0) :
    0 < zeroCharge f σ :=
  zeroCharge_pos_of_norm_le h hφ (TauCeti.contDiffOn_and_norm_add_I_smul_le_zero hφd).1
    (fun _ _ ↦ ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩)
    (TauCeti.contDiffOn_and_norm_add_I_smul_le_zero hφd).2 hZ

end ContinuousMap

end ZeroCharge

/-! ### Zero sets of pseudoholomorphic functions -/

namespace TauCeti

section Pseudoholomorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {J : SmoothAlmostComplexStructure I Y} {f : C(Y, ℂ)}

/-- *The positive cohomology assignment of the zero set of a {lean}`J`-holomorphic function.* For a
{lean}`J`-holomorphic $`f : Y \to \mathbb{C}`, the zero charges {lean}`ContinuousMap.zeroCharge f`
of the discs $`\sigma` with compact $`\sigma^{-1}(f^{-1}(0))` form a positive cohomology
assignment to $`f^{-1}(0)`: its integer of a holomorphic disc is the sum of the orders
of vanishing of {lean}`f` along the disc. -/
def PositiveCohomologyAssignment.zeroSet
    (hf : IsPseudoholomorphic J (AlmostComplexStructure.ofComplexModule ℂ).constSmooth f) :
    PositiveCohomologyAssignment J (f ⁻¹' {0}) where
  charge σ _ := f.zeroCharge σ
  charge_eq_zero _ _ hZ := ContinuousMap.zeroCharge_eq_zero_of_forall_ne_zero hZ
  charge_eq_of_homotopy F hF _ _ := f.zeroCharge_eq_of_homotopy F hF
  charge_comp o _ h _ hθ _ := ContinuousMap.zeroCharge_comp o h hθ
  charge_eq_sum _ h c r hc hr hdisj hcov _ := ContinuousMap.zeroCharge_eq_sum h c r hc hr hdisj hcov
  charge_pos _ h _ hu hhol _ hZ := by
    rw [← SmoothAlmostComplexStructure.ofComplexManifold_self_eq_constSmooth] at hf hhol
    exact ContinuousMap.zeroCharge_pos h (fun z ↦ congrArg f (hu z))
      ((hf.isPseudoholomorphicOn univ).differentiableOn_comp hhol (mapsTo_univ _ _)) hZ

/-- The integer of a disc for the zero set of a {lean}`J`-holomorphic function is its zero charge.
-/
@[simp]
theorem PositiveCohomologyAssignment.charge_zeroSet
    (hf : IsPseudoholomorphic J (AlmostComplexStructure.ofComplexModule ℂ).constSmooth f)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' (f ⁻¹' {0}))) :
    (PositiveCohomologyAssignment.zeroSet hf).charge σ h = f.zeroCharge σ :=
  (rfl)

/-- *The zero set of a product.* For {lean}`J`-holomorphic {lean}`f` and {lean}`g`, the sum of the
assignments of the zero sets of {lean}`f` and of {lean}`g` gives a disc its zero charge for
$`f \cdot g`. -/
theorem PositiveCohomologyAssignment.charge_add_zeroSet {g : C(Y, ℂ)}
    (hf : IsPseudoholomorphic J (AlmostComplexStructure.ofComplexModule ℂ).constSmooth f)
    (hg : IsPseudoholomorphic J (AlmostComplexStructure.ofComplexModule ℂ).constSmooth g)
    (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' (f ⁻¹' {0} ∪ g ⁻¹' {0}))) :
    ((zeroSet hf).add (zeroSet hg) (isClosed_singleton.preimage f.continuous)
      (isClosed_singleton.preimage g.continuous)).charge σ h = (f * g).zeroCharge σ := by
  rw [charge_add, charge_zeroSet, charge_zeroSet, ContinuousMap.zeroCharge_mul
    (h.preimage_of_isClosed_subset σ.continuous (isClosed_singleton.preimage f.continuous)
      subset_union_left)
    (h.preimage_of_isClosed_subset σ.continuous (isClosed_singleton.preimage g.continuous)
      subset_union_right)]

/-- *The zero set of a product of powers.* For finitely many {lean}`J`-holomorphic functions $`f(i)`
and positive integers $`m(i)`, the sum of the multiples $`m i \cdot A_i` of the assignments $`A_i`
of the zero sets of the $`f(i)` gives a disc its zero charge for $`\prod_i f(i)^{m(i)}`. -/
theorem PositiveCohomologyAssignment.charge_sum_smul_zeroSet {ι : Type*} [Fintype ι]
    {f : ι → C(Y, ℂ)}
    (hf : ∀ i, IsPseudoholomorphic J (AlmostComplexStructure.ofComplexModule ℂ).constSmooth (f i))
    (m : ι → ℕ+) (σ : C(𝔻, Y)) (h : IsCompact (σ ⁻¹' ⋃ i, f i ⁻¹' {0})) :
    (sum (fun i ↦ m i • zeroSet (hf i))
      fun i ↦ isClosed_singleton.preimage (f i).continuous).charge σ h =
      (∏ i, f i ^ (m i : ℕ)).zeroCharge σ := by
  rw [charge_sum, ContinuousMap.zeroCharge_prod _ fun i _ ↦
    ContinuousMap.isCompact_preimage_preimage_pow_zero
      (h.preimage_of_isClosed_subset σ.continuous
        (isClosed_singleton.preimage (f i).continuous) (subset_iUnion (fun i ↦ f i ⁻¹' {0}) i)) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [charge_smul, charge_zeroSet, ContinuousMap.zeroCharge_pow]

end Pseudoholomorphic

end TauCeti
