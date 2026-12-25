/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.NormalBasis
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.IntegerRing.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Galois-stable lattices from normal bases of local fields

Let $`L/K` be a finite Galois extension of nonarchimedean local fields with Galois group
$`G = L \simeq_{K\text{-alg}} L`. By the normal basis theorem ({name}`IsGalois.normalBasis`) there
is $`\alpha \in L` whose conjugates $`\sigma \alpha` form a $`K`-basis of $`L`; after multiplying by
a nonzero element of $`\mathcal{O}[K]` it may be taken in $`\mathcal{O}[L]`. The
$`\mathcal{O}[K]`-span $`A` of the orbit of such an $`\alpha` is then:

* stable under $`G` (Mathlib's {name}`Module.End.span_orbit_mem_invtSubmodule`);
* free over $`\mathcal{O}[K]` on the conjugates of $`\alpha`, that is, free of rank one over the
  group ring $`\mathcal{O}[K][G]` with generator $`\alpha` ({forward}`TauCeti.spanOrbitEquiv`);
* open in $`\mathcal{O}[L]`: it contains a power of the maximal ideal $`\mathcal{m}[L]`.

In general $`\mathcal{O}[L]` itself is not free over $`\mathcal{O}[K][G]` (this holds only for
tamely ramified extensions), so the lattice $`A` is the substitute. Scaling $`\alpha` further by a
nonzero element of $`\mathcal{O}[K]` shrinks $`A` without changing these properties, and makes it
nearly closed under multiplication: for any nonzero $`\varpi \in \mathcal{O}[K]` one can arrange
$`A \cdot A \le \varpi \cdot A`. For $`\varpi` a uniformizer this is the condition under which the
sets $`1 + \varpi^j \cdot A` form a decreasing chain of Galois-stable open subgroups of the units of
$`\mathcal{O}[L]`, with every successive quotient isomorphic to $`A / \varpi \cdot A`, a free module
over the group ring $`(\mathcal{O}[K] / \varpi)[G]`. Such a filtration of the local units is how
their Herbrand quotient is computed in the cyclic case.

## Main definitions

* {forward}`TauCeti.spanOrbitEquiv`: the isomorphism of representations from the group ring
  $`\mathcal{O}[K][G]` onto the $`\mathcal{O}[K]`-span of the orbit of an element of
  $`\mathcal{O}[L]` whose conjugates form a $`K`-basis of $`L`.

## Main results

* {forward}`TauCeti.exists_linearIndependent_algEquiv_apply_integerRing`: some element of
  $`\mathcal{O}[L]` has conjugates forming a $`K`-basis of $`L`.
* {forward}`TauCeti.linearIndependent_smul_integerRing`: the conjugates of such an element are
  linearly independent over $`\mathcal{O}[K]`.
* {forward}`TauCeti.exists_pow_maximalIdeal_le_span_orbit`: the $`\mathcal{O}[K]`-span of the orbit
  of such an element contains a power of $`\mathcal{m}[L]`.
* {forward}`TauCeti.exists_span_orbit_mul_le_smul`: for every nonzero $`\varpi \in \mathcal{O}[K]`
  there is such an element whose orbit spans a lattice $`A` with $`A \cdot A \le \varpi \cdot A`.

These elements lie in $`\mathcal{O}[L]` and their conjugates form a $`K`-basis of $`L`; they need
not give an $`\mathcal{O}[K]`-basis of $`\mathcal{O}[L]`.

## References

* J.-P. Serre, _Local class field theory_, in J. W. S. Cassels and A. Fröhlich (eds.),
  _Algebraic Number Theory_, Chapter VI.
* J. Neukirch, _Algebraic Number Theory_, Chapter V, §1.
-/

public section

open ValuativeRel IsLocalRing Submodule MulAction
open scoped Pointwise

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- If the conjugates of an element of $`\mathcal{O}[L]` are linearly independent over {lean}`K`,
they are linearly independent over $`\mathcal{O}[K]` as elements of $`\mathcal{O}[L]`. -/
theorem linearIndependent_smul_integerRing {α : 𝒪[L]}
    (h : LinearIndependent K fun σ : L ≃ₐ[K] L ↦ σ (α : L)) :
    LinearIndependent 𝒪[K] fun σ : L ≃ₐ[K] L ↦ σ • α :=
  .of_comp (IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L).toLinearMap <| by
    convert h.restrict_scalars' (R := 𝒪[K]) using 1
    ext σ
    simp [Algebra.algebraMap_ofSubsemiring_apply]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- The linear equivalence underlying {forward}`spanOrbitEquiv` sends
$`r \sigma \in \mathcal{O}[K][G]` to {lean}`r • σ α`. Its last factor {name}`LinearEquiv.ofEq`
identifies {lean}`span 𝒪[K] (Set.range ((· • α) : (L ≃ₐ[K] L) → 𝒪[L]))`, the target of
{name}`LinearIndependent.linearCombinationEquiv`, with the span of the orbit of {lean}`α`. -/
private theorem coe_linearCombinationEquiv_coeffLinearEquiv_single {α : 𝒪[L]}
    (h : LinearIndependent K fun σ : L ≃ₐ[K] L ↦ σ (α : L)) (σ : L ≃ₐ[K] L) (r : 𝒪[K]) :
    (((MonoidAlgebra.coeffLinearEquiv 𝒪[K]).trans
      ((linearIndependent_smul_integerRing h).linearCombinationEquiv.trans
        (.ofEq _ (span 𝒪[K] (orbit (L ≃ₐ[K] L) α)) (by rw [orbit]))) (MonoidAlgebra.single σ r)) :
      𝒪[L]) = r • σ • α := by
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single,
    LinearIndependent.linearCombinationEquiv_apply_coe, Finsupp.linearCombination_single]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- *The span of the orbit is free of rank one over the group ring.* If the conjugates of
$`\alpha \in \mathcal{O}[L]` are linearly independent over {lean}`K`, then
$`\sum_{\sigma} r_\sigma \sigma \mapsto \sum_{\sigma} r_\sigma \cdot \sigma \alpha` is an
isomorphism from the group ring $`\mathcal{O}[K][G]`, with $`G` acting by left multiplication, onto
the $`\mathcal{O}[K]`-span of the orbit of {lean}`α`, with the Galois action restricted from
$`\mathcal{O}[L]`. -/
noncomputable def spanOrbitEquiv {α : 𝒪[L]}
    (h : LinearIndependent K fun σ : L ≃ₐ[K] L ↦ σ (α : L)) :
    (Representation.leftRegular 𝒪[K] (L ≃ₐ[K] L)).Equiv
      ((Representation.ofDistribMulAction 𝒪[K] (L ≃ₐ[K] L) 𝒪[L]).subrepresentation
        (span 𝒪[K] (orbit (L ≃ₐ[K] L) α))
        fun σ ↦ (Module.End.mem_invtSubmodule _).1 <|
          Module.End.span_orbit_mem_invtSubmodule _ α σ) :=
  .mk ((MonoidAlgebra.coeffLinearEquiv 𝒪[K]).trans
    ((linearIndependent_smul_integerRing h).linearCombinationEquiv.trans
      (.ofEq _ _ (by rw [orbit])))) fun τ ↦ by
    ext σ : 2
    refine Subtype.ext ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
      Representation.ofMulAction_single, smul_eq_mul, LinearEquiv.coe_toLinearMap,
      Representation.subrepresentation_apply, LinearMap.coe_restrict_apply,
      Representation.ofDistribMulAction_apply_apply]
    rw [coe_linearCombinationEquiv_coeffLinearEquiv_single h,
      coe_linearCombinationEquiv_coeffLinearEquiv_single h]
    simp [mul_smul]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- {name}`spanOrbitEquiv` sends $`r \sigma \in \mathcal{O}[K][G]` to {lean}`r • σ α`. -/
@[simp]
theorem coe_spanOrbitEquiv_single {α : 𝒪[L]}
    (h : LinearIndependent K fun σ : L ≃ₐ[K] L ↦ σ (α : L)) (σ : L ≃ₐ[K] L) (r : 𝒪[K]) :
    (spanOrbitEquiv h (MonoidAlgebra.single σ r) : 𝒪[L]) = r • σ • α := by
  rw [spanOrbitEquiv, Representation.Equiv.mk_apply,
    coe_linearCombinationEquiv_coeffLinearEquiv_single h]

variable [IsGalois K L]

variable (K L) in
/-- Some element of $`\mathcal{O}[L]` has conjugates forming a {lean}`K`-basis of {lean}`L`: a
normal basis element of $`L/K` scaled into $`\mathcal{O}[L]`. -/
theorem exists_linearIndependent_algEquiv_apply_integerRing :
    ∃ α : 𝒪[L], LinearIndependent K fun σ : L ≃ₐ[K] L ↦ σ (α : L) := by
  obtain ⟨a, ha, hmem⟩ := exists_algebraMap_mul_mem_integerRing K L (IsGalois.normalBasis K L 1)
  have ha' : (a : K) ≠ 0 := fun h ↦ ha (Subtype.ext h)
  refine ⟨⟨_, hmem⟩, ?_⟩
  convert (IsGalois.normalBasis K L).linearIndependent.units_smul
    (fun _ ↦ Units.mk0 (a : K) ha') using 1
  ext σ
  rw [Pi.smul_apply', IsGalois.normalBasis_apply σ]
  simp [Algebra.smul_def]

/-- A nonzero element of $`\mathcal{O}[K]` carries all of $`\mathcal{O}[L]` into the
$`\mathcal{O}[K]`-span of the orbit of an element of $`\mathcal{O}[L]` whose conjugates form a
{lean}`K`-basis of {lean}`L`. -/
private theorem exists_smul_mem_span_orbit {α : 𝒪[L]}
    (h : LinearIndependent K fun σ : L ≃ₐ[K] L ↦ σ (α : L)) :
    ∃ d : 𝒪[K], d ≠ 0 ∧ ∀ x : 𝒪[L], d • x ∈ span 𝒪[K] (orbit (L ≃ₐ[K] L) α) := by
  -- The conjugates of `α` form a `K`-basis `v` of `L`; clear the denominators of the coordinates
  -- in `v` of an `𝒪[K]`-basis `e` of `𝒪[L]`.
  let v : Module.Basis (L ≃ₐ[K] L) K L :=
    basisOfLinearIndependentOfCardEqFinrank h <| by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  let e := Module.Free.chooseBasis 𝒪[K] 𝒪[L]
  let f := IsScalarTower.toAlgHom 𝒪[K] 𝒪[L] L
  obtain ⟨⟨d, hd⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors 𝒪[K]) fun p : Module.Free.ChooseBasisIndex 𝒪[K] 𝒪[L] × (L ≃ₐ[K] L) ↦
      v.repr (f (e p.1)) p.2
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun x ↦ ?_⟩
  rw [← e.sum_repr x, Finset.smul_sum]
  refine sum_mem fun i _ ↦ ?_
  rw [smul_comm]
  refine smul_mem _ _ ?_
  choose c hc using fun σ ↦ hint (i, σ)
  have hsum : d • e i = ∑ σ, c σ • σ • α := by
    apply FaithfulSMul.algebraMap_injective 𝒪[L] L
    rw [← IsScalarTower.coe_toAlgHom' 𝒪[K], map_smul, map_sum, ← v.sum_repr (f (e i)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, ← algebraMap_smul K (c σ), hc σ, smul_assoc]
    simp [v, f, Algebra.algebraMap_ofSubsemiring_apply]
  rw [hsum]
  exact sum_mem fun σ _ ↦ smul_mem _ _ (subset_span (mem_orbit α σ))

/-- *The span of the orbit is open*: if the conjugates of $`\alpha \in \mathcal{O}[L]` form a
{lean}`K`-basis of {lean}`L`, the $`\mathcal{O}[K]`-span of the orbit of {lean}`α` contains a power
of the maximal ideal of $`\mathcal{O}[L]`. -/
theorem exists_pow_maximalIdeal_le_span_orbit {α : 𝒪[L]}
    (h : LinearIndependent K fun σ : L ≃ₐ[K] L ↦ σ (α : L)) :
    ∃ n : ℕ, (𝓂[L] ^ n).restrictScalars 𝒪[K] ≤ span 𝒪[K] (orbit (L ≃ₐ[K] L) α) := by
  obtain ⟨d, hd, hdα⟩ := exists_smul_mem_span_orbit h
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  have hd' : Ideal.span {algebraMap 𝒪[K] 𝒪[L] d} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective 𝒪[K] 𝒪[L])).2 hd
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hd' hϖ
  refine ⟨n, fun x hx ↦ ?_⟩
  rw [restrictScalars_mem, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Ideal.span_singleton_pow, ← hn, Ideal.mem_span_singleton'] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [mul_comm, ← Algebra.smul_def]
  exact hdα y

/-- *A Galois-stable lattice that is almost closed under multiplication.* For every nonzero
$`\varpi \in \mathcal{O}[K]` there is $`\alpha \in \mathcal{O}[L]` whose conjugates form a
{lean}`K`-basis of {lean}`L` such that the $`\mathcal{O}[K]`-span $`A` of its orbit satisfies
$`A \cdot A \le \varpi \cdot A`. By {name}`spanOrbitEquiv` and
{name}`exists_pow_maximalIdeal_le_span_orbit`, this $`A` is free of rank one over
$`\mathcal{O}[K][G]` on $`\alpha` and contains a power of $`\mathcal{m}[L]`. -/
theorem exists_span_orbit_mul_le_smul {ϖ : 𝒪[K]} (hϖ : ϖ ≠ 0) :
    ∃ α : 𝒪[L], LinearIndependent K (fun σ : L ≃ₐ[K] L ↦ σ (α : L)) ∧
      span 𝒪[K] (orbit (L ≃ₐ[K] L) α) * span 𝒪[K] (orbit (L ≃ₐ[K] L) α) ≤
        ϖ • span 𝒪[K] (orbit (L ≃ₐ[K] L) α) := by
  obtain ⟨β, hβ⟩ := exists_linearIndependent_algEquiv_apply_integerRing K L
  obtain ⟨d, hd, hdβ⟩ := exists_smul_mem_span_orbit hβ
  -- Scale `β` by `c = ϖ * d`: then `A = c • span (orbit β)`, and for `a₀, b₀` in the span of the
  -- orbit of `β`, `(c • a₀) * (c • b₀) = ϖ • c • (d • (a₀ * b₀))` with `d • (a₀ * b₀)` back in
  -- that span.
  set c := ϖ * d
  have hc : (c : K) ≠ 0 := fun h ↦ mul_ne_zero hϖ hd (Subtype.ext h)
  have hα : LinearIndependent K fun σ : L ≃ₐ[K] L ↦ σ ((c • β : 𝒪[L]) : L) := by
    convert hβ.units_smul fun _ ↦ Units.mk0 (c : K) hc using 1
    ext σ
    simp [Algebra.smul_def]
  refine ⟨c • β, hα, ?_⟩
  have hspan : span 𝒪[K] (orbit (L ≃ₐ[K] L) (c • β)) =
      c • span 𝒪[K] (orbit (L ≃ₐ[K] L) β) := by
    rw [smul_span]
    congr 1
    ext x
    simp only [Set.mem_smul_set, mem_orbit_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ • β, ⟨σ, rfl⟩, (smul_comm σ c β).symm⟩
    · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
      exact ⟨σ, smul_comm σ c β⟩
  rw [mul_le]
  intro a ha b hb
  rw [hspan] at ha hb
  obtain ⟨a₀, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 ha
  obtain ⟨b₀, -, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hb
  have hmem : c • (d • (a₀ * b₀)) ∈ span 𝒪[K] (orbit (L ≃ₐ[K] L) (c • β)) :=
    hspan ▸ smul_mem_pointwise_smul _ _ _ (hdβ _)
  convert smul_mem_pointwise_smul _ ϖ _ hmem using 1
  simp only [c, Algebra.smul_def, map_mul]
  ring

end TauCeti
