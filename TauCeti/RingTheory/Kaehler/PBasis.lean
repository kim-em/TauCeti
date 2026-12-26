/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PBasis
public import TauCeti.RingTheory.Kaehler.DualDerivation
public import TauCeti.RingTheory.Kaehler.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# $`p`-bases and Kähler differentials

Let $`k` be a field of prime characteristic $`p` and $`R` a commutative ring with an algebra map
into $`k` whose image lies in the Frobenius subfield $`k^p`, i.e. the image
{name}`RingHom.fieldRange` of $`\operatorname{frobenius}(k, p)` (for instance, $`R = \mathbb{Z}`,
{forward_lean}`R = ZMod p`, $`R = k^p`, or any perfect ring $`R` of characteristic $`p`).

Every $`R`-derivation out of $`k` vanishes on $`k^p`, so $`\Omega[k/R]` is canonically isomorphic to
$`\Omega[k/k^p]`. From a $`p`-basis $`b : \iota \to k`, the coordinate $`k^p`-derivations
{name}`TauCeti.IsPBasis.coordDerivation` of $`hb` at $`j` lift to dual forms on $`\Omega[k/R]`,
showing that $`D R k \circ b` is a $`k`-basis of $`\Omega[k/R]`, and evaluation on $`b` identifies
$`\operatorname{Derivation}(R, k, M)` with $`\iota \to M`. Combining this with the existence of
possibly infinite $`p`-bases yields the equivalences between $`p`-independence and $`k`-linear
independence of differentials, between $`p`-bases and $`k`-bases of $`\Omega[k/R]`, the kernel
identification $`\ker(D(R, k)) = k^p`, the finiteness criterion
$`\operatorname{FiniteDimensional}(k, \Omega[k/R]) \iff \operatorname{FiniteDimensional}(k^p, k)`,
and the degree formula $`[k : k^p] = p^{\dim_k \Omega[k/R]}` when $`[k : k^p]` is finite.

## Main definitions

* {forward}`TauCeti.IsPBasis.kaehlerBasis`: the $`k`-basis $`i \mapsto D(R, k)(b(i))` of
  $`\Omega[k/R]` associated to a $`p`-basis $`b`.
* {forward}`TauCeti.IsPBasis.derivationEquiv`: evaluation on $`b` as a $`k`-linear equivalence
  from $`\operatorname{Derivation}(R, k, M)` to $`\iota \to M`.

## Main results

* {forward}`TauCeti.IsPBasis.linearIndependent_D`: the differentials $`\{D(R, k)(b(i))\}` of a
  $`p`-basis are linearly independent over $`k`.
* {forward}`TauCeti.span_range_D_eq_top_of_adjoin_eq_top`: if $`b` generates $`k` over $`k^p`, then
  $`\{D(R, k)(b(i))\}` spans $`\Omega[k/R]`.
* {forward}`TauCeti.IsPBasis.derivationEquiv_symm_apply_basis`: the inverse of
  {forward (full := TauCeti.IsPBasis.derivationEquiv)}`derivationEquiv` takes prescribed values on
  $`b`.
* {forward}`TauCeti.IsPBasis.coordDerivation_eq_dualDerivation`:
  {name}`TauCeti.IsPBasis.coordDerivation` of $`hb` at $`j` is the derivation dual to
  {name}`TauCeti.IsPBasis.kaehlerBasis` of $`hb` over $`k^p`.
* {forward}`TauCeti.isPIndependent_of_linearIndependent_D`,
  {forward}`TauCeti.isPIndependent_iff_linearIndependent_D`: a family is $`p`-independent iff its
  differentials are linearly independent over $`k`.
* {forward}`TauCeti.mem_adjoin_fieldRange_frobenius_iff_D_mem_span`: for any family $`b`,
  $`x \in k^p(\operatorname{range} b)` iff $`D(R, k)(x)` lies in the $`k`-span of
  $`\{D(R, k)(b(i))\}`.
* {forward}`TauCeti.adjoin_fieldRange_frobenius_eq_top_iff_span_D`:
  $`k^p(\operatorname{range} b) = k` iff $`\{D(R, k)(b(i))\}` spans $`\Omega[k/R]`.
* {forward}`TauCeti.isPBasis_iff_linearIndependent_and_span_D`: a family is a $`p`-basis iff its
  differentials form a $`k`-basis of $`\Omega[k/R]`.
* {forward}`TauCeti.D_eq_zero_iff_mem_fieldRange_frobenius`:
  $`D(R, k)(x) = 0 \iff x \in k^p`.
* {forward}`TauCeti.finiteDimensional_kaehlerDifferential_iff`: $`\Omega[k/R]` is finite-dimensional
  over $`k` iff $`k` is finite-dimensional over $`k^p`.
* {forward}`TauCeti.finrank_fieldRange_frobenius_eq_pow_finrank_kaehlerDifferential`:
  $`[k : k^p] = p^{\operatorname{finrank}_k \Omega[k/R]}` when $`[k : k^p]` is finite.
* {forward}`TauCeti.subsingleton_kaehlerDifferential_iff_perfectRing`: $`\Omega[k/R]` vanishes iff
  $`k` is perfect.

## References

* D. Clausen, A. Mathew, M. Morrow, _K-theory and topological cyclic homology of henselian pairs_,
  J. Amer. Math. Soc. 34 (2021), §5.1, Footnote 10.
* H. Matsumura, _Commutative Ring Theory_, second edition, Cambridge University Press, 1989, §26.
* The Stacks Project, Algebra, Definition 15.47.1 (Tag 07P1) and Lemma 15.47.2 (Tag 07P2).
-/

public section

noncomputable section

open KaehlerDifferential

namespace TauCeti

section KaehlerTheorems

variable {p : ℕ} [Fact p.Prime] {R k : Type*} [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
variable {ι : Type*}

/-- The differentials $`\{D(R, k)(b(i))\}` of a {lean}`p`-basis $`b : \iota \to k` are linearly
independent over {lean}`k`, for any base ring {lean}`R` whose image lies in $`k^p`. -/
theorem IsPBasis.linearIndependent_D {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    LinearIndependent k (fun i ↦ D R k (b i)) :=
  let φ : ι → Module.Dual k Ω[k⁄R] := fun j ↦
    (hb.coordDerivation j).liftKaehlerDifferential.comp
      (kaehlerEquivFieldRangeFrobenius p R k hR).toLinearMap
  LinearIndependent.of_pairwise_dual_eq_zero_one (fun i ↦ D R k (b i)) φ
    (fun i j hij ↦ by simp [φ, hij.symm])
    (fun i ↦ by simp [φ])

/-- If a family $`b : \iota \to k` generates {lean}`k` over $`k^p`, then $`\{D(R, k)(b(i))\}` spans
{lean}`Ω[k⁄R]`. -/
theorem span_range_D_eq_top_of_adjoin_eq_top {b : ι → k}
    (hadj : IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) = ⊤) :
    Submodule.span k (Set.range fun i ↦ D R k (b i)) = ⊤ := by
  rw [eq_top_iff, ← span_range_derivation R k, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  refine (D R k).map_mem_span_of_mem_adjoin (p := p) b ?_
  rw [hadj]
  exact IntermediateField.mem_top

/-- The differentials $`\{D(R, k)(b(i))\}` of a {lean}`p`-basis $`b : \iota \to k` form a
{lean}`k`-basis of {lean}`Ω[k⁄R]`, for any base ring {lean}`R` whose image lies in $`k^p`. -/
def IsPBasis.kaehlerBasis {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Module.Basis ι k Ω[k⁄R] :=
  Module.Basis.mk (hb.linearIndependent_D hR)
    (span_range_D_eq_top_of_adjoin_eq_top hb.adjoin_eq_top).ge

/-- Evaluating {name}`IsPBasis.kaehlerBasis` at {lean}`i` gives the differential
{lean}`D R k (b i)`. -/
@[simp]
theorem IsPBasis.kaehlerBasis_apply {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (i : ι) :
    hb.kaehlerBasis hR i = D R k (b i) := by
  rw [IsPBasis.kaehlerBasis, Module.Basis.coe_mk]

/-- Evaluating an {lean}`R`-derivation out of {lean}`k` on a {lean}`p`-basis $`b : \iota \to k`
gives a {lean}`k`-linear equivalence {lean}`Derivation R k M ≃ₗ[k] (ι → M)` whenever the image of
{lean}`R` lies in $`k^p`. -/
def IsPBasis.derivationEquiv {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower R k M] :
    Derivation R k M ≃ₗ[k] (ι → M) :=
  (KaehlerDifferential.linearMapEquivDerivation (R := R) (S := k)).symm.trans
    ((hb.kaehlerBasis hR).constr k).symm

/-- The forward map of {name}`IsPBasis.derivationEquiv` evaluates a derivation at each member of
{lean}`b`. -/
@[simp]
theorem IsPBasis.derivationEquiv_apply {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower R k M]
    (d : Derivation R k M) (i : ι) :
    hb.derivationEquiv hR d i = d (b i) := by
  simp [IsPBasis.derivationEquiv]

/-- The inverse map of {name}`IsPBasis.derivationEquiv` constructs the unique derivation taking
prescribed values on the {lean}`p`-basis {lean}`b`. -/
@[simp]
theorem IsPBasis.derivationEquiv_symm_apply_basis {b : ι → k} (hb : IsPBasis p b)
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    {M : Type*} [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower R k M]
    (v : ι → M) (i : ι) :
    ((hb.derivationEquiv hR).symm v) (b i) = v i := by
  rw [← hb.derivationEquiv_apply hR ((hb.derivationEquiv hR).symm v) i,
    LinearEquiv.apply_symm_apply]

/-- If the Kähler differentials $`\{D(R, k)(b(i))\}` are linearly independent over {lean}`k`, then
{lean}`b` is {lean}`p`-independent (without requiring the image of {lean}`R` to lie in $`k^p`). -/
theorem isPIndependent_of_linearIndependent_D {b : ι → k}
    (hlin : LinearIndependent k (fun i ↦ D R k (b i))) : IsPIndependent p b := by
  by_contra hnot
  obtain ⟨i, hi⟩ := exists_mem_adjoin_image_compl_singleton_of_not_isPIndependent hnot
  have hmem := (D R k).map_mem_span_of_mem_adjoin (fun j : ({i}ᶜ : Set ι) ↦ b j)
    ((Set.image_eq_range b ({i}ᶜ : Set ι)).symm ▸ hi)
  rw [← Set.image_eq_range (fun j ↦ D R k (b j)) ({i}ᶜ : Set ι)] at hmem
  exact hlin.notMem_span_image (Set.notMem_compl_iff.mpr rfl) hmem

/-- A family in a field {lean}`k` of prime characteristic {lean}`p` is {lean}`p`-independent if and
only if its Kähler differentials over {lean}`R` are linearly independent over {lean}`k`, for any
base ring {lean}`R` whose image lies in $`k^p`. -/
theorem isPIndependent_iff_linearIndependent_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (b : ι → k) :
    IsPIndependent p b ↔ LinearIndependent k (fun i ↦ D R k (b i)) := by
  refine ⟨fun hb ↦ ?_, isPIndependent_of_linearIndependent_D⟩
  let e : ι ≃ Set.range b := Equiv.ofInjective b hb.injective
  have hrange : IsPIndependent p ((↑) : Set.range b → k) := by
    have hcomp : (((↑) : Set.range b → k) ∘ e) = b :=
      funext fun i ↦ congrArg Subtype.val (Equiv.ofInjective_apply b hb.injective i)
    exact (isPIndependent_equiv ((↑) : Set.range b → k) e).mp (hcomp.symm ▸ hb)
  obtain ⟨t, hsub, ht⟩ := exists_isPBasis_of_isPIndependent hrange
  let f : ι → t := fun i ↦ ⟨b i, hsub ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i j h ↦ hb.injective (congrArg Subtype.val h)
  have hcoe : (fun i ↦ D R k (b i)) = (ht.kaehlerBasis hR) ∘ f :=
    funext fun i ↦ (ht.kaehlerBasis_apply hR (f i)).symm
  rw [hcoe]
  exact (ht.kaehlerBasis hR).linearIndependent.comp f hf

private theorem mem_adjoin_of_D_mem_span_of_isPIndependent {b : ι → k}
    (hb : IsPIndependent p b) (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    {x : k} (hmem : D R k x ∈ Submodule.span k (Set.range fun i ↦ D R k (b i))) :
    x ∈ IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) := by
  by_contra hx
  have hopt : IsPIndependent p (Option.elim' x b) := (isPIndependent_option_iff hb x).mpr hx
  have hopt_lin : LinearIndependent k (fun o ↦ D R k (Option.elim' x b o)) :=
    (isPIndependent_iff_linearIndependent_D hR _).mp hopt
  have hnotmem := hopt_lin.notMem_span_image (s := Set.range Option.some) (x := none) (by simp)
  rw [← Set.range_comp'] at hnotmem
  simp only [Option.elim'_some, Option.elim'_none] at hnotmem
  exact hnotmem hmem

/-- For any family $`b : \iota \to k`, an element $`x : k` lies in
{lean}`IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b)` if and only if its
differential {lean}`D R k x` lies in the {lean}`k`-linear span of $`\{D(R, k)(b(i))\}`, for any base
ring {lean}`R` whose image lies in $`k^p`. -/
theorem mem_adjoin_fieldRange_frobenius_iff_D_mem_span
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (b : ι → k) {x : k} :
    x ∈ IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) ↔
      D R k x ∈ Submodule.span k (Set.range fun i ↦ D R k (b i)) := by
  refine ⟨(D R k).map_mem_span_of_mem_adjoin b, fun hmem ↦ ?_⟩
  obtain ⟨t, -, -, ht_ind, hadj_t⟩ :=
    exists_isPIndependent_subset_adjoin_eq (p := p) (Set.empty_subset (Set.range b))
      (isPIndependent_empty _)
  have hle : Submodule.span k (Set.range fun i ↦ D R k (b i)) ≤
      Submodule.span k (Set.range fun y : t ↦ D R k y) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine (D R k).map_mem_span_of_mem_adjoin (p := p) ((↑) : t → k) ?_
    rw [Subtype.range_coe, hadj_t]
    exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  rw [← hadj_t, ← Subtype.range_coe (s := t)]
  exact mem_adjoin_of_D_mem_span_of_isPIndependent ht_ind hR (hle hmem)

/-- A family $`b : \iota \to k` generates {lean}`k` over $`k^p` if and only if its Kähler
differentials $`\{D(R, k)(b(i))\}` span {lean}`Ω[k⁄R]`, for any base ring {lean}`R` whose image lies
in $`k^p`. -/
theorem adjoin_fieldRange_frobenius_eq_top_iff_span_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (b : ι → k) :
    IntermediateField.adjoin (frobenius k p).fieldRange (Set.range b) = ⊤ ↔
      Submodule.span k (Set.range fun i ↦ D R k (b i)) = ⊤ :=
  ⟨span_range_D_eq_top_of_adjoin_eq_top, fun hspan ↦ by
    rw [eq_top_iff]
    intro x _
    exact (mem_adjoin_fieldRange_frobenius_iff_D_mem_span hR b).mpr (hspan.symm ▸ ⟨⟩)⟩

/-- A family in a field {lean}`k` of prime characteristic {lean}`p` is a {lean}`p`-basis if and only
if its Kähler differentials over {lean}`R` are linearly independent and span {lean}`Ω[k⁄R]`, for any
base ring {lean}`R` whose image lies in $`k^p`. -/
theorem isPBasis_iff_linearIndependent_and_span_D
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (b : ι → k) :
    IsPBasis p b ↔
      LinearIndependent k (fun i ↦ D R k (b i)) ∧
        Submodule.span k (Set.range fun i ↦ D R k (b i)) = ⊤ := by
  rw [isPBasis_iff_isPIndependent_and_adjoin_eq_top, isPIndependent_iff_linearIndependent_D hR,
    adjoin_fieldRange_frobenius_eq_top_iff_span_D hR]

/-- In a field {lean}`k` of prime characteristic {lean}`p`, the kernel of the universal derivation
{lean}`D R k : k → Ω[k⁄R]` is the Frobenius subfield $`k^p`, for any base ring {lean}`R` whose image
lies in $`k^p`. -/
theorem D_eq_zero_iff_mem_fieldRange_frobenius
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) (x : k) :
    D R k x = 0 ↔ x ∈ (frobenius k p).fieldRange := by
  have h := mem_adjoin_fieldRange_frobenius_iff_D_mem_span hR (Empty.elim : Empty → k) (x := x)
  simp only [Set.range_eq_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot,
    Submodule.span_empty, Submodule.mem_bot] at h
  exact ⟨fun hx ↦ (h.mpr hx).elim fun c hc ↦ hc ▸ c.property,
    fun hx ↦ h.mp ⟨⟨x, hx⟩, rfl⟩⟩

/-- *Finiteness criterion for differentials*: without assuming $`[k : k^p]` finite, {lean}`Ω[k⁄R]`
is finite-dimensional over {lean}`k` if and only if {lean}`k` is finite-dimensional over its
Frobenius subfield $`k^p`, for any base ring {lean}`R` whose image lies in $`k^p`. -/
theorem finiteDimensional_kaehlerDifferential_iff (p : ℕ) [Fact p.Prime] (R k : Type*)
    [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    FiniteDimensional k Ω[k⁄R] ↔ FiniteDimensional (frobenius k p).fieldRange k := by
  obtain ⟨t, ht⟩ := exists_isPBasis p k
  rw [← ht.finite_iff_finiteDimensional]
  constructor
  · intro hfd
    have : Fintype t := FiniteDimensional.fintypeBasisIndex (ht.kaehlerBasis hR)
    exact Finite.of_fintype t
  · intro hfin
    have : Fintype t := Fintype.ofFinite t
    exact Module.Finite.of_basis (ht.kaehlerBasis hR)

/-- *Degree-dimension formula*: when a field {lean}`k` of prime characteristic {lean}`p` is
finite-dimensional over its Frobenius subfield $`k^p`, $`[k : k^p] = p^{\dim_k \Omega[k/R]}` for any
base ring {lean}`R` whose image lies in $`k^p`. -/
theorem finrank_fieldRange_frobenius_eq_pow_finrank_kaehlerDifferential (p : ℕ) [Fact p.Prime]
    (R k : Type*) [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange)
    [FiniteDimensional (frobenius k p).fieldRange k] :
    Module.finrank (frobenius k p).fieldRange k = p ^ Module.finrank k Ω[k⁄R] := by
  obtain ⟨t, ht⟩ := exists_isPBasis p k
  have hfin : Finite t := ht.finite_iff_finiteDimensional.mpr ‹_›
  have : Fintype t := Fintype.ofFinite t
  rw [ht.finrank_fieldRange_frobenius, Nat.card_eq_fintype_card,
    Module.finrank_eq_card_basis (ht.kaehlerBasis hR)]

/-- A field {lean}`k` of prime characteristic {lean}`p` has vanishing Kähler differentials
{lean}`Ω[k⁄R]` if and only if {lean}`k` is perfect, for any base ring {lean}`R` whose image lies in
$`k^p`. -/
theorem subsingleton_kaehlerDifferential_iff_perfectRing (p : ℕ) [Fact p.Prime] (R k : Type*)
    [CommRing R] [Field k] [ExpChar k p] [Algebra R k]
    (hR : ∀ r : R, algebraMap R k r ∈ (frobenius k p).fieldRange) :
    Subsingleton Ω[k⁄R] ↔ PerfectRing k p := by
  constructor
  · intro _
    refine PerfectRing.ofSurjective k p fun x ↦ ?_
    exact (D_eq_zero_iff_mem_fieldRange_frobenius hR x).mp (Subsingleton.elim _ _)
  · intro hperf
    have hb : IsPBasis p (Empty.elim : Empty → k) :=
      (isPBasis_empty_iff_perfectRing _).mpr hperf
    exact (hb.kaehlerBasis hR).repr.toEquiv.subsingleton

end KaehlerTheorems

section DualDerivation

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [ExpChar k p] {ι : Type*}

/-- The coordinate derivation {lean}`hb.coordDerivation j` equals the derivation dual to
{name}`TauCeti.IsPBasis.kaehlerBasis` of $`hb` over the Frobenius subfield $`k^p`. -/
theorem IsPBasis.coordDerivation_eq_dualDerivation {b : ι → k} (hb : IsPBasis p b) (j : ι) :
    hb.coordDerivation j =
      (hb.kaehlerBasis (fun c : (frobenius k p).fieldRange ↦ c.property)).dualDerivation j := by
  classical
  refine Derivation.ext_of_adjoin_fieldRange_frobenius_eq_top hb.adjoin_eq_top fun i ↦ ?_
  rw [(hb.kaehlerBasis fun c : (frobenius k p).fieldRange ↦
    c.property).dualDerivation_apply_of_kaehlerD_eq
      (fun m ↦ (hb.kaehlerBasis_apply (fun c ↦ c.property) m).symm)]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

end DualDerivation

end TauCeti

end
