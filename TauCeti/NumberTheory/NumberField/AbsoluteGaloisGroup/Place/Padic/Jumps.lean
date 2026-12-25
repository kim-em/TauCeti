/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Decomposition
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Embedding
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# Hodge–Tate jumps of a Galois representation at a place of $`\Omega`

Let $`K` be a field, $`\Omega` an algebraically closed normal extension of $`K`, $`A` a place of
$`\Omega` (a valuation subring) and $`\rho` a representation of $`\operatorname{Gal}(\Omega/K)` over
$`\mathbb{Q}_{\mathcal{l}}^{alg}` = {forward_lean}`PadicAlgCl ℓ`. A _local datum_ at $`A`
({forward}`TauCeti.GaloisRep.PadicPlaceEmbedding` for ℓ and A) is an embedding $`e`, a ring
homomorphism from $`\Omega` to $`\mathbb{Q}_{\mathcal{l}}^{alg}`, under which the valuation ring of
$`\mathbb{Q}_{\mathcal{l}}^{alg}` pulls back to $`A`. Along it the decomposition group $`D_A` maps
to $`\operatorname{Gal}(\mathbb{Q}_{\mathcal{l}}^{alg}/\mathbb{Q}_{\mathcal{l}})` by
$`j = \operatorname{decompositionSubgroupEquiv}(K, e)`, with $`j(g)(e(x)) = e(g(x))`, so the
restriction $`\rho|_{D_A}` ({forward}`TauCeti.GaloisRep.decompRep`) has Hodge–Tate jumps
$`\operatorname{hodgeTateJump}(j, \rho|_{D_A}, \gamma, u)` ({name}`PadicComplex.hodgeTateJump`) at
each coefficient embedding $`\gamma`, a ring homomorphism from $`\mathbb{Q}_{\mathcal{l}}^{alg}` to
$`\mathbb{C}_{\mathcal{l}}`. The map $`j` matches Frobenius elements and inertia groups
({name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius")}`TauCeti.PadicAlgCl.isFrob_decompositionSubgroupEquiv_iff`,
{name (scope := "TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Frobenius")}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv_mem_inertiaGroup_iff`).

Fix $`\iota : \mathbb{C} \simeq_{+*} \mathbb{Q}_{\mathcal{l}}^{alg}` and multisets $`J \sigma` of
integers, one for each $`\sigma`, a ring homomorphism from $`K` to $`\mathbb{C}`. For a relation
$`R` on multiplicities, $`\operatorname{JumpsRelAt}(K, \rho, A, \iota, R, J)`
({forward}`TauCeti.GaloisRep.JumpsRelAt`) asks that for every local datum
{forward (full := TauCeti.GaloisRep.PadicPlaceEmbedding.e)}`e`, every
$`g \in \operatorname{Gal}(\mathbb{Q}_{\mathcal{l}}^{alg}/\mathbb{Q}_{\mathcal{l}})` and every $`u`,
the multiplicity of $`u` in $`J (\iota^{-1} \circ g^{-1} \circ e|_K)` is related by $`R` to the jump
of $`\rho|_{D_A}` in weight $`u` at the coefficient embedding $`g`. For {forward_lean}`R = Eq` the
jumps are exactly $`J` ({forward}`TauCeti.GaloisRep.HasJumpsAt`); for
{forward_lean}`R = TauCeti.GaloisRep.OccursIn` every member of $`J` occurs among the jumps. Both
hold vacuously when there is no local datum, for instance when $`A` does not lie above
$`\mathcal{l}`.

## Main definitions

* {forward}`TauCeti.GaloisRep.PadicPlaceEmbedding` for ℓ and A: an embedding of $`\Omega` in
  $`\mathbb{Q}_{\mathcal{l}}^{alg}` inducing $`A`.
* $`\operatorname{toGal}(K, L)` ({forward}`TauCeti.GaloisRep.PadicPlaceEmbedding.toGal`): the map
  $`j`, a monoid homomorphism from $`D_A` to
  $`\operatorname{Gal}(\mathbb{Q}_{\mathcal{l}}^{alg}/\mathbb{Q}_{\mathcal{l}})`.
* $`\operatorname{decompRep}(K, \rho, A)` ({forward}`TauCeti.GaloisRep.decompRep`): the restriction
  of $`\rho` to $`D_A`.
* {forward}`TauCeti.GaloisRep.JumpsRelAt`, {forward}`TauCeti.GaloisRep.HasJumpsAt`,
  {forward}`TauCeti.GaloisRep.OccursIn`.

## Main results

* {forward}`TauCeti.GaloisRep.PadicPlaceEmbedding.nonempty_of_liesOver`: every place of the
  algebraic closure of a number field above $`\mathcal{l}` has a local datum.
* {forward}`TauCeti.GaloisRep.PadicPlaceEmbedding.toGal_apply`: $`j` is
  $`\operatorname{decompositionSubgroupEquiv}(K, e)`, so the Frobenius and inertia results above
  apply to it.
* {forward}`TauCeti.GaloisRep.PadicPlaceEmbedding.toGal_apply_apply`: $`j(g)(e(x)) = e(g(x))`.
* {forward}`TauCeti.GaloisRep.PadicPlaceEmbedding.isOpenEmbedding_toGal`: for a number field, $`j`
  is an open embedding.
* {forward}`TauCeti.GaloisRep.PadicPlaceEmbedding.cyclotomicCharacter_toGal`: $`j` preserves the
  cyclotomic character.
* {forward}`TauCeti.GaloisRep.hasJumpsAt_iff`:
  {forward (full := TauCeti.GaloisRep.HasJumpsAt)}`HasJumpsAt` is
  {name}`PadicComplex.HasHodgeTateJumps` at each $`g`.
* {forward}`TauCeti.GaloisRep.HasJumpsAt.occursIn`: exact jumps imply that every member occurs.
* {forward}`TauCeti.GaloisRep.hasJumpsAt_trivial`: for a number field, the trivial representation on
  a space of dimension $`n` has the jump $`0` with multiplicity $`n` at every place.

## Provenance

The definitions follow New.GaloisRep.PadicPlaceEmbedding, New.GaloisRep.decompRep,
New.GaloisRep.JumpsRelAt, New.GaloisRep.HasJumpsAt, New.GaloisRep.OccursIn and
the source's lemma identifying the cyclotomic characters along a local datum
([grh/src/Lib/GaloisRep/Main/LocalConditions.lean][LocalConditions], commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1]) of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). Here the map $`j`
is not data but Tau Ceti's {name}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv`, the isomorphism
$`\iota` is an argument rather than an instance, $`\rho` is any representation rather than a
matrix-valued homomorphism, and the jumps are taken at the coefficient embedding
$`g : \mathbb{Q}_{\mathcal{l}}^{alg} \to \mathbb{C}_{\mathcal{l}}` itself rather than at every ring
map agreeing with it.

[LocalConditions]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/LocalConditions.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open PadicAlgCl TauCeti.PadicAlgCl

namespace TauCeti.GaloisRep

variable (ℓ : ℕ) [Fact ℓ.Prime] {Ω : Type*} [Field Ω]

/-- A _local datum_ at a place {lean}`A` of {lean}`Ω`: an embedding $`e`, a ring homomorphism from
$`\Omega` to $`\mathbb{Q}_{\mathcal{l}}^{alg}`, under which the valuation ring of
$`\mathbb{Q}_{\mathcal{l}}^{alg}` pulls back to {lean}`A`. It exists only if {lean}`A` lies above
{lean}`ℓ`. -/
@[ext]
structure PadicPlaceEmbedding (A : ValuationSubring Ω) where
  /-- The embedding of {lean}`Ω` in $`\mathbb{Q}_{\mathcal{l}}^{alg}`. -/
  e : Ω →+* PadicAlgCl ℓ
  /-- The embedding induces the place {lean}`A`. -/
  comap_eq : (integerValuationSubring ℓ).comap e = A

/-- *Local data exist above {lean}`ℓ`.* Every place {lean}`A` of {lean}`AlgebraicClosure K` above a
finite place {lean}`v` of a number field {lean}`K` lying over {lean}`ℓ` has a local datum. -/
theorem PadicPlaceEmbedding.nonempty_of_liesOver {K : Type*} [Field K] [NumberField K]
    {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {A : ValuationSubring (AlgebraicClosure K)}
    (hv : (ℓ : NumberField.RingOfIntegers K) ∈ v.asIdeal) (h : A.LiesOver v) :
    Nonempty (PadicPlaceEmbedding ℓ A) :=
  let ⟨e, he⟩ := ValuationSubring.LiesOver.exists_comap_integerValuationSubring_eq ℓ hv h
  ⟨⟨e, he⟩⟩

variable {ℓ} (K : Type*) [Field K] [Algebra K Ω] {A : ValuationSubring Ω}

namespace PadicPlaceEmbedding

/-- The complex embedding $`\iota^{-1} \circ g^{-1} \circ e|_K` of {lean}`K` given by a local datum
{lean}`L` and an element
$`g \in \operatorname{Gal}(\mathbb{Q}_{\mathcal{l}}^{alg}/\mathbb{Q}_{\mathcal{l}})`, for a fixed
isomorphism $`\iota : \mathbb{C} \simeq_{+*} \mathbb{Q}_{\mathcal{l}}^{alg}`. -/
noncomputable def complexEmbedding (L : PadicPlaceEmbedding ℓ A) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) : K →+* ℂ :=
  (ι.symm : PadicAlgCl ℓ →+* ℂ).comp <|
    (g.symm : PadicAlgCl ℓ →+* PadicAlgCl ℓ).comp (L.e.comp (algebraMap K Ω))

/-- The complex embedding of a local datum sends {lean}`x` to $`\iota^{-1}(g^{-1}(e(x)))`. -/
@[simp]
theorem complexEmbedding_apply (L : PadicPlaceEmbedding ℓ A) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (x : K) :
    L.complexEmbedding K ι g x = ι.symm (g.symm (L.e (algebraMap K Ω x))) :=
  (rfl)

end PadicPlaceEmbedding

variable {V : Type*} [AddCommMonoid V] [Module (PadicAlgCl ℓ) V]
  (ρ : Representation (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V)

/-- The restriction $`\rho|_{D_A}` of a representation of $`\operatorname{Gal}(\Omega/K)` to the
decomposition group of the place {lean}`A`. -/
noncomputable abbrev decompRep (A : ValuationSubring Ω) :
    Representation (PadicAlgCl ℓ) (A.decompositionSubgroup K) V :=
  ρ.comp (A.decompositionSubgroup K).subtype

variable [Normal K Ω] [IsAlgClosed Ω]

namespace PadicPlaceEmbedding

/-- The map $`j`, a monoid homomorphism from $`D_A` to
$`\operatorname{Gal}(\mathbb{Q}_{\mathcal{l}}^{alg}/\mathbb{Q}_{\mathcal{l}})` of a local datum
{lean}`L` at {lean}`A`: the decomposition group of {lean}`A` is that of the place induced by
{lean}`L.e`, which {name}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv` identifies with the
automorphisms of $`\mathbb{Q}_{\mathcal{l}}^{alg}` fixing the image of {lean}`K`. -/
noncomputable def toGal (L : PadicPlaceEmbedding ℓ A) :
    A.decompositionSubgroup K →* (PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) :=
  (Subgroup.subtype _).comp <| (decompositionSubgroupEquiv K L.e).toMonoidHom.comp
    (MulEquiv.subgroupCongr (congrArg (ValuationSubring.decompositionSubgroup K)
      L.comap_eq.symm)).toMonoidHom

/-- The map $`j` of a local datum is {lean}`TauCeti.PadicAlgCl.decompositionSubgroupEquiv K L.e`,
with $`g \in D_A` viewed in the decomposition group of the place induced by {lean}`L.e`. Through it
the Frobenius and inertia results on {name}`decompositionSubgroupEquiv` apply to $`j`. -/
theorem toGal_apply (L : PadicPlaceEmbedding ℓ A) (g : A.decompositionSubgroup K) :
    L.toGal K g = decompositionSubgroupEquiv K L.e ⟨g, by rw [L.comap_eq]; exact g.property⟩ :=
  -- `MulEquiv.subgroupCongr` keeps the underlying automorphism, by construction
  (rfl)

/-- The map $`j` of a local datum is injective. -/
theorem toGal_injective (L : PadicPlaceEmbedding ℓ A) : Function.Injective (L.toGal K) :=
  fun g h hgh ↦ by
    rw [toGal_apply, toGal_apply, SetLike.coe_eq_coe, EmbeddingLike.apply_eq_iff_eq,
      Subtype.mk.injEq] at hgh
    exact Subtype.ext hgh

/-- The map $`j` of a local datum is intertwined with the action on {lean}`Ω` by {name}`e`:
$`j(g)(e(x)) = e(g(x))`. -/
@[simp]
theorem toGal_apply_apply (L : PadicPlaceEmbedding ℓ A) (g : A.decompositionSubgroup K) (x : Ω) :
    L.toGal K g (L.e x) = L.e ((g : Ω ≃ₐ[K] Ω) x) := by
  rw [toGal_apply, decompositionSubgroupEquiv_apply_apply]

/-- For a number field {lean}`K`, the map $`j` of a local datum is an open embedding of $`D_A` in
$`\operatorname{Gal}(\mathbb{Q}_{\mathcal{l}}^{alg}/\mathbb{Q}_{\mathcal{l}})`. -/
theorem isOpenEmbedding_toGal [NumberField K] (L : PadicPlaceEmbedding ℓ A) :
    Topology.IsOpenEmbedding (L.toGal K) := by
  obtain ⟨e, rfl⟩ := L
  -- with `A` the place induced by `e`, `j` is `decompositionSubgroupEquiv K e` by `toGal_apply`
  -- and subtype eta
  convert isOpenEmbedding_decompositionSubgroupEquiv K e using 1
  exact funext fun g ↦ toGal_apply K _ g

/-- The map $`j` of a local datum preserves the {lean}`ℓ`-adic cyclotomic character: that of $`j(g)`
on $`\mathbb{Q}_{\mathcal{l}}^{alg}` equals that of {lean}`g` on {lean}`Ω`. -/
theorem cyclotomicCharacter_toGal (L : PadicPlaceEmbedding ℓ A) (g : A.decompositionSubgroup K) :
    cyclotomicCharacter (PadicAlgCl ℓ) ℓ (L.toGal K g).toRingEquiv =
      cyclotomicCharacter Ω ℓ (g : Ω ≃ₐ[K] Ω).toRingEquiv := by
  refine cyclotomicCharacter_eq_of_injective ℓ L.e.injective
    (fun _ x _ ↦ toGal_apply_apply K L g x) fun _ i ↦ ?_
  -- `ℓ ^ i` is nonzero in `ℚ_ℓᵃˡᵍ`, hence in `Ω`, which is algebraically closed
  have : NeZero ((ℓ ^ i : ℕ) : Ω) := .of_map L.e (neZero := by rw [map_natCast]; infer_instance)
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω _

end PadicPlaceEmbedding

/-- Comparison of the Hodge–Tate jumps of {lean}`ρ` at the place {lean}`A` with multisets
$`J \sigma`, one for each complex embedding $`\sigma` of {lean}`K`. For every local datum $`L` at
{lean}`A`, every
$`g \in \operatorname{Gal}(\mathbb{Q}_{\mathcal{l}}^{alg}/\mathbb{Q}_{\mathcal{l}})` and every
$`u : \mathbb{Z}`, the relation {lean}`R` holds between the multiplicity of $`u` in
$`J (\iota^{-1} \circ g^{-1} \circ e|_K)` and the jump of $`\rho|_{D_A}` in weight $`u` at the
coefficient embedding $`g : \mathbb{Q}_{\mathcal{l}}^{alg} \to \mathbb{C}_{\mathcal{l}}`, read along
$`j` = {name}`TauCeti.GaloisRep.PadicPlaceEmbedding.toGal` of $`L` and $`K`. It holds vacuously when
there is no local datum at {lean}`A`. -/
def JumpsRelAt (A : ValuationSubring Ω) (ι : ℂ ≃+* PadicAlgCl ℓ) (R : ℕ → ℕ → Prop)
    (J : (K →+* ℂ) → Multiset ℤ) : Prop :=
  ∀ (L : PadicPlaceEmbedding ℓ A) (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (u : ℤ),
    R ((J (L.complexEmbedding K ι g)).count u)
      (PadicComplex.hodgeTateJump (L.toGal K) (decompRep K ρ A)
        ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) u)

/-- {lean}`ρ` _has the jumps_ {lean}`J` at {lean}`A`: along every local datum $`L` and every $`g` in
$`\operatorname{Gal}(\mathbb{Q}_{\mathcal{l}}^{alg}/\mathbb{Q}_{\mathcal{l}})`, the Hodge–Tate jumps
of $`\rho|_{D_A}` at $`g`, with multiplicity, are $`J (\iota^{-1} \circ g^{-1} \circ e|_K)`. -/
abbrev HasJumpsAt (A : ValuationSubring Ω) (ι : ℂ ≃+* PadicAlgCl ℓ)
    (J : (K →+* ℂ) → Multiset ℤ) : Prop :=
  JumpsRelAt K ρ A ι Eq J

/-- Occurrence, as a relation between multiplicities: if {lean}`m` is nonzero, so is {lean}`n`. With
{name}`TauCeti.GaloisRep.JumpsRelAt`, every member of $`J` occurs among the jumps. -/
abbrev OccursIn (m n : ℕ) : Prop := m ≠ 0 → n ≠ 0

variable {K ρ} {ι : ℂ ≃+* PadicAlgCl ℓ} {J : (K →+* ℂ) → Multiset ℤ}

/-- Unfolding of {name}`TauCeti.GaloisRep.JumpsRelAt`: for every local datum $`L`, every $`g` and
every $`u`, {lean}`R` relates the multiplicity of $`u` in $`J (\iota^{-1} \circ g^{-1} \circ e|_K)`
to the jump of $`\rho|_{D_A}` in weight $`u` at $`g`. -/
theorem jumpsRelAt_iff {R : ℕ → ℕ → Prop} :
    JumpsRelAt K ρ A ι R J ↔ ∀ (L : PadicPlaceEmbedding ℓ A)
      (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (u : ℤ),
      R ((J (L.complexEmbedding K ι g)).count u)
        (PadicComplex.hodgeTateJump (L.toGal K) (decompRep K ρ A)
          ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) u) :=
  .rfl

/-- *Exact jumps are Hodge–Tate jumps.* {lean}`ρ` has the jumps {lean}`J` at {lean}`A` exactly when,
for every local datum $`L` and every $`g`, $`J (\iota^{-1} \circ g^{-1} \circ e|_K)` is the multiset
of Hodge–Tate jumps of $`\rho|_{D_A}` at the coefficient embedding
$`g : \mathbb{Q}_{\mathcal{l}}^{alg} \to \mathbb{C}_{\mathcal{l}}`. -/
theorem hasJumpsAt_iff :
    HasJumpsAt K ρ A ι J ↔ ∀ (L : PadicPlaceEmbedding ℓ A)
      (g : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ),
      PadicComplex.HasHodgeTateJumps (L.toGal K) (decompRep K ρ A)
        ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp g) (J (L.complexEmbedding K ι g)) := by
  simp only [HasJumpsAt, jumpsRelAt_iff, PadicComplex.hasHodgeTateJumps_iff, eq_comm]

/-- A comparison of jumps by {lean}`R` gives one by any weaker relation {lean}`R'`. -/
theorem JumpsRelAt.mono {R R' : ℕ → ℕ → Prop} (h : JumpsRelAt K ρ A ι R J)
    (hR : ∀ m n, R m n → R' m n) : JumpsRelAt K ρ A ι R' J :=
  jumpsRelAt_iff.2 fun L g u ↦ hR _ _ (jumpsRelAt_iff.1 h L g u)

/-- If the jumps of {lean}`ρ` at {lean}`A` are exactly {lean}`J`, then every member of {lean}`J`
occurs among them. -/
theorem HasJumpsAt.occursIn (h : HasJumpsAt K ρ A ι J) : JumpsRelAt K ρ A ι OccursIn J :=
  h.mono fun _ _ hmn hm ↦ hmn ▸ hm

/-- With no local datum at {lean}`A`, for instance when {lean}`A` does not lie above {lean}`ℓ`,
every comparison of jumps holds. -/
theorem jumpsRelAt_of_isEmpty [IsEmpty (PadicPlaceEmbedding ℓ A)] {R : ℕ → ℕ → Prop} :
    JumpsRelAt K ρ A ι R J :=
  jumpsRelAt_iff.2 fun L ↦ isEmptyElim L

/-- *The trivial representation has the jump $`0`.* For a number field {lean}`K`, the trivial
representation of $`\operatorname{Gal}(\Omega/K)` on a finite-dimensional space {lean}`V` over
$`\mathbb{Q}_{\mathcal{l}}^{alg}` has, at every place {lean}`A`, the jumps
$`J \sigma = \{0, \ldots, 0\}`, with $`0` of multiplicity the dimension of {lean}`V`, for every
$`\sigma`. -/
theorem hasJumpsAt_trivial [NumberField K] [Module.Finite (PadicAlgCl ℓ) V] :
    HasJumpsAt K (Representation.trivial (PadicAlgCl ℓ) (Ω ≃ₐ[K] Ω) V) A ι
      fun _ ↦ Multiset.replicate (Module.finrank (PadicAlgCl ℓ) V) 0 :=
  -- a module over a field is an additive group, hence free (`Module.Free.of_divisionRing`)
  letI := Module.addCommMonoidToAddCommGroup (PadicAlgCl ℓ) (M := V)
  hasJumpsAt_iff.2 fun L g ↦ PadicComplex.hasHodgeTateJumps_trivial
    ((L.isOpenEmbedding_toGal K).isOpen_range.mem_nhds ⟨1, map_one _⟩)
    fun r ↦ (PadicComplex.mem_range_coe_iff_eventually_smul_eq.1 ⟨g r, rfl⟩).comap _

end TauCeti.GaloisRep
