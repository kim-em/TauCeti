/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.SpreadingOut
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.AdicCompletion
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral models away from a set of places

Let $`R` be a Dedekind domain with fraction field $`K`, for instance the ring of integers of a
number field, let $`S` be a set of height one primes of $`R`, and let $`G = \operatorname{Spec} H`
be an affine group over $`K`, given by a commutative Hopf algebra $`H`. An integral model of $`G`
away from $`S` is a finitely presented commutative Hopf algebra $`\mathcal{H}` over the
$`S`-integers $`\mathcal{O}_{K,S}`, which is {name}`Set.integer` applied to $`S` and $`K` together
with an isomorphism of bialgebras $`K \otimes_{\mathcal{O}_{K,S}} \mathcal{H} \simeq H` identifying
its generic fibre with $`H`. Over a number field, with the infinite places understood to lie in
$`S`, this is the integral model through which the finite adelic points of $`G` become a restricted
product of the local points $`G(K_v)` with respect to the integral points
$`\mathcal{H}(\mathcal{O}_v)`.

For a finite place $`v \notin S`, every $`S`-integer is integral at $`v`, so the valuation ring
$`\mathcal{O}_v` of the completion $`K_v` is an algebra over $`\mathcal{O}_{K,S}`
({name}`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegersSubalgebra`). The integral points
$`\mathcal{H}(\mathcal{O}_v) = \operatorname{Hom}_{\mathcal{O}_{K,S}}(\mathcal{H}, \mathcal{O}_v)`
map injectively to the local points $`G(K_v)`, and their image is the subgroup
{forward (full := TauCeti.IntegralModel.SIntegerModel.localPoints)}`IntegralModel.SIntegerModel.localPoints`
of points of $`G(K_v)` with values in $`\mathcal{O}_v` on the image of $`\mathcal{H}`. The
restricting subgroups of the restricted product are the subgroups
{forward (full := TauCeti.IntegralModel.SIntegerModel.level)}`IntegralModel.SIntegerModel.level`:
$`\mathcal{H}(\mathcal{O}_v)` for $`v \notin S` and all of $`G(K_v)` for $`v \in S`.

The integral points depend on the identification of the generic fibre, not only on the abstract Hopf
algebra $`\mathcal{H}`: for the additive group $`H = K[T]`, the model $`\mathcal{O}_{K,S}[X]`
identified with $`H` by $`X \mapsto cT`, for a nonzero $`c \in K`, has integral points
$`\{a \in K_v \mid c a \in \mathcal{O}_v\}`. This is larger than $`\mathcal{O}_v` when
$`c \in \mathcal{O}_v` is not a unit, and smaller when $`c \notin \mathcal{O}_v`.

Every finitely generated $`H` has an integral model away from every set of places containing a
suitable finite set
({forward (full := TauCeti.IntegralModel.SIntegerModel.exists_finset_nonempty)}`IntegralModel.SIntegerModel.exists_finset_nonempty`),
by spreading out ({name}`TauCeti.CommHopfAlgCat.exists_finset_bialgEquiv_baseChange`).

## Main declarations

* {forward}`TauCeti.IntegralModel.SIntegerModel`: an integral model of $`\operatorname{Spec} H` away
  from $`S`.
* {forward}`TauCeti.IntegralModel.SIntegerModel.localPoints`: the integral points
  $`\mathcal{H}(\mathcal{O}_v) \subseteq G(K_v)` at a place $`v \notin S`, with membership criteria
  {forward (full := TauCeti.IntegralModel.SIntegerModel.mem_localPoints_iff)}`SIntegerModel.mem_localPoints_iff`
  and
  {forward (full := TauCeti.IntegralModel.SIntegerModel.mem_localPoints_iff_of_adjoin_eq_top)}`SIntegerModel.mem_localPoints_iff_of_adjoin_eq_top`,
  and the isomorphism
  {forward (full := TauCeti.IntegralModel.SIntegerModel.localPointsMulEquiv)}`SIntegerModel.localPointsMulEquiv`
  with $`\operatorname{Hom}_{\mathcal{O}_{K,S}}(\mathcal{H}, \mathcal{O}_v)`.
* {forward}`TauCeti.IntegralModel.SIntegerModel.level`: the restricting subgroup at a finite place.
* {forward}`TauCeti.IntegralModel.SIntegerModel.enlarge`: the base change of a model to a set $`S'`
  of places, keeping the integral points at the places outside $`S` and $`S'`
  ({forward (full := TauCeti.IntegralModel.SIntegerModel.localPoints_enlarge)}`SIntegerModel.localPoints_enlarge`,
  {forward (full := TauCeti.IntegralModel.SIntegerModel.level_enlarge)}`SIntegerModel.level_enlarge`).
* {forward}`TauCeti.IntegralModel.SIntegerModel.exists_finset_nonempty`: existence of integral
  models.

## References

* B. Conrad, _Weil and Grothendieck approaches to adelic points_, Enseign. Math. (2) 58 (2012),
  Theorem 3.4 and Remark 3.5, pp. 5–6.
-/

public section

open IsDedekindDomain TensorProduct

namespace TauCeti.IntegralModel

universe u

/-- An integral model of the affine group $`G = \operatorname{Spec} H` over the fraction field
{lean}`K` of a Dedekind domain {lean}`R`, away from a set {lean}`S` of height one primes of
{lean}`R`: a finitely presented commutative Hopf algebra over the {lean}`S`-integers
{lean}`S.integer K` with an isomorphism of bialgebras from its generic fibre to {lean}`H` (Conrad,
Theorem 3.4 and Remark 3.5). The identification of the generic fibre is part of the data: it
determines the integral points {forward}`SIntegerModel.localPoints`. -/
structure SIntegerModel (R : Type*) [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K] (H : Type u) [CommRing H] [HopfAlgebra K H]
    (S : Set (HeightOneSpectrum R)) where
  /-- The coordinate Hopf algebra $`\mathcal{H}` of the model over the {lean}`S`-integers. -/
  coord : CommHopfAlgCat.{u} (S.integer K)
  /-- The coordinate algebra of the model is finitely presented over the {lean}`S`-integers. -/
  finitePresentation : Algebra.FinitePresentation (S.integer K) coord
  /-- The identification $`K \otimes_{\mathcal{O}_{K,S}} \mathcal{H} \simeq H` of the generic fibre
  with {lean}`H`. -/
  genericFiberEquiv : K ⊗[S.integer K] coord ≃ₐc[K] H

namespace SIntegerModel

attribute [instance] SIntegerModel.finitePresentation

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {H : Type u} [CommRing H] [HopfAlgebra K H]
  {S : Set (HeightOneSpectrum R)} (M : SIntegerModel R K H S)

/-- The integral points $`\mathcal{H}(\mathcal{O}_v)` of a model at a place $`v \notin S`, as a
subgroup of the local points $`G(K_v)`: the image of
$`\operatorname{Hom}_{\mathcal{O}_{K,S}}(\mathcal{H}, \mathcal{O}_v)` under the inclusion
$`\mathcal{O}_v \to K_v` and the identification of the generic fibre. -/
noncomputable def localPoints (v : HeightOneSpectrum R) (hv : v ∉ S) :
    Subgroup (AdelicPoints.LocalPoints R K H v) :=
  (pointsMap M.genericFiberEquiv (v.adicCompletionIntegersSubalgebra K hv)).range

/-- Unfolding lemma for {name}`SIntegerModel.localPoints`. -/
theorem localPoints_def (v : HeightOneSpectrum R) (hv : v ∉ S) :
    M.localPoints v hv =
      (pointsMap M.genericFiberEquiv (v.adicCompletionIntegersSubalgebra K hv)).range :=
  (rfl)

/-- A local point $`g \in G(K_v)` at a place $`v \notin S` is integral for the model exactly when
its values on the image of a generating family of the coordinate algebra $`\mathcal{H}` lie in
$`\mathcal{O}_v`. -/
theorem mem_localPoints_iff_of_adjoin_eq_top (v : HeightOneSpectrum R) (hv : v ∉ S)
    {s : Set M.coord} (hs : Algebra.adjoin (S.integer K) s = ⊤)
    {g : AdelicPoints.LocalPoints R K H v} :
    g ∈ M.localPoints v hv ↔
      ∀ a ∈ s, g (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ v.adicCompletionIntegers K := by
  rw [localPoints_def, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    mem_mrange_pointsMap_iff_of_adjoin_eq_top _ _ hs]
  simp only [HeightOneSpectrum.mem_adicCompletionIntegersSubalgebra]

/-- A local point $`g \in G(K_v)` at a place $`v \notin S` is integral for the model exactly when
its values on the image of the coordinate algebra $`\mathcal{H}` of the model lie in
$`\mathcal{O}_v`. -/
theorem mem_localPoints_iff (v : HeightOneSpectrum R) (hv : v ∉ S)
    {g : AdelicPoints.LocalPoints R K H v} :
    g ∈ M.localPoints v hv ↔
      ∀ a : M.coord, g (M.genericFiberEquiv (1 ⊗ₜ a)) ∈ v.adicCompletionIntegers K := by
  simpa using M.mem_localPoints_iff_of_adjoin_eq_top v hv (Algebra.adjoin_univ _ _)

/-- The integral points
$`\mathcal{H}(\mathcal{O}_v) = \operatorname{Hom}_{\mathcal{O}_{K,S}}(\mathcal{H}, \mathcal{O}_v)`
of a model at a place $`v \notin S` are isomorphic to the subgroup {name}`SIntegerModel.localPoints`
of $`G(K_v)`, by the inclusion $`\mathcal{O}_v \to K_v`; in particular the map
$`\mathcal{H}(\mathcal{O}_v) \to G(K_v)` is injective. -/
noncomputable def localPointsMulEquiv (v : HeightOneSpectrum R) (hv : v ∉ S) :
    WithConv (M.coord →ₐ[S.integer K] v.adicCompletionIntegersSubalgebra K hv) ≃*
      M.localPoints v hv :=
  MonoidHom.ofInjective (pointsMap_injective _ _)

/-- The isomorphism {name}`SIntegerModel.localPointsMulEquiv` sends an integral point {lean}`x` to
the local point with value {lean}`x a` on the image of $`1 \otimes a`. -/
@[simp]
theorem localPointsMulEquiv_apply_one_tmul (v : HeightOneSpectrum R) (hv : v ∉ S)
    (x : WithConv (M.coord →ₐ[S.integer K] v.adicCompletionIntegersSubalgebra K hv))
    (a : M.coord) :
    (M.localPointsMulEquiv v hv x : AdelicPoints.LocalPoints R K H v)
        (M.genericFiberEquiv (1 ⊗ₜ a)) = x.ofConv a :=
  pointsMap_apply_one_tmul _ _ x a

/-- The restricting subgroup of the model at a finite place {lean}`v`: the integral points
{name}`SIntegerModel.localPoints` for $`v \notin S`, and all of $`G(K_v)` for $`v \in S`. -/
noncomputable def level (v : HeightOneSpectrum R) : Subgroup (AdelicPoints.LocalPoints R K H v) :=
  open Classical in
  if hv : v ∈ S then ⊤ else M.localPoints v hv

/-- At a place of {lean}`S` the restricting subgroup is the whole group of local points. -/
@[simp]
theorem level_of_mem {v : HeightOneSpectrum R} (hv : v ∈ S) : M.level v = ⊤ := by
  simp [level, hv]

/-- At a place outside {lean}`S` the restricting subgroup is the group of integral points. -/
@[simp]
theorem level_of_notMem {v : HeightOneSpectrum R} (hv : v ∉ S) :
    M.level v = M.localPoints v hv := by
  simp [level, hv]

section Enlarge

variable (S' : Set (HeightOneSpectrum R)) [Algebra (S.integer K) (S'.integer K)]
  [IsScalarTower (S.integer K) (S'.integer K) K]

/-- The enlargement of an integral model away from {lean}`S` to a set {lean}`S'` of places whose
integers $`\mathcal{O}_{K,S'}` are an algebra over $`\mathcal{O}_{K,S}` compatibly with {lean}`K`,
for instance a set $`S' \supseteq S` with the inclusion
{lean}`fun hS : S ⊆ S' => Subalgebra.inclusion (Set.integer_mono K hS)`, which the compatibility
with {lean}`K` forces the algebra structure to be: the base change
$`\mathcal{O}_{K,S'} \otimes_{\mathcal{O}_{K,S}} \mathcal{H}` of the coordinate algebra, with the
generic fibre identified with {lean}`H` through
$`K \otimes_{\mathcal{O}_{K,S'}} (\mathcal{O}_{K,S'} \otimes_{\mathcal{O}_{K,S}} \mathcal{H}) \simeq K \otimes_{\mathcal{O}_{K,S}} \mathcal{H}`
({forward}`SIntegerModel.enlarge_genericFiberEquiv_one_tmul`). Its integral points at the places
outside {lean}`S` and {lean}`S'` are those of the original model
({forward}`SIntegerModel.localPoints_enlarge`). -/
@[expose] noncomputable def enlarge : SIntegerModel R K H S' where
  coord := CommHopfAlgCat.baseChange (K := S'.integer K) M.coord
  finitePresentation := inferInstanceAs <|
    Algebra.FinitePresentation (S'.integer K) (S'.integer K ⊗[S.integer K] M.coord)
  genericFiberEquiv :=
    (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv (S.integer K) (S'.integer K) M.coord
      K).trans M.genericFiberEquiv

/-- The coordinate algebra of the enlargement is the base change of the coordinate algebra. -/
theorem enlarge_coord :
    (M.enlarge S').coord = CommHopfAlgCat.baseChange (K := S'.integer K) M.coord :=
  (rfl)

/-- The identification of the generic fibre of the enlargement is the tower isomorphism
$`K \otimes_{\mathcal{O}_{K,S'}} (\mathcal{O}_{K,S'} \otimes_{\mathcal{O}_{K,S}} \mathcal{H}) \simeq K \otimes_{\mathcal{O}_{K,S}} \mathcal{H}`
followed by that of the original model. -/
theorem enlarge_genericFiberEquiv :
    (M.enlarge S').genericFiberEquiv =
      (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv (S.integer K) (S'.integer K) M.coord
        K).trans M.genericFiberEquiv :=
  (rfl)

/-- On the generators $`1 \otimes (1 \otimes a)`, the identification of the generic fibre of the
enlargement agrees with that of the original model. -/
@[simp]
theorem enlarge_genericFiberEquiv_one_tmul (a : M.coord) :
    (M.enlarge S').genericFiberEquiv (1 ⊗ₜ ((1 : S'.integer K) ⊗ₜ[S.integer K] a)) =
      M.genericFiberEquiv (1 ⊗ₜ a) := by
  rw [enlarge_genericFiberEquiv]
  -- `rw [BialgEquiv.trans_apply]` fails here: the carrier of `(M.enlarge S').coord` is
  -- `𝒪_{K,S'} ⊗[𝒪_{K,S}] 𝓗` only after unfolding `CommHopfAlgCat.baseChange`, so the
  -- motive is not type-correct. State the unfolded goal, which `BialgEquiv.trans_apply` gives.
  change M.genericFiberEquiv (Bialgebra.TensorProduct.baseChangeTowerBialgEquiv (S.integer K)
    (S'.integer K) M.coord K (1 ⊗ₜ ((1 : S'.integer K) ⊗ₜ[S.integer K] a))) = _
  rw [Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_tmul, one_smul]

/-- Enlarging the set of places of an integral model does not change its integral points at the
places outside both sets. -/
theorem localPoints_enlarge (v : HeightOneSpectrum R) (hv : v ∉ S') (hvS : v ∉ S) :
    (M.enlarge S').localPoints v hv = M.localPoints v hvS := by
  ext g
  have hs : Algebra.adjoin (S'.integer K)
      (Set.range fun a : M.coord ↦ (1 : S'.integer K) ⊗ₜ[S.integer K] a) = ⊤ := by
    rw [← Set.image_univ]
    exact Algebra.TensorProduct.adjoin_one_tmul_image_eq_top _ (Algebra.adjoin_univ _ _)
  rw [mem_localPoints_iff_of_adjoin_eq_top (M.enlarge S') v hv hs, mem_localPoints_iff]
  refine ⟨fun h a ↦ ?_, ?_⟩
  · simpa only [enlarge_genericFiberEquiv_one_tmul] using h _ ⟨a, rfl⟩
  · rintro h _ ⟨a, rfl⟩
    simpa only [enlarge_genericFiberEquiv_one_tmul] using h a

/-- Enlarging the set of places of an integral model does not change its restricting subgroups at
the places outside both sets. -/
theorem level_enlarge {v : HeightOneSpectrum R} (hv : v ∉ S') (hvS : v ∉ S) :
    (M.enlarge S').level v = M.level v := by
  rw [level_of_notMem _ hv, level_of_notMem _ hvS, localPoints_enlarge]

end Enlarge

/-- *Existence of integral models.* A finitely generated commutative Hopf algebra {lean}`H` over the
fraction field {lean}`K` of a Dedekind domain {lean}`R` has an integral model away from every set
$`S` of places containing a suitable finite set $`S_0` (Conrad, Theorem 3.4(1)). -/
theorem exists_finset_nonempty [Algebra.FiniteType K H] :
    ∃ S₀ : Finset (HeightOneSpectrum R), ∀ S : Set (HeightOneSpectrum R), (S₀ : Set _) ⊆ S →
      Nonempty (SIntegerModel R K H S) := by
  obtain ⟨S₀, hS₀⟩ := CommHopfAlgCat.exists_finset_bialgEquiv_baseChange (R := R) (K := K) (H := H)
  refine ⟨S₀, fun S hS ↦ ?_⟩
  obtain ⟨𝓗, h𝓗, ⟨e⟩⟩ := hS₀ S hS
  exact ⟨⟨𝓗, h𝓗, e⟩⟩

end SIntegerModel

end TauCeti.IntegralModel
