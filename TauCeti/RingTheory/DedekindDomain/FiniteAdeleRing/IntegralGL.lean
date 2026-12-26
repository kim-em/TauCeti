/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Saturating
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.GeneralLinearGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.PiIntegralAdeles
import TauCeti.Algebra.Algebra.Subalgebra.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Subalgebra
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral matrices over the finite adeles

For a Dedekind domain $`R` with fraction field $`K` (for instance the ring of integers of a number
field), write $`\mathbb{A}_f` for the finite adeles and
$`\hat{\mathcal{O}} = \prod_v \mathcal{O}_v` for the integral ones. For a finite index type
$`\iota` of size $`n`, this file studies the inclusion
$`\mathrm{GL}_n(\hat{\mathcal{O}}) \to \mathrm{GL}_n(\mathbb{A}_f)` induced by
$`\hat{\mathcal{O}} \subseteq \mathbb{A}_f`
({forward}`IsDedekindDomain.FiniteAdeleRing.integralGL`).

It is injective, and its image consists of the matrices whose entries and inverse entries are
integral; it is an open embedding, as $`\hat{\mathcal{O}}` is open in $`\mathbb{A}_f`. A matrix of
$`\mathrm{GL}_n(\hat{\mathcal{O}})` carries the integral vectors $`\hat{\mathcal{O}}^n` onto
themselves, and a matrix of $`\mathrm{GL}_n(K)` of determinant $`1` with integral entries comes
from $`\mathrm{SL}_n(R)`. Membership in the image of a subgroup of
$`\mathrm{GL}_n(\hat{\mathcal{O}})` cut out by a condition on the entries is again a condition on
the entries, which is how the congruence levels of $`\mathrm{GL}_2(\mathbb{A}_f)`
({module -checked}`TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel`)
are described. These are the cases $`\hat{\mathcal{O}} \subseteq \mathbb{A}_f` of the general
statements for a subalgebra
({name}`Matrix.GeneralLinearGroup.mem_range_map_val_iff`,
{name}`Matrix.GeneralLinearGroup.forall_mulVec_mem_iff`,
{name}`Matrix.GeneralLinearGroup.mem_map_map_val_iff`) and for an open embedding
({name}`Topology.IsOpenEmbedding.generalLinearGroup_map`).

# Main declarations

* {forward}`IsDedekindDomain.FiniteAdeleRing.integralGL`: the inclusion
  $`\mathrm{GL}_n(\hat{\mathcal{O}}) \to \mathrm{GL}_n(\mathbb{A}_f)`, which is
  {name}`Matrix.GeneralLinearGroup.map` along $`\hat{\mathcal{O}} \subseteq \mathbb{A}_f`
  ({forward}`IsDedekindDomain.FiniteAdeleRing.integralGL_def`).
* {forward}`IsDedekindDomain.FiniteAdeleRing.mem_range_integralGL_iff`: its range is the set of
  matrices whose entries and inverse entries are integral.
* {forward}`IsDedekindDomain.FiniteAdeleRing.isOpenEmbedding_integralGL`: it is an open embedding.
* {forward}`IsDedekindDomain.FiniteAdeleRing.forall_mulVec_mem_integralAdeles_iff`: a matrix of
  $`\mathrm{GL}_n(\hat{\mathcal{O}})` carries a vector to an integral vector exactly when the
  vector is integral.
* {forward}`IsDedekindDomain.FiniteAdeleRing.comap_piIntegralAdeles_eq_of_mem_range_integralGL`:
  a matrix of $`\mathrm{GL}_n(\hat{\mathcal{O}})` carries the integral vectors
  $`\hat{\mathcal{O}}^\iota` onto themselves.
* {forward}`IsDedekindDomain.FiniteAdeleRing.mem_range_mapGL_of_det_eq_one`: a matrix in
  $`\mathrm{GL}_n(K)` of determinant $`1` whose entries are integral at every finite place comes
  from $`\mathrm{SL}_n(R)`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.mem_map_integralGL_iff`: entrywise membership in the
  image of a subgroup of $`\mathrm{GL}_n(\hat{\mathcal{O}})`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.map_subtype_map_integralProj`: integral projection
  followed by inclusion is projection of the adelic matrix.
* {forward}`IsDedekindDomain.FiniteAdeleRing.mem_range_integralGL_iff_forall_place`: membership in
  the image of {forward}`IsDedekindDomain.FiniteAdeleRing.integralGL` is equivalent to integrality
  of every local component.
* {forward}`IsDedekindDomain.FiniteAdeleRing.integralGLResiduePi`: reduction of integral matrices
  at a family of finite places.
* {forward}`IsDedekindDomain.FiniteAdeleRing.eventually_map_proj_mem_range`: the component at
  $`v` of a matrix of $`\mathrm{GL}_n(\mathbb{A}_f)` lies in $`\mathrm{GL}_n(\mathcal{O}_v)` for
  all but finitely many finite places $`v`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.ofLocalIntegralGL`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.map_proj_ofLocalIntegralGL`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.ofLocalIntegralGL_mem_range_integralGL`: assemble a
  family of local integral matrices in $`\prod_v \mathrm{GL}_n(\mathcal{O}_v)` into a global
  matrix in the range of {forward}`IsDedekindDomain.FiniteAdeleRing.integralGL`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.det_integralGL`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.map_det_map_integralGL`: compatibility with
  determinants.
* {forward}`Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem`: the
  determinant of a saturating matrix of $`g` is a local unit at every place where $`g` is
  integral.

# Attribution

{forward}`Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem` adapts
[New.IsSaturating.v\_det\_saturatingElem][grh-lean-641] and its application in
[New.Parameters.norm\_finMultiplier\_eq\_one][grh-lean-451] from
[src/Lib/Weil/Construction/FiniteMultiplier.lean][grh-lean-fm] and
[src/New/UpperBound/Seesaw/AdmissibleCombinations.lean][grh-lean-ac] of
[grh-lean](https://github.com/lsernau/grh-lean) at commit [72fead1][grh-lean-commit] (Apache 2.0,
Copyright 2026 Anthropic, PBC).

[grh-lean-641]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/FiniteMultiplier.lean#L641
[grh-lean-451]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean#L451
[grh-lean-fm]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Construction/FiniteMultiplier.lean
[grh-lean-ac]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/AdmissibleCombinations.lean
[grh-lean-commit]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section
noncomputable section

open Topology Matrix
open scoped Matrix

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The inclusion $`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\mathbb{A}_f)` induced by
$`\hat{O} \subseteq \mathbb{A}_f`, for a finite index type {lean}`ι` of size $`n`. -/
def integralGL : GL ι (integralAdeles R K) →* GL ι 𝔸ᶠ[R, K] :=
  Matrix.GeneralLinearGroup.map (integralAdeles R K).val.toRingHom

/-- The inclusion $`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\mathbb{A}_f)` is
{name}`Matrix.GeneralLinearGroup.map` along $`\hat{O} \subseteq \mathbb{A}_f`, so the general lemmas
about {name}`Matrix.GeneralLinearGroup.map` apply to it. -/
theorem integralGL_def :
    integralGL K ι = Matrix.GeneralLinearGroup.map (integralAdeles R K).val.toRingHom :=
  (rfl)

variable {K ι}

/-- The entries of the image of an integral matrix. -/
@[simp]
theorem integralGL_apply (g : GL ι (integralAdeles R K)) (i j : ι) :
    (integralGL K ι g : Matrix ι ι 𝔸ᶠ[R, K]) i j =
      (g : Matrix ι ι (integralAdeles R K)) i j :=
  (rfl)

/-- The image of an integral matrix is the matrix with the same entries, read in $`\mathbb{A}_f`.
Not a {tactic}`simp` lemma: {name}`integralGL_apply` already computes the entries. -/
theorem coe_integralGL (g : GL ι (integralAdeles R K)) :
    (integralGL K ι g : Matrix ι ι 𝔸ᶠ[R, K]) =
      (g : Matrix ι ι (integralAdeles R K)).map (integralAdeles R K).val.toRingHom := by
  ext i j
  simp

/-- The entries of the inverse of the image of an integral matrix. -/
@[simp]
theorem integralGL_inv_apply (g : GL ι (integralAdeles R K)) (i j : ι) :
    (↑(integralGL K ι g)⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) i j =
      (↑g⁻¹ : Matrix ι ι (integralAdeles R K)) i j :=
  (rfl)

/-- The determinant of the image in $`\operatorname{GL}_n(\mathbb{A}_f)` of a matrix of
$`\operatorname{GL}_n(\hat{O})` is the image in $`\mathbb{A}_f^\times` of its determinant. -/
@[simp]
theorem det_integralGL (g : GL ι (integralAdeles R K)) :
    Matrix.GeneralLinearGroup.det (integralGL K ι g) =
      Units.map ((integralAdeles R K).val.toRingHom : integralAdeles R K →* 𝔸ᶠ[R, K])
        (Matrix.GeneralLinearGroup.det g) :=
  Matrix.GeneralLinearGroup.map_det _ g

/-- The determinant of the image in $`\operatorname{GL}_n(\mathbb{A}_f)` of a subgroup
$`H \le \operatorname{GL}_n(\hat{O})` is the image in $`\mathbb{A}_f^\times` of the determinant of
{lean}`H`. -/
theorem map_det_map_integralGL (H : Subgroup (GL ι (integralAdeles R K))) :
    (H.map (integralGL K ι)).map Matrix.GeneralLinearGroup.det =
      (H.map Matrix.GeneralLinearGroup.det).map
        (Units.map ((integralAdeles R K).val.toRingHom : integralAdeles R K →* 𝔸ᶠ[R, K])) := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  exact MonoidHom.ext fun g ↦ det_integralGL g

variable (K ι) in
/-- The inclusion $`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\mathbb{A}_f)` is
injective. -/
theorem integralGL_injective : Function.Injective (integralGL K ι (R := R)) :=
  Matrix.GeneralLinearGroup.map_injective Subtype.val_injective

/-- A matrix in $`\operatorname{GL}_n(\mathbb{A}_f)` lies in $`\operatorname{GL}_n(\hat{O})` exactly
when its entries and the entries of its inverse are integral. -/
theorem mem_range_integralGL_iff {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ (integralGL K ι).range ↔
      (∀ i j, (g : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
        ∀ i j, (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K :=
  Matrix.GeneralLinearGroup.mem_range_map_val_iff (integralAdeles R K) g

/-- *Integral matrices preserve integral vectors.* For $`g \in \operatorname{GL}_n(\hat{O})`, the
vector $`g v` is integral exactly when {lean}`v` is: the entries of {lean}`g` and of $`g^{-1}` are
integral. -/
theorem forall_mulVec_mem_integralAdeles_iff {g : GL ι 𝔸ᶠ[R, K]}
    (hg : g ∈ (integralGL K ι).range) {v : ι → 𝔸ᶠ[R, K]} :
    (∀ i, ((g : Matrix ι ι 𝔸ᶠ[R, K]) *ᵥ v) i ∈ integralAdeles R K) ↔
      ∀ i, v i ∈ integralAdeles R K :=
  Matrix.GeneralLinearGroup.forall_mulVec_mem_iff hg

/-- *Integral matrices preserve the lattice $`\hat{O}^i`.* For
$`g \in \operatorname{GL}_n(\hat{O})`, the preimage of the integral vectors $`\hat{O}^i`
({lean}`piIntegralAdeles R K ι`) under {lean}`g` is $`\hat{O}^i` itself: a vector is integral
exactly when its image under {lean}`g` is. -/
theorem comap_piIntegralAdeles_eq_of_mem_range_integralGL {g : GL ι 𝔸ᶠ[R, K]}
    (hg : g ∈ (integralGL K ι).range) :
    (piIntegralAdeles R K ι).comap (g : Matrix ι ι 𝔸ᶠ[R, K]).mulVecLin.toAddMonoidHom =
      piIntegralAdeles R K ι := by
  ext a
  rw [mem_comap_piIntegralAdeles, forall_mulVec_mem_integralAdeles_iff hg,
    mem_piIntegralAdeles]

/-- A matrix in $`\operatorname{GL}_n(K)` of determinant $`1` whose entries are integral at every
finite place, that is whose diagonal images in $`\mathbb{A}_f` lie in {forward_lean}`Ô`, comes from
$`\operatorname{SL}_n(R)`. -/
theorem mem_range_mapGL_of_det_eq_one {γ : GL ι K}
    (hdet : Matrix.GeneralLinearGroup.det γ = 1)
    (hint : ∀ i j, algebraMap K 𝔸ᶠ[R, K] ((γ : Matrix ι ι K) i j) ∈ integralAdeles R K) :
    γ ∈ (Matrix.SpecialLinearGroup.mapGL (n := ι) (R := R) K).range := by
  have hent (i j : ι) : (γ : Matrix ι ι K) i j ∈ (algebraMap R K).range :=
    (algebraMap_mem_integralAdeles_iff (R := R) _).1 (hint i j)
  obtain ⟨σ, hσ⟩ := (Matrix.SpecialLinearGroup.mem_range_map_iff (IsFractionRing.injective R K)
    ⟨(γ : Matrix ι ι K), by simpa using congrArg Units.val hdet⟩).mpr hent
  exact ⟨σ, Units.ext ((Matrix.SpecialLinearGroup.mapGL_coe_matrix σ).trans
    (congrArg Subtype.val hσ))⟩

variable (K ι) in
/-- The inclusion $`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\mathbb{A}_f)` is an open
embedding, as $`\hat{O} \subseteq \mathbb{A}_f` is one. -/
theorem isOpenEmbedding_integralGL : IsOpenEmbedding (integralGL K ι (R := R)) :=
  (isOpen_integralAdeles R K).isOpenEmbedding_subtypeVal.generalLinearGroup_map

variable (K ι) in
/-- The inclusion $`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\mathbb{A}_f)` is
continuous. -/
theorem continuous_integralGL : Continuous (integralGL K ι (R := R)) :=
  (isOpenEmbedding_integralGL K ι).continuous

variable (ι) in
/-- Entrywise membership in the image of a subgroup $`H \le \operatorname{GL}_n(\hat{O})`, when
membership in {lean}`H` is a condition {lean}`P` on the matrix entries: integral entries, integral
inverse entries, and {lean}`P` for the matrix of entries viewed in {forward_lean}`Ô`. -/
theorem mem_map_integralGL_iff {H : Subgroup (GL ι (integralAdeles R K))}
    {P : Matrix ι ι (integralAdeles R K) → Prop} (hH : ∀ h, h ∈ H ↔ P h)
    {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ H.map (integralGL K ι) ↔
      ∃ (hg : ∀ i j, (g : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K),
        (∀ i j, (↑g⁻¹ : Matrix ι ι 𝔸ᶠ[R, K]) i j ∈ integralAdeles R K) ∧
          P (Matrix.of fun i j ↦ ⟨_, hg i j⟩) :=
  Matrix.GeneralLinearGroup.mem_map_map_val_iff hH

/-! # Components at the finite places -/

/-- The integral projection of a matrix gives its adelic component after inclusion into
the completion. -/
@[simp] theorem map_subtype_map_integralProj (v : HeightOneSpectrum R)
    (g : GL ι (integralAdeles R K)) :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype
      (GeneralLinearGroup.map (integralProj K v) g) =
    GeneralLinearGroup.map (proj K v) (integralGL K ι g) := by
  apply Units.ext
  ext i j
  simp [GeneralLinearGroup.map_apply]

/-- An invertible adelic matrix lies in the image of the integral general linear group if
and only if every local component belongs to the general linear group of the local integers. -/
theorem mem_range_integralGL_iff_forall_place {g : GL ι (FiniteAdeleRing R K)} :
    g ∈ (integralGL K ι).range ↔ ∀ v : HeightOneSpectrum R,
      GeneralLinearGroup.map (proj K v) g ∈
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype).range := by
  constructor
  · rintro ⟨g, rfl⟩ v
    exact ⟨GeneralLinearGroup.map (integralProj K v) g, map_subtype_map_integralProj v g⟩
  · intro h
    have he (v : HeightOneSpectrum R) := (GeneralLinearGroup.mem_range_map_subtype_iff
      (v.adicCompletionIntegers K).toSubring).mp (h v)
    rw [mem_range_integralGL_iff]
    constructor <;> intro i j <;> apply mem_integralAdeles.mpr <;> intro v
    · simpa only [GeneralLinearGroup.map_apply, RingHom.coe_coe, proj_apply,
        ValuationSubring.mem_toSubring] using (he v).1 i j
    · simpa only [← map_inv, GeneralLinearGroup.map_apply, RingHom.coe_coe, proj_apply,
        ValuationSubring.mem_toSubring] using (he v).2 i j

variable (K ι) in
/-- Reduce an integral adelic matrix at each place of the given family. -/
def integralGLResiduePi {σ : Type*} (w : σ → HeightOneSpectrum R) :
    GL ι (integralAdeles R K) →*
      ∀ i, GL ι (IsLocalRing.ResidueField ((w i).adicCompletionIntegers K)) :=
  MonoidHom.pi fun i ↦ GeneralLinearGroup.map
    ((IsLocalRing.residue ((w i).adicCompletionIntegers K)).comp (integralProj K (w i)))

/-- Each component of the family reduction is the residue of the integral projection. -/
@[simp] theorem integralGLResiduePi_apply {σ : Type*} (w : σ → HeightOneSpectrum R)
    (g : GL ι (integralAdeles R K)) (i : σ) :
    integralGLResiduePi K ι w g i = GeneralLinearGroup.map
      (IsLocalRing.residue ((w i).adicCompletionIntegers K))
      (GeneralLinearGroup.map (integralProj K (w i)) g) := (rfl)

/-- *Almost all components are integral.* The component at $`v` of a matrix of
$`\operatorname{GL}_n(\mathbb{A}_f)` lies in the image $`\operatorname{GL}_n(\mathcal{O}_v)` of the
general linear group over the local integers for all but finitely many finite places $`v`: the
entries of the matrix and of its inverse are integral there. -/
theorem eventually_map_proj_mem_range (g : GL ι 𝔸ᶠ[R, K]) :
    ∀ᶠ v in Filter.cofinite, Matrix.GeneralLinearGroup.map (proj K v).toRingHom g ∈
      (Matrix.GeneralLinearGroup.map (n := ι) (v.adicCompletionIntegers K).subtype).range := by
  have hS (v : HeightOneSpectrum R) (x : v.adicCompletion K) :
      x ∈ (v.adicCompletionIntegers K).subtype.range ↔ x ∈ v.adicCompletionIntegers K :=
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun h ↦ ⟨⟨x, h⟩, rfl⟩⟩
  have hent (A : Matrix ι ι 𝔸ᶠ[R, K]) :
      ∀ᶠ v in Filter.cofinite, ∀ i j, A i j v ∈ v.adicCompletionIntegers K :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_all.2 fun j ↦
      (A i j).cofinite_mem_adicCompletionIntegers
  filter_upwards [hent g, hent ↑g⁻¹] with v h₁ h₂
  simpa only [Matrix.GeneralLinearGroup.mem_range_map_iff_of_injective
    (ValuationSubring.subtype_injective _), hS, ← map_inv, Matrix.GeneralLinearGroup.map_apply,
    Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ContinuousAlgHom.coe_coe,
    proj_apply] using And.intro h₁ h₂

variable (K ι) in
/-- Assemble a family of local integral matrices $`k v \in \operatorname{GL}_n(\mathcal{O}_v)` into
a global matrix in $`\operatorname{GL}_n(\mathbb{A}_f)`: combine them into a matrix over
{forward_lean}`Ô` via the inverse ({name}`MulEquiv.symm`) of
{name}`Matrix.GeneralLinearGroup.piEquiv` and the inverse of {name}`integralAdelesEquivPi`, then
include it with {name}`integralGL`. -/
def ofLocalIntegralGL :
    (∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K)) →* GL ι 𝔸ᶠ[R, K] :=
  (integralGL K ι).comp
    ((Matrix.GeneralLinearGroup.map (integralAdelesEquivPi K).symm.toRingHom).comp
      (Matrix.GeneralLinearGroup.piEquiv
        (fun v : HeightOneSpectrum R ↦ v.adicCompletionIntegers K)).symm.toMonoidHom)

/-- The component at {lean}`v` of {lean}`ofLocalIntegralGL K ι k` is {lean}`k v`, viewed in
$`\operatorname{GL}_n(K_v)`. -/
@[simp]
theorem map_proj_ofLocalIntegralGL
    (k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K))
    (v : HeightOneSpectrum R) :
    Matrix.GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K)
      (ofLocalIntegralGL K ι k) =
      Matrix.GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype (k v) :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simp [ofLocalIntegralGL, integralGL_apply, ← coe_integralProj_apply,
      integralProj_integralAdelesEquivPi_symm]

/-- Every matrix assembled from local integral matrices lies in the range of {name}`integralGL`. -/
theorem ofLocalIntegralGL_mem_range_integralGL
    (k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K)) :
    ofLocalIntegralGL K ι k ∈ (integralGL K ι).range :=
  ⟨_, rfl⟩

/-- If every entry of $`g \in \operatorname{GL}_n(\mathbb{A}_f)` is integral at a finite place
{lean}`v`, then the determinant of any saturating matrix {lean}`u` of {lean}`g` is a local unit at
{lean}`v`. -/
theorem _root_.Matrix.GeneralLinearGroup.IsSaturating.valued_det_apply_eq_one_of_forall_mem
    {g u : GL ι 𝔸ᶠ[R, K]} (hu : Matrix.GeneralLinearGroup.IsSaturating (integralAdeles R K) g u)
    {v : HeightOneSpectrum R}
    (hg : ∀ i j, ((g : Matrix ι ι 𝔸ᶠ[R, K]) i j) v ∈ v.adicCompletionIntegers K) :
    Valued.v ((Matrix.GeneralLinearGroup.det u : 𝔸ᶠ[R, K]) v) = 1 := by
  let f : 𝔸ᶠ[R, K] →+* v.adicCompletion K := proj K v
  have hf (x : 𝔸ᶠ[R, K]) : f x = x v := proj_apply v x
  -- Fix the `Algebra ℤ` instance on `v.adicCompletion K` to `Ring.toIntAlgebra` so
  -- `subalgebraOfSubring` and `IsSaturating` agree instead of synthesizing
  -- `HeightOneSpectrum.instAlgebraAdicCompletion`.
  let : Algebra ℤ (v.adicCompletion K) := Ring.toIntAlgebra _
  let S := subalgebraOfSubring (v.adicCompletionIntegers K).toSubring
  have hu' : Matrix.GeneralLinearGroup.IsSaturating S
      (Matrix.GeneralLinearGroup.map f g) (Matrix.GeneralLinearGroup.map f u) :=
    hu.map f fun x hx ↦ by
      rw [hf, mem_subalgebraOfSubring]
      exact mem_integralAdeles.1 hx v
  have hg' : ((Matrix.GeneralLinearGroup.map f g : GL ι (v.adicCompletion K)) :
      Matrix ι ι (v.adicCompletion K)) ∈ S.matrix :=
    Subalgebra.mem_matrix.2 fun i j ↦ by
      rw [Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply, hf, mem_subalgebraOfSubring]
      exact hg i j
  obtain ⟨k, hk⟩ := (Matrix.GeneralLinearGroup.isSaturating_one_of_mem hg').exists_eq_mul_map hu'
  rw [one_mul] at hk
  let e : S →+* v.adicCompletionIntegers K :=
    S.val.toRingHom.codRestrict (v.adicCompletionIntegers K) fun x ↦
      mem_subalgebraOfSubring.1 x.property
  rw [← hf, ← Matrix.GeneralLinearGroup.val_det_map, hk, Matrix.GeneralLinearGroup.val_det_map]
  exact HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 (k.det.isUnit.map e)

end IsDedekindDomain.FiniteAdeleRing
