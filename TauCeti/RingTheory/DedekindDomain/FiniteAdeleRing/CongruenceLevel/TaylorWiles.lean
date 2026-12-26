/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.lineCongruenceSubgroup`, `TauCeti.lineCongruenceSubgroupOf` and the normalized
-- determinant `TauCeti.LineCongruenceSubgroup.normalizedDet`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LineCongruence
-- `IsDedekindDomain.FiniteAdeleRing.ofLocalIntegralGL` and the local components of `GL_n(𝔸_f)`.
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
-- Non-public: `Matrix.GeneralLinearGroup.map_injective`, used only in the proofs.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Taylor–Wiles levels $`K_0(Q) \supseteq K_H(Q) \supseteq K_1(Q)` of
$`\operatorname{GL}_n(\mathbb{A}_f)`

Let $`R` be a Dedekind domain with fraction field $`K` (for instance the ring of integers of a
number field), $`\mathbb{A}_f` its finite adeles, $`\iota` a finite index type of size $`n` and
$`i \in \iota`. At a finite place $`v`, with valuation ring $`\mathcal{O}_v` and residue field
$`k_v = \mathcal{O}_v / \mathfrak{m}_v`, the *local line congruence subgroup*
$`K_0(v) \subseteq \operatorname{GL}_n(K_v)` is the image of the matrices of
$`\operatorname{GL}_n(\mathcal{O}_v)` whose reduction modulo $`\mathfrak{m}_v` stabilizes the line
spanned by $`e_i` ({name}`TauCeti.lineCongruenceSubgroup`). It carries the normalized determinant
$`\det(g) \cdot g_{ii}^{-n} \bmod \mathfrak{m}_v` with values in $`k_v^x`, whose kernel is the local
level $`K_1(v)`.

For a subgroup $`U` of $`\operatorname{GL}_n(\mathbb{A}_f)` (a level) and a set $`Q` of finite
places, the *Taylor–Wiles level* $`K_0(Q)` consists of the elements of $`U` whose component at every
$`v \in Q` lies in $`K_0(v)`. The normalized determinants at the places of $`Q` assemble into a
homomorphism from $`K_0(Q)` to $`\Delta_Q = \prod_{v \in Q} k_v^x`, and for a subgroup
$`H \le \Delta_Q` the level $`K_H(Q)` is the preimage of $`H`. Thus $`K_1(Q) = K_{\bot}(Q)` consists
of the elements of $`U` whose component at every $`v \in Q` lies in $`K_1(v)`, and for a quotient
$`\Delta` of $`\Delta_Q` the level $`K_{\Delta}(Q)` of Calegari–Geraghty is $`K_H(Q)` for $`H` the
kernel of $`\Delta_Q \to \Delta`.

When $`U` contains $`\prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)`, that is, the elements of
$`\operatorname{GL}_n(\mathbb{A}_f)` that are integral at the places of $`Q` and trivial elsewhere
(as when $`U = U^Q \times \prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)` is maximal at $`Q`),
and $`n \ge 2`, the map from $`K_0(Q)` to $`\Delta_Q` is surjective. Hence $`K_1(Q)` is normal in
$`K_0(Q)` with quotient $`\Delta_Q = \prod_{v \in Q} k_v^x`, and $`[K_H(Q) : K_1(Q)] = \#H`. In the
Taylor–Wiles method $`Q` is finite and these are the levels of the covers $`Y_1(Q) \to Y_0(Q)` with
group $`\Delta_Q`.

## Main declarations

* {forward}`IsDedekindDomain.FiniteAdeleRing.localLineCongruenceSubgroup`: the local level $`K_0(v)`
  of $`\operatorname{GL}_n(K_v)`, with its normalized determinant
  {forward}`IsDedekindDomain.FiniteAdeleRing.LocalLineCongruenceSubgroup.normalizedDet` to $`k_v^x`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.localLineCongruenceSubgroupOf`: the local level
  $`K_H(v)` for a subgroup $`H \le k_v^x`; the kernel of the local normalized determinant is
  $`K_1(v) = K_{\bot}(v)`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.taylorWilesLevel` applied to $`U`, $`i` and $`Q`: the
  level $`K_0(Q)`, with membership criterion
  {forward}`IsDedekindDomain.FiniteAdeleRing.mem_taylorWilesLevel_iff`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.TaylorWilesGroup` applied to $`K` and $`Q`: the group
  $`\Delta_Q = \prod_{v \in Q} k_v^x`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.TaylorWilesLevel.normalizedDet`: the homomorphism
  from $`K_0(Q)` to $`\Delta_Q`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.taylorWilesLevelOf` applied to $`U`, $`i` and $`H`: the
  level $`K_H(Q)`; the level $`K_1(Q)` is the case $`H = \bot`, with placewise membership criterion
  {forward}`IsDedekindDomain.FiniteAdeleRing.mem_taylorWilesLevelOf_bot_iff`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.TaylorWilesLevel.normalizedDet_surjective`:
  surjectivity when $`U` contains $`\prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)` and
  $`n \ge 2`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.TaylorWilesLevel.quotientEquiv`:
  the multiplicative isomorphism $`K_0(Q) / K_1(Q) \simeq_{*} \prod_{v \in Q} k_v^x`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.relIndex_taylorWilesLevelOf_bot`:
  $`[K_H(Q) : K_1(Q)] = \#H`.
* {forward}`IsDedekindDomain.FiniteAdeleRing.taylorWilesLevel_empty`,
  {forward}`IsDedekindDomain.FiniteAdeleRing.taylorWilesLevelOf_empty`: for $`Q = \emptyset` all of
  these levels are $`U`.

## References

* F. Calegari and D. Geraghty, _Modularity lifting beyond the Taylor–Wiles method_, Invent. Math.
  211 (2018), §5.2.1 and §9.0.1.
* F. Calegari, D. Geraghty and M. Harris, *Bianchi modular forms and the integral Jacquet–Langlands
  correspondence*, Math. Ann. 379 (2021), §3.1.
-/

public section
noncomputable section

open Matrix TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The local levels $`K_0(v) \supseteq K_1(v)` -/

/-- The *local line congruence subgroup* $`K_0(v) \subseteq \operatorname{GL}_n(K_v)` at a finite
place {lean}`v` for the index {lean}`i`: the image of the matrices of
$`\operatorname{GL}_n(\mathcal{O}_v)` whose reduction modulo the maximal ideal stabilizes the line
spanned by $`e_i`. -/
def localLineCongruenceSubgroup (i : ι) (v : HeightOneSpectrum R) :
    Subgroup (GL ι (v.adicCompletion K)) :=
  (lineCongruenceSubgroup i (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))).map
    (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)

variable {K}

/-- The local line congruence subgroup is the image of the line congruence subgroup of
$`\operatorname{GL}_n(\mathcal{O}_v)` modulo the maximal ideal. -/
theorem localLineCongruenceSubgroup_def (i : ι) (v : HeightOneSpectrum R) :
    localLineCongruenceSubgroup K i v =
      (lineCongruenceSubgroup i (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) :=
  (rfl)

/-- The image in $`\operatorname{GL}_n(K_v)` of a matrix of $`\operatorname{GL}_n(\mathcal{O}_v)`
lies in the local line congruence subgroup exactly when the matrix lies in the line congruence
subgroup modulo the maximal ideal. -/
@[simp]
theorem map_mem_localLineCongruenceSubgroup_iff {i : ι} {v : HeightOneSpectrum R}
    {g : GL ι (v.adicCompletionIntegers K)} :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g ∈
        localLineCongruenceSubgroup K i v ↔
      g ∈ lineCongruenceSubgroup i (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)) :=
  (Subgroup.mem_map_iff_mem
    (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))).trans Iff.rfl

/-- An element of $`\operatorname{GL}_n(K_v)` lies in the local line congruence subgroup $`K_0(v)`
exactly when it is the image of a matrix of $`\operatorname{GL}_n(\mathcal{O}_v)` whose off-diagonal
entries in column {lean}`i` lie in the maximal ideal. -/
theorem mem_localLineCongruenceSubgroup_iff {i : ι} {v : HeightOneSpectrum R}
    {x : GL ι (v.adicCompletion K)} :
    x ∈ localLineCongruenceSubgroup K i v ↔
      ∃ g : GL ι (v.adicCompletionIntegers K),
        GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g = x ∧
          ∀ j, j ≠ i → (g : Matrix ι ι (v.adicCompletionIntegers K)) j i ∈
            IsLocalRing.maximalIdeal (v.adicCompletionIntegers K) := by
  simp only [localLineCongruenceSubgroup, Subgroup.mem_map, mem_lineCongruenceSubgroup_iff]
  exact exists_congr fun _ ↦ and_comm

variable (K) in
/-- For a subgroup {lean}`H` of $`k_v^x`, the *local level*
$`K_H(v) \subseteq \operatorname{GL}_n(K_v)` at a finite place {lean}`v` for the index {lean}`i`:
the image of the matrices of the line congruence subgroup of $`\operatorname{GL}_n(\mathcal{O}_v)`
modulo the maximal ideal whose normalized determinant lies in {lean}`H`. For $`H = \bot` this is
$`K_1(v)`. -/
def localLineCongruenceSubgroupOf (i : ι) (v : HeightOneSpectrum R)
    (H : Subgroup (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))ˣ) :
    Subgroup (GL ι (v.adicCompletion K)) :=
  (lineCongruenceSubgroupOf i H).map (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype)

/-- The local level $`K_H(v)` is the image of the level $`K_H(\mathfrak{m}_v)` of
$`\operatorname{GL}_n(\mathcal{O}_v)`. -/
theorem localLineCongruenceSubgroupOf_def (i : ι) (v : HeightOneSpectrum R)
    (H : Subgroup (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))ˣ) :
    localLineCongruenceSubgroupOf K i v H =
      (lineCongruenceSubgroupOf i H).map
        (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype) :=
  (rfl)

/-- The image in $`\operatorname{GL}_n(K_v)` of a matrix of $`\operatorname{GL}_n(\mathcal{O}_v)`
lies in the local level $`K_H(v)` exactly when the matrix lies in the level $`K_H(\mathfrak{m}_v)`
of $`\operatorname{GL}_n(\mathcal{O}_v)`. -/
@[simp]
theorem map_mem_localLineCongruenceSubgroupOf_iff {i : ι} {v : HeightOneSpectrum R}
    {H : Subgroup (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))ˣ}
    {g : GL ι (v.adicCompletionIntegers K)} :
    GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g ∈
        localLineCongruenceSubgroupOf K i v H ↔
      g ∈ lineCongruenceSubgroupOf i H :=
  Subgroup.mem_map_iff_mem
    (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))

variable (K) in
/-- The local level $`K_H(v)` lies in the local line congruence subgroup $`K_0(v)`. -/
theorem localLineCongruenceSubgroupOf_le (i : ι) (v : HeightOneSpectrum R)
    (H : Subgroup (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))ˣ) :
    localLineCongruenceSubgroupOf K i v H ≤ localLineCongruenceSubgroup K i v :=
  Subgroup.map_mono (lineCongruenceSubgroupOf_le i H)

variable (K) in
/-- The local level $`K_H(v)` grows with {lean}`H`. -/
theorem localLineCongruenceSubgroupOf_mono (i : ι) (v : HeightOneSpectrum R)
    {H H' : Subgroup (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))ˣ} (h : H ≤ H') :
    localLineCongruenceSubgroupOf K i v H ≤ localLineCongruenceSubgroupOf K i v H' :=
  Subgroup.map_mono (lineCongruenceSubgroupOf_mono i h)

variable (K) in
/-- For $`H = \top`, the local level $`K_H(v)` is the local line congruence subgroup $`K_0(v)`. -/
@[simp]
theorem localLineCongruenceSubgroupOf_top (i : ι) (v : HeightOneSpectrum R) :
    localLineCongruenceSubgroupOf K i v ⊤ = localLineCongruenceSubgroup K i v := by
  rw [localLineCongruenceSubgroupOf, lineCongruenceSubgroupOf_top, localLineCongruenceSubgroup]

namespace LocalLineCongruenceSubgroup

variable (K) in
/-- The *normalized determinant* on the local line congruence subgroup: the image in
$`\operatorname{GL}_n(K_v)` of $`g \in \operatorname{GL}_n(\mathcal{O}_v)` goes to
$`\det(g) \cdot g_{ii}^{-n}` modulo the maximal ideal, a unit of the residue field $`k_v`. -/
def normalizedDet (i : ι) (v : HeightOneSpectrum R) :
    localLineCongruenceSubgroup K i v →*
      (v.adicCompletionIntegers K ⧸ IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))ˣ :=
  (LineCongruenceSubgroup.normalizedDet i _).comp
    ((Subgroup.equivMapOfInjective _ _
      (GeneralLinearGroup.map_injective (ValuationSubring.subtype_injective _))).symm.toMonoidHom)

/-- The normalized determinant of the image of $`g \in \operatorname{GL}_n(\mathcal{O}_v)` is the
normalized determinant of {lean}`g`. -/
@[simp]
theorem normalizedDet_map {i : ι} {v : HeightOneSpectrum R}
    (g : lineCongruenceSubgroup i (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))) :
    normalizedDet K i v ⟨GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g,
        map_mem_localLineCongruenceSubgroup_iff.mpr g.property⟩ =
      LineCongruenceSubgroup.normalizedDet i _ g :=
  congrArg (LineCongruenceSubgroup.normalizedDet i _) ((MulEquiv.symm_apply_eq _).mpr
    (Subtype.ext (Subgroup.coe_equivMapOfInjective_apply _ _ _ g).symm))

/-- The normalized determinant of an element of $`K_0(v)` is the normalized determinant of the
matrix of $`\operatorname{GL}_n(\mathcal{O}_v)` it comes from. -/
theorem normalizedDet_eq {i : ι} {v : HeightOneSpectrum R} {x : GL ι (v.adicCompletion K)}
    (hx : x ∈ localLineCongruenceSubgroup K i v)
    (g : lineCongruenceSubgroup i (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K)))
    (hg : GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype g = x) :
    normalizedDet K i v ⟨x, hx⟩ = LineCongruenceSubgroup.normalizedDet i _ g := by
  subst hg
  exact normalizedDet_map g

end LocalLineCongruenceSubgroup

open LocalLineCongruenceSubgroup

variable (K) in
/-- Inside $`K_0(v)`, the local level $`K_H(v)` is the preimage of {lean}`H` under the local
normalized determinant. -/
theorem subgroupOf_localLineCongruenceSubgroupOf (i : ι) (v : HeightOneSpectrum R)
    (H : Subgroup (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))ˣ) :
    (localLineCongruenceSubgroupOf K i v H).subgroupOf (localLineCongruenceSubgroup K i v) =
      H.comap (normalizedDet K i v) := by
  ext ⟨x, hx⟩
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hx
  rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf, map_mem_localLineCongruenceSubgroupOf_iff,
    mem_lineCongruenceSubgroupOf_iff, normalizedDet_map (g := ⟨g, hg⟩)]
  simp [hg]

/-- Membership in the local level $`K_H(v)`: lying in $`K_0(v)`, with local normalized determinant
in {lean}`H`. -/
theorem mem_localLineCongruenceSubgroupOf_iff {i : ι} {v : HeightOneSpectrum R}
    {H : Subgroup (v.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))ˣ}
    {x : GL ι (v.adicCompletion K)} :
    x ∈ localLineCongruenceSubgroupOf K i v H ↔
      ∃ hx : x ∈ localLineCongruenceSubgroup K i v, normalizedDet K i v ⟨x, hx⟩ ∈ H := by
  refine ⟨fun h ↦ ⟨localLineCongruenceSubgroupOf_le K i v H h, ?_⟩, fun ⟨hx, h⟩ ↦ ?_⟩
  · rw [← Subgroup.mem_comap, ← subgroupOf_localLineCongruenceSubgroupOf]
    exact h
  · rwa [← Subgroup.mem_comap, ← subgroupOf_localLineCongruenceSubgroupOf,
      Subgroup.mem_subgroupOf] at h

namespace LocalLineCongruenceSubgroup

/-- The kernel of the local normalized determinant is the local level $`K_1(v)`. -/
theorem ker_normalizedDet (i : ι) (v : HeightOneSpectrum R) :
    (normalizedDet K i v).ker =
      (localLineCongruenceSubgroupOf K i v ⊥).subgroupOf (localLineCongruenceSubgroup K i v) := by
  rw [subgroupOf_localLineCongruenceSubgroupOf, MonoidHom.comap_bot]

/-- An element of $`K_0(v)` has trivial normalized determinant exactly when it lies in the local
level $`K_1(v)`. -/
theorem normalizedDet_eq_one_iff {i : ι} {v : HeightOneSpectrum R} {x : GL ι (v.adicCompletion K)}
    (hx : x ∈ localLineCongruenceSubgroup K i v) :
    normalizedDet K i v ⟨x, hx⟩ = 1 ↔ x ∈ localLineCongruenceSubgroupOf K i v ⊥ := by
  rw [← MonoidHom.mem_ker, ker_normalizedDet, Subgroup.mem_subgroupOf]

/-- If {lean}`ι` has at least two indices, the local normalized determinant is surjective. -/
theorem normalizedDet_surjective [Nontrivial ι] (i : ι) (v : HeightOneSpectrum R) :
    Function.Surjective (normalizedDet K i v) := fun u ↦ by
  obtain ⟨g, hg⟩ := LineCongruenceSubgroup.normalizedDet_surjective i
    (IsLocalRing.ringJacobson_eq_maximalIdeal (v.adicCompletionIntegers K)).ge u
  exact ⟨_, (normalizedDet_map g).trans hg⟩

end LocalLineCongruenceSubgroup

/-! ### The global levels $`K_0(Q) \supseteq K_H(Q) \supseteq K_1(Q)` -/

/-- The *Taylor–Wiles level* $`K_0(Q)`: the elements of the subgroup {lean}`U` of
$`\operatorname{GL}_n(\mathbb{A}_f)` whose component at every place $`v` of the set {lean}`Q` lies
in the local line congruence subgroup $`K_0(v)`. When
$`U = U^Q \times \prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)` this replaces the factor
$`\operatorname{GL}_n(\mathcal{O}_v)` by $`K_0(v)` at the places of {lean}`Q`. -/
def taylorWilesLevel (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι) (Q : Set (HeightOneSpectrum R)) :
    Subgroup (GL ι 𝔸ᶠ[R, K]) :=
  U ⊓ ⨅ v ∈ Q, (localLineCongruenceSubgroup K i v).comap (GeneralLinearGroup.map (proj K v))

/-- The Taylor–Wiles level $`K_0(Q)` is {lean}`U` cut by the local line congruence subgroups at the
places of {lean}`Q`. -/
theorem taylorWilesLevel_def (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι)
    (Q : Set (HeightOneSpectrum R)) :
    taylorWilesLevel U i Q =
      U ⊓ ⨅ v ∈ Q, (localLineCongruenceSubgroup K i v).comap (GeneralLinearGroup.map (proj K v)) :=
  (rfl)

/-- Membership in the Taylor–Wiles level $`K_0(Q)` is checked in {lean}`U` and place by place on
{lean}`Q`. -/
@[simp]
theorem mem_taylorWilesLevel_iff {U : Subgroup (GL ι 𝔸ᶠ[R, K])} {i : ι}
    {Q : Set (HeightOneSpectrum R)} {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ taylorWilesLevel U i Q ↔
      g ∈ U ∧ ∀ v ∈ Q, GeneralLinearGroup.map (proj K v) g ∈ localLineCongruenceSubgroup K i v := by
  simp [taylorWilesLevel]

/-- The Taylor–Wiles level $`K_0(Q)` lies in {lean}`U`. -/
theorem taylorWilesLevel_le (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι)
    (Q : Set (HeightOneSpectrum R)) : taylorWilesLevel U i Q ≤ U :=
  inf_le_left

/-- For the empty set of places, the Taylor–Wiles level $`K_0(\emptyset)` is {lean}`U`. -/
@[simp]
theorem taylorWilesLevel_empty (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι) :
    taylorWilesLevel U i ∅ = U := by
  simp [taylorWilesLevel]

/-- The Taylor–Wiles level $`K_0(Q)` shrinks as {lean}`Q` grows. -/
theorem taylorWilesLevel_anti (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι)
    {Q Q' : Set (HeightOneSpectrum R)} (h : Q ⊆ Q') :
    taylorWilesLevel U i Q' ≤ taylorWilesLevel U i Q := fun _ hg ↦
  mem_taylorWilesLevel_iff.mpr
    ⟨(mem_taylorWilesLevel_iff.mp hg).1, fun v hv ↦ (mem_taylorWilesLevel_iff.mp hg).2 v (h hv)⟩

/-- The Taylor–Wiles level $`K_0(Q)` grows with {lean}`U`. -/
theorem taylorWilesLevel_mono {U U' : Subgroup (GL ι 𝔸ᶠ[R, K])} (h : U ≤ U') (i : ι)
    (Q : Set (HeightOneSpectrum R)) : taylorWilesLevel U i Q ≤ taylorWilesLevel U' i Q :=
  inf_le_inf_right _ h

variable (K) in
/-- The group $`\Delta_Q = \prod_{v \in Q} k_v^x`, the product of the unit groups of the residue
fields $`k_v = \mathcal{O}_v / \mathfrak{m}_v` at the places of {lean}`Q`. When $`U` contains
$`\prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)` and $`n \ge 2` it is the quotient of the
Taylor–Wiles level $`K_0(Q)` by $`K_1(Q)`
({forward}`IsDedekindDomain.FiniteAdeleRing.TaylorWilesLevel.quotientEquiv`). -/
abbrev TaylorWilesGroup (Q : Set (HeightOneSpectrum R)) : Type _ :=
  ∀ v : Q, ((v : HeightOneSpectrum R).adicCompletionIntegers K ⧸
    IsLocalRing.maximalIdeal ((v : HeightOneSpectrum R).adicCompletionIntegers K))ˣ

namespace TaylorWilesLevel

/-- The component at a place $`v \in Q` of an element of $`K_0(Q)` lies in $`K_0(v)`. -/
theorem map_proj_mem_localLineCongruenceSubgroup {U : Subgroup (GL ι 𝔸ᶠ[R, K])} {i : ι}
    {Q : Set (HeightOneSpectrum R)} (g : taylorWilesLevel U i Q) {v : HeightOneSpectrum R}
    (hv : v ∈ Q) :
    GeneralLinearGroup.map (proj K v) (g : GL ι 𝔸ᶠ[R, K]) ∈ localLineCongruenceSubgroup K i v :=
  (mem_taylorWilesLevel_iff.mp g.property).2 v hv

/-- The component at a place $`v \in Q` of an element of $`K_0(Q)`, as an element of $`K_0(v)`. -/
private def component (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι)
    {Q : Set (HeightOneSpectrum R)} (v : Q) :
    taylorWilesLevel U i Q →* localLineCongruenceSubgroup K i (v : HeightOneSpectrum R) :=
  ((GeneralLinearGroup.map (proj K (v : HeightOneSpectrum R))).comp
    (taylorWilesLevel U i Q).subtype).codRestrict _ fun g ↦
      map_proj_mem_localLineCongruenceSubgroup g v.property

variable (K) in
/-- The *normalized determinant* on the Taylor–Wiles level $`K_0(Q)`: the family over the places
$`v \in Q` of the normalized determinants
$`\det(g_v) \cdot (g_v)_{ii}^{-n} \bmod \mathfrak{m}_v \in k_v^x` of the components.
-/
def normalizedDet (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι)
    (Q : Set (HeightOneSpectrum R)) :
    taylorWilesLevel U i Q →* TaylorWilesGroup K Q :=
  MonoidHom.pi fun v ↦
    (LocalLineCongruenceSubgroup.normalizedDet K i (v : HeightOneSpectrum R)).comp (component U i v)

/-- The component at $`v \in Q` of the normalized determinant of $`g \in K_0(Q)` is the local
normalized determinant of the component of {lean}`g` at {lean}`v`. -/
@[simp]
theorem normalizedDet_apply {U : Subgroup (GL ι 𝔸ᶠ[R, K])} {i : ι}
    {Q : Set (HeightOneSpectrum R)} (g : taylorWilesLevel U i Q) (v : Q) :
    normalizedDet K U i Q g v =
      LocalLineCongruenceSubgroup.normalizedDet K i (v : HeightOneSpectrum R)
        ⟨GeneralLinearGroup.map (proj K (v : HeightOneSpectrum R)) (g : GL ι 𝔸ᶠ[R, K]),
          map_proj_mem_localLineCongruenceSubgroup g v.property⟩ := by
  -- What remains is the defining equation of the private codomain restriction `component`.
  rw [normalizedDet, MonoidHom.pi_apply, MonoidHom.comp_apply]
  rfl

end TaylorWilesLevel

open TaylorWilesLevel

/-- For a subgroup {lean}`H` of $`\prod_{v \in Q} k_v^x`, the *Taylor–Wiles level* $`K_H(Q)`: the
elements of $`K_0(Q)` whose normalized determinant lies in {lean}`H`. For $`H = \bot` this is
$`K_1(Q)`, and for a quotient $`\Delta` of $`\prod_{v \in Q} k_v^x` the level $`K_{\Delta}(Q)` is
the case of the kernel of the quotient map. -/
def taylorWilesLevelOf (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι) {Q : Set (HeightOneSpectrum R)}
    (H : Subgroup (TaylorWilesGroup K Q)) :
    Subgroup (GL ι 𝔸ᶠ[R, K]) :=
  (H.comap (normalizedDet K U i Q)).map (taylorWilesLevel U i Q).subtype

section Of

variable {U : Subgroup (GL ι 𝔸ᶠ[R, K])} {i : ι} {Q : Set (HeightOneSpectrum R)}
  {H H' : Subgroup (TaylorWilesGroup K Q)}

variable (U i H) in
/-- $`K_H(Q)` is the image in $`\operatorname{GL}_n(\mathbb{A}_f)` of the preimage of {lean}`H`
under the normalized determinant on $`K_0(Q)`. -/
theorem taylorWilesLevelOf_def :
    taylorWilesLevelOf U i H =
      (H.comap (normalizedDet K U i Q)).map (taylorWilesLevel U i Q).subtype :=
  (rfl)

/-- Membership in $`K_H(Q)`: lying in $`K_0(Q)`, with normalized determinant in {lean}`H`. -/
@[simp]
theorem mem_taylorWilesLevelOf_iff {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ taylorWilesLevelOf U i H ↔
      ∃ hg : g ∈ taylorWilesLevel U i Q, normalizedDet K U i Q ⟨g, hg⟩ ∈ H := by
  simp [taylorWilesLevelOf]

variable (U i H) in
/-- $`K_H(Q)` lies in $`K_0(Q)`. -/
theorem taylorWilesLevelOf_le : taylorWilesLevelOf U i H ≤ taylorWilesLevel U i Q := fun _ hg ↦
  (mem_taylorWilesLevelOf_iff.mp hg).1

variable (U i) in
/-- $`K_H(Q)` grows with {lean}`H`. -/
theorem taylorWilesLevelOf_mono (h : H ≤ H') :
    taylorWilesLevelOf U i H ≤ taylorWilesLevelOf U i H' :=
  Subgroup.map_mono (Subgroup.comap_mono h)

variable (U i Q) in
/-- For $`H = \top`, $`K_H(Q)` is the Taylor–Wiles level $`K_0(Q)`. -/
@[simp]
theorem taylorWilesLevelOf_top :
    taylorWilesLevelOf U i (⊤ : Subgroup (TaylorWilesGroup K Q)) =
      taylorWilesLevel U i Q := by
  rw [taylorWilesLevelOf, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

variable (U i H) in
/-- Inside $`K_0(Q)`, $`K_H(Q)` is the preimage of {lean}`H` under the normalized determinant. -/
theorem subgroupOf_taylorWilesLevelOf :
    (taylorWilesLevelOf U i H).subgroupOf (taylorWilesLevel U i Q) =
      H.comap (normalizedDet K U i Q) :=
  Subgroup.comap_map_eq_self_of_injective (taylorWilesLevel U i Q).subtype_injective _

/-- $`K_H(Q)` is normal in $`K_0(Q)`. -/
instance normal_taylorWilesLevelOf_subgroupOf :
    ((taylorWilesLevelOf U i H).subgroupOf (taylorWilesLevel U i Q)).Normal :=
  -- Instance search does not find `IsMulCommutative` for these residue field units, so the
  -- commutativity of `∏_{v ∈ Q} k_vˣ` is supplied to Mathlib's `normal_of_isMulCommutative`.
  have : IsMulCommutative (TaylorWilesGroup K Q) := .of_comm fun a b ↦ mul_comm a b
  subgroupOf_taylorWilesLevelOf U i H ▸ (Subgroup.normal_of_isMulCommutative H).comap _

variable (U i Q) in
/-- The kernel of the normalized determinant on $`K_0(Q)` is $`K_1(Q) = K_{\bot}(Q)`. -/
theorem TaylorWilesLevel.ker_normalizedDet :
    (normalizedDet K U i Q).ker =
      (taylorWilesLevelOf U i (⊥ : Subgroup (TaylorWilesGroup K Q))).subgroupOf
        (taylorWilesLevel U i Q) := by
  rw [subgroupOf_taylorWilesLevelOf, MonoidHom.comap_bot]

/-- *The level $`K_1(Q)`, place by place.* An element of $`\operatorname{GL}_n(\mathbb{A}_f)` lies
in $`K_1(Q) = K_{\bot}(Q)` exactly when it lies in {lean}`U` and its component at every $`v \in Q`
lies in the local level $`K_1(v)`. -/
theorem mem_taylorWilesLevelOf_bot_iff {g : GL ι 𝔸ᶠ[R, K]} :
    g ∈ taylorWilesLevelOf U i (⊥ : Subgroup (TaylorWilesGroup K Q)) ↔
      g ∈ U ∧ ∀ v ∈ Q,
        GeneralLinearGroup.map (proj K v) g ∈ localLineCongruenceSubgroupOf K i v ⊥ := by
  rw [mem_taylorWilesLevelOf_iff]
  constructor
  · rintro ⟨hg, h⟩
    refine ⟨(mem_taylorWilesLevel_iff.mp hg).1, fun v hv ↦ ?_⟩
    have := congrFun (Subgroup.mem_bot.mp h) ⟨v, hv⟩
    rw [TaylorWilesLevel.normalizedDet_apply] at this
    exact (LocalLineCongruenceSubgroup.normalizedDet_eq_one_iff _).mp this
  · rintro ⟨hgU, h⟩
    have hg : g ∈ taylorWilesLevel U i Q := mem_taylorWilesLevel_iff.mpr
      ⟨hgU, fun v hv ↦ localLineCongruenceSubgroupOf_le K i v ⊥ (h v hv)⟩
    refine ⟨hg, Subgroup.mem_bot.mpr (funext fun v ↦ ?_)⟩
    rw [TaylorWilesLevel.normalizedDet_apply, Pi.one_apply]
    exact (LocalLineCongruenceSubgroup.normalizedDet_eq_one_iff _).mpr (h v v.property)

end Of

/-- For the empty set of places, every level $`K_H(\emptyset)` is {lean}`U`: the group
$`\prod_{v \in \emptyset} k_v^x` is trivial. -/
@[simp]
theorem taylorWilesLevelOf_empty (U : Subgroup (GL ι 𝔸ᶠ[R, K])) (i : ι)
    (H : Subgroup (TaylorWilesGroup K (∅ : Set (HeightOneSpectrum R)))) :
    taylorWilesLevelOf U i H = U := by
  rw [(Subgroup.eq_top_iff' H).mpr fun x ↦ Subsingleton.elim (1 : _) x ▸ H.one_mem,
    taylorWilesLevelOf_top, taylorWilesLevel_empty]

namespace TaylorWilesLevel

/-- *Surjectivity of the normalized determinant.* If {lean}`U` contains
$`\prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)`, that is, every element of
$`\operatorname{GL}_n(\mathbb{A}_f)` assembled from local integral matrices that are $`1` away from
{lean}`Q`, and {lean}`ι` has at least two indices, then the normalized determinant
from $`K_0(Q)` to $`\prod_{v \in Q} k_v^x` is surjective. -/
theorem normalizedDet_surjective [Nontrivial ι] {U : Subgroup (GL ι 𝔸ᶠ[R, K])} (i : ι)
    {Q : Set (HeightOneSpectrum R)}
    (hU : ∀ k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K),
      (∀ v ∉ Q, k v = 1) → ofLocalIntegralGL K ι k ∈ U) :
    Function.Surjective (normalizedDet K U i Q) := by
  classical
  intro u
  -- Choose, at each place `v ∈ Q`, a local matrix of `K₀(v)` with normalized determinant `u v`.
  have hloc (v : Q) := LineCongruenceSubgroup.normalizedDet_surjective i
    (IsLocalRing.ringJacobson_eq_maximalIdeal
      ((v : HeightOneSpectrum R).adicCompletionIntegers K)).ge (u v)
  choose h hh using hloc
  -- Assemble them into the element of `GL_n(𝔸_f)` with these components on `Q` and `1` elsewhere.
  let k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K) :=
    fun v ↦ if hv : v ∈ Q then h ⟨v, hv⟩ else 1
  have hk (v : Q) : GeneralLinearGroup.map (proj K (v : HeightOneSpectrum R))
      (ofLocalIntegralGL K ι k) =
        GeneralLinearGroup.map ((v : HeightOneSpectrum R).adicCompletionIntegers K).subtype
          (h v) := by
    rw [map_proj_ofLocalIntegralGL]
    simp [k, v.property]
  have hmem : ofLocalIntegralGL K ι k ∈ taylorWilesLevel U i Q :=
    mem_taylorWilesLevel_iff.mpr ⟨hU k fun v hv ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hv,
      fun v hv ↦ hk ⟨v, hv⟩ ▸ map_mem_localLineCongruenceSubgroup_iff.mpr (h ⟨v, hv⟩).property⟩
  refine ⟨⟨_, hmem⟩, funext fun v ↦ ?_⟩
  rw [normalizedDet_apply, LocalLineCongruenceSubgroup.normalizedDet_eq _ (h v) (hk v).symm, hh]

/-- *The Taylor–Wiles quotient.* If {lean}`U` contains
$`\prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)` and {lean}`ι` has at least two indices, the
normalized determinant identifies the quotient of $`K_0(Q)` by its normal subgroup $`K_1(Q)` with
$`\Delta_Q = \prod_{v \in Q} k_v^x`. -/
def quotientEquiv [Nontrivial ι] {U : Subgroup (GL ι 𝔸ᶠ[R, K])} (i : ι)
    {Q : Set (HeightOneSpectrum R)}
    (hU : ∀ k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K),
      (∀ v ∉ Q, k v = 1) → ofLocalIntegralGL K ι k ∈ U) :
    taylorWilesLevel U i Q ⧸
        (taylorWilesLevelOf U i (⊥ : Subgroup (TaylorWilesGroup K Q))).subgroupOf
          (taylorWilesLevel U i Q) ≃*
      TaylorWilesGroup K Q :=
  (QuotientGroup.quotientMulEquivOfEq (ker_normalizedDet U i Q).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (normalizedDet_surjective i hU))

/-- The identification of the Taylor–Wiles quotient sends a class to the normalized determinant of
a representative. -/
@[simp]
theorem quotientEquiv_mk [Nontrivial ι] {U : Subgroup (GL ι 𝔸ᶠ[R, K])} (i : ι)
    {Q : Set (HeightOneSpectrum R)}
    (hU : ∀ k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K),
      (∀ v ∉ Q, k v = 1) → ofLocalIntegralGL K ι k ∈ U) (g : taylorWilesLevel U i Q) :
    quotientEquiv i hU (g : taylorWilesLevel U i Q ⧸
        (taylorWilesLevelOf U i (⊥ : Subgroup (TaylorWilesGroup K Q))).subgroupOf
          (taylorWilesLevel U i Q)) = normalizedDet K U i Q g :=
  (rfl)

end TaylorWilesLevel

/-- If {lean}`U` contains $`\prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)` and {lean}`ι` has at
least two indices, the index of $`K_1(Q)` in $`K_H(Q)` is the order of {lean}`H`. For a quotient
$`\Delta` of $`\prod_{v \in Q} k_v^x` and {lean}`H` the kernel of the quotient map, this is the
index of $`K_1(Q)` in $`K_{\Delta}(Q)`. -/
theorem relIndex_taylorWilesLevelOf_bot [Nontrivial ι] {U : Subgroup (GL ι 𝔸ᶠ[R, K])} (i : ι)
    {Q : Set (HeightOneSpectrum R)}
    (hU : ∀ k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K),
      (∀ v ∉ Q, k v = 1) → ofLocalIntegralGL K ι k ∈ U)
    (H : Subgroup (TaylorWilesGroup K Q)) :
    (taylorWilesLevelOf U i (⊥ : Subgroup (TaylorWilesGroup K Q))).relIndex
        (taylorWilesLevelOf U i H) = Nat.card H := by
  rw [taylorWilesLevelOf, taylorWilesLevelOf,
    Subgroup.relIndex_map_map_of_injective _ _ (taylorWilesLevel U i Q).subtype_injective,
    Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective
      (TaylorWilesLevel.normalizedDet_surjective i hU), Subgroup.relIndex_bot_left]

/-- If {lean}`U` contains $`\prod_{v \in Q} \operatorname{GL}_n(\mathcal{O}_v)` and {lean}`ι` has at
least two indices, the index of $`K_1(Q)` in $`K_0(Q)` is the order of
$`\Delta_Q = \prod_{v \in Q} k_v^x`. -/
theorem relIndex_taylorWilesLevelOf_bot_taylorWilesLevel [Nontrivial ι]
    {U : Subgroup (GL ι 𝔸ᶠ[R, K])} (i : ι) {Q : Set (HeightOneSpectrum R)}
    (hU : ∀ k : ∀ v : HeightOneSpectrum R, GL ι (v.adicCompletionIntegers K),
      (∀ v ∉ Q, k v = 1) → ofLocalIntegralGL K ι k ∈ U) :
    (taylorWilesLevelOf U i (⊥ : Subgroup (TaylorWilesGroup K Q))).relIndex
        (taylorWilesLevel U i Q) =
      Nat.card (TaylorWilesGroup K Q) := by
  rw [← taylorWilesLevelOf_top, relIndex_taylorWilesLevelOf_bot i hU, Subgroup.card_top]

end IsDedekindDomain.FiniteAdeleRing
