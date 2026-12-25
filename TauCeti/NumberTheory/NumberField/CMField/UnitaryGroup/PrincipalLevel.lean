/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.NhdsBasis
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal levels of the finite adelic unitary group

Let $`E` be a CM field, {forward_lean}`Ô` its integral finite adeles, and
$`G_f = U(1_n)(\mathbb{A}_f)` the finite adelic unitary group of a finite index type $`\iota` of
size $`n`, with its subgroup $`K_0 = G_f \cap \operatorname{GL}_n(\hat{O})`
({name}`TauCeti.integralAdelicUnitaryGroup`). For an ideal $`N` of $`\mathcal{O}_E`, write
$`N\hat{O}` for its completion {name}`IsDedekindDomain.FiniteAdeleRing.completedIdeal` of $`E` and
$`N`. The *principal level* of $`N` is

$`K(N) = \{g \in K_0 : g \equiv 1 \bmod N\hat{O}\}`,

the trace on $`G_f` of the kernel of reduction
$`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\hat{O} / N\hat{O})`, read in
$`\operatorname{GL}_n(\mathbb{A}_f)` through {name}`IsDedekindDomain.FiniteAdeleRing.integralGL`.
For $`0 \ne a \in \mathcal{O}_E`, the principal level $`K(a)` of the element $`a` is
$`K(a \mathcal{O}_E)`; no generator is needed, so nonprincipal ideals are allowed.

For $`N \ne \bot` the principal level is a level of $`G_f` (an open subgroup contained in $`K_0`),
it shrinks as $`N` does (so $`K(b) \subseteq K(a)` when $`a \mid b`), and its index in $`K_0` is at
most $`N(N)^{n^2}`, where $`N(N) = [\mathcal{O}_E : N]` is the absolute norm: reduction embeds
$`K_0 / K(N)` in $`\operatorname{GL}_n(\hat{O} / N\hat{O})`, and
$`\hat{O} / N\hat{O} \cong \mathcal{O}_E / N`. The principal levels form a basis of neighbourhoods
of $`1` in $`G_f`, and already those of the ideals $`M \mathcal{O}_E` for integers $`M \ge 1` do:
every neighbourhood of $`1` in $`G_f` contains $`K(M)` for some integer $`M \ge 1`. Principal levels
thus give, inside any given level, a level of a standard shape.

## Main definitions

* {forward}`TauCeti.principalUnitaryLevel` applied to E, ι and N: the principal level $`K(N)`.
* {forward}`TauCeti.integralAdelicUnitaryReduction` applied to E, ι and N: reduction of $`K_0`
  modulo $`N\hat{O}`.

## Main results

* {forward}`TauCeti.integralAdelicUnitaryReduction_apply_apply`: the entries of the reduction of
  $`g \in K_0` are the residues of the entries of $`g`.
* {forward}`TauCeti.mem_principalUnitaryLevel_iff`: $`g \in K(N)` exactly when $`g` is the image of
  a matrix $`h \in \operatorname{GL}_n(\hat{O})` with $`h \equiv 1 \bmod N\hat{O}` entrywise.
* {forward}`TauCeti.coe_mem_principalLevel_iff_mem_principalUnitaryLevel`: $`g \in K(N)` exactly
  when $`g` lies in the principal level of $`N` in $`\operatorname{GL}_n(\mathbb{A}_f)`.
* {forward}`TauCeti.finiteAdelicUnitaryGroup.mem_principalUnitaryLevel_iff_forall_valued_le`:
  membership in $`K(N)` is integrality together with the entrywise valuation bounds at the prime
  powers dividing $`N`.
* {forward}`TauCeti.principalUnitaryLevel_le_integralAdelicUnitaryGroup`,
  {forward (full := TauCeti.principalUnitaryLevel_mono)}`principalUnitaryLevel_mono`,
  {forward (full := TauCeti.principalUnitaryLevel_top)}`principalUnitaryLevel_top`,
  {forward (full := TauCeti.principalUnitaryLevel_bot)}`principalUnitaryLevel_bot`:
  $`K(N) \subseteq K_0`, monotonicity in $`N`, $`K(\mathcal{O}_E) = K_0` and $`K(0) = 1`.
* {forward}`TauCeti.isUnitaryLevel_principalUnitaryLevel`: for $`N \ne \bot`, $`K(N)` is a level.
* {forward}`TauCeti.hasBasis_nhds_one_principalUnitaryLevel`,
  {forward}`TauCeti.hasBasis_nhds_one_principalUnitaryLevel_natCast`: the principal levels of the
  nonzero ideals, and already those of the positive integers, form a basis of neighbourhoods of $`1`
  in $`G_f`.
* {forward}`TauCeti.relIndex_principalUnitaryLevel_le`: $`[K_0 : K(N)] \le N(N)^{n^2}`.
* {forward}`TauCeti.mem_principalUnitaryLevel_of_sub_eq`: an element of $`G_f` whose difference from
  $`1` has entries in $`N\hat{O}` lies in $`K(N)`.

## References

* V. Platonov and A. Rapinchuk, _Algebraic Groups and Number Theory_, Academic Press (1994),
  Chapter 5.
* B. H. Gross, _Algebraic modular forms_, Israel J. Math. 113 (1999), 61–93, §4.

## Attribution

The principal level and the statements on it follow New.principalLevel,
New.isOpen_principalLevel, New.principalLevel_le_of_dvd, New.exists_principalLevel_subset
and New.relIndex_principalLevel_le in the file src/Lib/Adelic/Unitary/CongruenceLevels.lean of
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC); the
formalization here is independent of that code.
-/

public section
noncomputable section

open IsDedekindDomain Matrix NumberField Topology
open scoped NumberField.AdeleRing

namespace TauCeti

variable (E : Type*) [Field E] [NumberField E] [IsCMField E] (ι : Type*) [Fintype ι]
  [DecidableEq ι]

/-- The *principal level* $`K(N) = \{g \in K_0 : g \equiv 1 \bmod N\hat{O}\}` of an ideal {lean}`N`
of $`\mathcal{O}_E` in the finite adelic unitary group $`G_f` of a CM field {lean}`E`: the elements
of $`G_f` that are images under
{name (full := FiniteAdeleRing.integralGL)}`integralGL`, the map
$`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\mathbb{A}_f)`, of matrices in the kernel of
reduction $`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\hat{O} / N\hat{O})`, where
$`N\hat{O}` is the completion of {lean}`N`. -/
def principalUnitaryLevel (N : Ideal (𝓞 E)) : Subgroup (finiteAdelicUnitaryGroup E ι) :=
  ((GeneralLinearGroup.map (n := ι)
      (Ideal.Quotient.mk (FiniteAdeleRing.completedIdeal E N))).ker.map
    (FiniteAdeleRing.integralGL E ι)).subgroupOf (finiteAdelicUnitaryGroup E ι)

variable {E ι}

/-- The principal level $`K(N)` is the trace on $`G_f` of the image in
$`\operatorname{GL}_n(\mathbb{A}_f)` of the kernel of reduction
$`\operatorname{GL}_n(\hat{O}) \to \operatorname{GL}_n(\hat{O} / N\hat{O})`. -/
theorem principalUnitaryLevel_def (N : Ideal (𝓞 E)) :
    principalUnitaryLevel E ι N =
      ((GeneralLinearGroup.map (n := ι)
          (Ideal.Quotient.mk (FiniteAdeleRing.completedIdeal E N))).ker.map
        (FiniteAdeleRing.integralGL E ι)).subgroupOf (finiteAdelicUnitaryGroup E ι) :=
  (rfl)

/-- $`g \in G_f` lies in the principal level $`K(N)` exactly when it lies in the principal level
{lean}`FiniteAdeleRing.principalLevel E ι N` of {lean}`N` in $`\operatorname{GL}_n(\mathbb{A}_f)`.
-/
@[simp]
theorem coe_mem_principalLevel_iff_mem_principalUnitaryLevel {N : Ideal (𝓞 E)}
    {g : finiteAdelicUnitaryGroup E ι} :
    (g : GL ι 𝔸ᶠ[E]) ∈ FiniteAdeleRing.principalLevel E ι N ↔ g ∈ principalUnitaryLevel E ι N := by
  rw [principalUnitaryLevel_def, Subgroup.mem_subgroupOf, FiniteAdeleRing.principalLevel_eq_map_ker]

/-- $`g \in G_f` lies in the principal level $`K(N)` exactly when it is the image of a matrix
$`h \in \operatorname{GL}_n(\hat{O})` congruent to $`1` modulo $`N\hat{O}` entrywise. -/
theorem mem_principalUnitaryLevel_iff {N : Ideal (𝓞 E)} {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ principalUnitaryLevel E ι N ↔
      ∃ h : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E),
        FiniteAdeleRing.integralGL E ι h = g ∧
          ∀ i j, (h : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j -
            (1 : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j ∈
              FiniteAdeleRing.completedIdeal E N := by
  simp only [principalUnitaryLevel_def, Subgroup.mem_subgroupOf, Subgroup.mem_map,
    GeneralLinearGroup.mem_ker_map_quotientMk_iff]
  exact ⟨fun ⟨h, hh, hg⟩ ↦ ⟨h, hg, hh⟩, fun ⟨h, hg, hh⟩ ↦ ⟨h, hh, hg⟩⟩

open FiniteAdeleRing in
/-- An integral scalar matrix is in the principal level of {lean}`I` exactly when its scalar
is congruent to $`1` modulo the completed ideal. -/
theorem mem_principalUnitaryLevel_iff_of_eq_integralGL_scalar [Nonempty ι]
    {g : finiteAdelicUnitaryGroup E ι} {a : (integralAdeles (𝓞 E) E)ˣ}
    (hg : (g : GL ι 𝔸ᶠ[E]) = integralGL E ι (GeneralLinearGroup.scalar ι a))
    (I : Ideal (𝓞 E)) :
    g ∈ principalUnitaryLevel E ι I ↔ (a : integralAdeles (𝓞 E) E) - 1 ∈ completedIdeal E I := by
  rw [principalUnitaryLevel_def, Subgroup.mem_subgroupOf, hg,
    Subgroup.mem_map_iff_mem (integralGL_injective E ι),
    GeneralLinearGroup.scalar_mem_ker_map_quotientMk_iff]

variable (E ι) in
/-- A principal level is contained in $`K_0`. -/
theorem principalUnitaryLevel_le_integralAdelicUnitaryGroup (N : Ideal (𝓞 E)) :
    principalUnitaryLevel E ι N ≤ integralAdelicUnitaryGroup E ι :=
  fun _ hg ↦ mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.2 <|
    let ⟨h, hh, _⟩ := mem_principalUnitaryLevel_iff.1 hg
    ⟨h, hh⟩

open finiteAdelicUnitaryGroup in
/-- Membership in the principal unitary level is integrality together with entrywise
congruence to the identity at each positive prime power dividing the level ideal. -/
theorem finiteAdelicUnitaryGroup.mem_principalUnitaryLevel_iff_forall_valued_le
    {N : Ideal (𝓞 E)} {g : finiteAdelicUnitaryGroup E ι} :
    g ∈ principalUnitaryLevel E ι N ↔ g ∈ integralAdelicUnitaryGroup E ι ∧
      ∀ (w : HeightOneSpectrum (𝓞 E)) (k : ℕ), 0 < k → N ≤ w.asIdeal ^ k → ∀ i j : ι,
        Valued.v ((proj E ι w g : Matrix ι ι (w.adicCompletion E)) i j -
          (1 : Matrix ι ι (w.adicCompletion E)) i j) ≤ WithZero.exp (-(k : ℤ)) := by
  have hlocal (h : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E))
      (hh : FiniteAdeleRing.integralGL E ι h = g) (w : HeightOneSpectrum (𝓞 E)) (i j : ι) :
      ((↑((h : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j -
        (1 : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j) : 𝔸ᶠ[E]) w) =
        (proj E ι w g : Matrix ι ι (w.adicCompletion E)) i j -
          (1 : Matrix ι ι (w.adicCompletion E)) i j := by
    simp only [Subalgebra.coe_sub, FiniteAdeleRing.sub_apply, proj_apply, ← hh,
      FiniteAdeleRing.integralGL_apply, Matrix.one_apply]
    split <;> simp
  constructor
  · intro hg
    obtain ⟨h, hh, hN⟩ := mem_principalUnitaryLevel_iff.mp hg
    refine ⟨principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N hg, fun w k hk hle i j ↦ ?_⟩
    rw [← hlocal h hh w i j]
    exact FiniteAdeleRing.mem_completedIdeal_iff_forall_valued_le.mp (hN i j) w k hk hle
  · rintro ⟨hg, hN⟩
    obtain ⟨h, hh⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.mp hg
    refine mem_principalUnitaryLevel_iff.mpr ⟨h, hh, fun i j ↦ ?_⟩
    refine FiniteAdeleRing.mem_completedIdeal_iff_forall_valued_le.mpr fun w k hk hle ↦ ?_
    rw [hlocal h hh w i j]
    exact hN w k hk hle i j

variable (E ι) in
/-- The principal level $`K(N)` grows with $`N`; in particular $`K(b) \subseteq K(a)` when
$`a \mid b`. -/
theorem principalUnitaryLevel_mono : Monotone (principalUnitaryLevel E ι) :=
  fun _ _ hNN' ↦ Subgroup.subgroupOf_mono _
    (Subgroup.map_mono (GeneralLinearGroup.ker_map_quotientMk_mono
      (FiniteAdeleRing.completedIdeal_mono E hNN')))

variable (E ι) in
/-- The principal level of the unit ideal is $`K_0`. -/
@[simp]
theorem principalUnitaryLevel_top :
    principalUnitaryLevel E ι ⊤ = integralAdelicUnitaryGroup E ι := by
  refine le_antisymm (principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι ⊤) fun g hg ↦ ?_
  obtain ⟨h, hh⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hg
  exact mem_principalUnitaryLevel_iff.2 ⟨h, hh, fun i j ↦ by
    simp only [FiniteAdeleRing.completedIdeal_top, Submodule.mem_top]⟩

variable (E ι) in
/-- The principal level of the zero ideal is trivial. -/
@[simp]
theorem principalUnitaryLevel_bot : principalUnitaryLevel E ι ⊥ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg ↦ ?_
  obtain ⟨h, hgh, hh⟩ := mem_principalUnitaryLevel_iff.1 hg
  have h1 : h = 1 := GeneralLinearGroup.ext fun i j ↦ by
    simpa [FiniteAdeleRing.completedIdeal_bot, sub_eq_zero] using hh i j
  exact Subtype.ext (by rw [← hgh, h1, map_one, OneMemClass.coe_one])

variable (E ι) in
/-- *The principal levels form a basis of neighbourhoods of $`1` in $`G_f`*, as $`N` runs over the
nonzero ideals of $`\mathcal{O}_E`. -/
theorem hasBasis_nhds_one_principalUnitaryLevel :
    (𝓝 (1 : finiteAdelicUnitaryGroup E ι)).HasBasis (fun N : Ideal (𝓞 E) ↦ N ≠ ⊥) fun N ↦
      (principalUnitaryLevel E ι N : Set (finiteAdelicUnitaryGroup E ι)) := by
  rw [nhds_subtype, OneMemClass.coe_one]
  exact (FiniteAdeleRing.hasBasis_nhds_one_map_ker_integralGL E ι).comap _

variable (E ι) in
/-- *The principal levels of the positive integers form a basis of neighbourhoods of $`1` in
$`G_f`*: every neighbourhood of $`1` in $`G_f` contains
$`K(M) = \{g \in K_0 : g \equiv 1 \bmod M\hat{O}\}` for some integer $`M \ge 1`. -/
theorem hasBasis_nhds_one_principalUnitaryLevel_natCast :
    (𝓝 (1 : finiteAdelicUnitaryGroup E ι)).HasBasis (fun M : ℕ ↦ M ≠ 0) fun M ↦
      (principalUnitaryLevel E ι (Ideal.span {(M : 𝓞 E)}) :
        Set (finiteAdelicUnitaryGroup E ι)) := by
  rw [nhds_subtype, OneMemClass.coe_one]
  exact (FiniteAdeleRing.hasBasis_nhds_one_map_ker_integralGL_natCast E ι).comap _

/-- For $`N \ne \bot`, the principal level $`K(N)` is open in $`G_f`: it is a subgroup and, by
{name}`hasBasis_nhds_one_principalUnitaryLevel`, a neighbourhood of $`1`. -/
theorem isOpen_principalUnitaryLevel {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) :
    IsOpen (principalUnitaryLevel E ι N : Set (finiteAdelicUnitaryGroup E ι)) :=
  Subgroup.isOpen_of_mem_nhds _ ((hasBasis_nhds_one_principalUnitaryLevel E ι).mem_of_mem hN)

/-- For $`N \ne \bot`, the principal level $`K(N)` is a level: an open subgroup of $`G_f` contained
in $`K_0`. -/
theorem isUnitaryLevel_principalUnitaryLevel {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) :
    IsUnitaryLevel (principalUnitaryLevel E ι N) :=
  ⟨principalUnitaryLevel_le_integralAdelicUnitaryGroup E ι N, isOpen_principalUnitaryLevel hN⟩

variable (E ι) in
/-- Reduction of the integral adelic unitary group modulo the completed ideal of {lean}`N`, in
integral matrix coordinates. -/
def integralAdelicUnitaryReduction (N : Ideal (𝓞 E)) :
    integralAdelicUnitaryGroup E ι →* GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E ⧸
      FiniteAdeleRing.completedIdeal E N) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk (FiniteAdeleRing.completedIdeal E N))).comp
    ((unitarySubgroup _).subtype.comp (integralAdelicUnitaryGroupEquiv E ι).symm.toMonoidHom)

/-- The reduction is obtained by reducing the entries of the integral matrix representing {lean}`g`.
-/
theorem integralAdelicUnitaryReduction_apply (N : Ideal (𝓞 E))
    (g : integralAdelicUnitaryGroup E ι) :
    integralAdelicUnitaryReduction E ι N g =
      GeneralLinearGroup.map (Ideal.Quotient.mk (FiniteAdeleRing.completedIdeal E N))
        ((integralAdelicUnitaryGroupEquiv E ι).symm g : GL ι _) :=
  (rfl)

/-- The entries of the reduction of $`g \in K_0` are the residues of the entries of {lean}`g`. -/
@[simp]
theorem integralAdelicUnitaryReduction_apply_apply (N : Ideal (𝓞 E))
    (g : integralAdelicUnitaryGroup E ι) (i j : ι) :
    (integralAdelicUnitaryReduction E ι N g : Matrix ι ι _) i j =
      Ideal.Quotient.mk (FiniteAdeleRing.completedIdeal E N)
        ⟨(((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j,
          mem_integralAdelicUnitaryGroup_iff.1 g.property i j⟩ := by
  obtain ⟨h, rfl⟩ := (integralAdelicUnitaryGroupEquiv E ι).surjective g
  rw [integralAdelicUnitaryReduction_apply, MulEquiv.symm_apply_apply,
    Matrix.GeneralLinearGroup.map_apply]
  refine congrArg _ (Subtype.ext ?_)
  simp only [coe_integralAdelicUnitaryGroupEquiv, FiniteAdeleRing.integralGL_apply]

/-- The kernel of integral adelic unitary reduction is the principal level read inside $`K_0`. -/
@[simp]
theorem ker_integralAdelicUnitaryReduction (N : Ideal (𝓞 E)) :
    (integralAdelicUnitaryReduction E ι N).ker =
      (principalUnitaryLevel E ι N).subgroupOf (integralAdelicUnitaryGroup E ι) := by
  ext g
  let h := (integralAdelicUnitaryGroupEquiv E ι).symm g
  have hg : FiniteAdeleRing.integralGL E ι (h : GL ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) =
      ((g : finiteAdelicUnitaryGroup E ι) : GL ι 𝔸ᶠ[E]) := by
    rw [← coe_integralAdelicUnitaryGroupEquiv, MulEquiv.apply_symm_apply]
  rw [Subgroup.mem_subgroupOf, principalUnitaryLevel_def, Subgroup.mem_subgroupOf,
    Subgroup.mem_map, ← hg, MonoidHom.mem_ker, integralAdelicUnitaryReduction_apply]
  simp [(FiniteAdeleRing.integralGL_injective E ι).eq_iff, MonoidHom.mem_ker, h]

/-- *The index of a principal level.* For $`N \ne \bot`, $`[K_0 : K(N)] \le N(N)^{n^2}`, where
$`N(N)` is the absolute norm of {lean}`N` and $`n = |\iota|`: reduction modulo $`N\hat{O}` embeds
$`K_0 / K(N)` in $`\operatorname{GL}_n(\hat{O} / N\hat{O})`, which has at most
$`|\hat{O} / N\hat{O}|^{n^2} = N(N)^{n^2}` elements. -/
theorem relIndex_principalUnitaryLevel_le {N : Ideal (𝓞 E)} (hN : N ≠ ⊥) :
    (principalUnitaryLevel E ι N).relIndex (integralAdelicUnitaryGroup E ι) ≤
      Ideal.absNorm N ^ (Fintype.card ι ^ 2) := by
  set Q := FiniteAdeleRing.integralAdeles (𝓞 E) E ⧸ FiniteAdeleRing.completedIdeal E N
  have : Finite (𝓞 E ⧸ N) := Ring.HasFiniteQuotients.finiteQuotient hN
  have : Finite Q := FiniteAdeleRing.finite_quotient_completedIdeal E hN
  have hQ : Nat.card Q = Ideal.absNorm N := by
    rw [Ideal.absNorm_eq_natCard,
      Nat.card_congr (FiniteAdeleRing.quotientEquivQuotientCompletedIdeal E hN).toEquiv]
  calc (principalUnitaryLevel E ι N).relIndex (integralAdelicUnitaryGroup E ι)
      = Nat.card (integralAdelicUnitaryReduction E ι N).range := by
        rw [Subgroup.relIndex, ← ker_integralAdelicUnitaryReduction, Subgroup.index_ker]
    _ ≤ Nat.card (GL ι Q) := Subgroup.card_le_card_group _
    _ ≤ Nat.card (Matrix ι ι Q) := Nat.card_le_card_of_injective _ Units.val_injective
    _ = Ideal.absNorm N ^ (Fintype.card ι ^ 2) := by
      rw [card_matrix, hQ, Nat.card_eq_fintype_card, sq]

/-- An element $`g \in G_f` whose difference from $`1` has entries in the completed ideal
$`N\hat{O}` lies in the principal congruence level $`K(N)`. -/
theorem mem_principalUnitaryLevel_of_sub_eq {N : Ideal (𝓞 E)} {g : finiteAdelicUnitaryGroup E ι}
    {M : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)}
    (hM : ∀ i j, M i j ∈ FiniteAdeleRing.completedIdeal E N)
    (hg : ∀ i j,
      ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j - (1 : Matrix ι ι 𝔸ᶠ[E]) i j = M i j) :
    g ∈ principalUnitaryLevel E ι N := by
  have hg_int : g ∈ integralAdelicUnitaryGroup E ι :=
    mem_integralAdelicUnitaryGroup_iff.2 fun i j ↦ by
    have h1 : (1 : Matrix ι ι 𝔸ᶠ[E]) i j ∈ FiniteAdeleRing.integralAdeles (𝓞 E) E := by
      rw [Matrix.one_apply]
      split_ifs <;> [exact one_mem _; exact zero_mem _]
    have hadd : ((g : GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E]) i j =
        (M i j : 𝔸ᶠ[E]) + (1 : Matrix ι ι 𝔸ᶠ[E]) i j :=
      eq_add_of_sub_eq (hg i j)
    rw [hadd]
    exact add_mem (M i j).property h1
  obtain ⟨h, hgh⟩ := mem_integralAdelicUnitaryGroup_iff_mem_range_integralGL.1 hg_int
  refine mem_principalUnitaryLevel_iff.2 ⟨h, hgh, fun i j ↦ ?_⟩
  have hsub : (h : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j -
      (1 : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j = M i j := Subtype.ext <| by
    have h1 : (((1 : Matrix ι ι (FiniteAdeleRing.integralAdeles (𝓞 E) E)) i j :
        FiniteAdeleRing.integralAdeles (𝓞 E) E) : 𝔸ᶠ[E]) = (1 : Matrix ι ι 𝔸ᶠ[E]) i j := by
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [Subalgebra.coe_sub, h1, ← hg i j, ← hgh, FiniteAdeleRing.integralGL_apply]
  rw [hsub]
  exact hM i j

end TauCeti
