/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import TauCeti.FieldTheory.PExtension.Basic
import Mathlib.FieldTheory.PurelyInseparable.Tower
import scripts.DocRoles

set_option doc.verso true

/-!
# $`P`-closed and separably $`P`-closed fields

For a set $`P` of natural numbers, a field $`K` is $`P`-closed when it has no nontrivial finite
extension whose degree is a $`P`-number, and separably $`P`-closed when it has no nontrivial finite
separable extension whose degree is a $`P`-number (Temkin, *Tame distillation and desingularization
by $`p`-alterations*, Annals of Mathematics 186 (2017), §2.1.1). Purely inseparable extensions count
for the first notion, so an imperfect field of characteristic $`q \in P` is never $`P`-closed, while
the separable closure of $`\mathbb{F}_q(t)` is separably $`\{q\}`-closed. Temkin's tameness theorem
for valued fields is stated for $`P`-closed fields, and its form for imperfect fields for separably
$`P`-closed fields.

Both predicates are defined by testing the finite subextensions of {name}`AlgebraicClosure` $`K`;
the results below show that any algebraically (resp. separably) closed extension may be used
instead, and that the predicates are equivalently stated for abstract finite extensions.

## Main definitions and results

* {forward}`TauCeti.IsPClosed` $`P` $`K`, {forward}`TauCeti.IsSeparablyPClosed` $`P` $`K`: $`K` has
  no nontrivial finite (separable) extension of $`P`-number degree;
* {forward}`TauCeti.isPClosed_iff_of_isAlgClosed`,
  {forward}`TauCeti.isSeparablyPClosed_iff_of_isSepClosed`: the predicates may be tested in any
  algebraically (resp. separably) closed extension;
* {forward}`TauCeti.isPClosed_iff_forall_isPExtension`,
  {forward}`TauCeti.isSeparablyPClosed_iff_forall_isPExtension`: a field is (separably) $`P`-closed
  exactly when it has no nontrivial (separable) algebraic $`P`-extension;
* {forward}`TauCeti.IsPClosed.isSeparablyPClosed`,
  {forward}`TauCeti.isSeparablyPClosed_iff_isPClosed`: $`P`-closed fields are separably $`P`-closed,
  and the two notions agree for perfect fields;
* {forward}`TauCeti.isSeparablyPClosed_iff_of_isPurelyInseparable`: being separably $`P`-closed is
  invariant under purely inseparable extensions; consequently
  {forward}`TauCeti.isSeparablyPClosed_iff_isPClosed_perfectClosure`: $`K` is separably $`P`-closed
  exactly when its perfect closure is $`P`-closed;
* {forward}`TauCeti.isPClosed_of_maximal_isPExtension`,
  {forward}`TauCeti.isSeparablyPClosed_of_maximal_isPExtension`: a maximal $`P`-subextension of an
  algebraically (resp. separably) closed extension is $`P`-closed (resp. separably $`P`-closed);
* {forward}`TauCeti.IsPClosed.perfectField`: a $`P`-closed field whose characteristic exponent is a
  $`P`-number is perfect.

The invariance under purely inseparable extensions $`L / K` rests on Mathlib's comparison of
separable degrees: a finite separable extension $`F / L` has the degree of its separable part over
$`K` ({name}`Field.sepDegree_eq_of_isPurelyInseparable_of_isSeparable`), and the compositum $`L(S)`
of a finite separable extension $`S / K` has the degree of $`S`
({name}`IntermediateField.sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable'`).
-/

public section

open Module IntermediateField

namespace TauCeti

universe u

variable (P : Set ℕ) (K : Type u) [Field K]

/-- A field {lean}`K` is {lean}`P`-closed, for a set {lean}`P` of natural numbers, when it has no
nontrivial finite extension whose degree is a {lean}`P`-number. Purely inseparable extensions are
included. The condition is tested on the finite subextensions of {lean}`AlgebraicClosure K`; see
{forward}`isPClosed_iff_of_isAlgClosed` and {forward}`isPClosed_iff_forall_isPExtension` for
equivalent forms. -/
def IsPClosed : Prop :=
  ∀ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E →
    IsPNumber P (finrank K E) → E = ⊥

/-- A field {lean}`K` is separably {lean}`P`-closed, for a set {lean}`P` of natural numbers, when it
has no nontrivial finite separable extension whose degree is a {lean}`P`-number. No perfection is
imposed. The condition is tested on the finite separable subextensions of
{lean}`AlgebraicClosure K`; see {forward}`isSeparablyPClosed_iff_of_isSepClosed` and
{forward}`isSeparablyPClosed_iff_forall_isPExtension` for equivalent forms. -/
def IsSeparablyPClosed : Prop :=
  ∀ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E →
    Algebra.IsSeparable K E → IsPNumber P (finrank K E) → E = ⊥

variable {P K}

/-- A finite extension $`L / K` has degree one when its image under some {lean}`K`-embedding into
{lean}`M` is {lean}`(⊥ : IntermediateField K M)` as soon as that image has {lean}`P`-number degree.
-/
private theorem finrank_eq_one_of_algHom {L M : Type*} [Field L] [Field M] [Algebra K L]
    [Algebra K M] [FiniteDimensional K L] (f : L →ₐ[K] M)
    (hf : FiniteDimensional K f.fieldRange → IsPNumber P (finrank K f.fieldRange) →
      f.fieldRange = ⊥)
    (hL : IsPNumber P (finrank K L)) : finrank K L = 1 := by
  let e := f.equivFieldRange
  have hfin : FiniteDimensional K f.fieldRange := e.toLinearEquiv.finiteDimensional
  rw [e.toLinearEquiv.finrank_eq, IntermediateField.finrank_eq_one_iff]
  exact hf hfin (e.toLinearEquiv.finrank_eq ▸ hL)

/-- A {lean}`P`-subextension {lean}`E` of $`M / K` is {lean}`(⊥ : IntermediateField K M)` as soon as
$`K(x) = \bot` for every $`x \in E` for which $`K(x)` is finite of {lean}`P`-number degree. -/
private theorem eq_bot_of_isPExtension_of_adjoin_simple {M : Type*} [Field M] [Algebra K M]
    {E : IntermediateField K M} (hE : IsPExtension P K E)
    (h : ∀ x ∈ E, FiniteDimensional K K⟮x⟯ → IsPNumber P (finrank K K⟮x⟯) →
      K⟮x⟯ = ⊥) :
    E = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  have hfin : FiniteDimensional K K⟮x⟯ := adjoin.finiteDimensional <|
    isIntegral_iff.1 (hE.isAlgebraic.isAlgebraic (⟨x, hx⟩ : E)).isIntegral
  have hle : K⟮x⟯ ≤ E := adjoin_simple_le_iff.2 hx
  rw [← h x hx hfin ((isPExtension_intermediateField_iff.1 hE).2 _ hle hfin)]
  exact mem_adjoin_simple_self K x

section IsPClosed

/-- A {lean}`P`-closed field has no nontrivial finite extension of {lean}`P`-number degree. -/
theorem IsPClosed.finrank_eq_one (h : IsPClosed P K) (L : Type*) [Field L] [Algebra K L]
    [FiniteDimensional K L] (hL : IsPNumber P (finrank K L)) : finrank K L = 1 :=
  finrank_eq_one_of_algHom (IsAlgClosed.lift : L →ₐ[K] AlgebraicClosure K) (h _) hL

/-- Over a {lean}`P`-closed field, every finite subextension of {lean}`P`-number degree is trivial.
-/
theorem IsPClosed.eq_bot (h : IsPClosed P K) {M : Type*} [Field M] [Algebra K M]
    (E : IntermediateField K M) [FiniteDimensional K E] (hE : IsPNumber P (finrank K E)) :
    E = ⊥ :=
  IntermediateField.finrank_eq_one_iff.1 (h.finrank_eq_one E hE)

/-- Being {lean}`P`-closed may be tested in any algebraically closed extension {lean}`M` of
{lean}`K`. -/
theorem isPClosed_iff_of_isAlgClosed (M : Type*) [Field M] [Algebra K M] [IsAlgClosed M] :
    IsPClosed P K ↔ ∀ E : IntermediateField K M, FiniteDimensional K E →
      IsPNumber P (finrank K E) → E = ⊥ :=
  ⟨fun h E _ hE ↦ h.eq_bot E hE, fun h E _ hE ↦
    IntermediateField.finrank_eq_one_iff.1 <|
      finrank_eq_one_of_algHom (IsAlgClosed.lift : E →ₐ[K] M) (h _) hE⟩

/-- Over a {lean}`P`-closed field, every algebraic {lean}`P`-subextension is trivial. -/
theorem IsPClosed.eq_bot_of_isPExtension (h : IsPClosed P K) {M : Type*} [Field M] [Algebra K M]
    {E : IntermediateField K M} (hE : IsPExtension P K E) : E = ⊥ :=
  eq_bot_of_isPExtension_of_adjoin_simple hE fun x _ _ hx ↦ h.eq_bot K⟮x⟯ hx

/-- A {lean}`P`-closed field has no nontrivial algebraic {lean}`P`-extension. -/
theorem IsPClosed.finrank_eq_one_of_isPExtension (h : IsPClosed P K) {L : Type*} [Field L]
    [Algebra K L] (hL : IsPExtension P K L) : finrank K L = 1 :=
  bot_eq_top_iff_finrank_eq_one.1 <|
    (h.eq_bot_of_isPExtension ((isPExtension_congr topEquiv).2 hL)).symm

/-- A field is {lean}`P`-closed exactly when it has no nontrivial algebraic {lean}`P`-extension. -/
theorem isPClosed_iff_forall_isPExtension :
    IsPClosed P K ↔
      ∀ (L : Type u) [Field L] [Algebra K L], IsPExtension P K L → finrank K L = 1 :=
  ⟨fun h _ _ _ hL ↦ h.finrank_eq_one_of_isPExtension hL, fun h E _ hE ↦
    IntermediateField.finrank_eq_one_iff.1 (h E (isPExtension_iff_isPNumber_finrank.2 hE))⟩

/-- Shrinking {lean}`P` preserves {lean}`P`-closed fields. -/
theorem IsPClosed.mono {Q : Set ℕ} (h : IsPClosed Q K) (hPQ : P ⊆ Q) : IsPClosed P K :=
  fun E hE hP ↦ h E hE (hP.mono hPQ)

variable (K) in
/-- Every field is {lean}`(∅ : Set ℕ)`-closed: the only {lean}`(∅ : Set ℕ)`-number is $`1`. -/
@[simp]
theorem isPClosed_empty : IsPClosed ∅ K :=
  fun _ _ hE ↦ IntermediateField.finrank_eq_one_iff.1 (isPNumber_empty_iff.1 hE)

end IsPClosed

section IsSeparablyPClosed

/-- A separably {lean}`P`-closed field has no nontrivial finite separable extension of
{lean}`P`-number degree. -/
theorem IsSeparablyPClosed.finrank_eq_one (h : IsSeparablyPClosed P K) (L : Type*) [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (hL : IsPNumber P (finrank K L)) : finrank K L = 1 := by
  let f : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  exact finrank_eq_one_of_algHom f
    (fun hfin ↦ h _ hfin (AlgEquiv.Algebra.isSeparable (f.equivFieldRange))) hL

/-- Over a separably {lean}`P`-closed field, every finite separable subextension of {lean}`P`-number
degree is trivial. -/
theorem IsSeparablyPClosed.eq_bot (h : IsSeparablyPClosed P K) {M : Type*} [Field M]
    [Algebra K M] (E : IntermediateField K M) [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (hE : IsPNumber P (finrank K E)) : E = ⊥ :=
  IntermediateField.finrank_eq_one_iff.1 (h.finrank_eq_one E hE)

/-- Being separably {lean}`P`-closed may be tested in any separably closed extension {lean}`M` of
{lean}`K`. -/
theorem isSeparablyPClosed_iff_of_isSepClosed (M : Type*) [Field M] [Algebra K M]
    [IsSepClosed M] :
    IsSeparablyPClosed P K ↔ ∀ E : IntermediateField K M, FiniteDimensional K E →
      Algebra.IsSeparable K E → IsPNumber P (finrank K E) → E = ⊥ := by
  refine ⟨fun h E _ _ hE ↦ h.eq_bot E hE, fun h E _ _ hE ↦ ?_⟩
  let f : E →ₐ[K] M := IsSepClosed.lift
  exact IntermediateField.finrank_eq_one_iff.1 <| finrank_eq_one_of_algHom f
    (fun hfin ↦ h _ hfin (AlgEquiv.Algebra.isSeparable (f.equivFieldRange))) hE

/-- Over a separably {lean}`P`-closed field, every separable algebraic {lean}`P`-subextension is
trivial. -/
theorem IsSeparablyPClosed.eq_bot_of_isPExtension (h : IsSeparablyPClosed P K) {M : Type*}
    [Field M] [Algebra K M] {E : IntermediateField K M} [Algebra.IsSeparable K E]
    (hE : IsPExtension P K E) : E = ⊥ :=
  eq_bot_of_isPExtension_of_adjoin_simple hE fun x hx _ hdeg ↦
    have : Algebra.IsSeparable K K⟮x⟯ := .of_algHom K E (inclusion (adjoin_simple_le_iff.2 hx))
    h.eq_bot K⟮x⟯ hdeg

/-- A separably {lean}`P`-closed field has no nontrivial separable algebraic {lean}`P`-extension. -/
theorem IsSeparablyPClosed.finrank_eq_one_of_isPExtension (h : IsSeparablyPClosed P K)
    {L : Type*} [Field L] [Algebra K L] [Algebra.IsSeparable K L] (hL : IsPExtension P K L) :
    finrank K L = 1 := by
  have : Algebra.IsSeparable K (⊤ : IntermediateField K L) :=
    AlgEquiv.Algebra.isSeparable topEquiv.symm
  exact bot_eq_top_iff_finrank_eq_one.1 <|
    (h.eq_bot_of_isPExtension ((isPExtension_congr topEquiv).2 hL)).symm

/-- A field is separably {lean}`P`-closed exactly when it has no nontrivial separable algebraic
{lean}`P`-extension. -/
theorem isSeparablyPClosed_iff_forall_isPExtension :
    IsSeparablyPClosed P K ↔ ∀ (L : Type u) [Field L] [Algebra K L] [Algebra.IsSeparable K L],
      IsPExtension P K L → finrank K L = 1 :=
  ⟨fun h _ _ _ _ hL ↦ h.finrank_eq_one_of_isPExtension hL, fun h E _ _ hE ↦
    IntermediateField.finrank_eq_one_iff.1 (h E (isPExtension_iff_isPNumber_finrank.2 hE))⟩

/-- Shrinking {lean}`P` preserves separably {lean}`P`-closed fields. -/
theorem IsSeparablyPClosed.mono {Q : Set ℕ} (h : IsSeparablyPClosed Q K) (hPQ : P ⊆ Q) :
    IsSeparablyPClosed P K :=
  fun E hE hsep hP ↦ h E hE hsep (hP.mono hPQ)

/-- A {lean}`P`-closed field is separably {lean}`P`-closed. -/
theorem IsPClosed.isSeparablyPClosed (h : IsPClosed P K) : IsSeparablyPClosed P K :=
  fun E hfin _ hE ↦ h E hfin hE

variable (K) in
/-- Every field is separably {lean}`(∅ : Set ℕ)`-closed: the only {lean}`(∅ : Set ℕ)`-number is
$`1`. -/
@[simp]
theorem isSeparablyPClosed_empty : IsSeparablyPClosed ∅ K :=
  (isPClosed_empty K).isSeparablyPClosed

/-- For a perfect field, for instance one of characteristic zero, being separably {lean}`P`-closed
is the same as being {lean}`P`-closed. -/
theorem isSeparablyPClosed_iff_isPClosed [PerfectField K] :
    IsSeparablyPClosed P K ↔ IsPClosed P K :=
  ⟨fun h E _ hE ↦ h E ‹_› inferInstance hE, IsPClosed.isSeparablyPClosed⟩

variable (P K) in
/-- A separably closed field is separably {lean}`P`-closed for every {lean}`P`. -/
theorem isSeparablyPClosed_of_isSepClosed [IsSepClosed K] : IsSeparablyPClosed P K :=
  fun E _ _ _ ↦ eq_bot_of_isSepClosed_of_isSeparable E

variable (P K) in
/-- An algebraically closed field is {lean}`P`-closed for every {lean}`P`. -/
theorem isPClosed_of_isAlgClosed [IsAlgClosed K] : IsPClosed P K :=
  isSeparablyPClosed_iff_isPClosed.1 (isSeparablyPClosed_of_isSepClosed P K)

end IsSeparablyPClosed

section PurelyInseparable

variable (L : Type*) [Field L] [Algebra K L] [IsPurelyInseparable K L]

/-- Over a purely inseparable extension {lean}`L` of a separably {lean}`P`-closed field {lean}`K`, a
finite separable extension $`F / L` of {lean}`P`-number degree is trivial: its separable part over
{lean}`K` has degree $`[F : L]` over {lean}`K`. -/
private theorem IsSeparablyPClosed.finrank_eq_one_of_isPurelyInseparable
    (h : IsSeparablyPClosed P K) (F : Type*) [Field F] [Algebra L F] [FiniteDimensional L F]
    [Algebra.IsSeparable L F] (hF : IsPNumber P (finrank L F)) : finrank L F = 1 := by
  let : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L F := .of_algebraMap_eq fun _ ↦ rfl
  have hrank : Module.rank K (separableClosure K F) = Module.rank L F :=
    Field.sepDegree_eq_of_isPurelyInseparable_of_isSeparable K L F
  have : FiniteDimensional K (separableClosure K F) :=
    Module.rank_lt_aleph0_iff.1 (hrank ▸ Module.rank_lt_aleph0 L F)
  have hfinrank : finrank K (separableClosure K F) = finrank L F :=
    finrank_eq_of_rank_eq (hrank.trans (finrank_eq_rank L F).symm)
  rw [← hfinrank, IntermediateField.finrank_eq_one_iff]
  exact h.eq_bot _ (hfinrank ▸ hF)

/-- Below a purely inseparable extension {lean}`L` of {lean}`K`, a separably {lean}`P`-closed
{lean}`L` makes {lean}`K` separably {lean}`P`-closed: a finite separable extension $`S / K` has the
same degree as its compositum $`L(S)` with {lean}`L` inside an algebraic closure of {lean}`L`. -/
private theorem IsSeparablyPClosed.of_isPurelyInseparable (h : IsSeparablyPClosed P L) :
    IsSeparablyPClosed P K := by
  intro E _ _ hE
  let f : E →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let e := f.equivFieldRange
  let S := f.fieldRange
  have : Algebra.IsSeparable K S := AlgEquiv.Algebra.isSeparable e
  have : FiniteDimensional K S := e.toLinearEquiv.finiteDimensional
  have hS : S ≤ separableClosure K (AlgebraicClosure L) :=
    (le_separableClosure_iff _ _ _).2 ‹_›
  let F := adjoin L (S : Set (AlgebraicClosure L))
  have : Algebra.IsSeparable L F := (isSeparable_adjoin_iff_isSeparable L _).2 fun x hx ↦
    (mem_separableClosure_iff.1 (hS hx)).tower_top L
  have hrank : Module.rank L F = Module.rank K S := by
    rw [← Algebra.IsSeparable.sepDegree_eq, ← Algebra.IsSeparable.sepDegree_eq]
    exact sepDegree_adjoin_eq_of_isAlgebraic_of_isPurelyInseparable' L S
  have : FiniteDimensional L F := Module.rank_lt_aleph0_iff.1 (hrank ▸ Module.rank_lt_aleph0 K S)
  have hfinrank : finrank L F = finrank K E :=
    (finrank_eq_of_rank_eq (hrank.trans (finrank_eq_rank K S).symm)).trans
      e.toLinearEquiv.finrank_eq.symm
  rw [← IntermediateField.finrank_eq_one_iff, ← hfinrank, IntermediateField.finrank_eq_one_iff]
  exact h.eq_bot F (hfinrank ▸ hE)

/-- Being separably {lean}`P`-closed is invariant under purely inseparable extensions. -/
theorem isSeparablyPClosed_iff_of_isPurelyInseparable :
    IsSeparablyPClosed P K ↔ IsSeparablyPClosed P L :=
  ⟨fun h E _ _ hE ↦
    IntermediateField.finrank_eq_one_iff.1 (h.finrank_eq_one_of_isPurelyInseparable L E hE),
    IsSeparablyPClosed.of_isPurelyInseparable L⟩

/-- If $`L / K` is purely inseparable and {lean}`L` is perfect, then {lean}`K` is separably
{lean}`P`-closed exactly when {lean}`L` is {lean}`P`-closed. -/
theorem isSeparablyPClosed_iff_isPClosed_of_isPurelyInseparable [PerfectField L] :
    IsSeparablyPClosed P K ↔ IsPClosed P L :=
  (isSeparablyPClosed_iff_of_isPurelyInseparable L).trans isSeparablyPClosed_iff_isPClosed

variable (P K) in
/-- A field is separably {lean}`P`-closed exactly when its perfect closure is {lean}`P`-closed. -/
theorem isSeparablyPClosed_iff_isPClosed_perfectClosure :
    IsSeparablyPClosed P K ↔ IsPClosed P (perfectClosure K (AlgebraicClosure K)) :=
  isSeparablyPClosed_iff_isPClosed_of_isPurelyInseparable _

end PurelyInseparable

section Maximal

variable {M : Type*} [Field M] [Algebra K M] {E : IntermediateField K M}

/-- A maximal {lean}`P`-subextension of an algebraically closed extension of {lean}`K` is
{lean}`P`-closed. -/
theorem isPClosed_of_maximal_isPExtension [IsAlgClosed M]
    (hE : Maximal (fun E : IntermediateField K M ↦ IsPExtension P K E) E) : IsPClosed P E :=
  (isPClosed_iff_of_isAlgClosed M).2 fun _ _ hN ↦
    eq_bot_of_maximal_isPExtension hE (isPExtension_iff_isPNumber_finrank.2 hN)

/-- A maximal {lean}`P`-subextension of a separably closed extension of {lean}`K` is separably
{lean}`P`-closed. -/
theorem isSeparablyPClosed_of_maximal_isPExtension [IsSepClosed M]
    (hE : Maximal (fun E : IntermediateField K M ↦ IsPExtension P K E) E) :
    IsSeparablyPClosed P E :=
  (isSeparablyPClosed_iff_of_isSepClosed M).2 fun _ _ _ hN ↦
    eq_bot_of_maximal_isPExtension hE (isPExtension_iff_isPNumber_finrank.2 hN)

end Maximal

/-- A {lean}`P`-closed field whose characteristic exponent {lean}`q` is a {lean}`P`-number is
perfect: its finite purely inseparable extensions have degree a power of {lean}`q`. For {lean}`q`
prime the hypothesis says $`q \in P`, and in characteristic zero it always holds. -/
theorem IsPClosed.perfectField (h : IsPClosed P K) (q : ℕ) [ExpChar K q] (hq : IsPNumber P q) :
    PerfectField K := by
  refine perfectField_of_perfectClosure_eq_bot K (AlgebraicClosure K)
    (h.eq_bot_of_isPExtension ⟨inferInstance, fun F _ ↦ ?_⟩)
  have : IsPurelyInseparable K F :=
    IsPurelyInseparable.tower_bot K F (perfectClosure K (AlgebraicClosure K))
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow K F q
  exact hn ▸ hq.pow n

end TauCeti
