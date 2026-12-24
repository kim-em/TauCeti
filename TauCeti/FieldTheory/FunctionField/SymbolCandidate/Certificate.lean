/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Certificates for symbol candidates

Let $`K / k` be a function field of one variable. Explicit elements of $`K_2` of a curve are given
by symbol candidates $`\alpha = \sum n_{(f, g)} \{f, g\}` ({name}`TauCeti.SymbolCandidate`) whose
tame value {name}`TauCeti.SymbolCandidate.tame` P α is one at every place $`P`; their classes in
$`K_2^M(K)` are then in the kernel of the tame symbol. These are infinitely many conditions, but at
a place where every function of $`\alpha` is a unit the tame value is one
({name}`TauCeti.SymbolCandidate.tame_of_forall_ord_eq_zero`), and the functions of $`\alpha` have
finitely many zeros and poles. A *certificate* for $`\alpha` records the remaining finite local
proof data: a finite set $`S` of places, the fact that every function of $`\alpha` has order zero at
each place outside $`S`, and the triviality of the tame value of $`\alpha` at each place of $`S`.

The condition at a place of $`S` is triviality in the units of its residue field, not triviality
of the norm of the tame value to $`k`: at a place of degree larger than one these differ.

## Main definitions

* {name}`TauCeti.SymbolCandidate.divisorSupport` hK α: the places at which some function of
  $`\alpha` has a zero or a pole.
* {forward}`TauCeti.SymbolCertificate` k α: a certificate that $`\alpha` has tame value one at every
  place.
* {forward}`TauCeti.SymbolCertificate.ofForallTameEqOne`: the certificate, supported on
  {name (full := TauCeti.SymbolCandidate.divisorSupport)}`divisorSupport` hK α, of a candidate whose
  tame value is one at every place.
* {forward}`TauCeti.SymbolCertificate.ofForallOrdEqZero`: the certificate with empty support of a
  candidate whose functions have neither zeros nor poles, such as a symbol of constants.

## Main results

* {forward}`TauCeti.SymbolCertificate.tame_eq_one_everywhere`: a certified candidate has tame value
  one at every place.
* {forward}`TauCeti.SymbolCertificate.nonempty_iff`: a candidate has a certificate if and only if
  its tame value is one at every place.
* {forward}`TauCeti.SymbolCertificate.divisorSupport_subset`: the support of a certificate contains
  every zero and pole of the functions of the candidate.
* {forward}`TauCeti.SymbolCertificate.milnorResidue_toK2_eq_zero`: the class in $`K_2^M(K)` of a
  certified candidate has residue zero at every place.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, Compos. Math. 142 (2006), §4.
-/

public section

namespace TauCeti

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace SymbolCandidate

open scoped Classical in
/-- The places at which some function of the candidate {lean}`α` has a zero or a pole: the union,
over the symbols $`\{f, g\}` of {lean}`α`, of the supports of the divisors of $`f` and $`g`. -/
noncomputable def divisorSupport (hK : IsFunctionField k K) (α : SymbolCandidate K) :
    Finset (Place k K) :=
  α.support.biUnion fun fg ↦
    (Divisor.principal hK fg.1).support ∪ (Divisor.principal hK fg.2).support

/-- A place lies in {lean}`divisorSupport hK α` exactly when some function of {lean}`α` has a zero
or a pole there. -/
@[simp]
theorem mem_divisorSupport_iff (hK : IsFunctionField k K) {α : SymbolCandidate K}
    {P : Place k K} :
    P ∈ divisorSupport hK α ↔ ∃ fg ∈ α.support, P.ord (fg.1 : K) ≠ 0 ∨ P.ord (fg.2 : K) ≠ 0 := by
  simp only [divisorSupport, Finset.mem_biUnion, Finset.mem_union,
    Divisor.mem_support_principal_iff]

/-- A place lies outside {lean}`divisorSupport hK α` exactly when every function of {lean}`α` has
order zero there. -/
theorem notMem_divisorSupport_iff (hK : IsFunctionField k K) {α : SymbolCandidate K}
    {P : Place k K} :
    P ∉ divisorSupport hK α ↔ ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0 := by
  simp

end SymbolCandidate

open SymbolCandidate

variable (k) in
/-- A *certificate* that the symbol candidate {lean}`α` has tame value one at every place of
$`K / k`: a finite set of places, outside which every function of {lean}`α` has order zero, together
with the triviality of the tame value of {lean}`α`, in the units of the residue field, at each of
its places. Over a function field, a certificate exists exactly when the tame value of {lean}`α` is
one everywhere ({forward}`TauCeti.SymbolCertificate.nonempty_iff`). -/
@[ext]
structure SymbolCertificate (α : SymbolCandidate K) where
  /-- The finite set of places carrying the local data. -/
  support : Finset (Place k K)
  /-- At a place outside the support, every function of the candidate has order zero. -/
  unit_outside : ∀ P ∉ support, ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0
  /-- At a place of the support, the tame value of the candidate is one. -/
  tame_eq_one : ∀ P ∈ support, tame P α = 1

namespace SymbolCertificate

variable {α : SymbolCandidate K}

/-- *A certified candidate has tame value one at every place*, not only at the places of its
support. -/
theorem tame_eq_one_everywhere (c : SymbolCertificate k α) (P : Place k K) : tame P α = 1 := by
  by_cases hP : P ∈ c.support
  · exact c.tame_eq_one P hP
  · exact tame_of_forall_ord_eq_zero P (c.unit_outside P hP)

/-- *The support of a certificate contains every zero and pole* of the functions of the
candidate. -/
theorem divisorSupport_subset (hK : IsFunctionField k K) (c : SymbolCertificate k α) :
    divisorSupport hK α ⊆ c.support := fun P ↦
  not_imp_not.1 fun hP ↦ (notMem_divisorSupport_iff hK).2 (c.unit_outside P hP)

/-- A candidate with a nontrivial tame value at some place has no certificate. -/
theorem isEmpty_of_tame_ne_one {P : Place k K} (h : tame P α ≠ 1) :
    IsEmpty (SymbolCertificate k α) :=
  ⟨fun c ↦ h (c.tame_eq_one_everywhere P)⟩

/-- The certificate of a candidate whose tame value is one at every place, supported on the zeros
and poles of its functions. -/
noncomputable def ofForallTameEqOne (hK : IsFunctionField k K)
    (h : ∀ P : Place k K, tame P α = 1) : SymbolCertificate k α where
  support := divisorSupport hK α
  unit_outside _ hP := (notMem_divisorSupport_iff hK).1 hP
  tame_eq_one P _ := h P

/-- The certificate {name}`ofForallTameEqOne` is supported on the zeros and poles of the functions
of the candidate. -/
@[simp]
theorem ofForallTameEqOne_support (hK : IsFunctionField k K)
    (h : ∀ P : Place k K, tame P α = 1) :
    (ofForallTameEqOne hK h).support = divisorSupport hK α :=
  (rfl)

/-- *Over a function field, a candidate has a certificate if and only if its tame value is one at
every place.* Then {name}`TauCeti.SymbolCertificate.ofForallTameEqOne` is a certificate supported on
the zeros and poles of the functions of the candidate, the smallest possible support
({name}`TauCeti.SymbolCertificate.divisorSupport_subset`). -/
theorem nonempty_iff (hK : IsFunctionField k K) :
    Nonempty (SymbolCertificate k α) ↔ ∀ P : Place k K, tame P α = 1 :=
  ⟨fun ⟨c⟩ ↦ c.tame_eq_one_everywhere, fun h ↦ ⟨ofForallTameEqOne hK h⟩⟩

/-- The certificate with empty support of a candidate whose functions have order zero at every
place: for instance the zero candidate, or a symbol $`\{c, d\}` of constants $`c, d \in k^x`. -/
def ofForallOrdEqZero
    (h : ∀ P : Place k K, ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0) :
    SymbolCertificate k α where
  support := ∅
  unit_outside P _ := h P
  tame_eq_one P hP := (Finset.notMem_empty P hP).elim

/-- The certificate {name}`ofForallOrdEqZero` has empty support. -/
@[simp]
theorem ofForallOrdEqZero_support
    (h : ∀ P : Place k K, ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0) :
    (ofForallOrdEqZero (k := k) h).support = ∅ :=
  (rfl)

/-- *The class of a certified candidate lies in the kernel of the tame symbol*: for every place
{lean}`P` and {lean}`t` of order one at {lean}`P`, the residue
$`\partial_P : K_2^M(K) \to K_1^M(K_P)` kills the class of the candidate. -/
theorem milnorResidue_toK2_eq_zero (c : SymbolCertificate k α) (P : Place k K) {t : Kˣ}
    (ht : P.ord (t : K) = 1) :
    P.valuation.milnorResidue t (by rwa [Place.ord_valuation]) (toK2 α) = 0 :=
  (milnorResidue_toK2_eq_zero_iff P ht α).2 (c.tame_eq_one_everywhere P)

end SymbolCertificate

end TauCeti
