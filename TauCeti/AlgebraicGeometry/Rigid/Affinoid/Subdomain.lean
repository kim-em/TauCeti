/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Presheaf
public import TauCeti.RingTheory.Affinoid.Subdomain.Laurent
public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basic

import TauCeti.RingTheory.Affinoid.QuotientNorm
import scripts.DocRoles

set_option doc.verso true

/-!
# Idempotent, rational, and Laurent affinoid subdomains

This file wraps the algebraic idempotent, rational-domain, and Laurent-domain representation
theorems as constructors of {name}`TauCeti.AffinoidSubdomain`, requiring only algebraic affinoidness
(with no chosen norm on the ambient algebra):

* {forward}`TauCeti.AffinoidSubdomain.ofIsIdempotentElem`: clopen Zariski domains $`D(e)` for
  idempotents $`e \in A` (over any complete ultrametric field $`K`). The lemma
  {forward (full := TauCeti.AffinoidSubdomain.isClopen_ofIsIdempotentElem)}`isClopen_ofIsIdempotentElem`
  gives Zariski clopenness, and
  {forward (full := TauCeti.AffinoidSubdomain.coe_ofIsIdempotentElem_one_sub_eq_compl)}`coe_ofIsIdempotentElem_one_sub_eq_compl`
  identifies the complement with $`D(1 - e)`.
* {forward}`TauCeti.AffinoidSubdomain.rational`: rational domains $`R(f/g)` when
  $`(g, f_1, \ldots, f_m) = \top`.
* {forward}`TauCeti.AffinoidSubdomain.laurent`: Laurent domains $`L(f, g^{-1})`.
* {forward}`TauCeti.AffinoidSubdomain.eqOne`: unit-sphere loci
  $`\{x \in \operatorname{Sp} A : |f(x)| = 1\}`.
* {forward}`TauCeti.AffinoidSubdomain.closedSublevelPow`: closed rational sublevel domains
  $`R(f^n / \varpi) = \{x \in \operatorname{Sp} A : |f(x)|^n \le \|\varpi\|\}` for $`\varpi \ne 0`.
* {forward}`TauCeti.AffinoidSubdomain.closedSuperlevel`: closed rational superlevel domains
  $`R(\varpi / f) = \{x \in \operatorname{Sp} A : \|\varpi\| \le |f(x)|\}` for $`\varpi \ne 0`,
  complementary to the sublevel domains with $`n = 1` up to their common level set.

## References

* {cite "bosch-guntzer-remmert"}[Bosch, Güntzer, Remmert, _Non-Archimedean Analysis_], §§7.2.2 and
  7.2.3.
-/

public section

namespace TauCeti.AffinoidSubdomain

universe u

section Idempotent

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]

/-- The clopen affinoid subdomain $`D(e)` associated to an idempotent $`e \in A`. -/
def ofIsIdempotentElem (hA : IsAffinoidAlgebra K A) {e : A}
    (he : IsIdempotentElem e) : AffinoidSubdomain K A :=
  ofMap (IsAffinoidSubdomainMap.quotient_one_sub_of_isIdempotentElem hA he)

@[simp]
theorem coe_ofIsIdempotentElem (hA : IsAffinoidAlgebra K A) {e : A}
    (he : IsIdempotentElem e) :
    (ofIsIdempotentElem hA he : Set (MaximalSpectrum A)) =
      MaximalSpectrum.basicOpen e :=
  coe_ofMap _

/-- The underlying set of the idempotent affinoid subdomain $`D(e)` is Zariski clopen. -/
theorem isClopen_ofIsIdempotentElem (hA : IsAffinoidAlgebra K A) {e : A}
    (he : IsIdempotentElem e) :
    IsClopen (ofIsIdempotentElem hA he : Set (MaximalSpectrum A)) := by
  rw [coe_ofIsIdempotentElem]
  exact MaximalSpectrum.isClopen_basicOpen_of_isIdempotentElem he

/-- The underlying set of $`D(1 - e)` is the complement of $`D(e)` for idempotent {lean}`e`. -/
theorem coe_ofIsIdempotentElem_one_sub_eq_compl (hA : IsAffinoidAlgebra K A) {e : A}
    (he : IsIdempotentElem e) :
    (ofIsIdempotentElem hA he.one_sub : Set (MaximalSpectrum A)) =
      (ofIsIdempotentElem hA he : Set (MaximalSpectrum A))ᶜ := by
  simpa only [coe_ofIsIdempotentElem] using MaximalSpectrum.coe_basicOpen_one_sub he

end Idempotent

section RationalLaurent

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type u} [CommRing A] [Algebra K A]

/-- Any rational domain $`R(f/g)` with {lean}`Ideal.span (insert g (Set.range f)) = ⊤` is an
affinoid subdomain of $`\operatorname{Sp} A`, with no chosen norm on {lean}`A`. -/
noncomputable def rational (hA : IsAffinoidAlgebra K A) {m : ℕ} {g : A} {f : Fin m → A}
    (h : Ideal.span (insert g (Set.range f)) = ⊤) : AffinoidSubdomain K A :=
  let _ := hA.residueNormedCommRing; let _ := hA.residueNormedAlgebra
  have := hA.isUltrametricDist_residueNormedCommRing; have := hA.completeSpace_residueNormedCommRing
  ofMap (RationalFraction.isAffinoidSubdomainMap hA h)

@[simp]
theorem coe_rational (hA : IsAffinoidAlgebra K A) {m : ℕ} {g : A} {f : Fin m → A}
    (h : Ideal.span (insert g (Set.range f)) = ⊤) :
    (rational hA h : Set (MaximalSpectrum A)) = rationalDomain K g f := by
  let _ := hA.residueNormedCommRing; let _ := hA.residueNormedAlgebra
  have := hA.isUltrametricDist_residueNormedCommRing; have := hA.completeSpace_residueNormedCommRing
  exact coe_ofMap _

/-- Any Laurent domain $`L(f, g^{-1})` is an affinoid subdomain of $`\operatorname{Sp} A`, with no
chosen norm on {lean}`A`. -/
noncomputable def laurent (hA : IsAffinoidAlgebra K A) {r s : ℕ} (f : Fin r → A)
    (g : Fin s → A) : AffinoidSubdomain K A :=
  let _ := hA.residueNormedCommRing; let _ := hA.residueNormedAlgebra
  have := hA.isUltrametricDist_residueNormedCommRing; have := hA.completeSpace_residueNormedCommRing
  ofMap (LaurentFraction.isAffinoidSubdomainMap hA (f := f) (g := g))

@[simp]
theorem coe_laurent (hA : IsAffinoidAlgebra K A) {r s : ℕ} (f : Fin r → A) (g : Fin s → A) :
    (laurent hA f g : Set (MaximalSpectrum A)) = laurentDomain K f g := by
  let _ := hA.residueNormedCommRing; let _ := hA.residueNormedAlgebra
  have := hA.isUltrametricDist_residueNormedCommRing; have := hA.completeSpace_residueNormedCommRing
  exact coe_ofMap _

/-- The unit-sphere locus $`\{x \in \operatorname{Sp} A : |f(x)| = 1\}` as the Laurent subdomain
$`L(f, f^{-1})`. -/
noncomputable def eqOne (hA : IsAffinoidAlgebra K A) (f : A) : AffinoidSubdomain K A :=
  laurent hA (fun _ : Fin 1 ↦ f) (fun _ : Fin 1 ↦ f)

@[simp]
theorem coe_eqOne (hA : IsAffinoidAlgebra K A) (f : A) :
    (eqOne hA f : Set (MaximalSpectrum A)) = {x | pointNorm K x f = 1} := by
  ext x; simp [eqOne, le_antisymm_iff]

/-- The closed rational sublevel subdomain
$`R(f^n / \varpi) = \{x \in \operatorname{Sp} A : |f(x)|^n \le \|\varpi\|\}` for $`\varpi \ne 0`. -/
noncomputable def closedSublevelPow (hA : IsAffinoidAlgebra K A) (f : A) {ϖ : K} (hϖ : ϖ ≠ 0)
    (n : ℕ) : AffinoidSubdomain K A :=
  rational hA (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _))
    ((Ne.isUnit hϖ).map (algebraMap K A)) :
    Ideal.span (insert (algebraMap K A ϖ) (Set.range (fun _ : Fin 1 ↦ f ^ n))) = ⊤)

@[simp]
theorem coe_closedSublevelPow (hA : IsAffinoidAlgebra K A) (f : A) {ϖ : K} (hϖ : ϖ ≠ 0) (n : ℕ) :
    (closedSublevelPow hA f hϖ n : Set (MaximalSpectrum A)) =
      {x | pointNorm K x f ^ n ≤ ‖ϖ‖} := by
  ext x; simp [closedSublevelPow, hϖ, x.pointNorm_pow]

/-- The closed rational superlevel subdomain $`R(\varpi / f)` for a nonzero scalar {lean}`ϖ`. -/
noncomputable def closedSuperlevel (hA : IsAffinoidAlgebra K A) (f : A) {ϖ : K} (hϖ : ϖ ≠ 0) :
    AffinoidSubdomain K A :=
  rational hA (g := f) (f := fun _ : Fin 1 ↦ algebraMap K A ϖ)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨0, rfl⟩))
      ((Ne.isUnit hϖ).map (algebraMap K A)))

/-- The carrier of {lean}`closedSuperlevel hA f hϖ` is the rational domain $`R(\varpi / f)`. -/
theorem coe_closedSuperlevel_eq_rationalDomain (hA : IsAffinoidAlgebra K A) (f : A) {ϖ : K}
    (hϖ : ϖ ≠ 0) :
    (closedSuperlevel hA f hϖ : Set (MaximalSpectrum A)) =
      rationalDomain K f (fun _ : Fin 1 ↦ algebraMap K A ϖ) := by
  rw [closedSuperlevel, coe_rational]

/-- The carrier of {lean}`closedSuperlevel hA f hϖ` is the locus where $`\|\varpi\| \le |f(x)|`. -/
@[simp]
theorem coe_closedSuperlevel (hA : IsAffinoidAlgebra K A) (f : A) {ϖ : K} (hϖ : ϖ ≠ 0) :
    (closedSuperlevel hA f hϖ : Set (MaximalSpectrum A)) = {x | ‖ϖ‖ ≤ pointNorm K x f} := by
  rw [coe_closedSuperlevel_eq_rationalDomain]
  ext x
  simp only [mem_rationalDomain, pointNorm_algebraMap, forall_const, Set.mem_ofPred_eq]
  exact ⟨And.right, fun hx ↦ ⟨ne_of_gt ((norm_pos_iff.mpr hϖ).trans_le hx), hx⟩⟩

/-- The rational sublevel and superlevel domains at the same nonzero radius cover
$`\operatorname{Sp} A`. -/
theorem closedSublevelPow_one_union_closedSuperlevel (hA : IsAffinoidAlgebra K A) (f : A)
    {ϖ : K} (hϖ : ϖ ≠ 0) :
    (closedSublevelPow hA f hϖ 1 : Set (MaximalSpectrum A)) ∪
      (closedSuperlevel hA f hϖ : Set (MaximalSpectrum A)) = Set.univ := by
  rw [coe_closedSublevelPow, coe_closedSuperlevel]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, pow_one, Set.mem_univ, iff_true]
  exact le_total _ _

/-- The rational sublevel and superlevel domains at the same nonzero radius meet on the level set
$`|f(x)| = \|\varpi\|`. -/
theorem closedSublevelPow_one_inter_closedSuperlevel (hA : IsAffinoidAlgebra K A) (f : A)
    {ϖ : K} (hϖ : ϖ ≠ 0) :
    (closedSublevelPow hA f hϖ 1 : Set (MaximalSpectrum A)) ∩
      (closedSuperlevel hA f hϖ : Set (MaximalSpectrum A)) =
      {x | pointNorm K x f = ‖ϖ‖} := by
  rw [coe_closedSublevelPow, coe_closedSuperlevel]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, pow_one, le_antisymm_iff]

end RationalLaurent

end TauCeti.AffinoidSubdomain
