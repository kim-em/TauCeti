/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Trace.Star
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient conjugation of Temperley–Lieb algebras

Over a commutative star ring $`R`, conjugating coefficients is a ring isomorphism
$`\kappa : \operatorname{TemperleyLieb}(R, \delta, n) \simeq_{+*} \operatorname{TemperleyLieb}(R, \operatorname{star}(\delta), n)`
that fixes every generator and is conjugate-linear,
$`\kappa(r \cdot x) = \operatorname{star}(r) \cdot \kappa(x)`. It exists for every loop parameter
$`\delta`, since conjugating the quadratic relation $`e(i) \cdot e(i) = \delta \cdot e(i)` gives
$`e(i) \cdot e(i) = \operatorname{star}(\delta) \cdot e(i)`, while the other two families of
relations have integer coefficients. For $`R = \mathbb{C}` it identifies the algebra at $`\delta`
with the algebra at the complex conjugate loop parameter. By contrast the analytic adjoint of
{name}`TauCeti.TemperleyLieb.instStarRing` stays on one algebra and therefore needs $`\delta` to be
self-adjoint; for self-adjoint $`\delta` the two commute
({forward (full := TauCeti.TemperleyLieb.conjEquivOfStarEq_star)}`conjEquivOfStarEq_star`).

Coefficient conjugation is an involution
({forward (full := TauCeti.TemperleyLieb.conjEquivOfStarEq_apply_self)}`conjEquivOfStarEq_apply_self`),
it is the only conjugate-linear ring map fixing the generators
({forward (full := TauCeti.TemperleyLieb.eq_conjEquivOfStarEq_of_map_e)}`eq_conjEquivOfStarEq_of_map_e`),
it commutes with adding a straight strand
({forward (full := TauCeti.TemperleyLieb.conjEquivOfStarEq_strandIncl)}`conjEquivOfStarEq_strandIncl`),
it conjugates the augmentation
({forward (full := TauCeti.TemperleyLieb.aug_conjEquivOfStarEq)}`aug_conjEquivOfStarEq`), and it
carries Jones–Wenzl projections to Jones–Wenzl projections
({forward (full := TauCeti.TemperleyLieb.conjEquivOfStarEq_jonesWenzl)}`conjEquivOfStarEq_jonesWenzl`).
By uniqueness of Markov traces ({name}`TauCeti.TemperleyLieb.IsMarkovTrace.unique`), the Markov
trace at $`\operatorname{star}(\delta)` evaluated on $`\kappa x` is the conjugate of the Markov
trace at $`\delta` evaluated on $`x`
({forward}`TauCeti.TemperleyLieb.IsMarkovTrace.map_conjEquivOfStarEq`). Consequently $`\kappa`
matches the trace radicals
({forward}`TauCeti.TemperleyLieb.IsMarkovTrace.comap_traceRadical_conjEquivOfStarEq`) and induces
ring isomorphisms of the trace-radical quotients
({forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientConjEquivOfStarEq`), compatible with the
strand inclusions and conjugating the quotient traces.

To avoid transporting types along $`\operatorname{star}(\operatorname{star}(\delta)) = \delta`, or
along $`\operatorname{star}(\delta) = \delta` for a real loop parameter, the construction takes any
$`\delta'` with $`\operatorname{star}(\delta) = \delta'`
({forward}`TauCeti.TemperleyLieb.conjEquivOfStarEq`); its inverse is definitionally the same
construction with $`\delta` and $`\delta'` exchanged
({forward (full := TauCeti.TemperleyLieb.conjEquivOfStarEq_symm)}`conjEquivOfStarEq_symm`). The
construction is the coefficient change {name}`TauCeti.TemperleyLieb.mapRingHom` along
$`\operatorname{starRingEnd}(R)`, and the structure of this file (two loop parameters, a
definitional inverse, the transfer of Markov traces through
{name}`TauCeti.TemperleyLieb.IsMarkovTrace.unique` and the induced trace-radical quotient
isomorphisms) follows the sign isomorphism
{name (scope := "TauCeti.Algebra.TemperleyLieb.Sign")}`TauCeti.TemperleyLieb.signEquivOfAddEqZero`.

## Main definitions

* {forward}`TauCeti.TemperleyLieb.conjEquivOfStarEq`: the conjugate-linear ring isomorphism
  $`\operatorname{TemperleyLieb}(R, \delta, n) \simeq_{+*} \operatorname{TemperleyLieb}(R, \delta', n)`
  fixing every generator, when $`\operatorname{star}(\delta) = \delta'`.
* {forward}`TauCeti.TemperleyLieb.conjTraceOfStarEq`: the conjugate transport of trace families at
  $`\delta'` to trace families at $`\delta`,
  $`x \mapsto \operatorname{star}(\operatorname{tr}'(n, \kappa(x)))`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.quotientConjEquivOfStarEq`: the induced ring
  isomorphism of the trace-radical quotients.

## Main results

* {forward}`TauCeti.TemperleyLieb.conjEquivOfStarEq_e`,
  {forward}`TauCeti.TemperleyLieb.conjEquivOfStarEq_smul`: $`\kappa` fixes the generators and is
  conjugate-linear.
* {forward}`TauCeti.TemperleyLieb.conjEquivOfStarEq_apply_self`: $`\kappa` is involutive.
* {forward}`TauCeti.TemperleyLieb.eq_conjEquivOfStarEq_of_map_e`: uniqueness of $`\kappa`.
* {forward}`TauCeti.TemperleyLieb.conjEquivOfStarEq_strandIncl`,
  {forward}`TauCeti.TemperleyLieb.aug_conjEquivOfStarEq`,
  {forward}`TauCeti.TemperleyLieb.conjEquivOfStarEq_jonesWenzl`,
  {forward}`TauCeti.TemperleyLieb.conjEquivOfStarEq_star`: compatibility with the strand inclusion,
  the augmentation, the Jones–Wenzl projections and, for self-adjoint loop parameters, the analytic
  adjoint.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.conjTraceOfStarEq`: the conjugate transport of a
  Markov trace family is a Markov trace family.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.map_conjEquivOfStarEq`,
  {forward}`TauCeti.TemperleyLieb.markovTrace_conjEquivOfStarEq`:
  $`tr'(n, \kappa(x)) = \operatorname{star}(tr(n, x))`.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.traceSesqForm_conjEquivOfStarEq`: for a self-adjoint
  loop parameter, $`\kappa` conjugates the Hermitian trace form.
* {forward}`TauCeti.TemperleyLieb.IsMarkovTrace.comap_traceRadical_conjEquivOfStarEq`: $`\kappa`
  matches the trace radicals.

## References

* D. Penneys, _Unitary Quantum Symmetries Lite_, Chapter 4, for the adjoint and the Hermitian
  form of the Temperley–Lieb algebras.
-/

public section

namespace TauCeti.TemperleyLieb

section Algebra

variable {R : Type*} [CommSemiring R] [StarRing R] {δ δ' : R} {n : ℕ}

/-- *Coefficient conjugation* of Temperley–Lieb algebras: when {lean}`star δ = δ'`, the ring
isomorphism {lean}`TemperleyLieb R δ n ≃+* TemperleyLieb R δ' n` fixing every generator and
conjugating scalars ({forward}`conjEquivOfStarEq_smul`). It is the coefficient change
{name}`TauCeti.TemperleyLieb.mapRingHom` along {lean}`starRingEnd R`, with inverse the coefficient
change in the other direction. Taking {lean}`δ' = star δ` and {forward_lean}`h = rfl` gives the
isomorphism with the algebra at the conjugate loop parameter. -/
def conjEquivOfStarEq (h : star δ = δ') (n : ℕ) :
    TemperleyLieb R δ n ≃+* TemperleyLieb R δ' n :=
  have h' : star δ' = δ := star_eq_iff_star_eq.mp h
  RingEquiv.ofRingHom (mapRingHom n (starRingEnd R) h) (mapRingHom n (starRingEnd R) h')
    (RingHom.ext fun _ ↦ by simp) (RingHom.ext fun _ ↦ by simp)

/-- Coefficient conjugation is the coefficient change along {lean}`starRingEnd R`. -/
theorem conjEquivOfStarEq_apply (h : star δ = δ') (x : TemperleyLieb R δ n) :
    conjEquivOfStarEq h n x = mapRingHom n (starRingEnd R) h x :=
  (rfl)

/-- Coefficient conjugation fixes every generator. -/
@[simp]
theorem conjEquivOfStarEq_e (h : star δ = δ') (i : Fin (n - 1)) :
    conjEquivOfStarEq h n (e δ i) = e δ' i :=
  mapRingHom_e _ h i

/-- Coefficient conjugation conjugates the scalars $`\operatorname{algebraMap}(R, \_, r)`. -/
@[simp]
theorem conjEquivOfStarEq_algebraMap (h : star δ = δ') (r : R) :
    conjEquivOfStarEq h n (algebraMap R (TemperleyLieb R δ n) r) =
      algebraMap R (TemperleyLieb R δ' n) (star r) :=
  mapRingHom_algebraMap _ h r

/-- Coefficient conjugation is conjugate-linear. -/
@[simp]
theorem conjEquivOfStarEq_smul (h : star δ = δ') (r : R) (x : TemperleyLieb R δ n) :
    conjEquivOfStarEq h n (r • x) = star r • conjEquivOfStarEq h n x :=
  mapRingHom_smul _ h r x

/-- The inverse of coefficient conjugation is coefficient conjugation in the other direction. -/
@[simp]
theorem conjEquivOfStarEq_symm (h : star δ = δ') (n : ℕ) :
    (conjEquivOfStarEq h n).symm = conjEquivOfStarEq (star_eq_iff_star_eq.mp h) n :=
  (rfl)

/-- Coefficient conjugation is involutive. -/
@[simp]
theorem conjEquivOfStarEq_apply_self (h : star δ = δ') (h' : star δ' = δ)
    (x : TemperleyLieb R δ n) :
    conjEquivOfStarEq h' n (conjEquivOfStarEq h n x) = x :=
  (conjEquivOfStarEq h n).symm_apply_apply x

/-- Coefficient conjugation is the unique conjugate-linear ring homomorphism
{lean}`TemperleyLieb R δ n →+* TemperleyLieb R δ' n` fixing every generator. -/
theorem eq_conjEquivOfStarEq_of_map_e (h : star δ = δ')
    {f : TemperleyLieb R δ n →+* TemperleyLieb R δ' n}
    (hsmul : ∀ (r : R) x, f (r • x) = star r • f x) (he : ∀ i, f (e δ i) = e δ' i) :
    f = (conjEquivOfStarEq h n : TemperleyLieb R δ n →+* TemperleyLieb R δ' n) :=
  eq_mapRingHom_of_map_e _ h hsmul he

/-- Coefficient conjugation commutes with adding a straight strand. -/
@[simp]
theorem conjEquivOfStarEq_strandIncl (h : star δ = δ') (x : TemperleyLieb R δ (n + 1)) :
    conjEquivOfStarEq h (n + 2) (strandIncl x) = strandIncl (conjEquivOfStarEq h (n + 1) x) :=
  mapRingHom_strandIncl _ h x

/-- Coefficient conjugation commutes with {name}`strandInclAll` at every level $`n \ge 0`. -/
@[simp]
theorem conjEquivOfStarEq_strandInclAll (h : star δ = δ') (n : ℕ) (x : TemperleyLieb R δ n) :
    conjEquivOfStarEq h (n + 1) (strandInclAll n x) =
      strandInclAll n (conjEquivOfStarEq h n x) :=
  mapRingHom_strandInclAll _ h n x

/-- Coefficient conjugation conjugates the augmentation. -/
@[simp]
theorem aug_conjEquivOfStarEq (h : star δ = δ') (x : TemperleyLieb R δ n) :
    aug (conjEquivOfStarEq h n x) = star (aug x) :=
  aug_mapRingHom _ h x

/-- On at most one strand, where both algebras are identified with {lean}`R`, coefficient
conjugation is the star of {lean}`R`. -/
theorem algEquivOfLeOne_conjEquivOfStarEq (h : star δ = δ') (hn : n ≤ 1)
    (x : TemperleyLieb R δ n) :
    algEquivOfLeOne δ' hn (conjEquivOfStarEq h n x) = star (algEquivOfLeOne δ hn x) :=
  algEquivOfLeOne_mapRingHom _ h hn x

/-- Coefficient conjugation conjugates both coefficients of a Kauffman crossing. -/
theorem conjEquivOfStarEq_crossing (h : star δ = δ') (α β : R) (i : Fin (n - 1)) :
    conjEquivOfStarEq h n (crossing δ α β i) = crossing δ' (star α) (star β) i :=
  mapRingHom_crossing _ h α β i

end Algebra

section JonesWenzl

variable {R : Type*} [CommRing R] [StarRing R] {δ δ' : R}

/-- Coefficient conjugation carries the Jones–Wenzl projection at {lean}`δ` to the Jones–Wenzl
projection at {lean}`δ'`, with no invertibility assumption on the quantum integers. -/
@[simp]
theorem conjEquivOfStarEq_jonesWenzl (h : star δ = δ') :
    ∀ n : ℕ, conjEquivOfStarEq h n (jonesWenzl δ n) = jonesWenzl δ' n :=
  have : IsLocalHom (starRingEnd R) := ⟨fun _ ha ↦ isUnit_star.mp ha⟩
  mapRingHom_jonesWenzl _ h

end JonesWenzl

section Star

variable {R : Type*} [CommSemiring R] [StarRing R] {δ δ' : R}
  [Fact (IsSelfAdjoint δ)] [Fact (IsSelfAdjoint δ')]

/-- For self-adjoint loop parameters, coefficient conjugation commutes with the analytic
adjoint. -/
@[simp]
theorem conjEquivOfStarEq_star (h : star δ = δ') {n : ℕ} (x : TemperleyLieb R δ n) :
    conjEquivOfStarEq h n (star x) = star (conjEquivOfStarEq h n x) := by
  have hext : (RingHom.op (conjEquivOfStarEq h n : TemperleyLieb R δ n →+* _)).comp
      (starRingEquiv : TemperleyLieb R δ n ≃+* _).toRingHom =
      (starRingEquiv : TemperleyLieb R δ' n ≃+* _).toRingHom.comp (conjEquivOfStarEq h n) :=
    ringHom_ext (fun r ↦ by simp [← algebraMap_star_comm]) fun i ↦ by simp
  exact congrArg MulOpposite.unop (RingHom.congr_fun hext x)

end Star

section ConjTrace

variable {R : Type*} [CommSemiring R] [StarRing R] {δ δ' : R}

/-- The *conjugate transport of trace families* along coefficient conjugation, when
{lean}`star δ = δ'`: it sends a family {lean}`tr'` at {lean}`δ'` to
$`n \mapsto (x \mapsto \operatorname{star}(\operatorname{tr}'(n, \kappa(x))))`, where $`\kappa` is
{lean}`conjEquivOfStarEq h n`. It carries Markov traces to Markov traces
({forward}`IsMarkovTrace.conjTraceOfStarEq`). -/
def conjTraceOfStarEq (h : star δ = δ') (tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R) (n : ℕ) :
    TemperleyLieb R δ n →ₗ[R] R where
  toFun x := star (tr' n (conjEquivOfStarEq h n x))
  map_add' x y := by simp only [map_add, star_add]
  map_smul' r x := by simp [star_mul']

/-- Evaluation of the conjugate transport of a trace family. -/
@[simp]
theorem conjTraceOfStarEq_apply (h : star δ = δ') (tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R)
    {n : ℕ} (x : TemperleyLieb R δ n) :
    conjTraceOfStarEq h tr' n x = star (tr' n (conjEquivOfStarEq h n x)) :=
  (rfl)

end ConjTrace

namespace IsMarkovTrace

section Trace

variable {R : Type*} [CommSemiring R] [StarRing R] {δ δ' : R}
  {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} {tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R}

/-- The conjugate transport {name}`conjTraceOfStarEq` of a Markov trace family at {lean}`δ'` is a
Markov trace family at {lean}`δ`. -/
theorem conjTraceOfStarEq (htr' : IsMarkovTrace R δ' tr') (h : star δ = δ') :
    IsMarkovTrace R δ (TemperleyLieb.conjTraceOfStarEq h tr') := by
  have h' : star δ' = δ := star_eq_iff_star_eq.mp h
  constructor
  · intro n
    simp [htr'.map_one, h']
  · intro n x y
    simp [htr'.map_mul_comm n (conjEquivOfStarEq h n x)]
  · intro n x
    simp [htr'.map_strandIncl, h']
  · intro n x
    simp [htr'.map_strandIncl_mul_e_last]

/-- *Conjugation of Markov traces.* For Markov traces {lean}`tr` at {lean}`δ` and {lean}`tr'` at
{lean}`δ' = star δ`, the trace at {lean}`δ'` of the coefficient conjugate of {lean}`x` is the
conjugate of the trace of {lean}`x`. -/
theorem map_conjEquivOfStarEq (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R δ' tr')
    (h : star δ = δ') {n : ℕ} (x : TemperleyLieb R δ n) :
    tr' n (conjEquivOfStarEq h n x) = star (tr n x) := by
  have heq := LinearMap.congr_fun (congrFun ((htr'.conjTraceOfStarEq h).unique htr) n) x
  rw [conjTraceOfStarEq_apply] at heq
  rw [← heq, star_star]

end Trace

section Star

variable {R : Type*} [CommSemiring R] [StarRing R] {δ δ' : R}
  [Fact (IsSelfAdjoint δ)] [Fact (IsSelfAdjoint δ')]
  {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} {tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R}

/-- For self-adjoint loop parameters, coefficient conjugation conjugates the Hermitian trace
form. -/
theorem traceSesqForm_conjEquivOfStarEq (htr : IsMarkovTrace R δ tr)
    (htr' : IsMarkovTrace R δ' tr') (h : star δ = δ') {n : ℕ} (x y : TemperleyLieb R δ n) :
    (tr' n).traceSesqForm (conjEquivOfStarEq h n x) (conjEquivOfStarEq h n y) =
      star ((tr n).traceSesqForm x y) := by
  simp only [LinearMap.traceSesqForm_apply, ← conjEquivOfStarEq_star, ← map_mul,
    htr.map_conjEquivOfStarEq htr']

end Star

section Radical

variable {R : Type*} [CommRing R] [StarRing R] {δ δ' : R}
  {tr : ∀ n : ℕ, TemperleyLieb R δ n →ₗ[R] R} {tr' : ∀ n : ℕ, TemperleyLieb R δ' n →ₗ[R] R}
  (htr : IsMarkovTrace R δ tr) (htr' : IsMarkovTrace R δ' tr') (h : star δ = δ')

/-- Coefficient conjugation preserves and reflects membership in the trace radical. -/
theorem conjEquivOfStarEq_mem_traceRadical_iff {n : ℕ} (x : TemperleyLieb R δ n) :
    conjEquivOfStarEq h n x ∈ htr'.traceRadical n ↔ x ∈ htr.traceRadical n := by
  simp only [mem_traceRadical_iff]
  rw [(conjEquivOfStarEq h n).surjective.forall]
  simp [← map_mul, htr.map_conjEquivOfStarEq htr']

/-- Pulling back the trace radical at {lean}`δ'` along coefficient conjugation gives the trace
radical at {lean}`δ`. -/
theorem comap_traceRadical_conjEquivOfStarEq (n : ℕ) :
    Ideal.comap (conjEquivOfStarEq h n : TemperleyLieb R δ n →+* TemperleyLieb R δ' n)
      (htr'.traceRadical n) = htr.traceRadical n :=
  Ideal.ext fun x ↦ htr.conjEquivOfStarEq_mem_traceRadical_iff htr' h x

/-- Mapping the trace radical at {lean}`δ` forward along coefficient conjugation gives the trace
radical at {lean}`δ'`. -/
theorem map_traceRadical_conjEquivOfStarEq (n : ℕ) :
    Ideal.map (conjEquivOfStarEq h n : TemperleyLieb R δ n →+* TemperleyLieb R δ' n)
      (htr.traceRadical n) = htr'.traceRadical n := by
  rw [← htr.comap_traceRadical_conjEquivOfStarEq htr' h n,
    Ideal.map_comap_of_surjective
      (conjEquivOfStarEq h n : TemperleyLieb R δ n →+* TemperleyLieb R δ' n)
      (conjEquivOfStarEq h n).surjective]

/-- The ring isomorphism between the trace-radical quotients at {lean}`δ` and {lean}`δ' = star δ`
induced by coefficient conjugation. -/
def quotientConjEquivOfStarEq (n : ℕ) : htr.Quotient n ≃+* htr'.Quotient n :=
  Ideal.quotientEquiv _ _ (conjEquivOfStarEq h n)
    (htr.map_traceRadical_conjEquivOfStarEq htr' h n).symm

/-- {name}`quotientConjEquivOfStarEq` acts on quotient classes by conjugating representatives. -/
@[simp]
theorem quotientConjEquivOfStarEq_mk (n : ℕ) (x : TemperleyLieb R δ n) :
    htr.quotientConjEquivOfStarEq htr' h n (Ideal.Quotient.mk (htr.traceRadical n) x) =
      Ideal.Quotient.mk (htr'.traceRadical n) (conjEquivOfStarEq h n x) :=
  Ideal.quotientEquiv_mk _ _ _ _ x

/-- The inverse of {name}`quotientConjEquivOfStarEq` is coefficient conjugation of the quotients in
the other direction. -/
@[simp]
theorem quotientConjEquivOfStarEq_symm (n : ℕ) :
    (htr.quotientConjEquivOfStarEq htr' h n).symm =
      htr'.quotientConjEquivOfStarEq htr (star_eq_iff_star_eq.mp h) n := by
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingEquiv.symm_apply_eq, quotientConjEquivOfStarEq_mk, quotientConjEquivOfStarEq_mk,
    conjEquivOfStarEq_apply_self]

/-- Coefficient conjugation of the trace-radical quotients commutes with the strand maps
{name}`quotientStrandIncl`. -/
@[simp]
theorem quotientConjEquivOfStarEq_quotientStrandIncl (n : ℕ) (x : htr.Quotient n) :
    htr.quotientConjEquivOfStarEq htr' h (n + 1) (htr.quotientStrandIncl n x) =
      htr'.quotientStrandIncl n (htr.quotientConjEquivOfStarEq htr' h n x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp

/-- On the trace-radical quotients, coefficient conjugation conjugates
{name (full := LinearMap.quotientTrace)}`quotientTrace`. -/
@[simp]
theorem quotientTrace_quotientConjEquivOfStarEq (n : ℕ) (x : htr.Quotient n) :
    (tr' n).quotientTrace (htr'.map_mul_comm n) (htr.quotientConjEquivOfStarEq htr' h n x) =
      star ((tr n).quotientTrace (htr.map_mul_comm n) x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [htr.map_conjEquivOfStarEq htr']

end Radical

end IsMarkovTrace

section MarkovTrace

variable {R : Type*} [CommRing R] [StarRing R] {δ δ' : R}

/-- *Conjugation of the spin-model Markov trace*: for $`\delta = -(q + q^{-1})` and
$`\delta' = -(q' + q'^{-1}) = \operatorname{star}(\delta)`, the trace at {lean}`δ'` of the
coefficient conjugate of {lean}`x` is the conjugate of the trace of {lean}`x`. -/
theorem markovTrace_conjEquivOfStarEq (q q' : Rˣ) (hq : δ = -((q : R) + ((q⁻¹ : Rˣ) : R)))
    (hq' : δ' = -((q' : R) + ((q'⁻¹ : Rˣ) : R))) (h : star δ = δ') {n : ℕ}
    (x : TemperleyLieb R δ n) :
    markovTrace q' hq' (conjEquivOfStarEq h n x) = star (markovTrace q hq x) :=
  (isMarkovTrace_markovTrace q hq).map_conjEquivOfStarEq (isMarkovTrace_markovTrace q' hq') h x

end MarkovTrace

end TauCeti.TemperleyLieb
