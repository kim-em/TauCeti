/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Frobenius
public import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import scripts.DocRoles

set_option doc.verso true

/-!
# Frobenius actions on multiquadratic generators

Let $`K = \mathbb{Q}(\sqrt{d}_1, \ldots, \sqrt{d}_n)` be a number field generated over $`\mathbb{Q}`
by square roots $`r(i)` of integers $`d(i)`, and let $`p` be an odd prime dividing none of the
$`d(i)`. The splitting law comes in two forms: $`p` splits completely iff every $`d(i)` is a
quadratic residue mod $`p`
({name (scope := "TauCeti.NumberTheory.Multiquadratic.MultiquadraticSplitting")}`NumberField.ncard_primesOver_multiquadratic_iff`),
and, more precisely, the Frobenius at $`p` acts on the generators by the Legendre symbols. This file
supplies the second, finer form. An arithmetic Frobenius exists at every prime $`Q` of
$`\mathcal{O} K` above $`p` and acts on each generator by the corresponding symbol,

$`\sigma(r(i)) = \operatorname{legendreSym}(p, d(i)) \cdot r(i)`

({forward}`NumberField.exists_isArithFrobAt_multiquadratic`), and the Frobenius is trivial iff every
symbol is $`1`
({forward (full := NumberField.isArithFrobAt_multiquadratic_eq_one_iff)}`isArithFrobAt_multiquadratic_eq_one_iff`).

The sign-vector statement — the Frobenius equals $`((d_1/p), \ldots, (d_n/p))` under the
identification $`\operatorname{Gal} \cong (\mathbb{Z}/2)^n` — is then proved for the multiquadratic
field taken as the intermediate field
$`M = \mathbb{Q}(\sqrt{d_i} : i) = \operatorname{adjoin}(\mathbb{Q}, \operatorname{range}(\mathrm{root}))`
itself, where {name}`TauCeti.Multiquadratic.galoisGroupEquiv` lives (its automorphisms are of $`M`,
not of an abstract $`K`). For a Frobenius $`\sigma` on $`M` at a prime over $`p`,
{forward}`NumberField.signPattern_frobenius` gives each coordinate
$`\operatorname{signPattern}(\mathrm{root}, \sigma, i) = \text{if } \operatorname{legendreSym}(p, d(i)) = 1 \text{ then } 0 \text{ else } 1`,
and {forward}`NumberField.galoisGroupEquiv_frobenius` packages this as
$`\operatorname{galoisGroupEquiv}(\sigma) = ((d_1/p), \ldots, (d_n/p))`.

## Main results

* {forward}`NumberField.exists_isArithFrobAt_multiquadratic`: at every prime $`Q` over $`p` there is
  a Frobenius, and it sends each generator $`r(i)` to
  $`\operatorname{legendreSym}(p, d(i)) \cdot r(i)`.
* {forward}`NumberField.isArithFrobAt_multiquadratic_eq_one_iff`: a Frobenius at $`Q` is the
  identity iff every $`d(i)` is a quadratic residue mod $`p`.
* {forward}`NumberField.signPattern_frobenius` and
  {forward}`NumberField.galoisGroupEquiv_frobenius`: the Frobenius sign pattern on the
  multiquadratic field is the Legendre vector $`((d_1/p), \ldots, (d_n/p))` under
  $`\operatorname{Gal} \cong (\mathbb{Z}/2)^n`.
* {forward}`TauCeti.Multiquadratic.isArithFrobAt_eq_one_iff_mod_eight`: for radicands $`1` modulo
  $`4`, Frobenius at $`2` is trivial exactly when all radicands are $`1` modulo $`8`.
* {forward}`TauCeti.Multiquadratic.signPattern_frobenius_two` and
  {forward}`TauCeti.Multiquadratic.galoisGroupEquiv_frobenius_two`: its coordinates are $`0` at
  radicands $`1` modulo $`8` and $`1` at radicands $`5` modulo $`8`.
-/

public section

open NumberField Ideal

open scoped NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
  {p : ℕ} [Fact p.Prime]

omit [NumberField K] in
/-- *A multiquadratic Frobenius is trivial iff every radicand is a residue.* Let
$`K = \mathbb{Q}(\sqrt{d}_1, \ldots, \sqrt{d}_n)` be generated over $`\mathbb{Q}` by the square
roots $`r(i)` of the integers $`d(i)`, let {lean}`p` be an odd prime with $`p \nmid d i` for all
$`i`, and let {lean}`σ` be an arithmetic Frobenius at an ideal {lean}`Q` of {lean}`𝓞 K` above
{lean}`p`. Then $`\sigma = 1` iff every $`d(i)` is a quadratic residue mod {lean}`p`. Combined with
the splitting law, this is the Frobenius-theoretic reading of complete splitting. -/
theorem isArithFrobAt_multiquadratic_eq_one_iff [CharZero K] (d : ι → ℤ) (r : ι → K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i)) (htop : IntermediateField.adjoin ℚ (Set.range r) = ⊤)
    (hodd : p ≠ 2) (hcop : ∀ i, ¬ (p : ℤ) ∣ d i) (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(p : ℤ)})]
    {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) :
    σ = 1 ↔ ∀ i, legendreSym p (d i) = 1 := by
  constructor
  · rintro rfl i
    exact (isArithFrobAt_apply_sqrt_eq_self_iff hodd (hcop i) (hr i) Q hσ).mp
      (AlgEquiv.one_apply (r i))
  · intro hqr
    refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
    rintro x ⟨i, rfl⟩
    exact (isArithFrobAt_apply_sqrt_eq_self_iff hodd (hcop i) (hr i) Q hσ).mpr (hqr i)

/-- *The Frobenius of a multiquadratic field acts on each generator by a Legendre symbol.* For a
Galois number field {lean}`K` with elements $`r(i)` satisfying $`r(i)^2 = d(i) \in \mathbb{Z}`, an
odd prime {lean}`p` with $`p \nmid d i` for all $`i`, and any prime {lean}`Q` of {lean}`𝓞 K` above
{lean}`p`, there is an arithmetic Frobenius $`\sigma \in \operatorname{Gal}(K/\mathbb{Q})` at
{lean}`Q`, and it sends each generator to the corresponding Legendre multiple:
$`\sigma(r(i)) = \operatorname{legendreSym}(p, d(i)) \cdot r(i)`. This is the generator-wise
Frobenius input of the multiquadratic splitting law; the sign-vector description under
{name (full := TauCeti.Multiquadratic.galoisGroupEquiv)}`galoisGroupEquiv` is not formed here (see
the module docstring). The {lean}`IsGalois ℚ K` hypothesis holds in particular when the $`r(i)`
generate {lean}`K` ({name}`TauCeti.Multiquadratic.isGalois` transported along
$`\operatorname{adjoin}(\mathbb{Q}) \ldots = \top`). -/
theorem exists_isArithFrobAt_multiquadratic [IsGalois ℚ K] (d : ι → ℤ) (r : ι → K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i)) (hodd : p ≠ 2) (hcop : ∀ i, ¬ (p : ℤ) ∣ d i)
    (Q : Ideal (𝓞 K)) [Q.IsPrime] [Q.LiesOver (span {(p : ℤ)})] :
    ∃ σ : K ≃ₐ[ℚ] K, IsArithFrobAt ℤ σ Q ∧
      ∀ i, σ (r i) = legendreSym p (d i) • r i := by
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (p := p) Q
  exact ⟨σ, hσ, fun i => isArithFrobAt_apply_sqrt hodd (hcop i) (hr i) Q hσ⟩

/-! ### The Frobenius as a sign vector under $`\operatorname{Gal} \cong (\mathbb{Z}/2)^n`

The {name (full := TauCeti.Multiquadratic.signPattern)}`signPattern` and
{name (full := TauCeti.Multiquadratic.galoisGroupEquiv)}`galoisGroupEquiv` API of
{module}`TauCeti.NumberTheory.Multiquadratic.Galois.Group` is stated for automorphisms of the
intermediate field $`M = \operatorname{adjoin}(\mathbb{Q}, \operatorname{range}(\mathrm{root}))`. To
state the Frobenius as a vector under $`\operatorname{Gal}(K/\mathbb{Q}) \cong (\mathbb{Z}/2)^n` we
take that intermediate field (a number field when $`L` is, {name}`NumberField.of_intermediateField`)
as the multiquadratic field itself, and compute the Frobenius sign pattern there. Only
characteristic zero of $`L` is used. -/

section SignVector

open TauCeti.Multiquadratic

variable {L : Type*} [Field L] [CharZero L] {root : ι → L} {d : ι → ℤ}

/-- The rational algebra structure on the multiquadratic intermediate field. -/
local instance algebraRatAdjoinRange :
    Algebra ℚ ↥(IntermediateField.adjoin ℚ (Set.range root)) :=
  (IntermediateField.adjoin ℚ (Set.range root)).algebra'

/-- The integer defining equation $`\mathrm{root}(i)^2 = d(i)` recast with base field $`\mathbb{Q}`.
Only characteristic zero is needed (for the $`\mathbb{Z} \to \mathbb{Q} \to L` scalar tower). -/
private theorem root_sq_algebraMap_rat {L : Type*} [Field L] [CharZero L] {root : ι → L}
    {d : ι → ℤ} (hroot : ∀ i, root i ^ 2 = algebraMap ℤ L (d i)) (i : ι) :
    root i ^ 2 = algebraMap ℚ L (d i : ℚ) := by
  rw [hroot i, IsScalarTower.algebraMap_apply ℤ ℚ L]; simp

/-- *The Frobenius sign pattern of a multiquadratic field is the Legendre encoding.* For the
multiquadratic field
$`M = \mathbb{Q}(\sqrt{d_i} : i) = \operatorname{adjoin}(\mathbb{Q}, \operatorname{range}(\mathrm{root}))`,
an odd prime $`p \nmid d_i`, and an arithmetic Frobenius {lean}`σ` on $`M` at a prime {lean}`Q`
above {lean}`p`, the {lean}`i`-th coordinate of the sign pattern is $`0` when $`d_i` is a quadratic
residue mod {lean}`p` and $`1` otherwise. -/
theorem signPattern_frobenius (hroot : ∀ i, root i ^ 2 = algebraMap ℤ L (d i))
    (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) (hcop : ∀ i, ¬ (p : ℤ) ∣ d i)
    (Q : Ideal (𝓞 ↥(IntermediateField.adjoin ℚ (Set.range root)))) [Q.LiesOver (span {(p : ℤ)})]
    {σ : ↥(IntermediateField.adjoin ℚ (Set.range root)) ≃ₐ[ℚ]
        ↥(IntermediateField.adjoin ℚ (Set.range root))}
    (hσ : IsArithFrobAt ℤ σ Q) (i : ι) :
    signPattern root σ i = if legendreSym p (d i) = 1 then 0 else 1 := by
  -- `gen root i`, an element of `M = adjoin ℚ (Set.range root)`, squares to `d i` in `𝓞 M`.
  have hcast : algebraMap ℤ ↥(IntermediateField.adjoin ℚ (Set.range root)) (d i) =
      algebraMap ℚ ↥(IntermediateField.adjoin ℚ (Set.range root)) (d i : ℚ) := by
    rw [IsScalarTower.algebraMap_apply ℤ ℚ ↥(IntermediateField.adjoin ℚ (Set.range root))]; simp
  have hgensq : gen root i ^ 2 =
      algebraMap ℤ ↥(IntermediateField.adjoin ℚ (Set.range root)) (d i) := by
    rw [hcast]; exact gen_sq (root_sq_algebraMap_rat hroot) i
  have hd0 : d i ≠ 0 := fun h => hcop i (h ▸ dvd_zero _)
  -- The Frobenius acts on that generator by the Legendre symbol; feed it to the sign-pattern
  -- bridge of `Galois.Group`.
  have haction : σ (gen root i) = legendreSym p (d i) • gen root i :=
    isArithFrobAt_apply_sqrt hodd (hcop i) hgensq Q hσ
  exact signPattern_eq_ite_of_zsmul_gen (root_sq_algebraMap_rat hroot) σ
    (legendreSym.eq_one_or_neg_one p
      (by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hcop i))
    (by exact_mod_cast hd0) haction

/-- *The Frobenius of a multiquadratic field is the Legendre sign vector.* Under square-class
independence of the $`d_i` (so {name}`TauCeti.Multiquadratic.galoisGroupEquiv` is the identification
$`\operatorname{Gal}(M/\mathbb{Q}) \cong (\mathbb{Z}/2)^n`), an arithmetic Frobenius {lean}`σ` at a
prime {lean}`Q` above the odd prime $`p \nmid d_i` maps to the vector of Legendre symbols
$`i \mapsto (d_i/p)`. -/
theorem galoisGroupEquiv_frobenius [Finite ι] (hroot : ∀ i, root i ^ 2 = algebraMap ℤ L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) (hcop : ∀ i, ¬ (p : ℤ) ∣ d i)
    (Q : Ideal (𝓞 ↥(IntermediateField.adjoin ℚ (Set.range root)))) [Q.LiesOver (span {(p : ℤ)})]
    {σ : ↥(IntermediateField.adjoin ℚ (Set.range root)) ≃ₐ[ℚ]
        ↥(IntermediateField.adjoin ℚ (Set.range root))}
    (hσ : IsArithFrobAt ℤ σ Q) :
    galoisGroupEquiv
        (fun i => by rw [hroot i, IsScalarTower.algebraMap_apply ℤ ℚ L]; simp) hindep σ =
      Multiplicative.ofAdd (fun i => if legendreSym p (d i) = 1 then 0 else 1) := by
  rw [galoisGroupEquiv_apply]
  congr 1
  funext i
  exact signPattern_frobenius hroot p hodd hcop Q hσ i

end SignVector

end NumberField

/-! ### Dyadic Frobenius sign patterns in multiquadratic fields

For square roots of integers $`d_i \equiv 1 (\operatorname{mod}(4))`, Frobenius at a prime over $`2`
has sign coordinate $`0` if $`d_i \equiv 1 (\operatorname{mod}(8))` and $`1` if
$`d_i \equiv 5 (\operatorname{mod}(8))`. Under square-class independence these are its coordinates
in the explicit Galois-group isomorphism with $`(\mathbb{Z}/2)^n`. In particular, Frobenius is the
identity exactly when every radicand is $`1` modulo $`8`.

The condition modulo $`4` lets one use integral half-generators to separate the two conjugates
modulo $`2`. For prime-discriminant composita of odd discriminant, all generators satisfy this
condition. This complements the odd-prime Legendre-symbol calculation above.
-/

open IntermediateField

namespace TauCeti.Multiquadratic

/-- Frobenius above $`2` on a field generated by square roots of
$`d_i \equiv 1 (\operatorname{mod}(4))` is trivial exactly when all the radicands are $`1` modulo
$`8`. No independence assumption is needed. -/
theorem isArithFrobAt_eq_one_iff_mod_eight
    {K : Type*} [Field K] [CharZero K] {ι : Type*} (d : ι → ℤ) (r : ι → K)
    (hr : ∀ i, r i ^ 2 = algebraMap ℤ K (d i))
    (htop : adjoin ℚ (Set.range r) = ⊤) (hd : ∀ i, d i % 4 = 1)
    (Q : Ideal (𝓞 K)) [Q.LiesOver (span {(2 : ℤ)})]
    {σ : K ≃ₐ[ℚ] K} (hσ : IsArithFrobAt ℤ σ Q) :
    σ = 1 ↔ ∀ i, d i % 8 = 1 := by
  constructor
  · rintro rfl i
    exact (isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight (hr i) (hd i) Q hσ).mp
      (AlgEquiv.one_apply _)
  · intro h
    refine TauCeti.IntermediateField.algEquiv_eq_one_of_adjoin_eq_top htop ?_
    rintro _ ⟨i, rfl⟩
    exact (isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight (hr i) (hd i) Q hσ).mpr (h i)

variable {L : Type*} [Field L] [CharZero L] {ι : Type*} {d : ι → ℤ} {root : ι → L}

/-- The sign vector of a dyadic Frobenius has a $`1` exactly at the radicands congruent to $`5`
modulo $`8`. -/
theorem signPattern_frobenius_two
    (hroot : ∀ i, root i ^ 2 = algebraMap ℤ L (d i)) (hd : ∀ i, d i % 4 = 1)
    (Q : Ideal (𝓞 ↥(adjoin ℚ (Set.range root)))) [Q.LiesOver (span {(2 : ℤ)})]
    {σ : ↥(adjoin ℚ (Set.range root)) ≃ₐ[ℚ] ↥(adjoin ℚ (Set.range root))}
    (hσ : IsArithFrobAt ℤ σ Q) (i : ι) :
    signPattern root σ i = if d i % 8 = 1 then 0 else 1 := by
  have hsq : gen root i ^ 2 = algebraMap ℤ ↥(adjoin ℚ (Set.range root)) (d i) := by
    rw [IsScalarTower.algebraMap_apply ℤ ℚ]
    exact gen_sq (K := ℚ) (d := fun j ↦ (d j : ℚ))
      (fun j ↦ by simpa using hroot j) i
  simp only [signPattern,
    isArithFrobAt_apply_sqrt_eq_self_iff_mod_eight hsq (hd i) Q hσ]

/-- Under square-class independence, the Galois-group coordinates of Frobenius above $`2` are
$`0` at radicands $`1` modulo $`8` and $`1` at radicands $`5` modulo $`8`. -/
theorem galoisGroupEquiv_frobenius_two [Finite ι]
    (hroot : ∀ i, root i ^ 2 = algebraMap ℤ L (d i))
    (hindep : ∀ S : Finset ι, S.Nonempty → ¬ IsSquare (∏ i ∈ S, (d i : ℚ)))
    (hd : ∀ i, d i % 4 = 1)
    (Q : Ideal (𝓞 ↥(adjoin ℚ (Set.range root)))) [Q.LiesOver (span {(2 : ℤ)})]
    {σ : ↥(adjoin ℚ (Set.range root)) ≃ₐ[ℚ] ↥(adjoin ℚ (Set.range root))}
    (hσ : IsArithFrobAt ℤ σ Q) :
    galoisGroupEquiv (fun i ↦ by simpa using hroot i) hindep σ =
      Multiplicative.ofAdd (fun i ↦ if d i % 8 = 1 then 0 else 1) := by
  rw [galoisGroupEquiv_apply]
  congr 1
  funext i
  exact signPattern_frobenius_two hroot hd Q hσ i

end TauCeti.Multiquadratic
