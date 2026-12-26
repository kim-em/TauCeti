/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Fin.Basic
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TauCeti.Combinatorics.Enumerative.Composition
import TauCeti.Data.Finsupp.Single
import scripts.DocRoles

set_option doc.verso true

/-!
# Quasisymmetric power series

A power series in a linearly ordered set $`\sigma` of variables is _quasisymmetric_ when, for every
sequence of positive exponents $`a_0, \ldots, a_{k-1}`, the monomials
$`x_{\varphi 0}^{a_0} \cdots x_{\varphi (k-1)}^{a_{k-1}}` have the same coefficient for every
strictly increasing choice of variables $`\varphi 0 < \cdots < \varphi (k-1)`
({forward}`MvPowerSeries.IsQuasisymmetric`). For polynomials this is
{name (scope := "TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Basic")}`MvPolynomial.IsQuasisymmetric`
({name (scope := "TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Basic")}`MvPowerSeries.isQuasisymmetric_coe`).

As for polynomials, quasisymmetry is expressed by the algebra maps {name}`MvPowerSeries.killCompl`,
which keep the variables in the range of an embedding and set the others to zero: a power series is
quasisymmetric exactly when all order embeddings of the same {forward_lean}`Fin k` into $`\sigma`
give the same result ({forward}`MvPowerSeries.isQuasisymmetric_iff_killCompl`). Hence the
quasisymmetric power series over a commutative semiring form a subalgebra. The definition, the
conditions on the coefficients and the closure under sums, products and scalar multiples need only a
semiring. In the variables $`\mathbb{N}`, quasisymmetry is checked on the initial segments
({forward}`MvPowerSeries.isQuasisymmetric_iff_forall_killCompl_finValEmbedding`).

No bound on the degree is imposed here. The quasisymmetric functions are the quasisymmetric power
series of bounded degree in the variables $`\mathbb{N}`.

## Main definitions

* {forward}`MvPowerSeries.IsQuasisymmetric`: the coefficient of $`\prod_i x_{\varphi(i)}^{a_i}`, for
  positive exponents $`a`, does not depend on the order embedding $`\varphi` from
  $`\operatorname{Fin}(k)` to $`\sigma`.
* {forward}`MvPowerSeries.quasisymmetricSubalgebra`: the subalgebra of quasisymmetric power series.

## Main results

* {forward}`MvPowerSeries.isQuasisymmetric_iff_coeff_mapDomain`: the condition also holds for
  exponents that are allowed to vanish.
* {forward}`MvPowerSeries.isQuasisymmetric_iff_killCompl`: the form through
  {name}`MvPowerSeries.killCompl`.
* {forward}`MvPowerSeries.IsQuasisymmetric.coeff_eq_coeff_sum_single_ofFinsupp`: the coefficient at
  an exponent vector depends only on its composition.
* {forward}`MvPowerSeries.IsQuasisymmetric.killCompl`: setting the variables outside the range of a
  strictly increasing map to zero preserves quasisymmetry.
* {forward}`MvPowerSeries.isQuasisymmetric_iff_forall_killCompl_finValEmbedding`: a power series in
  the variables $`\mathbb{N}` is quasisymmetric exactly when its restrictions to the variables
  $`x_0, \ldots, x_{d-1}` are, for all $`d`.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984), where quasisymmetric functions are introduced, as power
  series.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Definition 5.1.1, for power series of
  bounded degree.
-/

public section

namespace MvPowerSeries

open Finsupp

variable {σ τ R S : Type*} [LinearOrder σ]

/-! ### The conditions on the coefficients -/

section Semiring

variable [Semiring R] [Semiring S] {f g : MvPowerSeries σ R}

/-- A power series in a linearly ordered set of variables is *quasisymmetric* when, for every
sequence of positive exponents $`a \colon \operatorname{Fin}(k) \to \mathbb{N}`, the monomial
$`\prod_i x_{\varphi(i)}^{a_i}` has the same coefficient for every order embedding $`\varphi` from
$`\operatorname{Fin}(k)` to $`\sigma`, that is, for every strictly increasing choice of variables.
No bound on the degree is imposed. -/
def IsQuasisymmetric (f : MvPowerSeries σ R) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → ∀ φ ψ : Fin k ↪o σ,
    coeff (∑ i, single (φ i) (a i)) f = coeff (∑ i, single (ψ i) (a i)) f

/-- The defining condition of {name}`MvPowerSeries.IsQuasisymmetric`: for positive exponents
$`a \colon \operatorname{Fin}(k) \to \mathbb{N}`, the coefficient of $`\prod_i x_{\varphi(i)}^{a_i}`
does not depend on the order embedding $`\varphi` from $`\operatorname{Fin}(k)` to $`\sigma`. -/
theorem isQuasisymmetric_iff :
    f.IsQuasisymmetric ↔ ∀ (k : ℕ) (a : Fin k → ℕ), (∀ i, 0 < a i) → ∀ φ ψ : Fin k ↪o σ,
      coeff (∑ i, single (φ i) (a i)) f = coeff (∑ i, single (ψ i) (a i)) f :=
  Iff.rfl

/-- *Moving a monomial along the variables*: a quasisymmetric power series has the same coefficient
at an exponent vector {lean}`t` of degree {lean}`n` as at the monomial
$`\prod_i x_{\varphi(i)}^{a_i}` of the composition $`(a_0, \ldots, a_{k-1})` of {lean}`t`
({name}`Composition.ofFinsupp`), along any order embedding $`\varphi` from $`\operatorname{Fin}(k)`
to $`\sigma`. -/
theorem IsQuasisymmetric.coeff_eq_coeff_sum_single_ofFinsupp (hf : f.IsQuasisymmetric) {n : ℕ}
    {t : σ →₀ ℕ} (ht : t.degree = n) (φ : Fin (Composition.ofFinsupp t ht).length ↪o σ) :
    coeff t f = coeff (∑ i, single (φ i) ((Composition.ofFinsupp t ht).blocksFun i)) f := by
  conv_lhs => rw [← Composition.sum_single_ofFinsupp_blocksFun t ht]
  exact hf _ _ (Composition.ofFinsupp t ht).one_le_blocksFun _ _

/-- *Quasisymmetry with vanishing exponents*: a power series is quasisymmetric exactly when, for
every exponent vector $`s` on {forward_lean}`Fin k`, whose entries may vanish, the coefficients at
the image of $`s` along $`\varphi` ({name}`Finsupp.mapDomain`) agree for all order embeddings
$`\varphi` from $`\operatorname{Fin}(k)` to $`\sigma`. -/
theorem isQuasisymmetric_iff_coeff_mapDomain :
    f.IsQuasisymmetric ↔ ∀ (k : ℕ) (φ ψ : Fin k ↪o σ) (s : Fin k →₀ ℕ),
      coeff (s.mapDomain φ) f = coeff (s.mapDomain ψ) f := by
  refine ⟨fun hf k φ ψ s => ?_, fun hf k a _ φ ψ => ?_⟩
  · -- Enumerate the support of `s` increasingly; on it the exponents of `s` are positive.
    rw [Composition.mapDomain_eq_sum_single_ofFinsupp_blocksFun φ s rfl,
      Composition.mapDomain_eq_sum_single_ofFinsupp_blocksFun ψ s rfl]
    let ι := s.support.orderEmbOfFin (Composition.ofFinsupp_length s rfl).symm
    simpa only [RelEmbedding.coe_trans, Function.comp_apply] using
      hf _ _ (Composition.ofFinsupp s rfl).one_le_blocksFun (ι.trans φ) (ι.trans ψ)
  · simpa only [mapDomain_equivFunOnFinite_symm] using hf k φ ψ (equivFunOnFinite.symm a)

namespace IsQuasisymmetric

/-- The coefficients of a quasisymmetric power series at {lean}`s.mapDomain φ` and
{lean}`s.mapDomain ψ` agree, for order embeddings {lean}`φ` and {lean}`ψ` of type
{lean}`Fin k ↪o σ` and any exponent vector {lean}`s` on {lean}`Fin k`. -/
theorem coeff_mapDomain_eq (hf : f.IsQuasisymmetric) {k : ℕ} (φ ψ : Fin k ↪o σ) (s : Fin k →₀ ℕ) :
    coeff (s.mapDomain φ) f = coeff (s.mapDomain ψ) f :=
  isQuasisymmetric_iff_coeff_mapDomain.mp hf k φ ψ s

/-- Changing the coefficients along a ring homomorphism preserves quasisymmetry. -/
@[simp]
theorem map (hf : f.IsQuasisymmetric) (φ : R →+* S) : (map φ f).IsQuasisymmetric :=
  isQuasisymmetric_iff_coeff_mapDomain.mpr fun _ χ ψ s => by
    rw [coeff_map, coeff_map, hf.coeff_mapDomain_eq χ ψ s]

/-- The homogeneous components of a quasisymmetric power series are quasisymmetric. -/
theorem homogeneousComponent (hf : f.IsQuasisymmetric) (n : ℕ) :
    (homogeneousComponent n f).IsQuasisymmetric :=
  isQuasisymmetric_iff_coeff_mapDomain.mpr fun _ φ ψ s => by
    simp only [coeff_homogeneousComponent, degree_mapDomain, hf.coeff_mapDomain_eq φ ψ s]

@[simp]
theorem C (r : R) : IsQuasisymmetric (C r : MvPowerSeries σ R) := by
  classical
  exact isQuasisymmetric_iff_coeff_mapDomain.mpr fun _ φ ψ s => by
    simp only [coeff_C, ← degree_eq_zero_iff, degree_mapDomain]

@[simp]
theorem zero : IsQuasisymmetric (0 : MvPowerSeries σ R) := fun _ _ _ _ _ => by
  rw [map_zero, map_zero]

@[simp]
theorem one : IsQuasisymmetric (1 : MvPowerSeries σ R) := by
  rw [← map_one MvPowerSeries.C]
  exact .C 1

theorem add (hf : f.IsQuasisymmetric) (hg : g.IsQuasisymmetric) : (f + g).IsQuasisymmetric :=
  fun k a ha φ ψ => by rw [map_add, map_add, hf k a ha φ ψ, hg k a ha φ ψ]

/-- The multiples of a quasisymmetric power series by scalars acting on the coefficients are
quasisymmetric. -/
theorem smul {A : Type*} [Semiring A] [Module A R] (c : A) (hf : f.IsQuasisymmetric) :
    (c • f).IsQuasisymmetric := fun k a ha φ ψ => by
  -- Scalars act on a power series coefficientwise, by definition.
  have key (t : σ →₀ ℕ) : coeff t (c • f) = c • coeff t f := rfl
  rw [key, key, hf k a ha φ ψ]

/-- The product of two quasisymmetric power series is quasisymmetric. -/
theorem mul (hf : f.IsQuasisymmetric) (hg : g.IsQuasisymmetric) : (f * g).IsQuasisymmetric := by
  classical
  refine isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => ?_
  -- The factorizations of the monomial `s.mapDomain χ` are those of `s`, moved along `χ`.
  have key (χ : Fin k ↪o σ) : coeff (s.mapDomain χ) (f * g) = ∑ x ∈ Finset.antidiagonal s,
      coeff (x.1.mapDomain χ) f * coeff (x.2.mapDomain χ) g := by
    have hχ := embDomain_injective (M := ℕ) χ.toEmbedding
    simpa only [embDomain_eq_mapDomain, RelEmbedding.coe_toEmbedding, Prod.map_fst, Prod.map_snd,
      image_prodMap_embDomain_antidiagonal, coeff_mul] using
      Finset.sum_image (s := Finset.antidiagonal s) (hχ.prodMap hχ).injOn
        (f := fun x => coeff x.1 f * coeff x.2 g)
  simp only [key, hf.coeff_mapDomain_eq φ ψ, hg.coeff_mapDomain_eq φ ψ]

end IsQuasisymmetric

end Semiring

namespace IsQuasisymmetric

section Ring

variable [Ring R] {f g : MvPowerSeries σ R}

theorem neg (hf : f.IsQuasisymmetric) : (-f).IsQuasisymmetric :=
  fun k a ha φ ψ => by rw [map_neg, map_neg, hf k a ha φ ψ]

theorem sub (hf : f.IsQuasisymmetric) (hg : g.IsQuasisymmetric) : (f - g).IsQuasisymmetric :=
  fun k a ha φ ψ => by rw [map_sub, map_sub, hf k a ha φ ψ, hg k a ha φ ψ]

end Ring

end IsQuasisymmetric

/-! ### Setting variables to zero, and the subalgebra -/

variable [CommSemiring R] {f : MvPowerSeries σ R}

/-- *Quasisymmetry through {name}`killCompl`*: a power series is quasisymmetric exactly when setting
the variables outside the range of an order embedding $`\varphi` from $`\operatorname{Fin}(k)` to
$`\sigma` to zero, and renaming $`x_{\varphi i}` to $`x_i`, gives a result independent of
$`\varphi`. -/
theorem isQuasisymmetric_iff_killCompl :
    f.IsQuasisymmetric ↔ ∀ (k : ℕ) (φ ψ : Fin k ↪o σ),
      killCompl φ.toEmbedding f = killCompl ψ.toEmbedding f := by
  simp only [isQuasisymmetric_iff_coeff_mapDomain, MvPowerSeries.ext_iff, coeff_killCompl,
    embDomain_eq_mapDomain, RelEmbedding.coe_toEmbedding]

variable (σ R) in
/-- The subalgebra of quasisymmetric power series. -/
noncomputable def quasisymmetricSubalgebra : Subalgebra R (MvPowerSeries σ R) where
  carrier := Set.ofPred IsQuasisymmetric
  algebraMap_mem' r := by
    rw [← c_eq_algebraMap]
    exact .C r
  mul_mem' := .mul
  add_mem' := .add

@[simp]
theorem mem_quasisymmetricSubalgebra (f : MvPowerSeries σ R) :
    f ∈ quasisymmetricSubalgebra σ R ↔ f.IsQuasisymmetric :=
  Iff.rfl

namespace IsQuasisymmetric

/-- Setting the variables outside the range of two order embeddings of the same {lean}`Fin k` to
zero turns a quasisymmetric power series into the same power series in the variables {lean}`Fin k`.
-/
theorem killCompl_eq (hf : f.IsQuasisymmetric) {k : ℕ} (φ ψ : Fin k ↪o σ) :
    killCompl φ.toEmbedding f = killCompl ψ.toEmbedding f :=
  isQuasisymmetric_iff_killCompl.mp hf k φ ψ

/-- *Setting variables to zero preserves quasisymmetry*: for a strictly increasing map {lean}`e` of
variables, setting the variables outside the range of {lean}`e` to zero and renaming $`x_{e j}` to
$`x_j` sends quasisymmetric power series to quasisymmetric power series. -/
theorem killCompl [LinearOrder τ] (hf : f.IsQuasisymmetric) {e : τ ↪ σ} (he : StrictMono e) :
    (killCompl e f).IsQuasisymmetric :=
  isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => by
    have h := hf.coeff_mapDomain_eq (.ofStrictMono _ (he.comp φ.strictMono))
      (.ofStrictMono _ (he.comp ψ.strictMono)) s
    simp only [OrderEmbedding.coe_ofStrictMono, mapDomain_comp] at h
    simpa only [coeff_killCompl, embDomain_eq_mapDomain] using h

end IsQuasisymmetric

/-- *Quasisymmetry in the variables $`\mathbb{N}` is checked on the initial segments*: a power
series in the variables $`x_0, x_1, \ldots` is quasisymmetric exactly when, for every $`d`, setting
the variables $`x_d, x_{d+1}, \ldots` to zero gives a quasisymmetric power series in
$`x_0, \ldots, x_{d-1}`. -/
theorem isQuasisymmetric_iff_forall_killCompl_finValEmbedding {f : MvPowerSeries ℕ R} :
    f.IsQuasisymmetric ↔
      ∀ d, (killCompl (Fin.valEmbedding (n := d)) f).IsQuasisymmetric := by
  refine ⟨fun hf d => hf.killCompl (Fin.valOrderEmb d).strictMono, fun hf =>
    isQuasisymmetric_iff_coeff_mapDomain.mpr fun k φ ψ s => ?_⟩
  -- Both choices of variables lie in a common initial segment `Fin d`.
  obtain ⟨d, hd⟩ := Finset.exists_nat_subset_range (Finset.univ.image φ ∪ Finset.univ.image ψ)
  have key (χ : Fin k ↪o ℕ) (hχ : ∀ i, χ i < d) :
      ∃ χ' : Fin k ↪o Fin d, ⇑Fin.valEmbedding ∘ ⇑χ' = χ := by
    have hmono : StrictMono fun i => (⟨χ i, hχ i⟩ : Fin d) := fun i j h => by simpa using h
    exact ⟨.ofStrictMono _ hmono, funext fun i => by simp⟩
  obtain ⟨φ', hφ'⟩ := key φ fun i => Finset.mem_range.mp (hd (by simp))
  obtain ⟨ψ', hψ'⟩ := key ψ fun i => Finset.mem_range.mp (hd (by simp))
  simpa only [coeff_killCompl, embDomain_eq_mapDomain, ← mapDomain_comp, hφ', hψ'] using
    (hf d).coeff_mapDomain_eq φ' ψ' s

end MvPowerSeries
