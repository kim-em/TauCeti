/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
import Mathlib.Data.Nat.Prime.Int
import scripts.DocRoles

set_option doc.verso true

/-!
# The double coset of $`\operatorname{diag}(1, p)` is stable under conjugation by $`\Gamma_0(N)`

The diamond operators act on $`M_k(\Gamma_1(N))` through $`\Gamma_0(N) / \Gamma_1(N)`, and they
commute with $`T_p`. On the Hecke-ring side that commutation is not an analytic fact but a statement
about double cosets. The diamond $`\langle d\rangle` is the basis element of
$`\Gamma_1(N) \cdot g \cdot \Gamma_1(N)` for a $`g \in \Gamma_0(N)`, and such a $`g` normalizes
$`\Gamma_1(N)`, so products taken with it carry no structure constant
({name}`HeckeCosetModule.single_mul_single_of_mem_normalizer`, and
{name (scope := "TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.DiamondCosets")}`HeckeRing.GL2.single_diamondCosetGamma1_mul_single_diamondCosetGamma1`
for the diamonds among themselves). Commuting $`\langle d\rangle` past the basis element of
$`\Gamma_1(N) \cdot \operatorname{diag}(1, p) \cdot \Gamma_1(N)` therefore comes down to one
equation between double cosets,

$`\Gamma_1(N) \cdot (g \cdot \operatorname{diag}(1, p)) \cdot \Gamma_1(N) = \Gamma_1(N) \cdot (\operatorname{diag}(1, p) \cdot g) \cdot \Gamma_1(N)`,

which — $`g` normalizing $`\Gamma_1(N)`, so that a $`\Gamma_1(N)` factor may be moved across it — is
exactly the assertion that conjugating $`\operatorname{diag}(1, p)` by $`g` does not leave the
double coset. This file proves that assertion, for $`p` prime.

## The two branches, and why neither covers the other

Write $`g = \begin{pmatrix} a & b \\ c & e \end{pmatrix} \in \Gamma_0(N)`, so $`N \mid c` and
$`a e - b c = 1`. The conjugate is

$`g \cdot \operatorname{diag}(1, p) \cdot g^{-1} = \begin{pmatrix} 1 + b c (1 - p) & a b (p - 1) \\ c e (1 - p) & p + b c (p - 1) \end{pmatrix}`,

and membership in the double coset means writing it as
$`\tau \cdot \operatorname{diag}(1, p) \cdot \gamma` with $`\tau, \gamma \in \Gamma_1(N)`.

* *$`e` coprime to $`p`.* The right factor can be taken to be a power of
  {forward_lean}`T = !![1, 1; 0, 1]`: the congruence $`p \mid b + j e` is solvable because $`e` is
  invertible modulo $`p`, and then $`\tau = C \cdot (\operatorname{diag}(1, p) \cdot T^j)^{-1}` is
  integral of determinant one and satisfies the $`\Gamma_1(N)` congruences, because $`N \mid c`
  makes the whole lower row divisible by $`N`.
* *$`p \mid e`.* No power of $`T` can work, so this is not a gap in the first argument: $`p \mid e`
  together with $`a e - b c = 1` forces $`b(c) \equiv -1 (\operatorname{mod}(p))`, hence
  $`p \nmid b` once $`1 < p`, while $`p \mid b + j e` reduces to $`p \mid b`. What happens instead
  is that the conjugate's first _column_ becomes divisible by $`p` — writing $`e = p f`, the
  $`(0, 0)` entry is $`a e - b c p = p (a f - b c)` — so the conjugate factors as
  $`\tau' \cdot \operatorname{diag}(1, p) \cdot \gamma` with
  $`\gamma = \begin{pmatrix} a f p & b c' \\ N & 1 \end{pmatrix} \in \Gamma_1(N)`, writing
  $`c = N c'`. The product $`\operatorname{diag}(1, p) \cdot \gamma` is then the _twisted_
  representative $`\sigma \cdot \operatorname{diag}(p, 1)` rather than an upper-triangular one.

The coprime branch reads its offset straight off a Bézout pair for $`e` and $`p`, and both outer
factors land in $`\Gamma_1(N)` — the left one because $`N \mid c` makes the whole lower row
divisible by $`N`, the right one because every power of $`T` lies in $`\Gamma_1(N)`.

At a prime the two branches are exhaustive, which is
{forward (full := HeckeRing.GL2.conj_natDiagGL_mem_doubleCoset_of_prime)}`conj_natDiagGL_mem_doubleCoset_of_prime`.
Neither needs $`p` to be prime on its own, and neither needs a coprimality hypothesis relating $`p`
to $`N`: reducing $`a (p f) - b c = 1` along $`N \mid c` leaves
$`(a(f))(p) \equiv 1 (\operatorname{mod}(N))`, so $`p` is automatically invertible modulo the level
wherever the twisted branch needs it.

## Main results

* {forward}`HeckeRing.GL2.conj_natDiagGL_mem_doubleCoset_of_isCoprime`: the coprime branch.
* {forward}`HeckeRing.GL2.conj_natDiagGL_mem_doubleCoset_of_dvd`: the branch where $`p` divides the
  lower-right entry of the conjugating matrix.
* {forward}`HeckeRing.GL2.conj_natDiagGL_mem_doubleCoset_of_prime`: the two combined, at a prime.

## Provenance

No code is transcribed, and the statement has no counterpart to port. The AINTLIB LeanModularForms
project (Chris Birkbeck, Apache-2.0, commit
[6d87d596a5372d5b122c47b7082d4c3afa9b7c3b][AINTLIB-6d87d59]) proves the diamond/Hecke commutation
twice, but never on the coset side: the source's lemma commuting $`T_n`
with the diamond operators (file HeckeRIngs/GL2/Unified/RingTransport.lean, line 298) argues on the
character eigenspace, where the diamond is the scalar $`\chi(d)` and commutation is automatic, and
the source's lemma commuting $`T_p` with the diamond operators (file HeckeRIngs/GL2/HeckeT\_p.lean,
line 983) is an operator-level slash identity. Both take the analytic action as given; the
double-coset statement below is what a Hecke _ring_ needs, and is proved here from the group law and
the matrix entries.

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_], §5.2.
* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.4–3.5.

[AINTLIB-6d87d59]: https://github.com/CBirkbeck/AINTLIB/tree/6d87d596a5372d5b122c47b7082d4c3afa9b7c3b
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup DoubleCoset HeckeRing.GLn

open scoped MatrixGroups Pointwise

namespace HeckeRing.GL2

variable {N p : ℕ}

/-- The conjugate $`g \cdot \operatorname{diag}(1, p) \cdot g^{-1}` of the diagonal matrix by
{forward_lean}`g = !![a, b; c, e]`, for $`g` of determinant one, written out. -/
private def conjDiag (a b c e p : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1 + b * c * (1 - p), a * b * (p - 1); c * e * (1 - p), p + b * c * (p - 1)]

/-- *{name}`conjDiag` is what the triple product is*, by
{lean}`!![a, b; c, e]⁻¹ = !![e, -b; -c, a]`. -/
private lemma conjDiag_eq (a b c e p : ℤ) (hdet : a * e - b * c = 1) :
    (!![a, b; c, e] * !![1, 0; 0, p] * !![e, -b; -c, a] : Matrix (Fin 2) (Fin 2) ℤ) =
      conjDiag a b c e p := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [conjDiag, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hdet
  · ring
  · ring
  · linear_combination p * hdet

/-- *The conjugate is the integer matrix {name}`conjDiag`*, cast into $`\mathbb{Q}`. -/
private lemma coe_conj_natDiagGL (hp : 0 < p) (g : SL(2, ℤ)) :
    ((mapGL ℚ g * natDiagGL 2 ![1, p] * mapGL ℚ g⁻¹ : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ)
      = (conjDiag (g 0 0) (g 0 1) (g 1 0) (g 1 1) (p : ℤ)).map (Int.cast : ℤ → ℚ) := by
  have hginv : ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      = !![g 1 1, -(g 0 1); -(g 1 0), g 0 0] := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  rw [mapGL_mul_coe_eq_intMatrix 2 g g⁻¹ _ _ (coe_natDiagGL_one_eq_map hp),
    Matrix.eta_fin_two ((g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ), hginv,
    conjDiag_eq _ _ _ _ _ (Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one g)]
  simp

/-- The $`\Gamma_1` factor of the coprime branch:
$`\operatorname{conjDiag} \cdot (\operatorname{diag}(1, p) \cdot T^j)^{-1}`, at an offset with
{lean}`b + j * e = p * t`. -/
private def conjTau (a b c e p j t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1 + b * c * (1 - p), a * b + j * (b * c) - a * t;
     c * e * (1 - p), 1 + b * c + j * c * e - c * t]

/-- *$`\tau \cdot (\operatorname{diag}(1, p) \cdot T^j) = C`*; the offset hypothesis is what clears
the $`(0,1)` entry. -/
private lemma conjTau_mul (a b c e p j t : ℤ) (hdet : a * e - b * c = 1)
    (ht : b + j * e = p * t) :
    (conjTau a b c e p j t * !![1, j; 0, p] : Matrix (Fin 2) (Fin 2) ℤ) =
      conjDiag a b c e p := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [conjTau, conjDiag, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (-j) * hdet + a * ht
  · linear_combination c * ht

/-- *$`\det \tau = 1`*, by expanding against {lean}`a * e - b * c = 1` and
{lean}`b + j * e = p * t`. -/
private lemma conjTau_det (a b c e p j t : ℤ) (hdet : a * e - b * c = 1) (ht : b + j * e = p * t) :
    (conjTau a b c e p j t).det = 1 := by
  rw [conjTau, Matrix.det_fin_two_of]
  linear_combination (c * (1 - p) * (t - b)) * hdet + c * ht

/-- *$`\tau` satisfies the $`\Gamma_1(N)` congruences on its lower row*, both because that row
carries a factor of {lean}`c`, which $`\Gamma_0(N)` membership makes divisible by {lean}`N`. -/
private lemma conjTau_gamma1 (a b c e p j t : ℤ) (hc : (N : ℤ) ∣ c) :
    (N : ℤ) ∣ conjTau a b c e p j t 1 0 ∧ (N : ℤ) ∣ conjTau a b c e p j t 1 1 - 1 := by
  obtain ⟨d, rfl⟩ := hc
  exact ⟨⟨d * e * (1 - p), by simp [conjTau]; ring⟩,
    ⟨b * d + j * d * e - d * t, by simp [conjTau]; ring⟩⟩

/-- *The coprime branch, at the level of integer matrices.* A Bézout pair
{lean}`u * e + v * (p : ℤ) = 1` hands over the offset $`j = -b u` outright — no division is needed,
since $`b + j e = p (b v)` follows by multiplying the relation by {lean}`b`. -/
private lemma exists_mem_Gamma1_mul_diag_mul_eq_conjDiag_of_bezout {a b c e u v : ℤ}
    (hdet : a * e - b * c = 1) (hc : (N : ℤ) ∣ c) (huv : u * e + v * (p : ℤ) = 1) :
    ∃ τ ∈ Gamma1 N, ∃ γ ∈ Gamma1 N, (τ : Matrix (Fin 2) (Fin 2) ℤ) *
      !![1, 0; 0, (p : ℤ)] * (γ : Matrix (Fin 2) (Fin 2) ℤ) = conjDiag a b c e (p : ℤ) := by
  have ht : b + (-b * u) * e = (p : ℤ) * (b * v) := by linear_combination (-b) * huv
  refine ⟨⟨_, conjTau_det _ _ _ _ _ _ _ hdet ht⟩,
    mem_Gamma1_iff_dvd_lowerRow.mpr <| conjTau_gamma1 _ _ _ _ _ _ _ hc, ModularGroup.T ^ (-b * u),
    T_zpow_mem_Gamma1 N _, ?_⟩
  rw [ModularGroup.coe_T_zpow, mul_assoc, Matrix.mul_fin_two]
  simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  exact conjTau_mul _ _ _ _ _ _ _ hdet ht

/-- *Conjugation by $`\Gamma_0(N)` fixes the double coset of $`\operatorname{diag}(1, p)`*, when the
lower-right entry of the conjugating matrix is coprime to {lean}`p`. The complementary case, where
{lean}`p` divides that entry, is {forward}`conj_natDiagGL_mem_doubleCoset_of_dvd`. -/
theorem conj_natDiagGL_mem_doubleCoset_of_isCoprime (hp : 0 < p) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N)
    (hco : IsCoprime (g 1 1) (p : ℤ)) :
    mapGL ℚ g * natDiagGL 2 ![1, p] * mapGL ℚ g⁻¹ ∈ doubleCoset (natDiagGL 2 ![1, p] : GL (Fin 2) ℚ)
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
  obtain ⟨u, v, huv⟩ := hco
  obtain ⟨τ, hτ, γ, hγ, h⟩ := exists_mem_Gamma1_mul_diag_mul_eq_conjDiag_of_bezout
    g.fin_two_mul_sub_mul_eq_one (mem_Gamma0_iff_dvd.mp hg) huv
  exact mem_doubleCoset_of_intMatrix_eq_of_mem 2 τ γ (Subgroup.mem_map_of_mem _ hτ)
    (Subgroup.mem_map_of_mem _ hγ) _ _ _ _ (coe_natDiagGL_one_eq_map hp) (coe_conj_natDiagGL hp g) h

/-- *The twisted $`\Gamma_1` factor, parametrized by the conjugate's entries.* If the conjugate is
{lean}`!![p * α, β; p * γ, δ]` — i.e. its first column is divisible by {lean}`p`, which is what
$`p \mid e` gives — then this is $`C \cdot (\sigma \cdot \operatorname{diag}(p, 1))^{-1}` for
{forward_lean}`σ = !![m, n; N, p]`.

Stated in $`\alpha, \beta, \gamma, \delta` rather than in $`a, b, c, f` so that it composes with
whatever expression the conjugate is presented as. -/
private def twistTau (p α β γ δ m n N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![p * α - β * N, -α * n + β * m; p * γ - δ * N, -γ * n + δ * m]

/-- *$`\tau' \cdot (\sigma \cdot \operatorname{diag}(p, 1)) = C`*, one {tactic}`linear_combination`
per entry against {lean}`m * p - n * N = 1`. -/
private lemma twistTau_mul (p α β γ δ m n N : ℤ) (hσ : m * p - n * N = 1) :
    (twistTau p α β γ δ m n N * !![m * p, n; N * p, p] : Matrix (Fin 2) (Fin 2) ℤ)
      = !![p * α, β; p * γ, δ] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [twistTau, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (p * α) * hσ
  · linear_combination β * hσ
  · linear_combination (p * γ) * hσ
  · linear_combination δ * hσ

/-- *$`\det \tau' = 1`*, since $`\det \tau' = (\alpha \delta - \beta \gamma) (m p - n N)`. -/
private lemma twistTau_det (p α β γ δ m n N : ℤ) (hσ : m * p - n * N = 1)
    (hαδ : α * δ - β * γ = 1) : (twistTau p α β γ δ m n N).det = 1 := by
  rw [twistTau, Matrix.det_fin_two_of]
  linear_combination (α * δ - β * γ) * hσ + hαδ

/-- *$`\tau'` satisfies the $`\Gamma_1(N)` congruences on its lower row.* The two hypotheses are
what the concrete conjugate supplies — $`N \mid \gamma` and $`\delta \equiv p`, both because the
conjugate's lower row carries a factor of $`c`. The $`(1, 1)` entry additionally needs
$`m(p) \equiv 1 (\operatorname{mod}(N))`, which is {lean}`hσ` reduced. -/
private lemma twistTau_gamma1 (p α β γ δ m n : ℤ) (hγ : (N : ℤ) ∣ γ) (hδ : (N : ℤ) ∣ δ - p)
    (hσ : m * p - n * (N : ℤ) = 1) :
    (N : ℤ) ∣ twistTau p α β γ δ m n (N : ℤ) 1 0 ∧
      (N : ℤ) ∣ twistTau p α β γ δ m n (N : ℤ) 1 1 - 1 := by
  obtain ⟨v, rfl⟩ := hγ
  obtain ⟨w, hw⟩ := hδ
  exact ⟨⟨p * v - δ, by simp [twistTau]; ring⟩,
    ⟨-v * n + n + w * m, by simp [twistTau]; linear_combination m * hw + hσ⟩⟩

/-- *The conjugate, in the $`p \mid e` parametrisation.* Writing $`e = p f`, the conjugate matrix
$`\begin{pmatrix} 1 + b c (1 - p) & a b (p - 1) \\ c e (1 - p) & p + b c (p - 1) \end{pmatrix}` has
its first column divisible by {lean}`p`, with quotients $`\alpha = a f - b c` and
$`\gamma = c f (1 - p)` — the $`(0, 0)` entry because $`1 + b c = a e` by the determinant relation,
so the entry is $`a e - b c p`. -/
private lemma conjDiag_eq_twisted (a b c f p : ℤ) (hdet : a * (p * f) - b * c = 1) :
    conjDiag a b c (p * f) p
      = !![p * (a * f - b * c), a * b * (p - 1);
           p * (c * f * (1 - p)), p + b * c * (p - 1)] := by
  rw [conjDiag]
  ext i k
  fin_cases i <;> fin_cases k <;> simp
  · linear_combination -hdet
  · ring

/-- *The twisted representative is an integer matrix*, cast into $`\mathbb{Q}` — the shape
{name}`eq_mapGL_mul_mul_mapGL_of_intMatrix_eq` consumes. Only a change of shape on top of
CoprimeCosets' {name}`coe_primeRep_none`. -/
private lemma coe_primeRep_none_eq_map (hp : 0 < p) (σ : SL(2, ℤ)) :
    ((primeRep σ p none : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ)
      = (!![σ 0 0 * (p : ℤ), σ 0 1; σ 1 0 * (p : ℤ), σ 1 1] :
          Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) := by
  rw [coe_primeRep_none hp]
  ext i k
  fin_cases i <;> fin_cases k <;> simp

/-- *The twisted branch, at the level of integer matrices.* A Bézout relation $`a f p - b c' N = 1`
supplies a $`\tau' \in \Gamma_1(N)` carrying the matrix of the last right coset's twisted
representative — $`\sigma \cdot \operatorname{diag}(p, 1)` for $`\sigma` with bottom row $`(N, p)` —
onto $`\operatorname{conjDiag}(a, b, N c', p f, p)`.

Only the left factor is built here. The right one is CoprimeCosets' own: at that bottom row
{name}`exists_mem_Gamma1_natDiagGL_mul_eq_primeRep_none` already produces a
$`\gamma \in \Gamma_1(N)` with
$`\operatorname{diag}(1, p) \cdot \gamma = \operatorname{primeRep}(\sigma, p, \operatorname{none})`,
so there is nothing to re-derive. -/
private lemma exists_mem_Gamma1_mul_twistedRep_eq_conjDiag_of_bezout {a b c' f : ℤ}
    (hσ : a * f * (p : ℤ) - b * c' * (N : ℤ) = 1) :
    ∃ τ ∈ Gamma1 N, (τ : Matrix (Fin 2) (Fin 2) ℤ) *
      !![a * f * (p : ℤ), b * c'; (N : ℤ) * (p : ℤ), (p : ℤ)] =
        conjDiag a b ((N : ℤ) * c') ((p : ℤ) * f) (p : ℤ) := by
  -- the conjugate's entries, in the form `!![p α, β; p γ, δ]`
  have hconj := conjDiag_eq_twisted a b ((N : ℤ) * c') f (p : ℤ) (by linear_combination hσ)
  -- the left factor `τ′`, with `α, β, γ, δ` read off `hconj`
  refine ⟨⟨_, twistTau_det _ _ _ _ _ _ _ _ hσ ?_⟩,
    mem_Gamma1_iff_dvd_lowerRow.mpr <| twistTau_gamma1 _ _ _ _ _ _ _ ?_ ?_ hσ,
    (twistTau_mul _ _ _ _ _ _ _ _ hσ).trans hconj.symm⟩
  · linear_combination (1 + b * ((N : ℤ) * c') * ((p : ℤ) - 1)) * hσ
  · exact ((dvd_mul_right _ _).mul_right _).mul_right _
  · rw [add_sub_cancel_left]
    exact ((dvd_mul_right _ _).mul_left _).mul_right _

/-- *Conjugation by $`\Gamma_0(N)` fixes the double coset of $`\operatorname{diag}(1, p)`*, when
{lean}`p` divides the lower-right entry of the conjugating matrix. The complementary case, where
that entry is coprime to {lean}`p`, is {name}`conj_natDiagGL_mem_doubleCoset_of_isCoprime`. -/
theorem conj_natDiagGL_mem_doubleCoset_of_dvd (hp : 0 < p) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N)
    (he : (p : ℤ) ∣ g 1 1) :
    mapGL ℚ g * natDiagGL 2 ![1, p] * mapGL ℚ g⁻¹ ∈ doubleCoset (natDiagGL 2 ![1, p] : GL (Fin 2) ℚ)
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
  obtain ⟨f, hf⟩ := he
  obtain ⟨c', hc'⟩ := mem_Gamma0_iff_dvd.mp hg
  have hσ : g 0 0 * f * (p : ℤ) - g 0 1 * c' * (N : ℤ) = 1 := by
    linear_combination g.fin_two_mul_sub_mul_eq_one - g 0 0 * hf + g 0 1 * hc'
  -- the last right coset's twisted representative, with bottom row `(N, p)`
  let σ : SL(2, ℤ) := .mk !![g 0 0 * f, g 0 1 * c'; N, p] ((Matrix.det_fin_two_of _ _ _ _).trans hσ)
  obtain ⟨γ, hγ, hγeq⟩ := exists_mem_Gamma1_natDiagGL_mul_eq_primeRep_none (N := N) (σ := σ) hp
    (by simp [σ]) (by simp [σ])
  obtain ⟨τ, hτ, hτeq⟩ := exists_mem_Gamma1_mul_twistedRep_eq_conjDiag_of_bezout hσ
  refine mem_doubleCoset.mpr ⟨_, Subgroup.mem_map_of_mem _ hτ, _, Subgroup.mem_map_of_mem _ hγ, ?_⟩
  rw [mul_assoc (mapGL ℚ τ), hγeq]
  have hA := coe_primeRep_none_eq_map hp σ
  simp only [σ, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at hA
  exact (eq_mapGL_mul_mul_mapGL_of_intMatrix_eq 2 τ 1 _ _ _ _ hA
    (coe_conj_natDiagGL hp g) (by rwa [hc', hf, coe_one, mul_one])).trans (by rw [map_one, mul_one])

/-- *The $`\Gamma_1(N)` double coset of $`\operatorname{diag}(1, p)` is stable under conjugation by
$`\Gamma_0(N)`*, for {lean}`p` prime.

Combines {name}`conj_natDiagGL_mem_doubleCoset_of_dvd` and
{name}`conj_natDiagGL_mem_doubleCoset_of_isCoprime`, which between them cover every case at a prime.
-/
theorem conj_natDiagGL_mem_doubleCoset_of_prime (hp : p.Prime) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N) :
    mapGL ℚ g * natDiagGL 2 ![1, p] * mapGL ℚ g⁻¹ ∈ doubleCoset (natDiagGL 2 ![1, p] : GL (Fin 2) ℚ)
      ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
  by_cases he : (p : ℤ) ∣ g 1 1
  · exact conj_natDiagGL_mem_doubleCoset_of_dvd hp.pos hg he
  · exact conj_natDiagGL_mem_doubleCoset_of_isCoprime hp.pos hg
      ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr he).symm

end HeckeRing.GL2
