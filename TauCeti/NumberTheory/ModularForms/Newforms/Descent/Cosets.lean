/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.Data.Nat.ExactDivisor
import scripts.DocRoles

set_option doc.verso true

/-!
# The descent matrices at a prime

Miyake's level descent at a prime $`p` runs over the $`p` upper-triangular matrices
$`\begin{pmatrix} 1 & v \\ 0 & p \end{pmatrix}` together with, when $`p` divides $`N` but $`p^2`
does not, one further matrix built from an element of $`\Gamma_0(N / p)` reducing to
$`S = [[0, -1], [1, 0]]` modulo $`p` and to the identity modulo $`N / p`. This file supplies that
extra matrix, assembles the family of $`p` or $`p + 1` elements of
$`\operatorname{GL}_2(\mathbb{R})` the descent runs over, and computes their determinants.

The extra matrix comes from strong approximation at a coprime pair of levels,
{name}`CongruenceSubgroup.exists_mem_Gamma_map_intCast_zmod_eq`: for coprime $`d` and $`d'` the
principal congruence subgroup $`\Gamma(d')` still surjects onto
$`\operatorname{SL}_2(\mathbb{Z}/d\mathbb{Z})`. The descent is that statement at $`d = p` and
$`d' = N / p` — a coprime pair exactly because $`p` divides $`N` while $`p^2` does not — with $`S`
as the prescribed reduction modulo $`p`. Approximation returns membership in $`\Gamma(N / p)`, which
is stronger than the $`\Gamma_0(N / p)` the descent asks for, so the second reduction is the
identity rather than merely lower-triangular.

## Main definitions

* {forward}`TauCeti.descendMatrixCount`: the size of the family, $`p` when $`p^2 \mid N` and
  $`p + 1` otherwise.
* {forward}`TauCeti.descendExtraGamma`: the extra matrix, with the junk value $`1` outside the
  hypotheses that make the choice.
* {forward}`TauCeti.descendMatrixRat`: the family before the embedding into
  $`\operatorname{GL}_2(\mathbb{R})`, indexed by
  {forward_lean (ns := TauCeti)}`Fin (descendMatrixCount p N)`.
* {forward}`TauCeti.descendMatrix`: the family itself, the image of
  {forward (full := TauCeti.descendMatrixRat)}`descendMatrixRat` in
  $`\operatorname{GL}_2(\mathbb{R})`
  ({forward (full := TauCeti.descendMatrix_eq_map)}`descendMatrix_eq_map`);
  {forward (full := TauCeti.descendMatrixRat_of_lt)}`descendMatrixRat_of_lt`,
  {forward (full := TauCeti.descendMatrixRat_of_le)}`descendMatrixRat_of_le`,
  {forward (full := TauCeti.descendMatrix_of_lt)}`descendMatrix_of_lt` and
  {forward (full := TauCeti.descendMatrix_of_le)}`descendMatrix_of_le`
  describe the members, and {forward (full := TauCeti.descendMatrixRat_det)}`descendMatrixRat_det`/
  {forward (full := TauCeti.descendMatrix_det)}`descendMatrix_det` their determinant.

## Main results

* {forward}`TauCeti.exists_mem_Gamma0_map_intCast_zmod_eq_S`: for a prime $`p` with $`p \mid N` and
  $`p^2 \nmid N`, some $`\gamma \in \Gamma_0(N / p)` reduces to $`S` modulo $`p` and to the identity
  modulo $`N / p`.
* {forward}`TauCeti.descendExtraGamma_mem_Gamma0`,
  {forward}`TauCeti.descendExtraGamma_map_intCast_zmod_eq_S` and
  {forward}`TauCeti.descendExtraGamma_map_intCast_zmod_div_eq_one`: those three properties, read
  back off the chosen matrix.
* {forward}`TauCeti.descendExtraGamma_eq_one_of_not`: outside the hypotheses that make the choice,
  the extra matrix is the identity.
* {forward}`TauCeti.descendMatrixCount_of_sq_dvd` and
  {forward}`TauCeti.descendMatrixCount_of_not_sq_dvd`: the two values of the count.
* {forward}`TauCeti.descendMatrix_of_lt` and {forward}`TauCeti.descendMatrix_of_le`: the two
  branches of the family, as equations in $`\operatorname{GL}_2(\mathbb{R})`.
* {forward}`TauCeti.descendMatrix_det`: every member of the family has determinant $`p`.
* {forward}`TauCeti.descendMatrix_det_pos`: that determinant is positive, which is what the slash
  action needs to pull a scalar through a member of the family.

## Scope

The family is defined and its determinants computed. That its members _are_ a set of coset
representatives, and that the associated slash sum descends the level, are separate statements about
the double coset $`\Gamma_0(N) \operatorname{diag}(1, p) \Gamma_0(N)`; neither is proved here. Until
they are, the family is the intended list of representatives rather than a formalized one.

Follows the AINTLIB LeanModularForms project, whose
{forward (full := TauCeti.descendExtraGamma)}`descendExtraGamma`, the coset count descendCosetCount,
the coset list descendCosetList and the determinant lemma for descendCosetList are the counterparts
of the declarations here — the names differ because nothing here proves these matrices are coset
representatives — and specializes its existence lemma for descendExtraGamma
([LeanModularForms/StrongMultiplicityOne/DescentCosets.lean][DescentCosets], Chris Birkbeck, commit
[2baa76f742bdb4fb8ee323fabba41203bd390e08][AINTLIB-2baa76f], Apache-2.0,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`), which proves the
same existence directly; here it is read off the general coprime-level statement instead.

[DescentCosets]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/DescentCosets.lean
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
-/

public section

open CongruenceSubgroup HeckeRing.GL2

open scoped MatrixGroups

namespace TauCeti

/-- *A matrix with prescribed reductions at {lean}`p` and at $`N / p`.* For a prime {lean}`p` with
$`p \mid N` but $`p^2 \nmid N`, there is a $`\gamma \in \Gamma_0(N / p)` reducing to
$`S = [[0, -1], [1, 0]]` modulo {lean}`p` and to the identity modulo $`N / p`.

$`p^2 \nmid N` is exactly what makes {lean}`p` coprime to $`N / p`; the target modulo {lean}`p` is
$`S`, and membership in $`\Gamma_0(N / p)` comes from the stronger $`\Gamma(N / p)` that
{name}`CongruenceSubgroup.exists_mem_Gamma_map_intCast_zmod_eq` already delivers.

This is the matrix Miyake's Lemma 4.5.11 takes as its extra coset representative for the level
descent when {lean}`p` exactly divides {lean}`N`. Only existence and the two reductions are proved
here: the coset system is not formalized, so nothing is claimed about enumerating or completing it.
-/
theorem exists_mem_Gamma0_map_intCast_zmod_eq_S {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hpsq : ¬ p ^ 2 ∣ N) :
    ∃ γ ∈ Gamma0 (N / p),
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ =
          Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S ∧
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (N / p))) γ = 1 := by
  obtain ⟨γ, hγ, hγp⟩ := exists_mem_Gamma_map_intCast_zmod_eq
    (Nat.IsExactDivisor.of_not_sq_dvd hp hpN hpsq).coprime
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
  exact ⟨γ, Gamma_le_Gamma0 _ hγ, hγp, Gamma_mem'.mp hγ⟩

/-- *The size of the descent family at {lean}`p`.* Miyake's count: {lean}`p` when $`p^2` divides
{lean}`N`, and $`p + 1` when it does not, the extra member being the one
{forward}`descendExtraGamma` supplies. -/
def descendMatrixCount (p N : ℕ) : ℕ := if p ^ 2 ∣ N then p else p + 1

/-- The descent family has {lean}`p` members when $`p^2` divides {lean}`N`. -/
@[simp]
theorem descendMatrixCount_of_sq_dvd {p N : ℕ} (h : p ^ 2 ∣ N) : descendMatrixCount p N = p := by
  simp [descendMatrixCount, h]

/-- The descent family has $`p + 1` members when $`p^2` does not divide {lean}`N`. -/
@[simp]
theorem descendMatrixCount_of_not_sq_dvd {p N : ℕ} (h : ¬ p ^ 2 ∣ N) :
    descendMatrixCount p N = p + 1 := by
  simp [descendMatrixCount, h]

/-- *The extra descent matrix.* For a prime {lean}`p` exactly dividing {lean}`N`, an element of
$`\Gamma_0(N / p)` reducing to $`S` modulo {lean}`p` and to the identity modulo $`N / p`; the junk
value $`1` when those hypotheses fail, so that the definition is total. Its three defining
properties are {forward}`descendExtraGamma_mem_Gamma0`,
{forward}`descendExtraGamma_map_intCast_zmod_eq_S` and
{forward}`descendExtraGamma_map_intCast_zmod_div_eq_one`. -/
noncomputable def descendExtraGamma (p N : ℕ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  if h : p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N then
    (exists_mem_Gamma0_map_intCast_zmod_eq_S h.1 h.2.1 h.2.2).choose
  else 1

/-- Under the hypotheses that make the choice, {name}`descendExtraGamma` _is_ the chosen matrix. -/
private theorem descendExtraGamma_eq_choose {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hpsq : ¬ p ^ 2 ∣ N) :
    descendExtraGamma p N = (exists_mem_Gamma0_map_intCast_zmod_eq_S hp hpN hpsq).choose :=
  -- `dif_pos` is deprecated on the current pin, so the guard is discharged the way
  -- `TauCeti.diamondOpNat_of_coprime` does it
  dite_eq_left_of_eq_true (by simp [hp, hpN, hpsq])

/-- *The extra descent matrix lies in $`\Gamma_0(N / p)`.* -/
theorem descendExtraGamma_mem_Gamma0 {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hpsq : ¬ p ^ 2 ∣ N) : descendExtraGamma p N ∈ Gamma0 (N / p) := by
  rw [descendExtraGamma_eq_choose hp hpN hpsq]
  exact (exists_mem_Gamma0_map_intCast_zmod_eq_S hp hpN hpsq).choose_spec.1

/-- *The extra descent matrix reduces to $`S` modulo {lean}`p`.* -/
@[simp]
theorem descendExtraGamma_map_intCast_zmod_eq_S {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hpsq : ¬ p ^ 2 ∣ N) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (descendExtraGamma p N) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S := by
  rw [descendExtraGamma_eq_choose hp hpN hpsq]
  exact (exists_mem_Gamma0_map_intCast_zmod_eq_S hp hpN hpsq).choose_spec.2.1

/-- *The extra descent matrix reduces to the identity modulo $`N / p`.* -/
@[simp]
theorem descendExtraGamma_map_intCast_zmod_div_eq_one {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N)
    (hpsq : ¬ p ^ 2 ∣ N) :
    Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (N / p))) (descendExtraGamma p N) = 1 := by
  rw [descendExtraGamma_eq_choose hp hpN hpsq]
  exact (exists_mem_Gamma0_map_intCast_zmod_eq_S hp hpN hpsq).choose_spec.2.2

/-- *Outside its guard the extra matrix is the identity.* For {lean}`p` not prime, or not dividing
{lean}`N`, or with $`p^2` dividing {lean}`N`, the choice is not available and
{name}`descendExtraGamma` takes its junk value. -/
@[simp]
theorem descendExtraGamma_eq_one_of_not {p N : ℕ} (h : ¬ (p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N)) :
    descendExtraGamma p N = 1 := by
  simp [descendExtraGamma, h]

/-- *The descent family at {lean}`p`, over $`\mathbb{Q}`* (Miyake, Lemma 4.5.11): a family in
$`\operatorname{GL}_2(\mathbb{Q})` made of the {lean}`p` upper-triangular matrices
{name}`upperTriRep` of $`p` and $`v`, which is $`\begin{pmatrix} 1 & v \\ 0 & p \end{pmatrix}`, for
$`v < p` — this repository's $`T_p` representative family — together with, when $`p^2` does not
divide {lean}`N`, so that {name}`descendMatrixCount` is $`p + 1`, the further matrix
$`\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix} \cdot \operatorname{mapGL}(\mathbb{Q})(\gamma_p)`,
where $`\gamma_p = \operatorname{descendExtraGamma}(p, N)` is embedded into
$`\operatorname{GL}_2(\mathbb{Q})` by $`\operatorname{mapGL}(\mathbb{Q})`.

Neither $`p \mid N` nor primality of {lean}`p` is required: the construction uses only $`p \ne 0`,
to name the zero index of {lean}`Fin p`. Those two hypotheses are what make the family the _descent_
family at a prime — without $`p \mid N` the matrix {lean}`descendExtraGamma p N` is $`1` and the
extra member degenerates to $`\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}`, which the first branch
already lists at $`v = 0` — so they belong on the later results that establish descent, not on the
family itself. -/
noncomputable def descendMatrixRat (p N : ℕ) [NeZero p] :
    Fin (descendMatrixCount p N) → GL (Fin 2) ℚ := fun v ↦
  if h : v.val < p then upperTriRep p ⟨v.val, h⟩
  else upperTriRep p ⟨0, NeZero.pos p⟩ * Matrix.SpecialLinearGroup.mapGL ℚ (descendExtraGamma p N)

/-- *The descent family*, the image of {lean}`descendMatrixRat p N` in
$`\operatorname{GL}_2(\mathbb{R})`, where the slash action of a modular form lives. -/
noncomputable def descendMatrix (p N : ℕ) [NeZero p] :
    Fin (descendMatrixCount p N) → GL (Fin 2) ℝ := fun v ↦
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (descendMatrixRat p N v)

/-- The descent family is the image of the rational descent family. -/
theorem descendMatrix_eq_map (p N : ℕ) [NeZero p] (v : Fin (descendMatrixCount p N)) :
    descendMatrix p N v = Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (descendMatrixRat p N v) :=
  (rfl)

/-- The members of the rational descent family below index {lean}`p` are the upper-triangular
matrices $`\begin{pmatrix} 1 & v \\ 0 & p \end{pmatrix}`. -/
@[simp]
theorem descendMatrixRat_of_lt {p N : ℕ} [NeZero p]
    {v : Fin (descendMatrixCount p N)} (h : v.val < p) :
    descendMatrixRat p N v = upperTriRep p ⟨v.val, h⟩ := by
  rw [descendMatrixRat]
  split_ifs
  rfl

/-- The member of the rational descent family at index {lean}`p`, present exactly when $`p^2` does
not divide {lean}`N`, is $`\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}` times the extra matrix. -/
@[simp]
theorem descendMatrixRat_of_le {p N : ℕ} [NeZero p]
    {v : Fin (descendMatrixCount p N)} (h : p ≤ v.val) :
    descendMatrixRat p N v = upperTriRep p ⟨0, NeZero.pos p⟩ *
      Matrix.SpecialLinearGroup.mapGL ℚ (descendExtraGamma p N) := by
  rw [descendMatrixRat]
  split_ifs <;> simp_all
  omega

/-- The members of the descent family below index {lean}`p` are the upper-triangular matrices
$`\begin{pmatrix} 1 & v \\ 0 & p \end{pmatrix}`. -/
@[simp]
theorem descendMatrix_of_lt {p N : ℕ} [NeZero p]
    {v : Fin (descendMatrixCount p N)} (h : v.val < p) :
    descendMatrix p N v =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep p ⟨v.val, h⟩) := by
  rw [descendMatrix_eq_map, descendMatrixRat_of_lt h]

/-- The member of the descent family at index {lean}`p`, present exactly when $`p^2` does not divide
{lean}`N`, is $`\begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}` times the extra matrix. -/
@[simp]
theorem descendMatrix_of_le {p N : ℕ} [NeZero p]
    {v : Fin (descendMatrixCount p N)} (h : p ≤ v.val) :
    descendMatrix p N v =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (upperTriRep p ⟨0, NeZero.pos p⟩) *
        Matrix.SpecialLinearGroup.mapGL ℝ (descendExtraGamma p N) := by
  rw [descendMatrix_eq_map, descendMatrixRat_of_le h, map_mul, Matrix.SpecialLinearGroup.map_mapGL]

/-- *Every member of the rational descent family has determinant {lean}`p`.* Every element of the
double coset $`\Gamma_0(N) \operatorname{diag}(1, p) \Gamma_0(N)` that the descent sum runs over has
determinant {lean}`p`, so this is a necessary condition for lying in it, not a characterisation of
it; that these matrices lie in the double coset is not proved here. -/
@[simp]
theorem descendMatrixRat_det (p N : ℕ) [NeZero p] (v : Fin (descendMatrixCount p N)) :
    (descendMatrixRat p N v : Matrix (Fin 2) (Fin 2) ℚ).det = (p : ℚ) := by
  have hγ : (Matrix.SpecialLinearGroup.mapGL ℚ (descendExtraGamma p N) :
      Matrix (Fin 2) (Fin 2) ℚ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  rw [descendMatrixRat]
  split_ifs
  · simp [Matrix.det_fin_two]
  · rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hγ, mul_one]
    simp [Matrix.det_fin_two]

/-- *Every member of the descent family has determinant {lean}`p`*: the image under
{lean}`algebraMap ℚ ℝ` of {name}`descendMatrixRat_det`. -/
@[simp]
theorem descendMatrix_det (p N : ℕ) [NeZero p]
    (v : Fin (descendMatrixCount p N)) :
    (descendMatrix p N v : Matrix (Fin 2) (Fin 2) ℝ).det = (p : ℝ) := by
  rw [descendMatrix_eq_map, Matrix.GeneralLinearGroup.val_map_apply, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, descendMatrixRat_det, map_natCast]

/-- Every member of the descent family has positive determinant, namely {lean}`p`. -/
theorem descendMatrix_det_pos (p N : ℕ) [NeZero p] (v : Fin (descendMatrixCount p N)) :
    0 < (descendMatrix p N v : Matrix (Fin 2) (Fin 2) ℝ).det := by
  rw [descendMatrix_det]
  exact_mod_cast NeZero.pos p

end TauCeti
