/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.CosetMap
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Cosets
public import TauCeti.NumberTheory.HeckeRing.Normalizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`\Gamma_0(N)`-double coset of a diagonal matrix

$`\operatorname{diag}(a_1, a_2)` lies in $`\Delta_0(N)` as soon as $`a_1` is coprime to the level —
the lower-left entry vanishes, so the only condition beyond integrality and positive determinant is
that the upper-left entry be a unit modulo $`N`. That gives the $`\Gamma_0(N)`-level analogue
{forward (full := HeckeRing.GL2.diagCosetGamma0)}`diagCosetGamma0` of
{name (full := HeckeRing.GLn.diagCoset)}`diagCoset`, and it sits over the level-one one:

{forward_lean (ns := HeckeRing.GL2)}`toLevelOneCoset N (diagCosetGamma0 N a h) = GLn.diagCoset a`

These are the double cosets the level-$`N` Hecke operators are built from — $`T(a_1, a_2)` at level
$`N`. The bridge identifies the _image_ of the level-$`N` coset under
{forward_lean (ns := HeckeRing.GL2)}`toLevelOneCoset` with $`\operatorname{diagCoset}(a)`; it says
nothing about the Hecke-ring operations, and it does not by itself supply the coprime-determinant
hypothesis that {name (full := HeckeRing.GL2.toLevelOneCoset_injOn)}`toLevelOneCoset_injOn` needs.

Ported from the AINTLIB LeanModularForms project (file
LeanModularForms/HeckeRIngs/GLn/CongruenceHecke/Props.lean, Chris Birkbeck,
{url}`https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms`), the source's
membership lemma for diagonal matrices in $`\Delta_0(N)` and source's diagonal
$`\Gamma_0(N)`-double-coset construction declarations.

## Main definitions

* {forward}`HeckeRing.GL2.diagCosetGamma0`: the $`\Gamma_0(N)`-double coset of
  $`\operatorname{diag}(a)`.

## Main results

* {forward}`HeckeRing.GL2.natDiagGL_mem_Delta0_of_coprime`:
  $`\operatorname{diag}(a) \in \Delta_0(N)` when $`a_1` is coprime to $`N`.
* {forward}`HeckeRing.GL2.diagCosetGamma0_toSet`: its underlying set.
* {forward}`HeckeRing.GL2.toLevelOneCoset_diagCosetGamma0`: the $`\Gamma_0(N)`-coset of
  $`\operatorname{diag}(a)` lies over the level-one coset $`T(a)`.
* {forward}`HeckeRing.GL2.diagCosetGamma0_one`: the all-ones tuple gives the identity coset.
* {forward}`HeckeRing.GL2.diagCosetGamma0_of_not_pos`: so does any tuple that is not everywhere
  positive.
* {forward}`HeckeRing.GL2.doubleCoset_out_diagCosetGamma0_const_eq_iUnion_rightCosets`: a scalar
  double coset is a single right coset.
* {forward}`HeckeRing.GL2.coprimeDetCoset_diagCosetGamma0_of_coprime`: the coset of
  $`\operatorname{diag}(a)` has determinant prime to $`m` when $`a_0 a_1` is.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.3.
-/

public section

open Matrix Matrix.SpecialLinearGroup HeckeRing.GLn CongruenceSubgroup

open scoped Pointwise MatrixGroups

namespace HeckeRing.GL2

variable (N : ℕ)

/-- A diagonal whose upper-left entry is coprime to {lean}`N` lies in $`\Delta_0(N)`: the lower-left
entry is zero, so only the unit condition has content — and when positivity fails {name}`natDiagGL`
is the identity, which is in $`\Delta_0(N)` anyway. Coprimality is therefore only needed in the
positive branch, and the hypothesis asks for it only there. -/
lemma natDiagGL_mem_Delta0_of_coprime (a : Fin 2 → ℕ)
    (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) :
    natDiagGL 2 a ∈ Delta0 N := by
  by_cases ha : ∀ i, 0 < a i
  case neg => rw [natDiagGL_of_not_pos (n := 2) ha]; exact one_mem _
  refine (mem_Delta0_iff N).mpr ⟨Matrix.diagonal (fun i ↦ (a i : ℤ)), ?_, ?_, ?_, ?_⟩
  · rw [natDiagGL_coe 2 a ha]
    ext i j
    simp [Matrix.diagonal, Matrix.map_apply, apply_ite (Int.cast : ℤ → ℚ)]
  · exact natDiagGL_det_pos 2 a
  · simp [Matrix.diagonal_apply_ne]
  · simpa [Matrix.diagonal_apply_eq] using (ZMod.isUnit_iff_coprime (a 0) N).mpr (hgcd ha)

/-- The $`\Gamma_0(N)`-double coset of $`\operatorname{diag}(a)` when the upper-left entry is
coprime to the level: the level-{lean}`N` analogue of {name}`diagCoset`.

Coprimality stays in the signature because it is what puts the matrix in $`\Delta_0(N)`, but only
under positivity: without it {name}`natDiagGL` falls back to the identity, which lies in
$`\Delta_0(N)` regardless of the level. -/
noncomputable def diagCosetGamma0 (a : Fin 2 → ℕ) (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) :
    HeckeCoset (Delta0 N) ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) :=
  HeckeCoset.mk _ _ ⟨natDiagGL 2 a, natDiagGL_mem_Delta0_of_coprime N a hgcd⟩

/-- Defining equation for the sealed definition {name}`diagCosetGamma0`. -/
lemma diagCosetGamma0_def (a : Fin 2 → ℕ) (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) :
    diagCosetGamma0 N a hgcd =
      HeckeCoset.mk ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ))
        ⟨natDiagGL 2 a, natDiagGL_mem_Delta0_of_coprime N a hgcd⟩ := (rfl)

/-- The underlying set of {forward_lean}`diagCosetGamma0 a` is the $`\Gamma_0(N)`-double coset of
$`\operatorname{diag}(a)`. -/
@[simp] lemma diagCosetGamma0_toSet (a : Fin 2 → ℕ) (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) :
    (diagCosetGamma0 N a hgcd).toSet =
      DoubleCoset.doubleCoset (natDiagGL 2 a) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) :=
  HeckeCoset.toSet_mk _

/-- The $`\Gamma_0(N)`-coset of $`\operatorname{diag}(a)` lies over the level-one coset $`T(a)`:
widening both coefficient subgroups from $`\Gamma_0(N)` to $`\operatorname{SL}_2(\mathbb{Z})` along
{name}`toLevelOneCoset` gives the double coset of the same representative, hence exactly
{lean}`diagCoset a`. (The $`\Gamma_0(N)`-coset itself is in general strictly smaller than the
level-one one.) -/
@[simp] lemma toLevelOneCoset_diagCosetGamma0 (a : Fin 2 → ℕ)
    (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) :
    toLevelOneCoset N (diagCosetGamma0 N a hgcd) = diagCoset a := by
  refine HeckeCoset.toSet_injective ?_
  rw [diagCosetGamma0_def, toLevelOneCoset_mk, HeckeCoset.toSet_mk, diagCoset_toSet,
    Submonoid.coe_inclusion]

/-- The identity normal form, mirroring {name}`diagCoset_one`: the all-ones tuple gives the identity
double coset, whatever proof of the coprimality condition is supplied. -/
@[simp] lemma diagCosetGamma0_one (h : (∀ _ : Fin 2, 0 < (1 : ℕ)) → Nat.Coprime 1 N) :
    diagCosetGamma0 N (fun _ ↦ 1) h = 1 :=
  congrArg (HeckeCoset.mk _ _) (Subtype.ext (natDiagGL_one 2))

/-- The junk normal form, mirroring {name}`diagCoset_of_not_pos`: a tuple that is not everywhere
positive gives the identity coset, matching the junk value of {name}`natDiagGL`. The coprimality
condition is vacuous in this branch, so it is irrelevant which proof is supplied. -/
@[simp] lemma diagCosetGamma0_of_not_pos {a : Fin 2 → ℕ}
    (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) (ha : ¬ ∀ i, 0 < a i) :
    diagCosetGamma0 N a hgcd = 1 :=
  congrArg (HeckeCoset.mk _ _) (Subtype.ext (natDiagGL_of_not_pos (n := 2) ha))

/-- The representative of the $`\Gamma_0(N)`-coset of $`\operatorname{diag}(a)` differs from
$`\operatorname{diag}(a)` by a left and a right factor in $`\Gamma_0(N)`. -/
lemma exists_rep_diagCosetGamma0_eq_mul_natDiagGL_mul (a : Fin 2 → ℕ)
    (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) :
    ∃ h₁ ∈ (Gamma0 N).map (mapGL ℚ), ∃ h₂ ∈ (Gamma0 N).map (mapGL ℚ),
      ((diagCosetGamma0 N a hgcd).rep : GL (Fin 2) ℚ) = h₁ * natDiagGL 2 a * h₂ := by
  have hmem : ((diagCosetGamma0 N a hgcd).rep : GL (Fin 2) ℚ) ∈
      DoubleCoset.doubleCoset (natDiagGL 2 a) ((Gamma0 N).map (mapGL ℚ))
        ((Gamma0 N).map (mapGL ℚ)) := by
    rw [← diagCosetGamma0_toSet]
    exact HeckeCoset.rep_mem _
  exact DoubleCoset.mem_doubleCoset.mp hmem

/-- The scalar $`\Gamma_0(N)` double coset is the single right coset represented by its natural
diagonal matrix. The coprimality hypothesis is only needed on the positive branch, matching
the junk-branch convention of {name}`diagCosetGamma0`: at $`c = 0` the representative is the
identity and the statement is the trivial decomposition of $`\Gamma_0(N)` itself. -/
theorem doubleCoset_out_diagCosetGamma0_const_eq_iUnion_rightCosets (c : ℕ)
    (hcN : 0 < c → Nat.Coprime c N) :
    DoubleCoset.doubleCoset
        ((diagCosetGamma0 N ![c, c] fun h ↦ by simpa using hcN (by simpa using h 0)).out :
          GL (Fin 2) ℚ)
        ((Gamma0 N).map (mapGL ℚ)) ((Gamma0 N).map (mapGL ℚ)) =
      ⋃ _ : Unit, MulOpposite.op (natDiagGL 2 ![c, c]) •
        ((Gamma0 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  have hvec : ![c, c] = fun _ : Fin 2 ↦ c := by
    funext i
    fin_cases i <;> rfl
  rw [Set.iUnion_const, diagCosetGamma0_def]
  apply HeckeCoset.doubleCoset_out_mk_eq_rightCoset_of_mem_normalizer
  simpa only [hvec] using natDiagGL_const_mem_normalizer 2 c ((Gamma0 N).map (mapGL ℚ))

/-- *The scalar double coset has degree one*: $`\operatorname{diag}(c, c)` is central, so its
$`\Gamma_0(N)`-double coset is a single right coset. The level-{lean}`N` companion of
{name (scope := "TauCeti.NumberTheory.HeckeRing.GLn.Degree")}`HeckeRing.GLn.degree_diagCoset_const`;
it is what bounds the multiplicity of a product one of whose factors is scalar. -/
@[simp]
theorem degree_diagCosetGamma0_const (c : ℕ)
    (hgcd : (∀ _ : Fin 2, 0 < c) → Nat.Coprime c N) :
    (diagCosetGamma0 N (fun _ ↦ c) hgcd).degree = 1 := by
  rw [diagCosetGamma0_def, HeckeCoset.degree_mk]
  have hnorm := natDiagGL_const_mem_normalizer 2 c ((Gamma0 N).map (mapGL ℚ))
  rw [Subgroup.conjAct_pointwise_smul_eq_self hnorm, Subgroup.relIndex_self]

/-- *A diagonal double coset has determinant prime to {lean}`m`* as soon as $`a_0 a_1` is: the
determinant of $`\operatorname{diag}(a_0, a_1)` is $`a_0 a_1`. At $`m = Q` for an exact divisor $`Q`
of the level this is the hypothesis {forward_lean}`CoprimeDetCoset N Q` under which the Hecke
operator $`T(a_0, a_1)` commutes with the Atkin–Lehner operator $`W_Q`; at $`m = N` it is the one
for the Fricke operator. -/
theorem coprimeDetCoset_diagCosetGamma0_of_coprime {m : ℕ} {a : Fin 2 → ℕ} (ha : ∀ i, 0 < a i)
    (hgcd : (∀ i, 0 < a i) → Nat.Coprime (a 0) N) (h : Nat.Coprime (a 0 * a 1) m) :
    CoprimeDetCoset N m (diagCosetGamma0 N a hgcd) := by
  rw [diagCosetGamma0_def, coprimeDetCoset_mk]
  intro A hA
  obtain rfl : Matrix.diagonal (fun i ↦ (a i : ℤ)) = A := Matrix.map_injective Int.cast_injective
    ((natDiagGL_coe_eq_map_intCast 2 a ha).symm.trans hA)
  simp only [Matrix.det_fin_two, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero]
  rw [← Nat.cast_mul, Int.gcd_natCast_natCast]
  exact h

end HeckeRing.GL2
