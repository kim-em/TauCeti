/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.LinearAlgebra.RootSystem.Basic
public import TauCeti.LinearAlgebra.RootSystem.Rescale
public import TauCeti.LinearAlgebra.RootSystem.Symmetrizer
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt
import TauCeti.LinearAlgebra.RootSystem.Positive
import scripts.DocRoles

set_option doc.verso true

/-!
# The level-$`\mathcal{l}` pairing of a root system

Let $`P` be a reduced crystallographic root pairing over a field $`K` of characteristic zero, with
roots $`\beta \in M` and coroots $`\beta^\vee \in N`, and let $`d` be a symmetrizer of $`P`
({name}`RootPairing.IsSymmetrizer`), such as the numbers $`d_{\beta} = (\beta, \beta)/2` for a
$`W`-invariant form $`(-, -)`, which the quantum group at a root of unity normalizes to be $`1` on
the short roots of each simple factor.

For a positive integer $`\mathcal{l}`, the order of $`q^2` for a root of unity $`q`, the *level of a
root* is $`\mathcal{l}_{\beta} = \mathcal{l} / \gcd(\mathcal{l}, d_{\beta})`
({forward}`TauCeti.rootLevel`), and the *level-$`\mathcal{l}` pairing* $`P_{\mathcal{l}}`
({forward}`RootPairing.levelPairing`) is the root pairing on $`N` and $`M` with roots
$`\beta^\vee/\mathcal{l}_{\beta}` and coroots $`\mathcal{l}_{\beta} \beta`. It is the flip of $`P`
rescaled by the invariant family $`1/\mathcal{l}_{\beta}` ({name}`RootPairing.rescale`), so it has
the reflections of $`P`, and its roots, viewed as functionals
$`x \mapsto \langle x, \beta^\vee \rangle/\mathcal{l}_{\beta}` on the weights, cut out the walls
$`\langle x, \beta^\vee \rangle \in \mathcal{l}_{\beta} \mathbb{Z}` of the affine Weyl group
$`W_{\mathcal{l}}` acting on weights.

The level-$`\mathcal{l}` pairing is reduced and crystallographic:
$`\langle \mathcal{l}_j \alpha_j, \alpha_i^\vee/\mathcal{l}_i \rangle = (g_i/g_j) \langle \alpha_j, \alpha_i^\vee \rangle`
with $`g_{\beta} = \gcd(\mathcal{l}, d_{\beta})`, and $`g_j` divides
$`g_i \langle \alpha_j, \alpha_i^\vee \rangle`
({name}`RootPairing.IsSymmetrizer.gcd_dvd_gcd_mul_pairingIn`). A base $`b` of $`P` gives a base of
$`P_{\mathcal{l}}` on the same simple indices, with simple roots $`\alpha_i^\vee/\mathcal{l}_i`
({forward}`RootPairing.Base.levelPairing`). Its roots span the span of the coroots of $`P` and its
coroots the span of the roots of $`P` ({forward}`RootPairing.rootSpan_levelPairing`,
{forward}`RootPairing.corootSpan_levelPairing`), so $`P_{\mathcal{l}}` is a root system exactly when
the coroots of $`P` span $`N`.

Two cases give the explicit roots of $`P_{\mathcal{l}}` underlying the two descriptions of
$`W_{\mathcal{l}}` in Sawin's Lemma 1 (this file does not define $`W_{\mathcal{l}}`). When
$`d_{\beta}` is prime to $`\mathcal{l}`, $`\mathcal{l}_{\beta} = \mathcal{l}`
({forward}`TauCeti.rootLevel_of_coprime`), and the root of $`P_{\mathcal{l}}` is
$`\beta^\vee/\mathcal{l}`. When $`d_{\beta}` divides $`\mathcal{l}`,
$`\mathcal{l}_{\beta} d_{\beta} = \mathcal{l}` ({forward}`TauCeti.rootLevel_mul_of_dvd`), and the
root of $`P_{\mathcal{l}}` is $`(d_{\beta}/\mathcal{l}) \beta^\vee`; when $`d` comes from a
$`W`-invariant form with $`\beta \mapsto d_{\beta} \beta^\vee`, this is the image of
$`\beta/\mathcal{l}`. For an irreducible root system with lacing number $`m \in \{1, 2, 3\}` and
$`d_{\beta} \in \{1, m\}`, these are the cases $`m \nmid \mathcal{l}` and $`m \mid \mathcal{l}`.

## Main definitions

* {forward}`TauCeti.rootLevel`: the level
  $`\mathcal{l}_{\beta} = \mathcal{l} / \gcd(\mathcal{l}, d_{\beta})` of a root.
* {forward}`RootPairing.levelPairing`: the level-$`\mathcal{l}` pairing, with roots
  $`\beta^\vee/\mathcal{l}_{\beta}` and coroots $`\mathcal{l}_{\beta} \beta`.
* {forward}`RootPairing.Base.levelPairing`: the base of the level-$`\mathcal{l}` pairing given by a
  base of $`P`.

## Main results

* {forward}`RootPairing.pairing_levelPairing`:
  $`\langle \mathcal{l}_j \alpha_j, \alpha_i^\vee/\mathcal{l}_i \rangle = (\mathcal{l}_j/\mathcal{l}_i) \langle \alpha_j, \alpha_i^\vee \rangle`.
* {forward}`RootPairing.instLevelPairingIsCrystallographic`,
  {forward}`RootPairing.instLevelPairingIsReduced`,
  {forward}`RootPairing.instLevelPairingIsIrreducible`: the level-$`\mathcal{l}` pairing is
  crystallographic and reduced, and irreducible when $`P` is.
* {forward}`RootPairing.corootSpan_levelPairing_of_coprime`,
  {forward}`RootPairing.corootSpan_levelPairing_of_dvd` and
  {forward}`RootPairing.corootSpan_levelPairing_eq_map_of_dvd`: the lattice $`M_{\mathcal{l}}`
  spanned by the coroots $`\mathcal{l}_{\beta} \beta` is $`\mathcal{l} \mathbb{Z}\Phi` when every
  $`d_{\beta}` is prime to $`\mathcal{l}`, and $`\mathcal{l} \mathbb{Z}\Phi^\vee` through the form
  when every $`d_{\beta}` divides $`\mathcal{l}` (Sawin, Lemma 1).

## References

* S. F. Sawin, _Quantum groups at roots of unity and modularity_, J. Knot Theory Ramifications
  15 (2006), §2 and Lemma 1.
-/

public section

open Set Function Module Submodule

namespace TauCeti

variable {ι : Type*}

/-- The *level of a root* at level {lean}`ℓ`:
$`\mathcal{l}_{\beta} = \mathcal{l} / \gcd(\mathcal{l}, d_{\beta})` for a symmetrizer {lean}`d`. -/
def rootLevel (d : ι → ℕ) (ℓ : ℕ) (i : ι) : ℕ :=
  ℓ / ℓ.gcd (d i)

variable {d : ι → ℕ} {ℓ : ℕ}

theorem rootLevel_def (i : ι) : rootLevel d ℓ i = ℓ / ℓ.gcd (d i) :=
  (rfl)

theorem rootLevel_mul_gcd (i : ι) : rootLevel d ℓ i * ℓ.gcd (d i) = ℓ :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)

theorem rootLevel_pos [NeZero ℓ] (i : ι) : 0 < rootLevel d ℓ i :=
  Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos ℓ)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ))

theorem rootLevel_cast_ne_zero {K : Type*} [Semiring K] [CharZero K] [NeZero ℓ] (i : ι) :
    (rootLevel d ℓ i : K) ≠ 0 := by
  exact_mod_cast (rootLevel_pos i).ne'

/-- If $`d_{\beta}` is prime to {lean}`ℓ`, then $`\mathcal{l}_{\beta} = \mathcal{l}`. -/
theorem rootLevel_of_coprime {i : ι} (h : ℓ.Coprime (d i)) : rootLevel d ℓ i = ℓ := by
  rw [rootLevel_def, Nat.Coprime.gcd_eq_one h, Nat.div_one]

/-- If $`d_{\beta}` divides {lean}`ℓ`, then $`\mathcal{l}_{\beta} d_{\beta} = \mathcal{l}`. -/
theorem rootLevel_mul_of_dvd {i : ι} (h : d i ∣ ℓ) : rootLevel d ℓ i * d i = ℓ := by
  rw [← Nat.gcd_eq_right h]
  exact rootLevel_mul_gcd i

end TauCeti

namespace RootPairing

open TauCeti

/-- *The level of a root is invariant under the reflections*:
$`\mathcal{l}_{s_i \beta} = \mathcal{l}_{\beta}`. -/
theorem IsSymmetrizer.rootLevel_reflectionPerm {ι R M N : Type*} [CommRing R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {P : RootPairing ι R M N}
    [P.IsCrystallographic] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) (i j : ι) :
    rootLevel d ℓ (P.reflectionPerm i j) = rootLevel d ℓ j := by
  rw [rootLevel_def, rootLevel_def, hd.apply_reflectionPerm]

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) [P.IsCrystallographic]
  [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) [NeZero ℓ]

/-- The unit $`1/\mathcal{l}_{\beta}` by which the level-{lean}`ℓ` pairing rescales the coroot
$`\beta^\vee`. -/
private noncomputable def levelScale (i : ι) : Kˣ :=
  (Units.mk0 (rootLevel d ℓ i : K) (rootLevel_cast_ne_zero i))⁻¹

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem val_levelScale (i : ι) :
    (levelScale (K := K) (d := d) ℓ i : K) = (rootLevel d ℓ i : K)⁻¹ := by
  rw [levelScale, Units.val_inv_eq_inv_val, Units.val_mk0]

omit [Finite ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem val_inv_levelScale (i : ι) :
    ((levelScale (K := K) (d := d) ℓ i)⁻¹ : Kˣ) = (rootLevel d ℓ i : K) := by
  rw [levelScale, inv_inv, Units.val_mk0]

omit [Finite ι] [P.IsReduced] in
include hd in
private theorem levelScale_reflectionPerm (i j : ι) :
    levelScale (K := K) (d := d) ℓ (P.reflectionPerm i j) = levelScale (K := K) (d := d) ℓ j := by
  rw [levelScale, levelScale]
  simp only [hd.rootLevel_reflectionPerm]

omit [Finite ι] [P.IsReduced] in
include hd in
private theorem inv_levelScale_reflectionPerm (i j : ι) :
    (levelScale (K := K) (d := d) ℓ (P.reflectionPerm i j))⁻¹ =
      (levelScale (K := K) (d := d) ℓ j)⁻¹ := by
  rw [levelScale_reflectionPerm P hd]

/-- *The level-{lean}`ℓ` pairing* $`P_{\mathcal{l}}` of a root pairing {lean}`P` with symmetrizer
{lean}`d`: the root pairing on the coweights and weights of {lean}`P` with roots
$`\beta^\vee/\mathcal{l}_{\beta}` and coroots $`\mathcal{l}_{\beta} \beta`, where
$`\mathcal{l}_{\beta} = \mathcal{l} / \gcd(\mathcal{l}, d_{\beta})`. It is the flip of {lean}`P`
rescaled by $`1/\mathcal{l}_{\beta}`. -/
noncomputable def levelPairing : RootPairing ι K N M :=
  P.flip.rescale (levelScale (K := K) (d := d) ℓ) (levelScale_reflectionPerm P hd ℓ)
    (injective_smul_root P.flip (levelScale_reflectionPerm P hd ℓ))
    (injective_smul_root P (c := fun i ↦ (levelScale (K := K) (d := d) ℓ i)⁻¹)
      (inv_levelScale_reflectionPerm P hd ℓ))

-- The lemmas below close with `P.flip.root i = P.coroot i` and the like, which hold by
-- definition of `RootPairing.flip`.

@[simp]
theorem levelPairing_toLinearMap : (P.levelPairing hd ℓ).toLinearMap = P.toLinearMap.flip :=
  P.flip.rescale_toLinearMap _ _ _

/-- The roots of the level-{lean}`ℓ` pairing are the coroots $`\beta^\vee` scaled by
$`1/\mathcal{l}_{\beta}`. -/
@[simp]
theorem levelPairing_root (i : ι) :
    (P.levelPairing hd ℓ).root i = (rootLevel d ℓ i : K)⁻¹ • P.coroot i := by
  refine (P.flip.rescale_root _ _ _ i).trans ?_
  rw [val_levelScale]
  rfl

/-- The coroots of the level-{lean}`ℓ` pairing are the roots $`\beta` scaled by
$`\mathcal{l}_{\beta}`. -/
@[simp]
theorem levelPairing_coroot (i : ι) :
    (P.levelPairing hd ℓ).coroot i = (rootLevel d ℓ i : K) • P.root i := by
  refine (P.flip.rescale_coroot _ _ _ i).trans ?_
  rw [Units.smul_def, val_inv_levelScale]
  rfl

@[simp]
theorem levelPairing_reflectionPerm (i : ι) :
    (P.levelPairing hd ℓ).reflectionPerm i = P.reflectionPerm i :=
  P.flip.rescale_reflectionPerm _ _ _ i

/-- The level-{lean}`ℓ` pairing has the coreflections of {lean}`P` as its reflections. -/
@[simp]
theorem reflection_levelPairing (i : ι) :
    (P.levelPairing hd ℓ).reflection i = P.coreflection i :=
  P.flip.reflection_rescale _ _ _ i

/-- The level-{lean}`ℓ` pairing has the reflections of {lean}`P` as its coreflections. -/
@[simp]
theorem coreflection_levelPairing (i : ι) :
    (P.levelPairing hd ℓ).coreflection i = P.reflection i :=
  P.flip.coreflection_rescale _ _ _ i

/-- $`\langle \mathcal{l}_j \alpha_j, \alpha_i^\vee/\mathcal{l}_i \rangle` =
$`(\mathcal{l}_j/\mathcal{l}_i) \langle \alpha_j, \alpha_i^\vee \rangle`.
-/
@[simp]
theorem pairing_levelPairing (i j : ι) :
    (P.levelPairing hd ℓ).pairing i j =
      (rootLevel d ℓ i : K)⁻¹ * rootLevel d ℓ j * P.pairing j i := by
  refine (P.flip.pairing_rescale _ _ _ i j).trans ?_
  rw [val_levelScale, val_inv_levelScale, pairing_flip]

/-- $`\langle \mathcal{l}_j \alpha_j, \alpha_i^\vee/\mathcal{l}_i \rangle \gcd(\mathcal{l}, d_j)` =
$`\gcd(\mathcal{l}, d_i) \langle \alpha_j, \alpha_i^\vee \rangle`.
-/
theorem pairing_levelPairing_mul_gcd (i j : ι) :
    (P.levelPairing hd ℓ).pairing i j * (ℓ.gcd (d j) : K) =
      (ℓ.gcd (d i) : K) * P.pairing j i := by
  have hi : (rootLevel d ℓ i : K) * ℓ.gcd (d i) = ℓ := by exact_mod_cast rootLevel_mul_gcd i
  have hj : (rootLevel d ℓ j : K) * ℓ.gcd (d j) = ℓ := by exact_mod_cast rootLevel_mul_gcd j
  have hi0 : (rootLevel d ℓ i : K) ≠ 0 := rootLevel_cast_ne_zero i
  rw [pairing_levelPairing]
  field_simp
  linear_combination (P.pairing j i) * (hj - hi)

/-- *The level-{lean}`ℓ` pairing is crystallographic.* -/
instance instLevelPairingIsCrystallographic : (P.levelPairing hd ℓ).IsCrystallographic := by
  refine ⟨fun i j ↦ ?_⟩
  obtain ⟨z, hz⟩ := hd.gcd_dvd_gcd_mul_pairingIn ℓ i j
  refine ⟨z, ?_⟩
  have hj0 : (ℓ.gcd (d j) : K) ≠ 0 := by
    exact_mod_cast (Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ)).ne'
  have hp : P.pairing j i = (P.pairingIn ℤ j i : K) := by
    rw [← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, eq_intCast]
  have hz' : ((ℓ.gcd (d i) : ℕ) : K) * P.pairing j i = (ℓ.gcd (d j) : K) * z := by
    rw [hp]
    exact_mod_cast hz
  rw [algebraMap_int_eq, eq_intCast]
  apply mul_left_cancel₀ hj0
  rw [← hz', ← pairing_levelPairing_mul_gcd, mul_comm]

/-- *The level-{lean}`ℓ` pairing is reduced.* -/
instance instLevelPairingIsReduced : (P.levelPairing hd ℓ).IsReduced := by
  exact P.flip.instRescaleIsReduced _ _ _

/-- *The level-{lean}`ℓ` pairing of an irreducible pairing is irreducible.* -/
instance instLevelPairingIsIrreducible [P.IsIrreducible] : (P.levelPairing hd ℓ).IsIrreducible :=
  P.flip.instRescaleIsIrreducible _ _ _

/-- $`\langle \mathcal{l}_j \alpha_j, \alpha_i^\vee/\mathcal{l}_i \rangle \gcd(\mathcal{l}, d_j)` =
$`\gcd(\mathcal{l}, d_i) \langle \alpha_j, \alpha_i^\vee \rangle`,
as integers. -/
theorem pairingIn_levelPairing_mul_gcd (i j : ι) :
    (P.levelPairing hd ℓ).pairingIn ℤ i j * ℓ.gcd (d j) = ℓ.gcd (d i) * P.pairingIn ℤ j i := by
  have h := P.pairing_levelPairing_mul_gcd hd ℓ i j
  rw [← (P.levelPairing hd ℓ).algebraMap_pairingIn ℤ, ← P.algebraMap_pairingIn ℤ,
    algebraMap_int_eq, eq_intCast, eq_intCast] at h
  exact_mod_cast h

/-- The roots of the level-{lean}`ℓ` pairing span the span of the coroots of {lean}`P`. -/
theorem rootSpan_levelPairing : (P.levelPairing hd ℓ).rootSpan K = P.corootSpan K :=
  P.flip.rootSpan_rescale _ _ _

/-- The coroots of the level-{lean}`ℓ` pairing span the span of the roots of {lean}`P`. -/
theorem corootSpan_levelPairing : (P.levelPairing hd ℓ).corootSpan K = P.rootSpan K :=
  P.flip.corootSpan_rescale _ _ _

/-- If $`d_{\beta}` is prime to {lean}`ℓ`, the root $`\beta^\vee/\mathcal{l}_{\beta}` of the
level-{lean}`ℓ` pairing is $`\beta^\vee/\mathcal{l}`. -/
theorem levelPairing_root_of_coprime {i : ι} (h : ℓ.Coprime (d i)) :
    (P.levelPairing hd ℓ).root i = (ℓ : K)⁻¹ • P.coroot i := by
  rw [levelPairing_root, rootLevel_of_coprime h]

/-- If $`d_{\beta}` divides {lean}`ℓ`, the root $`\beta^\vee/\mathcal{l}_{\beta}` of the
level-{lean}`ℓ` pairing is $`(d_{\beta}/\mathcal{l}) \beta^\vee`. -/
theorem levelPairing_root_of_dvd {i : ι} (h : d i ∣ ℓ) :
    (P.levelPairing hd ℓ).root i = ((d i : K) / ℓ) • P.coroot i := by
  have h' : (rootLevel d ℓ i : K) * d i = ℓ := by exact_mod_cast rootLevel_mul_of_dvd h
  have hd0 : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  rw [levelPairing_root, ← h', div_mul_cancel_right₀ hd0]

/-- The roots of the level-{lean}`ℓ` pairing as functionals on {lean}`M`:
$`x \mapsto \langle x, \beta^\vee \rangle/\mathcal{l}_{\beta}`. -/
@[simp]
theorem root'_levelPairing (i : ι) (x : M) :
    (P.levelPairing hd ℓ).root' i x = (rootLevel d ℓ i : K)⁻¹ * P.coroot' i x := by
  simp [root', coroot', levelPairing_toLinearMap, levelPairing_root]

/-- The lattice $`M_{\mathcal{l}}` of the level-{lean}`ℓ` pairing is spanned by the
$`\mathcal{l}_{\beta} \beta`. -/
theorem corootSpan_levelPairing_int :
    (P.levelPairing hd ℓ).corootSpan ℤ =
      span ℤ (range fun i ↦ (rootLevel d ℓ i : K) • P.root i) := by
  rw [corootSpan]
  congr 2
  ext i
  exact P.levelPairing_coroot hd ℓ i

/-- When every $`d_{\beta}` is prime to {lean}`ℓ`, the lattice $`M_{\mathcal{l}}` is
$`\mathcal{l} \mathbb{Z}\Phi`. -/
theorem corootSpan_levelPairing_of_coprime (h : ∀ i, ℓ.Coprime (d i)) :
    (P.levelPairing hd ℓ).corootSpan ℤ = span ℤ (range fun i ↦ (ℓ : K) • P.root i) := by
  simp only [corootSpan_levelPairing_int, rootLevel_of_coprime (h _)]

/-- When every $`d_{\beta}` divides {lean}`ℓ`, the lattice $`M_{\mathcal{l}}` is spanned by the
$`(\mathcal{l}/d_{\beta}) \beta`. -/
theorem corootSpan_levelPairing_of_dvd (h : ∀ i, d i ∣ ℓ) :
    (P.levelPairing hd ℓ).corootSpan ℤ =
      span ℤ (range fun i ↦ ((ℓ : K) / d i) • P.root i) := by
  rw [corootSpan_levelPairing_int]
  congr! with i
  have hdi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  rw [eq_div_iff hdi]
  exact_mod_cast rootLevel_mul_of_dvd (h i)

/-- When every $`d_{\beta}` divides {lean}`ℓ`, the lattice $`M_{\mathcal{l}}` is
$`\mathcal{l} \mathbb{Z}\Phi^\vee` through any linear map $`\varphi : N \to M` with
$`d_{\beta} \varphi(\beta^\vee) = \beta`, such as the inverse of the map
$`\beta \mapsto d_{\beta} \beta^\vee` given by an invariant form. -/
theorem corootSpan_levelPairing_eq_map_of_dvd (h : ∀ i, d i ∣ ℓ) {φ : N →ₗ[K] M}
    (hφ : ∀ i, (d i : K) • φ (P.coroot i) = P.root i) :
    (P.levelPairing hd ℓ).corootSpan ℤ =
      (span ℤ (range fun i ↦ (ℓ : K) • P.coroot i)).map (φ.restrictScalars ℤ) := by
  rw [corootSpan_levelPairing_of_dvd P hd ℓ h, map_span, ← range_comp]
  congr! with i
  have hdi : (d i : K) ≠ 0 := by exact_mod_cast (hd.pos i).ne'
  simp only [comp_apply, LinearMap.coe_restrictScalars, map_smul]
  rw [← hφ i, smul_smul, div_mul_cancel₀ _ hdi]

/-- The roots of the level-{lean}`ℓ` pairing vanish on a weight exactly when the coroots of
{lean}`P` do: the central kernel of the flip of $`P_{\mathcal{l}}` is that of {lean}`P`. -/
@[simp]
theorem corootKer_flip_levelPairing : (P.levelPairing hd ℓ).flip.corootKer = P.corootKer := by
  ext x
  simp [mem_corootKer, rootLevel_cast_ne_zero (K := K) (ℓ := ℓ) (d := d)]

namespace Base

variable {P}

/-- *The base of the level-{lean}`ℓ` pairing*: for a base {lean}`b` of {lean}`P`, the scaled simple
coroots $`\alpha_i^\vee/\mathcal{l}_i`, $`i` in {lean}`b.support`, are a base of the level-{lean}`ℓ`
pairing. -/
noncomputable def levelPairing (b : P.Base) : (P.levelPairing hd ℓ).Base :=
  -- distinct simple roots keep the sign of their pairing, since `⟨ℓⱼ αⱼ, αᵢ^∨/ℓᵢ⟩` is a positive
  -- multiple of `⟨αⱼ, αᵢ^∨⟩`, and every root and coroot lies in the `ℤ`-span of the simple ones
  Base.mkOfPairwiseLEZero (P.levelPairing hd ℓ) (s := b.support)
    (by
      unfold LinearIndepOn
      convert b.linearIndepOn_coroot.linearIndependent.units_smul
        (fun i : b.support ↦ Units.mk0 ((rootLevel d ℓ i : K)⁻¹)
          (inv_ne_zero (rootLevel_cast_ne_zero (d := d) (ℓ := ℓ) (i : ι)))) using 1
      ext i
      simp)
    (fun i hi j hj hij ↦ by
      have h := P.pairingIn_levelPairing_mul_gcd hd ℓ i j
      have hle := b.pairingIn_le_zero_of_ne (Ne.symm hij) hj hi
      have hpos : (0 : ℤ) < ℓ.gcd (d j) := by
        exact_mod_cast Nat.gcd_pos_of_pos_left _ (NeZero.pos ℓ)
      nlinarith)
    (b.root_mem_span_int_of_reflectionPerm_eq (P.levelPairing hd ℓ).flip
      (P.levelPairing_reflectionPerm hd ℓ))
    (b.root_mem_span_int_of_reflectionPerm_eq (P.levelPairing hd ℓ)
      (P.levelPairing_reflectionPerm hd ℓ))

@[simp]
theorem levelPairing_support (b : P.Base) : (b.levelPairing hd ℓ).support = b.support :=
  Base.mkOfPairwiseLEZero_support ..

/-- *A root is positive for the base of the level-{lean}`ℓ` pairing exactly when it is positive for
{lean}`b`.* -/
@[simp]
theorem isPos_levelPairing_iff (b : P.Base) (i : ι) : (b.levelPairing hd ℓ).IsPos i ↔ b.IsPos i :=
  b.isPos_iff_of_reflectionPerm_eq (b.levelPairing hd ℓ) (levelPairing_support hd ℓ b)
    (fun i j ↦ by rw [levelPairing_reflectionPerm]) i

end Base

end RootPairing
