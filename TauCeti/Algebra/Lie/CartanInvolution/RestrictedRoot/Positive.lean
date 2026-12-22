/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Decomposition
public import Mathlib.Algebra.Lie.Engel
import scripts.DocRoles

set_option doc.verso true

/-!
# The positive restricted root space $`\mathfrak{n}`

Let $`\mathfrak{a}` be a submodule of a Lie algebra $`L` over an ordered ring and
$`H_0 \in \mathfrak{a}`. The restricted roots $`\lambda` with $`\lambda(H_0) > 0` form the positive
system $`\Sigma^+` cut out by $`H_0`, and the sum of their restricted root spaces is

$`\mathfrak{n} = \bigoplus_{\lambda \in \Sigma^+} \mathfrak{g}_{\lambda}`
({forward}`Submodule.positiveRestrictedRootSpace` applied to $`\mathfrak{a}` and $`H_0`).

Since $`[\mathfrak{g}_{\lambda}, \mathfrak{g}_{\mu}] \subseteq \mathfrak{g}_{\lambda + \mu}` and
$`\lambda(H_0) > 0`, $`\mu(H_0) \ge 0` give $`(\lambda + \mu)(H_0) > 0`, the space $`\mathfrak{n}`
is a Lie subalgebra ({forward}`Submodule.positiveRestrictedRootSubalgebra`), normalized by
$`\mathfrak{a}` and by the centralizer $`\mathfrak{g}_0` of $`\mathfrak{a}`. If $`L` is Noetherian,
each $`\operatorname{ad}(x)`, $`x \in \mathfrak{n}`, strictly raises the value at $`H_0` of the
restricted roots involved, which takes finitely many values, so a power of $`\operatorname{ad}(x)`
kills $`\mathfrak{n}` and $`\mathfrak{n}` is a nilpotent Lie algebra. If moreover the restricted
root spaces span $`L`, $`\operatorname{ad}(x)` is nilpotent on $`L`, and by Engel's theorem
$`\mathfrak{n}` acts nilpotently on $`L`. For an automorphism $`\theta` with
$`\mathfrak{a} \subseteq \mathfrak{p}`, $`\theta` maps $`\mathfrak{n}` onto the negative counterpart
$`\mathfrak{n}^- = \operatorname{positiveRestrictedRootSpace}(\mathfrak{a}, -H_0)`, and
$`\mathfrak{g}_0 + \mathfrak{n}` meets $`\mathfrak{n}^-` trivially.

For a Cartan involution of a real Lie algebra and an abelian $`\mathfrak{a} \subseteq \mathfrak{p}`
these hypotheses hold. For $`\mathfrak{a}` maximal abelian and $`H_0` regular, $`\mathfrak{n}` is
the Lie algebra of the nilpotent factor $`N` of the Iwasawa decomposition $`G = KAN` of a real
semisimple Lie group, and an ideal of the minimal parabolic subalgebra
$`\mathfrak{g}_0 \oplus \mathfrak{n} = \mathfrak{m} \oplus \mathfrak{a} \oplus \mathfrak{n}`. The
Lie algebra decompositions
$`\mathfrak{g}_0 = \mathfrak{n}^- \oplus \mathfrak{g}_0 \oplus \mathfrak{n}` and
$`\mathfrak{g}_0 = \mathfrak{k} \oplus \mathfrak{a} \oplus \mathfrak{n}` are in
{module -checked}`TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.Iwasawa`.

## Main definitions

* {forward}`Submodule.positiveRestrictedRootSpace`: the sum $`\mathfrak{n}` of the restricted root
  spaces of the restricted roots positive at $`H_0`.
* {forward}`Submodule.positiveRestrictedRootSubalgebra`: $`\mathfrak{n}` as a Lie subalgebra.

## Main results

* {forward}`Submodule.positiveRestrictedRootSpace_le_iff`: $`\mathfrak{n} \le N` exactly when
  $`\mathfrak{g}_{\lambda} \le N` for every $`\lambda` with $`\lambda(H_0) > 0`;
  {forward}`Submodule.apply_mem_of_mem_positiveRestrictedRootSpace` is its form for the image of
  $`\mathfrak{n}` under a linear map.
* {forward}`Submodule.lie_mem_positiveRestrictedRootSpace`:
  $`[\mathfrak{n}, \mathfrak{n}] \subseteq \mathfrak{n}`.
* {forward}`Submodule.lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace`:
  $`[\mathfrak{g}_{\mu}, \mathfrak{n}] \subseteq \mathfrak{n}` for $`\mu(H_0) \ge 0`, in particular
  for $`\mu = 0`.
* {forward}`Submodule.lie_mem_positiveRestrictedRootSpace_of_mem`:
  $`[\mathfrak{a}, \mathfrak{n}] \subseteq \mathfrak{n}`.
* {forward}`Submodule.disjoint_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace`:
  $`\mathfrak{g}_0 + \mathfrak{n}` and $`\mathfrak{n}^-` are independent;
  {forward}`Submodule.disjoint_restrictedRootSpace_zero_positiveRestrictedRootSpace` and
  {forward}`Submodule.disjoint_positiveRestrictedRootSpace`:
  $`\mathfrak{g}_0 \cap \mathfrak{n} = 0`, and $`\mathfrak{a} \cap \mathfrak{n} = 0` for abelian
  $`\mathfrak{a}`.
* {forward}`LieEquiv.map_positiveRestrictedRootSpace`: $`\theta \mathfrak{n} = \mathfrak{n}^-` for
  $`\mathfrak{a} \subseteq \mathfrak{p}`.
* {forward}`Submodule.lieRing_isNilpotent_positiveRestrictedRootSubalgebra`: $`\mathfrak{n}` is a
  nilpotent Lie algebra if $`L` is torsion-free and Noetherian over a linearly ordered commutative
  ring; {forward}`LieEquiv.IsCartanInvolution.lieRing_isNilpotent_positiveRestrictedRootSubalgebra`
  is its form for a Lie algebra with a Cartan involution.
* {forward}`Submodule.isNilpotent_ad_of_mem_positiveRestrictedRootSpace`,
  {forward}`Submodule.lieModule_isNilpotent_positiveRestrictedRootSubalgebra`: if moreover the
  restricted root spaces span $`L`, $`\operatorname{ad}(x)` is nilpotent for $`x \in \mathfrak{n}`
  and $`\mathfrak{n}` acts nilpotently on $`L`.
* {forward}`LieEquiv.IsCartanInvolution.lieModule_isNilpotent_positiveRestrictedRootSubalgebra`: the
  same for a Cartan involution of a real Lie algebra and an abelian
  $`\mathfrak{a} \subseteq \mathfrak{p}`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4, Proposition 6.40 and
  the definition of $`\mathfrak{n}` before Proposition 6.43.
-/

public section

open LieAlgebra Module

namespace Submodule

section Preorder

variable {R L : Type*} [CommRing R] [Preorder R] [LieRing L] [LieAlgebra R L]
  {𝔞 : Submodule R L} {H₀ : 𝔞} {μ : Dual R 𝔞} {x y : L}

/-- The positive restricted root space
$`\mathfrak{n} = \bigoplus_{\lambda \in \Sigma^+} \mathfrak{g}_{\lambda}` of a submodule {lean}`𝔞`
and $`H_0 \in \mathfrak{a}`: the sum of the restricted root spaces $`\mathfrak{g}_{\lambda}` of the
restricted roots $`\lambda` with $`\lambda(H_0) > 0`. -/
def positiveRestrictedRootSpace (𝔞 : Submodule R L) (H₀ : 𝔞) : Submodule R L :=
  ⨆ (μ ∈ 𝔞.restrictedRoots) (_ : 0 < μ H₀), 𝔞.restrictedRootSpace μ

/-- $`\mathfrak{n}` is the sum of the restricted root spaces of all functionals positive at
{lean}`H₀`: those that are not restricted roots contribute $`0`. -/
theorem positiveRestrictedRootSpace_eq_iSup :
    𝔞.positiveRestrictedRootSpace H₀ =
      ⨆ (μ : Dual R 𝔞) (_ : 0 < μ H₀), 𝔞.restrictedRootSpace μ := by
  refine le_antisymm (iSup₂_le fun μ _ ↦ iSup_le fun h ↦ le_iSup₂_of_le μ h le_rfl)
    (iSup₂_le fun μ h ↦ ?_)
  by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
  · exact hbot.le.trans bot_le
  have hμ : μ ≠ 0 := by
    rintro rfl
    exact lt_irrefl _ h
  exact le_iSup₂_of_le μ (mem_restrictedRoots.mpr ⟨hμ, hbot⟩) (le_iSup_of_le h le_rfl)

/-- $`\mathfrak{n}` contains the restricted root space of every functional positive at {lean}`H₀`.
-/
theorem restrictedRootSpace_le_positiveRestrictedRootSpace (h : 0 < μ H₀) :
    𝔞.restrictedRootSpace μ ≤ 𝔞.positiveRestrictedRootSpace H₀ := by
  rw [positiveRestrictedRootSpace_eq_iSup]
  exact le_iSup₂_of_le μ h le_rfl

/-- $`\mathfrak{n}` lies in a submodule {lean}`N` exactly when {lean}`N` contains the restricted
root space of every functional positive at {lean}`H₀`. -/
theorem positiveRestrictedRootSpace_le_iff {N : Submodule R L} :
    𝔞.positiveRestrictedRootSpace H₀ ≤ N ↔
      ∀ μ : Dual R 𝔞, 0 < μ H₀ → 𝔞.restrictedRootSpace μ ≤ N := by
  rw [positiveRestrictedRootSpace_eq_iSup]
  exact iSup₂_le_iff

/-- A linear map sends $`\mathfrak{n}` into a submodule {lean}`N` when it sends the restricted root
space of every functional positive at {lean}`H₀` into {lean}`N`. -/
theorem apply_mem_of_mem_positiveRestrictedRootSpace {M : Type*} [AddCommGroup M] [Module R M]
    {N : Submodule R M} (f : L →ₗ[R] M)
    (hf : ∀ μ : Dual R 𝔞, 0 < μ H₀ → ∀ z ∈ 𝔞.restrictedRootSpace μ, f z ∈ N)
    (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) : f y ∈ N :=
  mem_comap.mp <| positiveRestrictedRootSpace_le_iff.mpr
    (fun μ hμ z hz ↦ mem_comap.mpr (hf μ hμ z hz)) hy

/-- *{lean}`𝔞` normalizes $`\mathfrak{n}`*: $`[x, y] \in \mathfrak{n}` for $`x \in \mathfrak{a}` and
$`y \in \mathfrak{n}`. -/
theorem lie_mem_positiveRestrictedRootSpace_of_mem (hx : x ∈ 𝔞)
    (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) :
    ⁅x, y⁆ ∈ 𝔞.positiveRestrictedRootSpace H₀ := by
  rw [← ad_apply R]
  refine apply_mem_of_mem_positiveRestrictedRootSpace _ (fun μ hμ z hz ↦ ?_) hy
  rw [ad_apply, mem_restrictedRootSpace.mp hz ⟨x, hx⟩]
  exact smul_mem _ _ (restrictedRootSpace_le_positiveRestrictedRootSpace hμ hz)

/-- The zero subspace has $`\mathfrak{n} = 0`: it has no restricted roots. -/
@[simp]
theorem positiveRestrictedRootSpace_bot (H₀ : (⊥ : Submodule R L)) :
    (⊥ : Submodule R L).positiveRestrictedRootSpace H₀ = ⊥ := by
  simp [positiveRestrictedRootSpace]

/-- $`\mathfrak{g}_0` and $`\mathfrak{n}` are independent. -/
theorem disjoint_restrictedRootSpace_zero_positiveRestrictedRootSpace [IsDomain R]
    [IsTorsionFree R L] :
    Disjoint (𝔞.restrictedRootSpace 0) (𝔞.positiveRestrictedRootSpace H₀) := by
  refine (iSupIndep_restrictedRootSpace.disjoint_biSup (y := {μ | 0 < μ H₀})
    (by simp)).mono_right ?_
  exact positiveRestrictedRootSpace_le_iff.mpr fun μ hμ ↦ le_biSup _ hμ

/-- An abelian submodule {lean}`𝔞` and $`\mathfrak{n}` are independent. -/
theorem disjoint_positiveRestrictedRootSpace [IsDomain R] [IsTorsionFree R L]
    (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) : Disjoint 𝔞 (𝔞.positiveRestrictedRootSpace H₀) :=
  disjoint_restrictedRootSpace_zero_positiveRestrictedRootSpace.mono_left
    (le_restrictedRootSpace_zero hab)

end Preorder

section OrderedRing

variable {R L : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R] [LieRing L]
  [LieAlgebra R L] {𝔞 : Submodule R L} {H₀ : 𝔞} {μ : Dual R 𝔞} {x y : L}

/-- *$`[\mathfrak{g}_{\mu}, \mathfrak{n}] \subseteq \mathfrak{n}` for $`\mu(H_0) \ge 0`*: the
bracket raises the value at {lean}`H₀`. -/
theorem lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace (hμ : 0 ≤ μ H₀)
    (hx : x ∈ 𝔞.restrictedRootSpace μ) (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) :
    ⁅x, y⁆ ∈ 𝔞.positiveRestrictedRootSpace H₀ := by
  rw [← ad_apply R]
  refine apply_mem_of_mem_positiveRestrictedRootSpace _ (fun ν hν z hz ↦ ?_) hy
  rw [ad_apply]
  refine restrictedRootSpace_le_positiveRestrictedRootSpace ?_ (lie_mem_restrictedRootSpace hx hz)
  rw [LinearMap.add_apply]
  exact add_pos_of_nonneg_of_pos hμ hν

/-- *The centralizer $`\mathfrak{g}_0` of {lean}`𝔞` normalizes $`\mathfrak{n}`.* -/
theorem lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace_zero
    (hx : x ∈ 𝔞.restrictedRootSpace 0) (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) :
    ⁅x, y⁆ ∈ 𝔞.positiveRestrictedRootSpace H₀ :=
  lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace le_rfl hx hy

/-- *$`\mathfrak{n}` is closed under the bracket.* -/
theorem lie_mem_positiveRestrictedRootSpace (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀)
    (hy : y ∈ 𝔞.positiveRestrictedRootSpace H₀) : ⁅x, y⁆ ∈ 𝔞.positiveRestrictedRootSpace H₀ := by
  rw [← lie_skew, neg_mem_iff, ← ad_apply R]
  refine apply_mem_of_mem_positiveRestrictedRootSpace _ (fun μ hμ z hz ↦ ?_) hx
  rw [ad_apply, ← lie_skew, neg_mem_iff]
  exact lie_mem_positiveRestrictedRootSpace_of_mem_restrictedRootSpace hμ.le hz hy

variable (𝔞 H₀) in
/-- The positive restricted root space
$`\mathfrak{n} = \bigoplus_{\lambda \in \Sigma^+} \mathfrak{g}_{\lambda}` as a Lie subalgebra. -/
def positiveRestrictedRootSubalgebra : LieSubalgebra R L where
  toSubmodule := 𝔞.positiveRestrictedRootSpace H₀
  lie_mem' := lie_mem_positiveRestrictedRootSpace

@[simp]
theorem toSubmodule_positiveRestrictedRootSubalgebra :
    (𝔞.positiveRestrictedRootSubalgebra H₀).toSubmodule = 𝔞.positiveRestrictedRootSpace H₀ :=
  SetLike.ext fun _ ↦ Iff.rfl

@[simp]
theorem mem_positiveRestrictedRootSubalgebra :
    x ∈ 𝔞.positiveRestrictedRootSubalgebra H₀ ↔ x ∈ 𝔞.positiveRestrictedRootSpace H₀ :=
  Iff.rfl

/-- $`\mathfrak{n}^- = \operatorname{positiveRestrictedRootSpace}(\mathfrak{a}, -H_0)` is the sum of
the restricted root spaces of the functionals negative at {lean}`H₀`. -/
theorem positiveRestrictedRootSpace_neg_le_iff {N : Submodule R L} :
    𝔞.positiveRestrictedRootSpace (-H₀) ≤ N ↔
      ∀ μ : Dual R 𝔞, μ H₀ < 0 → 𝔞.restrictedRootSpace μ ≤ N := by
  simp only [positiveRestrictedRootSpace_le_iff, map_neg, neg_pos]

/-- *$`\mathfrak{g}_0 + \mathfrak{n}` and $`\mathfrak{n}^-` are independent*: the restricted root
spaces of functionals with $`\lambda(H_0) \ge 0` and with $`\lambda(H_0) < 0` are independent. -/
theorem disjoint_restrictedRootSpace_zero_sup_positiveRestrictedRootSpace [IsDomain R]
    [IsTorsionFree R L] :
    Disjoint (𝔞.restrictedRootSpace 0 ⊔ 𝔞.positiveRestrictedRootSpace H₀)
      (𝔞.positiveRestrictedRootSpace (-H₀)) := by
  refine (iSupIndep_restrictedRootSpace.disjoint_biSup_biSup
    (s := {μ | 0 ≤ μ H₀}) (t := {μ | μ H₀ < 0})
    (Set.disjoint_left.mpr fun μ h h' ↦ not_lt_of_ge h h')).mono
    (sup_le (le_biSup _ (by simp))
      (positiveRestrictedRootSpace_le_iff.mpr fun μ hμ ↦ le_biSup _ hμ.le))
    (positiveRestrictedRootSpace_neg_le_iff.mpr fun μ hμ ↦ le_biSup _ hμ)

end OrderedRing

/-! ### Nilpotence of $`\mathfrak{n}` -/

section LinearOrderedRing

variable {K L : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {𝔞 : Submodule K L} {H₀ : 𝔞} {ν : Dual K 𝔞} {x z : L}

/-- {forward_lean}`ad x`, $`x \in \mathfrak{n}`, carries $`\mathfrak{g}_{\nu}` into the sum of the
restricted root spaces of the functionals whose value at {lean}`H₀` exceeds $`\nu(H_0)`. -/
private theorem lie_mem_iSup_lt_of_mem_positiveRestrictedRootSpace
    (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀) (hz : z ∈ 𝔞.restrictedRootSpace ν) :
    ⁅x, z⁆ ∈ ⨆ (μ : Dual K 𝔞) (_ : ν H₀ < μ H₀), 𝔞.restrictedRootSpace μ := by
  rw [← lie_skew, neg_mem_iff, ← ad_apply K]
  refine apply_mem_of_mem_positiveRestrictedRootSpace _ (fun μ hμ y hy ↦ ?_) hx
  have hlt : ν H₀ < (ν + μ) H₀ := by
    rw [LinearMap.add_apply]
    exact lt_add_of_pos_right _ hμ
  rw [ad_apply]
  exact mem_iSup_of_mem (ν + μ) (mem_iSup_of_mem hlt (lie_mem_restrictedRootSpace hz hy))

/-- {forward_lean}`ad x`, $`x \in \mathfrak{n}`, has a power killing the sum of the restricted root
spaces of the functionals whose value at {lean}`H₀` exceeds {lean}`t`. -/
private theorem exists_iSup_lt_le_ker_ad_pow [IsTorsionFree K L] [IsNoetherian K L]
    (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀) (t : K) :
    ∃ n : ℕ, ⨆ (μ : Dual K 𝔞) (_ : t < μ H₀), 𝔞.restrictedRootSpace μ ≤
      LinearMap.ker ((ad K L x) ^ n) := by
  have hfin : {μ : Dual K 𝔞 | 𝔞.restrictedRootSpace μ ≠ ⊥}.Finite :=
    finite_ne_bot_of_iSupIndep iSupIndep_restrictedRootSpace
  set F := hfin.toFinset
  -- By induction on the number of nonzero restricted root spaces with value `> t` at `H₀`, a power
  -- of `ad x` bounded by that number kills their sum.
  have key (n : ℕ) : ∀ t : K, (F.filter (t < · H₀)).card ≤ n →
      ⨆ (μ : Dual K 𝔞) (_ : t < μ H₀), 𝔞.restrictedRootSpace μ ≤
        LinearMap.ker ((ad K L x) ^ n) := by
    induction n with
    | zero =>
      intro t ht
      refine iSup₂_le fun μ hμ ↦ ?_
      by_contra hbot
      have hmem : μ ∈ F.filter (t < · H₀) := by
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, F]
        exact ⟨fun h ↦ hbot (h.le.trans bot_le), hμ⟩
      exact (Finset.card_pos.mpr ⟨μ, hmem⟩).ne' (Nat.le_zero.mp ht)
    | succ n ih =>
      intro t ht
      refine iSup₂_le fun μ hμ ↦ ?_
      by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
      · exact hbot.le.trans bot_le
      intro z hz
      have hsub : F.filter (μ H₀ < · H₀) ⊂ F.filter (t < · H₀) := by
        refine (Finset.ssubset_iff_of_subset fun ν h ↦ ?_).mpr ⟨μ, ?_, ?_⟩
        · simp only [Finset.mem_filter] at h ⊢
          exact ⟨h.1, hμ.trans h.2⟩
        · simp only [Finset.mem_filter, Set.Finite.mem_toFinset, F]
          exact ⟨hbot, hμ⟩
        · simp
      have hz' := ih (μ H₀) (by have := Finset.card_lt_card hsub; omega)
        (lie_mem_iSup_lt_of_mem_positiveRestrictedRootSpace hx hz)
      rw [LinearMap.mem_ker, pow_succ, mul_apply_eq_comp, ad_apply]
      exact LinearMap.mem_ker.mp hz'
  exact ⟨_, key _ t le_rfl⟩

/-- *{forward_lean}`ad x` is nilpotent for $`x \in \mathfrak{n}`.* If the restricted root spaces of
{lean}`𝔞` span a torsion-free Noetherian Lie algebra {lean}`L` over a linearly ordered commutative
ring, then {forward_lean}`ad x` is nilpotent for every {lean}`x` in the positive restricted root
space $`\mathfrak{n}`. -/
theorem isNilpotent_ad_of_mem_positiveRestrictedRootSpace [IsTorsionFree K L] [IsNoetherian K L]
    (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤)
    (hx : x ∈ 𝔞.positiveRestrictedRootSpace H₀) : IsNilpotent (ad K L x) := by
  have hfin : {μ : Dual K 𝔞 | 𝔞.restrictedRootSpace μ ≠ ⊥}.Finite :=
    finite_ne_bot_of_iSupIndep iSupIndep_restrictedRootSpace
  -- Take `t` below the value at `H₀` of every functional with nonzero restricted root space.
  obtain ⟨b, hb⟩ := (hfin.image fun μ ↦ μ H₀).bddBelow
  obtain ⟨n, hn⟩ := exists_iSup_lt_le_ker_ad_pow hx (b - 1)
  refine ⟨n, LinearMap.ext fun y ↦ ?_⟩
  rw [LinearMap.zero_apply, ← LinearMap.mem_ker]
  refine hn ?_
  refine (hspan.symm.le.trans (iSup_le fun μ ↦ ?_)) mem_top
  by_cases hbot : 𝔞.restrictedRootSpace μ = ⊥
  · exact hbot.le.trans bot_le
  exact le_iSup₂_of_le μ ((sub_one_lt b).trans_le (hb ⟨μ, hbot, rfl⟩)) le_rfl

/-- *$`\mathfrak{n}` acts nilpotently on {lean}`L`.* If the restricted root spaces of {lean}`𝔞` span
a torsion-free Noetherian Lie algebra {lean}`L` over a linearly ordered commutative ring, the
positive restricted root subalgebra acts nilpotently on {lean}`L` by Engel's theorem. -/
theorem lieModule_isNilpotent_positiveRestrictedRootSubalgebra [IsTorsionFree K L]
    [IsNoetherian K L] (hspan : ⨆ μ : Dual K 𝔞, 𝔞.restrictedRootSpace μ = ⊤) :
    LieModule.IsNilpotent (𝔞.positiveRestrictedRootSubalgebra H₀) L := by
  refine (LieModule.isNilpotent_iff_forall' (R := K)).mpr fun x ↦ ?_
  convert isNilpotent_ad_of_mem_positiveRestrictedRootSpace (K := K) hspan x.property using 1
  ext y
  simp

/-- *$`\mathfrak{n}` is a nilpotent Lie algebra.* For a torsion-free Noetherian Lie algebra
{lean}`L` over a linearly ordered commutative ring, the positive restricted root subalgebra is
nilpotent: for $`x \in \mathfrak{n}`, a power of {forward_lean}`ad x` kills $`\mathfrak{n}`. -/
theorem lieRing_isNilpotent_positiveRestrictedRootSubalgebra [IsTorsionFree K L]
    [IsNoetherian K L] : LieRing.IsNilpotent (𝔞.positiveRestrictedRootSubalgebra H₀) := by
  refine (LieAlgebra.isNilpotent_iff_forall (R := K)).mpr fun x ↦ ?_
  obtain ⟨n, hn⟩ := exists_iSup_lt_le_ker_ad_pow x.property 0
  rw [← positiveRestrictedRootSpace_eq_iSup] at hn
  refine ⟨n, LinearMap.ext fun y ↦ Subtype.ext ?_⟩
  have h := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute
    ((𝔞.positiveRestrictedRootSubalgebra H₀).ad_comp_incl_eq x) n) y
  simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieSubalgebra.coe_incl] at h
  rw [LinearMap.mem_ker.mp (hn y.property)] at h
  rw [← h, LinearMap.zero_apply, ZeroMemClass.coe_zero]

end LinearOrderedRing

end Submodule

namespace LieEquiv

open Submodule

variable {R L : Type*} [CommRing R] [Preorder R] [LieRing L] [LieAlgebra R L] {θ : L ≃ₗ⁅R⁆ L}
  {𝔞 : Submodule R L}

/-- *$`\theta \mathfrak{n} = \mathfrak{n}^-`.* For $`\mathfrak{a} \subseteq \mathfrak{p}`, an
automorphism {lean}`θ` maps the positive restricted root space of {lean}`H₀` onto that of $`-H_0`,
the sum of the restricted root spaces of the functionals negative at {lean}`H₀`. -/
theorem map_positiveRestrictedRootSpace (h𝔞 : 𝔞 ≤ θ.cartanP) (H₀ : 𝔞) :
    (𝔞.positiveRestrictedRootSpace H₀).map (θ : L →ₗ[R] L) =
      𝔞.positiveRestrictedRootSpace (-H₀) := by
  simp only [positiveRestrictedRootSpace_eq_iSup, Submodule.map_iSup, map_restrictedRootSpace h𝔞]
  refine le_antisymm (iSup₂_le fun μ h ↦ le_iSup₂_of_le (-μ) (by simpa using h) le_rfl)
    (iSup₂_le fun μ h ↦ le_iSup₂_of_le (-μ) (by simpa using h) (by rw [neg_neg]))

end LieEquiv

namespace LieEquiv.IsCartanInvolution

open Submodule

section Real

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} {𝔞 : Submodule ℝ L}

/-- *$`\mathfrak{n}` acts nilpotently.* For a Cartan involution {lean}`θ` of a real Lie algebra and
an abelian subspace {lean}`𝔞` of $`\mathfrak{p}`, the positive restricted root subalgebra of any
$`H_0 \in \mathfrak{a}` acts nilpotently on the Lie algebra. -/
theorem lieModule_isNilpotent_positiveRestrictedRootSubalgebra (hθ : θ.IsCartanInvolution)
    (h𝔞 : 𝔞 ≤ θ.cartanP) (hab : ∀ x ∈ 𝔞, ∀ y ∈ 𝔞, ⁅x, y⁆ = 0) (H₀ : 𝔞) :
    LieModule.IsNilpotent (𝔞.positiveRestrictedRootSubalgebra H₀) L :=
  have := hθ.finiteDimensional
  Submodule.lieModule_isNilpotent_positiveRestrictedRootSubalgebra
    (hθ.iSup_restrictedRootSpace_eq_top h𝔞 hab)

end Real

section LinearOrderedField

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [LieRing L]
  [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L} {𝔞 : Submodule K L}

/-- *$`\mathfrak{n}` is a nilpotent Lie algebra.* For a Cartan involution {lean}`θ` of a Lie algebra
over a linearly ordered field and any subspace {lean}`𝔞`, the positive restricted root subalgebra of
any $`H_0 \in \mathfrak{a}` is nilpotent. -/
theorem lieRing_isNilpotent_positiveRestrictedRootSubalgebra (hθ : θ.IsCartanInvolution)
    (H₀ : 𝔞) : LieRing.IsNilpotent (𝔞.positiveRestrictedRootSubalgebra H₀) :=
  have := hθ.finiteDimensional
  Submodule.lieRing_isNilpotent_positiveRestrictedRootSubalgebra

end LinearOrderedField

end LieEquiv.IsCartanInvolution
