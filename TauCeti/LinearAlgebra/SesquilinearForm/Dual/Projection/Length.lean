/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Localization
public import TauCeti.LinearAlgebra.SesquilinearForm.Dual.Submodule
import TauCeti.Algebra.Module.Lattice.BaseChange
import TauCeti.LinearAlgebra.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual index of a projected lattice

Let $`O` be a Noetherian domain of dimension at most one with fraction field $`K` (for instance a
discrete valuation ring), $`V` a finite-dimensional $`K`-space and $`B` a form on $`V`,
$`\sigma`-semilinear in its first variable and $`K`-linear in its second, with
$`\sigma(O) \subseteq O`. Write $`v(a) = \log(\operatorname{ordFrac}_O(a))` ({name}`WithZero.log` of
{name}`Ring.ordFrac`), the normalized valuation when $`O` is a discrete valuation ring, and
$`L^\vee = \{x \mid B(x, L) \subseteq O\}` for the dual ({name}`LinearMap.dualSubmodule`).

For a subspace $`Z` with a complement $`Q` orthogonal to $`Z` (for instance $`Q = Z^\perp` when
$`V = Z \oplus Z^\perp`), the projection $`P` onto $`Z` along $`Q` and a full lattice $`M`, the dual
of $`P M` inside $`Z` is $`M^\vee \cap Z` ({name}`LinearMap.dualSubmodule_map_projectionOnto`). If
$`a \in O` is nonzero and $`a (M \cap Z) \subseteq M^\vee`, then
$`a (M \cap Z) \subseteq P M \cap (P M)^\vee`, so

$`\operatorname{length}(P M / (P M \cap (P M)^\vee)) \le \operatorname{length}(P M / (M \cap Z)) + v(a) \cdot \dim Z`

({forward}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`), because $`M \cap Z` is a
full lattice of $`Z` whose quotient by $`a (M \cap Z)` has length $`v(a) \cdot \dim Z`. The same
bound holds for the index $`\operatorname{idx}(P M, (P M)^\vee)`, which is at most the left side
({forward}`LinearMap.lengthIndex_map_projectionOnto_dualSubmodule_le`), and with $`a = d b` for
$`d M' \subseteq M^\vee` and $`b (M \cap Z) \subseteq M'`
({forward}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le_of_smul_mem_of_smul_mem`).

Over a ring $`R` with a localization $`O = R_S` (for instance a Dedekind domain and its localization
at a prime $`\mathfrak{p}`), the bound holds for the $`O`-span of a full $`R`-lattice $`N` as soon
as $`a (N \cap Z) \subseteq N^\vee` over $`R`
({forward}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_span_le`): the hypothesis
passes to the localization by {name}`LinearMap.smul_mem_dualSubmodule_span_of_isLocalization`.

The underlying lattice statement is {name}`Submodule.length_quotient_le_of_smul_mem`: for full
lattices $`X \le A` and a submodule $`Y` with $`a X \subseteq Y`,
$`\operatorname{length}(A / (A \cap Y)) \le \operatorname{length}(A / X) + v(a) \cdot \dim V`.

## Main statements

* {forward}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`: the dual index bound for
  a projected lattice.
* {forward}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le_of_smul_mem_of_smul_mem`:
  the same bound through an auxiliary lattice $`M'` with $`d M' \subseteq M^\vee` and
  $`b (M \cap Z) \subseteq M'`.
* {forward}`LinearMap.lengthIndex_map_projectionOnto_dualSubmodule_le`: the bound for the signed
  index.
* {forward}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_span_le`: the bound for the
  localization of a lattice over $`R`, from a hypothesis over $`R`.
-/

public section

open Module TauCeti

namespace LinearMap

variable {O K V : Type*} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]
  [IsNoetherianRing O] [Ring.KrullDimLE 1 O] [Nontrivial O] [AddCommGroup V] [Module K V]
  [Module O V] [IsScalarTower O K V] {σ : K →+* K} (B : V →ₛₗ[σ] V →ₗ[K] K)
  (hσ : ∀ r : O, σ (algebraMap O K r) ∈ (1 : Submodule O K))
  {Z Q : Submodule K V} (h : IsCompl Z Q) (M : Submodule O V) [M.IsFullLattice K]

/-- *The dual index of a projected lattice.* Let {lean}`Z` have a complement {lean}`Q` orthogonal to
{lean}`Z`, $`P` the projection onto {lean}`Z` along {lean}`Q`, {lean}`M` a full lattice and
$`a \in O` nonzero with $`a (M \cap Z) \subseteq M^\vee`. Then, with duals in {lean}`Z` taken for
the restricted form,
$`\operatorname{length}(P M / (P M \cap (P M)^\vee)) \le \operatorname{length}(P M / (M \cap Z)) + v(a) \cdot \dim Z`.
-/
theorem length_quotient_dualSubmodule_map_projectionOnto_le (hQ : Q ≤ Z.orthogonalBilin B) {a : O}
    (ha : a ≠ 0)
    (hM : ∀ z : Z, (z : V) ∈ M → a • (z : V) ∈ B.dualSubmodule hσ M) :
    ((length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        ((B.domRestrict₁₂ Z Z).dualSubmodule hσ
          (M.map ((Z.projectionOnto Q h).restrictScalars O))).comap
            (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat : ℤ) ≤
      (length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        (M.comap (Z.subtype.restrictScalars O)).comap
          (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat +
        WithZero.log (Ring.ordFrac O (algebraMap O K a)) * finrank K Z := by
  have := Submodule.isFullLattice_map (A := K) M (Z.projectionOnto Q h)
    (Submodule.projectionOnto_surjective h)
  have := Submodule.isFullLattice_comap (A := K) M Z.subtype Z.injective_subtype
  refine Submodule.length_quotient_le_of_smul_mem K
    (Submodule.comap_subtype_le_map_projectionOnto h M) ha fun z hz ↦ ?_
  rw [dualSubmodule_map_projectionOnto B hσ h hQ, Submodule.mem_comap]
  simpa using hM z hz

/-- *The dual index of a projected lattice, through an auxiliary lattice.* If
$`d M' \subseteq M^\vee` and $`b (M \cap Z) \subseteq M'` for nonzero $`b, d \in O`, then
$`\operatorname{length}(P M / (P M \cap (P M)^\vee)) \le \operatorname{length}(P M / (M \cap Z)) + (v(b) + v(d)) \cdot \dim Z`.
For a discrete valuation ring and $`b = \varpi^J` this is the bound with $`\dim Z \cdot (J + v(d))`.
-/
theorem length_quotient_dualSubmodule_map_projectionOnto_le_of_smul_mem_of_smul_mem
    (hQ : Q ≤ Z.orthogonalBilin B) {M' : Submodule O V}
    {b d : O} (hb : b ≠ 0) (hd : d ≠ 0) (hdM : ∀ x ∈ M', d • x ∈ B.dualSubmodule hσ M)
    (hbM : ∀ z : Z, (z : V) ∈ M → b • (z : V) ∈ M') :
    ((length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        ((B.domRestrict₁₂ Z Z).dualSubmodule hσ
          (M.map ((Z.projectionOnto Q h).restrictScalars O))).comap
            (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat : ℤ) ≤
      (length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        (M.comap (Z.subtype.restrictScalars O)).comap
          (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat +
        (WithZero.log (Ring.ordFrac O (algebraMap O K b)) +
          WithZero.log (Ring.ordFrac O (algebraMap O K d))) * finrank K Z := by
  have : IsDomain O := (IsFractionRing.injective O K).isDomain _
  have hinj := IsFractionRing.injective O K
  have h := length_quotient_dualSubmodule_map_projectionOnto_le B hσ h M hQ (a := d * b)
    (mul_ne_zero hd hb) fun z hz ↦ by simpa [mul_smul] using hdM _ (hbM z hz)
  rw [map_mul, map_mul, WithZero.log_mul (by simpa using hinj.ne hd)
    (by simpa using hinj.ne hb)] at h
  linarith

/-- *The signed dual index of a projected lattice.* Under the hypotheses of
{name}`LinearMap.length_quotient_dualSubmodule_map_projectionOnto_le`, the index of $`(P M)^\vee` in
$`P M` satisfies
$`\operatorname{idx}(P M, (P M)^\vee) \le \operatorname{length}(P M / (M \cap Z)) + v(a) \cdot \dim Z`.
-/
theorem lengthIndex_map_projectionOnto_dualSubmodule_le (hQ : Q ≤ Z.orthogonalBilin B) {a : O}
    (ha : a ≠ 0)
    (hM : ∀ z : Z, (z : V) ∈ M → a • (z : V) ∈ B.dualSubmodule hσ M) :
    Submodule.lengthIndex (M.map ((Z.projectionOnto Q h).restrictScalars O))
        ((B.domRestrict₁₂ Z Z).dualSubmodule hσ
          (M.map ((Z.projectionOnto Q h).restrictScalars O))) ≤
      (length O (M.map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        (M.comap (Z.subtype.restrictScalars O)).comap
          (M.map ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat +
        WithZero.log (Ring.ordFrac O (algebraMap O K a)) * finrank K Z :=
  (Submodule.lengthIndex_le _ _).trans
    (length_quotient_dualSubmodule_map_projectionOnto_le B hσ h M hQ ha hM)

/-- *The dual index of a projected lattice, from a global hypothesis.* Let {lean}`O` be the
localization of {lean}`R` at {lean}`S` (for instance a Dedekind domain at a prime $`\mathfrak{p}`),
{lean}`N` a full {lean}`R`-lattice and $`a \in R` with nonzero image in {lean}`O` and
$`a (N \cap Z) \subseteq N^\vee`. Then for $`M = O N` the bound
$`\operatorname{length}(P M / (P M \cap (P M)^\vee)) \le \operatorname{length}(P M / (M \cap Z)) + v(a) \cdot \dim Z`
holds over {lean}`O`. -/
theorem length_quotient_dualSubmodule_map_projectionOnto_span_le {R : Type*} [CommRing R]
    [Algebra R O] [Algebra R K] [IsScalarTower R O K] [Module R V] [IsScalarTower R K V]
    [IsScalarTower R O V] (S : Submonoid R) [IsLocalization S O]
    (hσR : ∀ r : R, σ (algebraMap R K r) ∈ (1 : Submodule R K))
    (hQ : Q ≤ Z.orthogonalBilin B) (N : Submodule R V) [N.IsFullLattice K] {a : R}
    (ha : algebraMap R O a ≠ 0) (haN : ∀ z ∈ Z, z ∈ N → a • z ∈ B.dualSubmodule hσR N) :
    ((length O ((Submodule.span O (N : Set V)).map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        ((B.domRestrict₁₂ Z Z).dualSubmodule hσ
          ((Submodule.span O (N : Set V)).map ((Z.projectionOnto Q h).restrictScalars O))).comap
            ((Submodule.span O (N : Set V)).map
              ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat : ℤ) ≤
      (length O ((Submodule.span O (N : Set V)).map ((Z.projectionOnto Q h).restrictScalars O) ⧸
        ((Submodule.span O (N : Set V)).comap (Z.subtype.restrictScalars O)).comap
          ((Submodule.span O (N : Set V)).map
            ((Z.projectionOnto Q h).restrictScalars O)).subtype)).toNat +
        WithZero.log (Ring.ordFrac O (algebraMap O K (algebraMap R O a))) * finrank K Z :=
  length_quotient_dualSubmodule_map_projectionOnto_le B hσ h _ hQ ha fun z hz ↦
    smul_mem_dualSubmodule_span_of_isLocalization B hσR hσ S haN z.property hz

end LinearMap
