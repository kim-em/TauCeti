/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.LineHyperplane.Transfer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.CongruenceLevel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.LineCongruence
public import Mathlib.GroupTheory.Index
-- Non-public, used only in the proofs: `ZMod.card_units`, the evaluation of the first isomorphism
-- theorem on a class, and the local ring homomorphism `PadicInt.toZMod`.
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.Padics.RingHoms
-- Non-public, used only in the proofs: the Levi embedding of the diagonal matrices used to lift
-- a unit of `K` to an element of the Klingen level.
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Levi
import scripts.DocRoles

set_option doc.verso true

/-!
# The Klingen level subgroups $`\Pi(f) \supseteq \Pi^+(f)` of the symplectic similitude group

Let $`K` be a field and $`e_{\operatorname{inl} i}` one of the first $`g` standard basis vectors of
$`K^{l \oplus l}`. Every line is isotropic for the standard alternating form, and the *Klingen
parabolic subgroup* {forward}`TauCeti.GSp.klingenParabolic` $`l` $`K` $`i` of
$`\operatorname{GSp}(l \oplus l, K)` is the stabiliser of the line
$`K \cdot e_{\operatorname{inl} i}`, the intersection of $`\operatorname{GSp}(l \oplus l, K)` with
{name}`TauCeti.lineStabilizer` applied to $`K` and $`\operatorname{inl} i`: the similitudes whose
$`\operatorname{inl} i`-th column vanishes off the diagonal. Its *Klingen character*
{forward}`TauCeti.GSp.klingenCharacter` is the eigenvalue
$`\gamma \mapsto \gamma_{\operatorname{inl} i, \operatorname{inl} i}` of $`\gamma` on that line, the
restriction of {name}`TauCeti.lineStabilizerChar`.

A parahoric subgroup is the preimage of a parabolic subgroup under reduction to the residue
field. Accordingly, for a ring morphism $`f : R \to K` to a field, the *Klingen level subgroups*
are

* $`\Pi(f) = \{\gamma : f(\gamma) \text{ stabilises the line } K \cdot e_{\operatorname{inl} i}\}`
  ({forward}`TauCeti.GSp.klingenLevel`), the preimage of the Klingen parabolic under reduction;
* $`\Pi^+(f) = \{\gamma \in \Pi(f) : f(\gamma_{\operatorname{inl} i, \operatorname{inl} i}) = 1\}`
  ({forward}`TauCeti.GSp.klingenLevelPlus`), the kernel of the Klingen character of the reduction
  ({forward}`TauCeti.GSp.klingenLevel.character`).

For $`R = \mathbb{Z}_x`, $`f` the reduction modulo the prime $`x` and {forward_lean}`l = Fin 2`, the
group $`\Pi(f)` is the Klingen parahoric subgroup $`\Pi(x)` of
$`\operatorname{GSp}_4(\mathbb{Z}_x)`, the elements whose reduction modulo $`x` stabilises the line
$`\mathbb{F}_x e_1`, and $`\Pi^+(f)` is its subgroup $`\Pi(x)^+` fixing $`e_1` modulo $`x`. In terms
of level structures on abelian surfaces, $`\Pi(x)` corresponds to a subgroup of order $`x` of the
$`x`-torsion and $`\Pi(x)^+` to a generator of it. When $`f` is surjective and reflects units, every
unit of $`K` is the Klingen character of some $`\gamma \in \Pi(f)`, given by a diagonal Levi
element, so

```
Π(f) / Π⁺(f) ≃* Kˣ        (TauCeti.GSp.klingenLevel.quotientKlingenLevelPlusEquivUnits).
```

For the reduction modulo $`x` this is
$`\Pi(x) / \Pi(x)^+ \simeq_{*} (\mathbb{Z}/x\mathbb{Z})^\times`, of order $`x - 1`
({forward}`TauCeti.GSp.relIndex_klingenLevelPlus_toZMod`): the deck group of the cover of Siegel
threefolds from level $`\Pi(x)^+` to level $`\Pi(x)`, through which the auxiliary diamond operators
of Taylor–Wiles patching at Klingen level act. Both groups contain the principal congruence subgroup
$`\Gamma(f)`, and $`\Pi^+(f)` contains the Siegel-type $`\Gamma_1(f)`.

## Main definitions

* {forward}`TauCeti.GSp.klingenParabolic`: the stabiliser of the line
  $`K \cdot e_{\operatorname{inl} i}` in $`\operatorname{GSp}(l \oplus l, K)`.
* {forward}`TauCeti.GSp.klingenCharacter`: its character
  $`\gamma \mapsto \gamma_{\operatorname{inl} i, \operatorname{inl} i}`.
* {forward}`TauCeti.GSp.klingenLevel`, {forward}`TauCeti.GSp.klingenLevelPlus`: the level subgroups
  $`\Pi(f)` and $`\Pi^+(f)`.
* {forward}`TauCeti.GSp.klingenLevel.character`: the Klingen character of the reduction,
  a monoid homomorphism from $`\Pi(f)` to $`K^\times`.
* {forward}`TauCeti.GSp.klingenLevel.quotientKlingenLevelPlusEquivUnits`:
  $`\Pi(f) / \Pi^+(f) \simeq_{*} K^\times`.

## Main results

* {forward}`TauCeti.GSp.apply_inr_eq_zero_of_mem_klingenParabolic`: the Klingen parabolic also
  stabilises the orthogonal hyperplane $`e_{\operatorname{inl} i}^\perp`, so the
  $`\operatorname{inr} i`-th row of its elements vanishes off the diagonal.
* {forward}`TauCeti.GSp.mem_klingenLevel_iff`, {forward}`TauCeti.GSp.mem_klingenLevelPlus_iff`: the
  congruence conditions; {forward}`TauCeti.GSp.mem_klingenLevel_iff_map_mem` restates the first
  through the reduction.
* {forward}`TauCeti.GSp.klingenLevel_eq_comap_lineCongruenceSubgroup`,
  {forward}`TauCeti.GSp.klingenLevel.character_eq_lineChar`: $`\Pi(f)` and its Klingen character are
  the traces on {forward_lean (ns := TauCeti.GSp.klingenLevel)}`GSp` of the line congruence subgroup
  of $`\operatorname{GL}(l \oplus l, R)` modulo $`\ker f` and of its line character.
* {forward}`TauCeti.GSp.klingenLevel.ker_character`: the kernel of the Klingen character on
  $`\Pi(f)` is $`\Pi^+(f)`, which is therefore normal in $`\Pi(f)`.
* {forward}`TauCeti.GSp.klingenLevel.character_surjective`: the Klingen character is surjective when
  $`f` is surjective and reflects units.
* {forward}`TauCeti.GSp.relIndex_klingenLevelPlus`: $`[\Pi(f) : \Pi^+(f)] = |K^x|`; for the
  reduction of $`\mathbb{Z}_p` modulo $`p`, {forward}`TauCeti.GSp.relIndex_klingenLevelPlus_toZMod`
  computes it as $`p - 1`.
* {forward}`TauCeti.GSp.Gamma_le_klingenLevelPlus`,
  {forward}`TauCeti.GSp.Gamma1_le_klingenLevelPlus` and
  {forward}`TauCeti.GSp.klingenLevelPlus_le_klingenLevel`:
  $`\Gamma(f) \subseteq \Gamma_1(f) \subseteq \Pi^+(f) \subseteq \Pi(f)`.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020); arXiv:1907.08691, §§5.1–5.2 and §7.2: the Klingen
  levels $`\Pi(x)`, $`\Pi(x)^+` at auxiliary primes and the diamond group
  $`(\mathbb{Z}/x\mathbb{Z})^\times`.
* V. Pilloni, _Higher coherent cohomology and p-adic modular forms of singular weight_, Duke
  Math. J. 169 (2020), §5.1.2: the Klingen parahoric as the stabiliser of a residual line.
-/

public section

open Matrix

namespace TauCeti

namespace GSp

universe u v

variable {l : Type*} [DecidableEq l] [Fintype l]

/-! ### The Klingen parabolic subgroup -/

section Parabolic

variable (l) (K : Type v) [Field K]

/-- The *Klingen parabolic subgroup* of $`\operatorname{GSp}(l \oplus l, K)`: the stabiliser of the
line $`K \cdot e_{\operatorname{inl} i}`, that is, the similitudes whose $`\operatorname{inl} i`-th
column vanishes off the diagonal. -/
def klingenParabolic (i : l) : Subgroup (GSp l K) :=
  (lineStabilizer K (Sum.inl i)).comap (GSp l K).subtype

variable {l K}

/-- Membership in the Klingen parabolic: the $`\operatorname{inl} i`-th column vanishes off the
diagonal. -/
@[simp]
theorem mem_klingenParabolic_iff {i : l} {M : GSp l K} :
    M ∈ klingenParabolic l K i ↔
      ∀ k, k ≠ Sum.inl i → ((M : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) k (Sum.inl i) = 0 := by
  rw [klingenParabolic, Subgroup.mem_comap, Subgroup.coe_subtype, mem_lineStabilizer_iff]

variable (l K) in
/-- The *Klingen character* of the Klingen parabolic: the eigenvalue
$`\gamma_{\operatorname{inl} i, \operatorname{inl} i}` of $`\gamma` on the stable line
$`K \cdot e_{\operatorname{inl} i}`, the restriction of {name}`TauCeti.lineStabilizerChar`. -/
noncomputable def klingenCharacter (i : l) : klingenParabolic l K i →* Kˣ :=
  (lineStabilizerChar K (Sum.inl i)).comp
    (((GSp l K).subtype.comp (klingenParabolic l K i).subtype).codRestrict
      (lineStabilizer K (Sum.inl i)) fun M ↦
        mem_lineStabilizer_iff.2 (mem_klingenParabolic_iff.1 M.property))

/-- The Klingen character is the diagonal entry
$`\gamma_{\operatorname{inl} i, \operatorname{inl} i}`. -/
@[simp]
theorem coe_klingenCharacter (i : l) (M : klingenParabolic l K i) :
    (klingenCharacter l K i M : K) =
      (((M : GSp l K) : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inl i) := by
  simp [klingenCharacter, MonoidHom.codRestrict_apply]

/-- *The Klingen parabolic stabilises the hyperplane $`e_{\operatorname{inl} i}^\perp`*: the
$`\operatorname{inr} i`-th row of an element of the Klingen parabolic vanishes off the diagonal. The
orthogonal complement of $`K \cdot e_{\operatorname{inl} i}` for the standard alternating form is
spanned by the $`e_k` with $`k \ne \operatorname{inr} i`, and a similitude stabilising a line
stabilises its orthogonal complement. -/
theorem apply_inr_eq_zero_of_mem_klingenParabolic {i : l} {M : GSp l K}
    (hM : M ∈ klingenParabolic l K i) {b : l ⊕ l} (hb : b ≠ Sum.inr i) :
    ((M : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inr i) b = 0 := by
  have : Nonempty l := ⟨i⟩
  have hii := (klingenCharacter l K i ⟨M, hM⟩).ne_zero
  rw [coe_klingenCharacter] at hii
  -- The `inl i`-th row of `Mᵀ J` is `M_{inl i, inl i}` times that of `J`, since the `inl i`-th
  -- column of `M` vanishes off the diagonal.
  have hrow (d : l ⊕ l) :
      (((M : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K)ᵀ * J l K) (Sum.inl i) d =
      ((M : GL (l ⊕ l) K) : Matrix (l ⊕ l) (l ⊕ l) K) (Sum.inl i) (Sum.inl i) *
        J l K (Sum.inl i) d := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl i) (fun k _ hk ↦ by
      rw [Matrix.transpose_apply, mem_klingenParabolic_iff.1 hM k hk, zero_mul]) (by simp),
      Matrix.transpose_apply]
  -- So the `(inl i, b)` entry of `Mᵀ J M = c • J` reads `-M_{inl i, inl i} M_{inr i, b} = 0`.
  have h := congrFun (congrFun (transpose_mul_J_mul M) (Sum.inl i)) b
  rw [Matrix.mul_apply] at h
  simp only [hrow] at h
  rcases b with y | y
  · simpa [J, Fintype.sum_sum_type, Matrix.one_apply, hii] using h
  · have hy : y ≠ i := fun h ↦ hb (h ▸ rfl)
    simpa [J, Fintype.sum_sum_type, Matrix.one_apply, hii, Ne.symm hy] using h

end Parabolic

/-! ### The Klingen level subgroups -/

section Level

variable (l) {R : Type u} [CommRing R] {K : Type v} [Field K]

/-- The *Klingen level subgroup* $`\Pi(f)`: the similitudes whose reduction along {lean}`f` lies in
the Klingen parabolic, that is, stabilises the line $`K \cdot e_{\operatorname{inl} i}`. For the
reduction $`\mathbb{Z}_x \to \mathbb{Z}/x\mathbb{Z}` and {forward_lean}`l = Fin 2` this is the
Klingen parahoric subgroup $`\Pi(x)` of $`\operatorname{GSp}_4(\mathbb{Z}_x)`. -/
def klingenLevel (f : R →+* K) (i : l) : Subgroup (GSp l R) :=
  (klingenParabolic l K i).comap (map l f)

variable {l}

/-- $`\gamma \in \Pi(f)` exactly when its reduction along {lean}`f` lies in the Klingen parabolic.
-/
theorem mem_klingenLevel_iff_map_mem {f : R →+* K} {i : l} {M : GSp l R} :
    M ∈ klingenLevel l f i ↔ map l f M ∈ klingenParabolic l K i := by
  rw [klingenLevel, Subgroup.mem_comap]

/-- *Membership in $`\Pi(f)`*: the reduction of the $`\operatorname{inl} i`-th column vanishes off
the diagonal. -/
@[simp]
theorem mem_klingenLevel_iff {f : R →+* K} {i : l} {M : GSp l R} :
    M ∈ klingenLevel l f i ↔
      ∀ k, k ≠ Sum.inl i →
        f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) k (Sum.inl i)) = 0 := by
  rw [mem_klingenLevel_iff_map_mem, mem_klingenParabolic_iff]
  simp

/-- $`\Pi(f)` is the trace on $`\operatorname{GSp}(l \oplus l, R)` of the line congruence subgroup
{name}`TauCeti.lineCongruenceSubgroup` applied to $`\operatorname{inl} i` and $`\ker f` of
$`\operatorname{GL}(l \oplus l, R)`. -/
theorem klingenLevel_eq_comap_lineCongruenceSubgroup (f : R →+* K) (i : l) :
    klingenLevel l f i =
      (lineCongruenceSubgroup (Sum.inl i) (RingHom.ker f)).comap (GSp l R).subtype := by
  ext M
  rw [mem_klingenLevel_iff, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_lineCongruenceSubgroup_iff]
  simp_rw [RingHom.mem_ker]

namespace klingenLevel

variable (l) in
/-- The *Klingen character of the reduction* on $`\Pi(f)`:
$`\gamma \mapsto f(\gamma_{\operatorname{inl} i, \operatorname{inl} i})`, the eigenvalue of the
reduction of $`\gamma` on the line $`K \cdot e_{\operatorname{inl} i}`. Its kernel is $`\Pi^+(f)`
({forward}`TauCeti.GSp.klingenLevel.ker_character`). -/
noncomputable def character (f : R →+* K) (i : l) : klingenLevel l f i →* Kˣ :=
  (klingenCharacter l K i).comp
    (((map l f).comp (klingenLevel l f i).subtype).codRestrict (klingenParabolic l K i)
      fun M ↦ mem_klingenLevel_iff_map_mem.1 M.property)

/-- The Klingen character of the reduction of $`\gamma` is
$`f(\gamma_{\operatorname{inl} i, \operatorname{inl} i})`. -/
@[simp]
theorem coe_character (f : R →+* K) (i : l) (M : klingenLevel l f i) :
    (character l f i M : K) =
      f ((((M : GSp l R) : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inl i) (Sum.inl i)) := by
  rw [character, MonoidHom.comp_apply, coe_klingenCharacter, MonoidHom.codRestrict_apply]
  simp

/-- The Klingen character of the reduction is the line character
{name}`TauCeti.LineCongruenceSubgroup.lineChar` of the line congruence subgroup modulo $`\ker f`,
pushed to $`K^x` along $`R / \ker f \to K`. -/
theorem character_eq_lineChar (f : R →+* K) (i : l) (M : klingenLevel l f i) :
    character l f i M =
      Units.map (RingHom.kerLift f : R ⧸ RingHom.ker f →* K)
        (LineCongruenceSubgroup.lineChar (Sum.inl i) (RingHom.ker f)
          ⟨((M : GSp l R) : GL (l ⊕ l) R),
            (klingenLevel_eq_comap_lineCongruenceSubgroup f i).le M.property⟩) := by
  ext
  simp

end klingenLevel

variable (l) in
/-- The *Klingen level subgroup* $`\Pi^+(f)`: the elements of $`\Pi(f)` whose reduction fixes
$`e_{\operatorname{inl} i}`, defined as the kernel of the Klingen character of the reduction
({forward}`TauCeti.GSp.mem_klingenLevelPlus_iff`). For the reduction
$`\mathbb{Z}_x \to \mathbb{Z}/x\mathbb{Z}` and {forward_lean}`l = Fin 2` this is the subgroup
$`\Pi(x)^+` of the Klingen parahoric $`\Pi(x)` of $`\operatorname{GSp}_4(\mathbb{Z}_x)`. -/
noncomputable def klingenLevelPlus (f : R →+* K) (i : l) : Subgroup (GSp l R) :=
  (klingenLevel.character l f i).ker.map (klingenLevel l f i).subtype

/-- $`\Pi^+(f) \subseteq \Pi(f)`. -/
theorem klingenLevelPlus_le_klingenLevel (f : R →+* K) (i : l) :
    klingenLevelPlus l f i ≤ klingenLevel l f i := by
  rintro _ ⟨M, -, rfl⟩
  exact M.property

/-- *Membership in $`\Pi^+(f)`*: the reduction of the $`\operatorname{inl} i`-th column is
$`e_{\operatorname{inl} i}`. -/
@[simp]
theorem mem_klingenLevelPlus_iff {f : R →+* K} {i : l} {M : GSp l R} :
    M ∈ klingenLevelPlus l f i ↔
      (∀ k, k ≠ Sum.inl i →
          f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) k (Sum.inl i)) = 0) ∧
        f (((M : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) (Sum.inl i) (Sum.inl i)) = 1 := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, klingenLevel.coe_character] at hM
    exact ⟨mem_klingenLevel_iff.1 M.property, hM⟩
  · rintro ⟨hM, h1⟩
    refine ⟨⟨M, mem_klingenLevel_iff.2 hM⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, klingenLevel.coe_character]
    exact h1

namespace klingenLevel

/-- *The kernel of the Klingen character on $`\Pi(f)` is $`\Pi^+(f)`.* -/
theorem ker_character (f : R →+* K) (i : l) :
    (character l f i).ker = (klingenLevelPlus l f i).subgroupOf (klingenLevel l f i) :=
  (Subgroup.comap_map_eq_self_of_injective (klingenLevel l f i).subtype_injective _).symm

/-- *$`\Pi^+(f)` is normal in $`\Pi(f)`.* -/
instance normal_klingenLevelPlus (f : R →+* K) (i : l) :
    ((klingenLevelPlus l f i).subgroupOf (klingenLevel l f i)).Normal := by
  rw [← ker_character]
  exact MonoidHom.normal_ker _

/-- When {lean}`f` is surjective and reflects units, the Klingen character of the reduction is
surjective on $`\Pi(f)`: a unit $`u` of {lean}`K` is the character of the diagonal Levi element
$`\operatorname{diag}(v, 1, \ldots, 1, v^{-1}, 1, \ldots, 1)`, for any unit $`v` of {lean}`R`
lifting $`u`. -/
theorem character_surjective {f : R →+* K} [IsLocalHom f] (hf : Function.Surjective f)
    (i : l) : Function.Surjective (character l f i) := by
  intro u
  obtain ⟨v, rfl⟩ := IsLocalRing.surjective_units_map_of_local_ringHom f hf inferInstance u
  -- The Levi element `diag(A, (A⁻¹)ᵀ)` for the diagonal matrix `A = diag(…, v, …)`.
  set L : GSp l R := ⟨GLSymplectic.leviHom (GeneralLinearGroup.diagonal (Pi.mulSingle i v)),
    GLSymplectic_le_GSp l R
      (GLSymplectic.leviHom (GeneralLinearGroup.diagonal (Pi.mulSingle i v))).property⟩
  have hL (k : l ⊕ l) : ((L : GL (l ⊕ l) R) : Matrix (l ⊕ l) (l ⊕ l) R) k (Sum.inl i) =
      if k = Sum.inl i then (v : R) else 0 := by
    rcases k with k | k
    · by_cases hk : k = i
      · subst hk
        simp [L]
      · simp [L, hk]
    · simp [L]
  refine ⟨⟨L, mem_klingenLevel_iff.2 fun k hk ↦ by simp [hL, hk]⟩, Units.ext ?_⟩
  simp [hL]

variable (l) in
/-- *$`\Pi(f) / \Pi^+(f) \simeq_{*} K^\times`* through the Klingen character of the reduction, when
{lean}`f` is surjective and reflects units. For the reduction modulo a prime $`x` this is
$`\Pi(x) / \Pi(x)^+ \simeq_{*} (\mathbb{Z}/x\mathbb{Z})^\times`. -/
noncomputable def quotientKlingenLevelPlusEquivUnits {f : R →+* K} [IsLocalHom f]
    (hf : Function.Surjective f) (i : l) :
    klingenLevel l f i ⧸ (klingenLevelPlus l f i).subgroupOf (klingenLevel l f i) ≃* Kˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_character f i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (character_surjective hf i))

/-- The isomorphism $`\Pi(f) / \Pi^+(f) \simeq_{*} K^\times` sends the class of $`\gamma` to its
Klingen character $`f(\gamma_{\operatorname{inl} i, \operatorname{inl} i})`. -/
@[simp]
theorem quotientKlingenLevelPlusEquivUnits_mk {f : R →+* K} [IsLocalHom f]
    (hf : Function.Surjective f) (i : l) (M : klingenLevel l f i) :
    quotientKlingenLevelPlusEquivUnits l hf i (QuotientGroup.mk M) = character l f i M := by
  rw [quotientKlingenLevelPlusEquivUnits, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

end klingenLevel

/-- *The index of $`\Pi^+(f)` in $`\Pi(f)`* is the number of units of {lean}`K`, when {lean}`f` is
surjective and reflects units (both sides being $`0` when infinite). -/
theorem relIndex_klingenLevelPlus {f : R →+* K} [IsLocalHom f] (hf : Function.Surjective f)
    (i : l) : (klingenLevelPlus l f i).relIndex (klingenLevel l f i) = Nat.card Kˣ := by
  rw [Subgroup.relIndex, ← klingenLevel.ker_character, Subgroup.index_ker,
    MonoidHom.range_eq_top.2 (klingenLevel.character_surjective hf i), Subgroup.card_top]

/-- $`\Gamma_1(f) \subseteq \Pi^+(f)`: an element whose reduction is
$`\begin{pmatrix} 1 & * \\ 0 & 1 \end{pmatrix}` fixes $`e_{\operatorname{inl} i}` modulo {lean}`f`.
-/
theorem Gamma1_le_klingenLevelPlus [Nonempty l] (f : R →+* K) (i : l) :
    Gamma1 l f ≤ klingenLevelPlus l f i := by
  intro M hM
  obtain ⟨h₁₁, h₂₁, -⟩ := mem_Gamma1_iff.1 hM
  refine mem_klingenLevelPlus_iff.2 ⟨fun k hk ↦ ?_, ?_⟩
  · rcases k with k | k
    · have hki : k ≠ i := fun h ↦ hk (congrArg Sum.inl h)
      simpa [toBlocks₁₁, hki] using congrFun (congrFun h₁₁ k) i
    · simpa [toBlocks₂₁] using congrFun (congrFun h₂₁ k) i
  · simpa [toBlocks₁₁] using congrFun (congrFun h₁₁ i) i

/-- $`\Gamma(f) \subseteq \Pi^+(f)`. -/
theorem Gamma_le_klingenLevelPlus (f : R →+* K) (i : l) :
    Gamma l f ≤ klingenLevelPlus l f i := by
  have : Nonempty l := ⟨i⟩
  exact (Gamma_le_Gamma1 f).trans (Gamma1_le_klingenLevelPlus f i)

/-- $`\Gamma(f) \subseteq \Pi(f)`. -/
theorem Gamma_le_klingenLevel (f : R →+* K) (i : l) : Gamma l f ≤ klingenLevel l f i :=
  (Gamma_le_klingenLevelPlus f i).trans (klingenLevelPlus_le_klingenLevel f i)

end Level

/-! ### The $`p`-adic Klingen levels -/

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- *$`[\Pi(p) : \Pi^+(p)] = p - 1`*: the quotient $`\Pi(p) / \Pi(p)^+` of the Klingen parahoric of
$`\operatorname{GSp}(l \oplus l, \mathbb{Z}_p)` is the diamond group
$`(\mathbb{Z}/p\mathbb{Z})^\times` of order $`p - 1`. -/
theorem relIndex_klingenLevelPlus_toZMod (i : l) :
    (klingenLevelPlus l (PadicInt.toZMod (p := p)) i).relIndex
        (klingenLevel l (PadicInt.toZMod (p := p)) i) =
      p - 1 := by
  rw [relIndex_klingenLevelPlus (ZMod.ringHom_surjective _), Nat.card_eq_fintype_card,
    ZMod.card_units]

end Padic

end GSp

end TauCeti
