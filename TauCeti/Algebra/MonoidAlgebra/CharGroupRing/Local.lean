/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Algebra.Subalgebra.Pi
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Residue
public import TauCeti.Algebra.MonoidAlgebra.CharGroupRing.Finite
public import TauCeti.GroupTheory.Complement.Prod
public import TauCeti.GroupTheory.PGroup.Quotient
public import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Units, locality, and adic completeness of character group rings

Let $`O` be a commutative ring, $`G` a commutative group, and $`\Psi` a set of characters (monoid
homomorphisms from $`G` to $`O^{\times}`) with character group ring
$`R_{\Psi} \subseteq \prod_{\psi \in \Psi} O`. Following Dasgupta and Kakde (§2.3, §5.1, §7.1,
§7.2.9), this file establishes when $`R_{\Psi}` is a local ring, describes its maximal ideal,
residue field, and adic topology, and equips it with its complete Noetherian local $`O`-algebra
structure:

* *Units ({forward}`Set.charGroupRing.isUnit_iff`)*: when $`\Psi` is finite, $`y \in R_{\Psi}` is a
  unit in $`R_{\Psi}` (not merely in the ambient product $`\prod_{\psi \in \Psi} O`) if and only if
  every coordinate $`y(\psi)` is a unit in $`O`, equivalently
  ({name}`Subalgebra.isUnit_iff_isUnit_prod`) if and only if $`\prod_{\psi \in \Psi} y(\psi)` is a
  unit in $`O`, obtained directly from {module}`TauCeti.Algebra.Algebra.Subalgebra.Pi`.
* *Locality ({forward}`Set.charGroupRing.isLocalRing_of_residue_eq`,
  {forward}`Set.charGroupRing.isLocalRing`)*: suppose $`(O, \mathfrak{m})` is a local ring and
  $`\Psi` is finite, nonempty, and any two characters in $`\Psi` agree modulo $`\mathfrak{m}` at
  every $`g : G`. Then all members of $`\Psi` induce the same homomorphism
  $`R_{\Psi} \to \operatorname{ResidueField}(O)` modulo $`\mathfrak{m}`, so coordinate evaluation
  $`\operatorname{evalAlgHom} : R_{\Psi} \to O` at any $`\psi \in \Psi` is a local homomorphism
  ({forward}`Set.charGroupRing.isLocalHom_evalAlgHom_of_residue_eq`), and $`R_{\Psi}` is a local
  ring. In particular, when {name (full := IsLocalRing.ResidueField)}`ResidueField` $`O` has
  exponential characteristic $`p` ($`\operatorname{ExpChar}(\operatorname{ResidueField}(O), p)`) and
  $`\Psi` satisfies the $`p`-power congruence condition
  $`\forall \psi_1 \in \Psi, \forall \psi_2 \in \Psi, \forall g \in G, \exists k \in \mathbb{N}, \psi_1(g)^{p^k} = \psi_2(g)^{p^k}`,
  {name (full := IsLocalRing.ResidueField)}`ResidueField` $`O` is reduced of exponential
  characteristic $`p`, so characters in $`\Psi` agree modulo $`\mathfrak{m}` and $`R_{\Psi}` is a
  local ring!
* *Consequences of locality*: once the instance {name}`IsLocalRing` on {name}`Set.charGroupRing` of
  $`\Psi` holds (with {forward_lean}`[Nontrivial O]`, and no finiteness or $`p`-power hypotheses
  repeated), surjectivity of {name (full := Set.charGroupRing.evalAlgHom)}`evalAlgHom` makes every
  coordinate evaluation a local homomorphism
  ({forward (full := Set.charGroupRing.isLocalHom_evalAlgHom_of_isLocalRing)}`isLocalHom_evalAlgHom_of_isLocalRing`),
  so $`y \in R_{\Psi}` is a unit iff $`y(\psi) \in O^x` at any single $`\psi \in \Psi`
  ({forward}`Set.charGroupRing.isUnit_iff_isUnit_apply`). When $`O` is a local ring, this identifies
  the maximal ideal of $`R_{\Psi}` as the preimage of $`\mathfrak{m}` at any single $`\psi \in \Psi`
  ({forward}`Set.charGroupRing.maximalIdeal_eq_comap`) and identifies the residue field of
  $`R_{\Psi}` with {name (full := IsLocalRing.ResidueField)}`ResidueField` $`O`
  ({forward}`Set.charGroupRing.residueFieldEquiv`). When in addition $`R_{\Psi}` is module-finite
  over $`O` (e.g. when $`G` is finite, or when $`O` is Noetherian and $`\Psi` is finite), some
  positive power of $`\mathfrak{m}_{R_{\Psi}}` lies inside $`\mathfrak{m} R_{\Psi}` by
  {name (scope := "TauCeti.RingTheory.LocalRing.MaximalIdeal.Finite")}`TauCeti.IsLocalRing.exists_maximalIdeal_pow_le_map`
  and the $`\mathfrak{m}_{R_{\Psi}}`-adic topology coincides with the
  $`(\mathfrak{m}_O R_{\Psi})`-adic topology (the theorem relating the two adic topologies, applied
  to $`O` and $`R_{\Psi}`; Dasgupta–Kakde §7.2.9), and when $`O` is a complete Noetherian local
  ring, $`R_{\Psi}` is Noetherian ({name}`Set.charGroupRing.instIsNoetherianRing`) and
  $`\mathfrak{m}_{R_{\Psi}}`-adically complete.
* *Component specialization ({forward}`Set.charGroupRing.isLocalRing_of_subset_component`,
  {forward}`Set.charGroupRing.isLocalRing_component`)*: whenever $`G / H` is a $`p`-group
  ({name}`IsPGroup` for $`p` and $`G / H`), any two characters of $`G` agreeing on $`H` have equal
  $`p^k`-th powers at each element of $`G` ({name}`IsPGroup.exists_pow_pow_eq_of_comp_eq`), so every
  finite nonempty subset $`\Psi \subseteq \Psi_{\chi}` yields a local character group ring
  $`R_{\Psi}`. In particular, for complementary subgroups {name}`Subgroup.IsComplement'` of $`P` and
  $`H` with $`P` a $`p`-group and $`\operatorname{Hom}(P, O^{\times})` finite, the full component
  $`R_{\Psi_{\chi}}` is a local ring.

## Main definitions and results

* {forward}`Set.charGroupRing.isUnit_iff`: the coordinatewise criterion for units of $`R_{\Psi}`
  when $`\Psi` is finite (the product criterion is {name}`Subalgebra.isUnit_iff_isUnit_prod`).
* {forward}`Set.charGroupRing.isLocalHom_evalAlgHom_of_residue_eq` and
  {forward}`Set.charGroupRing.isLocalRing_of_residue_eq`: locality of $`R_{\Psi}` when characters in
  $`\Psi` agree modulo the maximal ideal of $`O`.
* {forward}`Set.charGroupRing.isLocalRing`: locality of $`R_{\Psi}` when characters in $`\Psi` have
  equal $`p^k`-th powers.
* {forward}`Set.charGroupRing.isUnit_iff_isUnit_apply`,
  {forward}`Set.charGroupRing.maximalIdeal_eq_comap`, and
  {forward}`Set.charGroupRing.residueFieldEquiv`: single-coordinate unit criterion, maximal ideal,
  and residue field of a local character group ring (with adic topology given by
  {name (scope := "TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.LocalRing")}`IsLocalRing.maximalIdeal_adicTopology_eq_map`).
* {forward}`Set.charGroupRing.isLocalRing_of_subset_component` and
  {forward}`Set.charGroupRing.isLocalRing_component`: specialization to subsets of a
  $`\chi`-component when $`G / H` is a $`p`-group.

## References

* S. Dasgupta, M. Kakde, _On the Brumer–Stark conjecture_, Ann. of Math. (2) 197 (2023), §2.3,
  §5.1, §7.1, and §7.2.9.
-/

public section

namespace Set.charGroupRing

section Units

variable {O G : Type*} [CommRing O] [CommGroup G] {Ψ : Set (G →* Oˣ)}

/-- *Units in a finite character group ring*: when {lean}`Ψ` is finite, an element $`y \in R_{\Psi}`
is a unit in $`R_{\Psi}` (and not merely in $`\prod_{\psi \in \Psi} O`) if and only if every
coordinate $`y(\psi)` is a unit in {lean}`O`. -/
theorem isUnit_iff [Finite Ψ] {y : Ψ.charGroupRing} :
    IsUnit y ↔ ∀ ψ : Ψ, IsUnit ((y : Ψ → O) ψ) :=
  Subalgebra.isUnit_iff_forall_isUnit_apply

end Units

section LocalStructure

variable {O G : Type*} [CommRing O] [CommGroup G] {Ψ : Set (G →* Oˣ)}

/-- When $`R_{\Psi}` is a local ring and $`R_{\Psi'}` is nontrivial for $`\Psi' \subseteq \Psi`, the
surjective transition homomorphism
{lean}`(restrictAlgHom h : Ψ.charGroupRing →ₐ[O] Ψ'.charGroupRing)` is automatically a local
homomorphism. -/
instance isLocalHom_restrictAlgHom {Ψ' Ψ : Set (G →* Oˣ)} (h : Ψ' ⊆ Ψ)
    [IsLocalRing Ψ.charGroupRing] [Nontrivial Ψ'.charGroupRing] :
    IsLocalHom (restrictAlgHom h) :=
  ⟨((restrictAlgHom_surjective h).isLocalHom (f := (restrictAlgHom h).toRingHom)).map_nonunit⟩

/-- When $`R_{\Psi}` is a local ring and {lean}`O` is nontrivial, coordinate evaluation
{lean}`(evalAlgHom hψ : Ψ.charGroupRing →ₐ[O] O)` at any $`\psi \in \Psi` is automatically a local
homomorphism by surjectivity. -/
instance isLocalHom_evalAlgHom_of_isLocalRing [Nontrivial O] [IsLocalRing Ψ.charGroupRing]
    {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ) :
    IsLocalHom (evalAlgHom hψ) :=
  ⟨((evalAlgHom_surjective hψ).isLocalHom (f := (evalAlgHom hψ).toRingHom)).map_nonunit⟩

/-- When $`R_{\Psi}` is a local ring and {lean}`O` is nontrivial, an element $`y \in R_{\Psi}` is a
unit in $`R_{\Psi}` if and only if its {lean}`ψ`-coordinate is a unit in {lean}`O` at any single
$`\psi \in \Psi`. -/
theorem isUnit_iff_isUnit_apply [Nontrivial O] [IsLocalRing Ψ.charGroupRing] {ψ : G →* Oˣ}
    (hψ : ψ ∈ Ψ) {y : Ψ.charGroupRing} :
    IsUnit y ↔ IsUnit ((y : Ψ → O) ⟨ψ, hψ⟩) := by
  rw [← evalAlgHom_apply hψ]
  exact (isUnit_map_iff (evalAlgHom hψ) y).symm

variable [IsLocalRing O]

/-- When $`R_{\Psi}` is local and $`\psi \in \Psi`, its maximal ideal is the preimage of
$`\operatorname{maximalIdeal}(O)` under coordinate evaluation at {lean}`ψ`. -/
theorem maximalIdeal_eq_comap [IsLocalRing Ψ.charGroupRing] {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ) :
    IsLocalRing.maximalIdeal Ψ.charGroupRing =
      (IsLocalRing.maximalIdeal O).comap (evalAlgHom hψ : Ψ.charGroupRing →+* O) :=
  (IsLocalRing.maximalIdeal_comap (evalAlgHom hψ : Ψ.charGroupRing →+* O)).symm

/-- When $`R_{\Psi}` is local and $`\psi \in \Psi`, an element $`y \in R_{\Psi}` lies in
$`\operatorname{maximalIdeal}(R_{\Psi})` if and only if its {lean}`ψ`-coordinate lies in
$`\operatorname{maximalIdeal}(O)`. -/
theorem mem_maximalIdeal_iff [IsLocalRing Ψ.charGroupRing] {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ)
    {y : Ψ.charGroupRing} :
    y ∈ IsLocalRing.maximalIdeal Ψ.charGroupRing ↔
      (y : Ψ → O) ⟨ψ, hψ⟩ ∈ IsLocalRing.maximalIdeal O := by
  simp [maximalIdeal_eq_comap hψ]

/-- When $`R_{\Psi}` is local, $`y \in R_{\Psi}` lies in $`\operatorname{maximalIdeal}(R_{\Psi})` if
and only if every coordinate of {lean}`y` lies in $`\operatorname{maximalIdeal}(O)`. -/
theorem mem_maximalIdeal_iff_forall [IsLocalRing Ψ.charGroupRing] {y : Ψ.charGroupRing} :
    y ∈ IsLocalRing.maximalIdeal Ψ.charGroupRing ↔
      ∀ ψ : Ψ, (y : Ψ → O) ψ ∈ IsLocalRing.maximalIdeal O := by
  obtain ⟨ψ₀, hψ₀⟩ := nonempty_of_nontrivial (Ψ := Ψ)
  exact ⟨fun hy ψ ↦ (mem_maximalIdeal_iff ψ.property).mp hy,
    fun hy ↦ (mem_maximalIdeal_iff hψ₀).mpr (hy ⟨ψ₀, hψ₀⟩)⟩

/-- When $`R_{\Psi}` is local and $`\psi \in \Psi`, every $`y \in R_{\Psi}` has the same residue
modulo $`\operatorname{maximalIdeal}(R_{\Psi})` as its {lean}`ψ`-coordinate {lean}`evalAlgHom hψ y`
embedded from {lean}`O`. -/
theorem residue_algebraMap_evalAlgHom [IsLocalRing Ψ.charGroupRing] {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ)
    (y : Ψ.charGroupRing) :
    IsLocalRing.residue Ψ.charGroupRing (algebraMap O Ψ.charGroupRing (evalAlgHom hψ y)) =
      IsLocalRing.residue Ψ.charGroupRing y := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_iff hψ]
  simp

private theorem comp_evalAlgHom_surjective {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ) :
    Function.Surjective
      ((Algebra.ofId O (IsLocalRing.ResidueField O)).comp (evalAlgHom hψ)) := by
  simpa only [Function.Surjective, Function.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply,
    IsLocalRing.ResidueField.algebraMap_eq] using
    IsLocalRing.residue_surjective.comp (evalAlgHom_surjective hψ)

variable (Ψ) in
/-- *Residue field isomorphism*: when $`R_{\Psi}` is local,
{name (full := IsLocalRing.ResidueField)}`ResidueField` $`O` is canonically isomorphic to
$`\operatorname{ResidueField}(R_{\Psi})` via {name}`algebraMap`. -/
noncomputable def residueFieldEquiv [IsLocalRing Ψ.charGroupRing] :
    IsLocalRing.ResidueField O ≃+* IsLocalRing.ResidueField Ψ.charGroupRing :=
  (TauCeti.residueFieldAlgEquivOfSurjective
    (comp_evalAlgHom_surjective (nonempty_of_nontrivial (Ψ := Ψ)).some_mem)).symm.toRingEquiv

/-- {name}`residueFieldEquiv` acts as
{lean}`algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField Ψ.charGroupRing)`. -/
@[simp]
theorem residueFieldEquiv_apply [IsLocalRing Ψ.charGroupRing] (z : IsLocalRing.ResidueField O) :
    residueFieldEquiv Ψ z =
      algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField Ψ.charGroupRing) z := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  have h : ((Algebra.ofId O (IsLocalRing.ResidueField O)).comp
      (evalAlgHom (nonempty_of_nontrivial (Ψ := Ψ)).some_mem))
      (algebraMap O Ψ.charGroupRing a) = IsLocalRing.residue O a := by
    simp [IsLocalRing.ResidueField.algebraMap_eq]
  have hres := TauCeti.residueFieldAlgEquivOfSurjective_symm_apply
    (comp_evalAlgHom_surjective (nonempty_of_nontrivial (Ψ := Ψ)).some_mem)
    (algebraMap O Ψ.charGroupRing a)
  rw [h] at hres
  exact hres.trans (IsLocalRing.ResidueField.algebraMap_residue _).symm

/-- When $`R_{\Psi}` is local, the canonical map (a ring homomorphism) from
{name (full := IsLocalRing.ResidueField)}`ResidueField` $`O` to
{name (full := IsLocalRing.ResidueField)}`ResidueField` $`R_{\Psi}` is bijective: $`R_{\Psi}` has no
residue field extension over {lean}`O`. -/
theorem algebraMap_residueField_bijective [IsLocalRing Ψ.charGroupRing] :
    Function.Bijective
      (algebraMap (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField Ψ.charGroupRing)) := by
  simpa only [← funext residueFieldEquiv_apply] using (residueFieldEquiv Ψ).bijective

/-- For any $`\psi \in \Psi`, the inverse of {name}`residueFieldEquiv` agrees with the residue-field
map induced by coordinate evaluation {lean}`(evalAlgHom hψ : Ψ.charGroupRing →+* O)`. -/
theorem residueFieldEquiv_symm_apply [IsLocalRing Ψ.charGroupRing] {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ)
    (w : IsLocalRing.ResidueField Ψ.charGroupRing) :
    (residueFieldEquiv Ψ).symm w =
      IsLocalRing.ResidueField.map (evalAlgHom hψ : Ψ.charGroupRing →+* O) w := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective w
  rw [IsLocalRing.ResidueField.map_residue]
  apply (residueFieldEquiv Ψ).injective
  rw [RingEquiv.apply_symm_apply, residueFieldEquiv_apply,
    IsLocalRing.ResidueField.algebraMap_residue, AlgHom.coe_toRingHom,
    residue_algebraMap_evalAlgHom hψ y]

/-- For any local ring {lean}`O` and single character {lean}`ψ : G →* Oˣ`, $`R_{\{\psi\}}` is a
local ring. -/
instance isLocalRing_singleton (ψ : G →* Oˣ) :
    IsLocalRing ({ψ} : Set (G →* Oˣ)).charGroupRing :=
  (singletonAlgEquiv ψ).symm.toRingEquiv.isLocalRing

/-- Over a complete Noetherian local ring {lean}`O`, any module-finite local character group ring
$`R_{\Psi}` is adically complete with respect to its own maximal ideal (Dasgupta–Kakde, §7.1,
§7.2.9). -/
instance [IsNoetherianRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [IsLocalRing Ψ.charGroupRing] [Module.Finite O Ψ.charGroupRing] :
    IsAdicComplete (IsLocalRing.maximalIdeal Ψ.charGroupRing) Ψ.charGroupRing :=
  IsAdicComplete.of_finite_of_isLocalRing O Ψ.charGroupRing

section ResidueEq

/-- When any two characters in {lean}`Ψ` agree modulo the maximal ideal of {lean}`O` at every
element of {lean}`G`, all coordinates of any element $`y \in R_{\Psi}` have the same residue in
{name (full := IsLocalRing.ResidueField)}`ResidueField` $`O`. -/
theorem residue_apply_eq_of_residue_eq
    (hΨ : ∀ ψ₁ ∈ Ψ, ∀ ψ₂ ∈ Ψ, ∀ g : G,
      IsLocalRing.residue O (ψ₁ g) = IsLocalRing.residue O (ψ₂ g))
    (y : Ψ.charGroupRing) (ψ₁ ψ₂ : Ψ) :
    IsLocalRing.residue O ((y : Ψ → O) ψ₁) = IsLocalRing.residue O ((y : Ψ → O) ψ₂) := by
  obtain ⟨x, rfl⟩ := proj_surjective Ψ y
  rw [coe_proj_apply, coe_proj_apply]
  exact TauCeti.residue_charEval_eq_of_residue_eq (hΨ ψ₁.val ψ₁.property ψ₂.val ψ₂.property) x

/-- *Coordinate evaluation is a local homomorphism*: when {lean}`Ψ` is finite and any two characters
in {lean}`Ψ` agree modulo the maximal ideal of {lean}`O` at each element of {lean}`G`, coordinate
evaluation at $`\psi \in \Psi` reflects units. -/
theorem isLocalHom_evalAlgHom_of_residue_eq [Finite Ψ]
    (hΨ : ∀ ψ₁ ∈ Ψ, ∀ ψ₂ ∈ Ψ, ∀ g : G,
      IsLocalRing.residue O (ψ₁ g) = IsLocalRing.residue O (ψ₂ g))
    {ψ : G →* Oˣ} (hψ : ψ ∈ Ψ) :
    IsLocalHom (evalAlgHom hψ) := by
  refine ⟨fun y hy ↦ isUnit_iff.mpr fun χ ↦ ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, residue_apply_eq_of_residue_eq hΨ y χ ⟨ψ, hψ⟩,
    IsLocalRing.residue_ne_zero_iff_isUnit, ← evalAlgHom_apply hψ]
  exact hy

/-- *Locality criterion for character group rings via residue equality*: over a local ring
{lean}`O`, the character group ring $`R_{\Psi}` of any finite nonempty set {lean}`Ψ` of characters
whose values at each element of {lean}`G` agree modulo the maximal ideal of {lean}`O` is a local
ring. -/
theorem isLocalRing_of_residue_eq [Finite Ψ]
    (hΨ : ∀ ψ₁ ∈ Ψ, ∀ ψ₂ ∈ Ψ, ∀ g : G,
      IsLocalRing.residue O (ψ₁ g) = IsLocalRing.residue O (ψ₂ g))
    (hne : Ψ.Nonempty) :
    IsLocalRing Ψ.charGroupRing := by
  obtain ⟨ψ, hψ⟩ := hne
  have := isLocalHom_evalAlgHom_of_residue_eq hΨ hψ
  exact (evalAlgHom hψ : Ψ.charGroupRing →+* O).domain_isLocalRing

end ResidueEq

section ExpChar

variable (p : ℕ) [ExpChar (IsLocalRing.ResidueField O) p]

/-- *Locality criterion for character group rings* (Dasgupta–Kakde, §2.3, §5.1, §7.1): over a local
ring {lean}`O` whose residue field has exponential characteristic {lean}`p`, the character group
ring $`R_{\Psi}` of any finite nonempty set {lean}`Ψ` of characters whose values at each element of
{lean}`G` have equal $`p^k`-th powers for some $`k` is a local ring. -/
theorem isLocalRing [Finite Ψ]
    (hΨ : ∀ ψ₁ ∈ Ψ, ∀ ψ₂ ∈ Ψ, ∀ g : G, ∃ k : ℕ, ψ₁ g ^ p ^ k = ψ₂ g ^ p ^ k)
    (hne : Ψ.Nonempty) :
    IsLocalRing Ψ.charGroupRing :=
  isLocalRing_of_residue_eq
    (fun _ h₁ _ h₂ g ↦ IsLocalRing.residue_units_eq_of_exists_pow_eq p (hΨ _ h₁ _ h₂ g))
    hne

end ExpChar

end LocalStructure

section ComponentLocality

variable {O G : Type*} [CommRing O] [IsLocalRing O] [CommGroup G]

/-- *Locality of character group rings inside a {lean}`χ`-component* (Dasgupta–Kakde, §2.3, §5.1,
§7.1): when $`(O, \mathfrak{m})` is a local ring of residue exponential characteristic {lean}`p`,
$`H \le G` is a subgroup such that $`G / H` is a {lean}`p`-group ({lean}`IsPGroup p (G ⧸ H)`), and
{lean}`Ψ` is any finite nonempty subset of $`\Psi_{\chi}` =
{lean}`{ψ : G →* Oˣ | ψ.comp H.subtype = χ}`, the character group ring $`R_{\Psi}` is a local ring.
In particular, this applies both to the full component $`\Psi_{\chi}` and to norm quotients
$`\Psi_{\chi} \cap \{\psi \mid I \not\le \ker(\psi)\}`. -/
theorem isLocalRing_of_subset_component (p : ℕ) [ExpChar (IsLocalRing.ResidueField O) p]
    {H : Subgroup G} (hGH : IsPGroup p (G ⧸ H)) {χ : H →* Oˣ} {Ψ : Set (G →* Oˣ)} [Finite Ψ]
    (hΨ : Ψ ⊆ {ψ : G →* Oˣ | ψ.comp H.subtype = χ}) (hne : Ψ.Nonempty) :
    IsLocalRing Ψ.charGroupRing :=
  isLocalRing p
    (fun _ h₁ _ h₂ ↦ hGH.exists_pow_pow_eq_of_comp_eq ((hΨ h₁).trans (hΨ h₂).symm)) hne

/-- Over a local ring {lean}`O` of residue exponential characteristic {lean}`p` and complementary
subgroups {lean}`P.IsComplement' H` with {lean}`P` a {lean}`p`-group and {lean}`Finite (P →* Oˣ)`
(ensuring finiteness of {lean}`{ψ : G →* Oˣ | ψ.comp H.subtype = χ}`), the {lean}`χ`-component
character group ring $`R_{\Psi_{\chi}}` is a local ring. -/
theorem isLocalRing_component {P H : Subgroup G} [Finite (P →* Oˣ)] (p : ℕ)
    [ExpChar (IsLocalRing.ResidueField O) p] (hPH : P.IsComplement' H) (hP : IsPGroup p P)
    (χ : H →* Oˣ) :
    IsLocalRing {ψ : G →* Oˣ | ψ.comp H.subtype = χ}.charGroupRing := by
  have : Finite {ψ : G →* Oˣ | ψ.comp H.subtype = χ} :=
    Finite.of_surjective
      (fun φ : P →* Oˣ ↦ (⟨hPH.extendChar φ χ, hPH.extendChar_comp_right φ χ⟩ :
        {ψ : G →* Oˣ | ψ.comp H.subtype = χ}))
      fun ⟨ψ, hψ⟩ ↦ ⟨ψ.comp P.subtype, Subtype.ext <| by
        dsimp only
        rw [← Set.mem_ofPred_eq.mp hψ, hPH.extendChar_comp_self]⟩
  exact isLocalRing_of_subset_component p (hP.of_equiv hPH.QuotientMulEquiv.symm)
    Set.Subset.rfl ⟨hPH.extendChar 1 χ, hPH.extendChar_comp_right 1 χ⟩

-- For any local ring `R` and single character `ψ : M →* Rˣ`, `R_{{ψ}}` is a local ring with
-- residue field canonically isomorphic to `ResidueField R`.
example {R M : Type*} [CommRing R] [IsLocalRing R] [CommGroup M] (ψ : M →* Rˣ) :
    Nonempty (IsLocalRing.ResidueField R ≃+*
      IsLocalRing.ResidueField ({ψ} : Set (M →* Rˣ)).charGroupRing) :=
  ⟨residueFieldEquiv {ψ}⟩

-- Over any local domain `R` whose residue field has characteristic `2`, the character group ring
-- of all characters of the 2-element group `ℤˣ` is a local ring (with `H = ⊥`).
example {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [ExpChar (IsLocalRing.ResidueField R) 2] :
    IsLocalRing (Set.univ : Set (ℤˣ →* Rˣ)).charGroupRing := by
  have hP : IsPGroup 2 (⊤ : Subgroup ℤˣ) := by
    refine IsPGroup.of_card_dvd_pow (n := 1) ?_
    have hcard : Nat.card ℤˣ = 2 := by
      rw [Nat.card_eq_fintype_card]
      decide
    rw [Subgroup.card_top, hcard, pow_one]
  have huniv : (Set.univ : Set (ℤˣ →* Rˣ)) ⊆
      {ψ : ℤˣ →* Rˣ | ψ.comp (⊥ : Subgroup ℤˣ).subtype = 1} := fun ψ _ ↦
    MonoidHom.ext fun g ↦ by rw [Subsingleton.elim g 1, map_one, map_one]
  exact isLocalRing_of_subset_component 2
    (hP.of_equiv Subgroup.isComplement'_top_bot.QuotientMulEquiv.symm) huniv ⟨1, trivial⟩

end ComponentLocality

end Set.charGroupRing
