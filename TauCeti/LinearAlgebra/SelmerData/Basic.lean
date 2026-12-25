/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Selmer data over a ring and their Selmer modules

*Selmer data* over a semiring $`R`, indexed by a type $`\iota` of places, consist of a global
$`R`-module $`H`, local $`R`-modules $`\operatorname{Hloc}(v)`, $`R`-linear localisation maps
$`\operatorname{res}_v : H \to \operatorname{Hloc}(v)`, and local conditions
$`L_v \le \operatorname{Hloc}(v)`. Their *Selmer module* is

```
Sel(D) = {c ∈ H | ∀ v, res_v c ∈ L_v} = ker(H → ∏_v Hloc v ⧸ L_v).
```

In the arithmetic applications $`H = H^1(G_{K,\Sigma}, M)` and
$`\operatorname{Hloc}(v) = H^1(K_v, M)` for discrete, compact lattice or rational coefficients $`M`,
and $`R` is the coefficient ring. Only the module-theoretic diagram enters here. The discrete Selmer
structures of
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Basic")}`TauCeti.ContCohomology.SelmerStructure`
are an instance over $`\mathbb{Z}`
({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.SelmerData")}`TauCeti.ContCohomology.SelmerStructure.toSelmerData`),
and the Selmer structures on compact lattice and rational coefficients of
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Continuous.Basic")}`TauCeti.ContinuousCohomology.TopSelmerStructure`
an instance over their coefficient ring
({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Continuous.Basic")}`TauCeti.ContinuousCohomology.TopSelmerStructure.toSelmerData`).
A change of coefficients commuting with the localisations, such as $`T \to V \to V/T`, carries
Selmer modules into Selmer modules for the pushed-forward local conditions, and pulled-back local
conditions cut out the preimage of the Selmer module.

The local conditions can be modified on a set of places: relaxed ($`L_v = \operatorname{Hloc}(v)`)
on $`B` and strict ($`L_v = 0`) on $`A`. Mazur–Rubin's $`F^b_a` is
{forward}`TauCeti.SelmerData.relax` on $`b` of {forward}`TauCeti.SelmerData.strict` on $`a` of $`D`,
and Rubin's $`S^{\Sigma}` and $`S_{\Sigma}` are $`D` relaxed on $`\Sigma` and $`D` made strict on
$`\Sigma`. The localisation is a product over all places: for compact or rational coefficients a
single global class can have infinitely many nonzero singular localisations, so no restricted
product is used.

## Main definitions

* {forward}`TauCeti.SelmerData`: localisation maps and local conditions.
* {forward}`TauCeti.SelmerData.selmerModule`: the Selmer module, the intersection of the preimages
  of the local conditions.
* {forward}`TauCeti.SelmerData.withLocalConditions`: replace the local conditions.
* {forward}`TauCeti.SelmerData.relax`, {forward}`TauCeti.SelmerData.strict`: relaxed and strict
  conditions on a set of places.
* {forward}`TauCeti.SelmerData.singularLocalization`: the map
  $`H \to \prod_v \operatorname{Hloc}(v) / L_v`.

## Main results

* {forward}`TauCeti.SelmerData.mem_selmerModule_iff`: a class is Selmer exactly when every
  localisation satisfies the local condition.
* {forward}`TauCeti.SelmerData.ker_singularLocalization`: the Selmer module is the kernel of
  $`H \to \prod_v \operatorname{Hloc}(v) / L_v`.
* {forward}`TauCeti.SelmerData.selmerModule_withLocalConditions_mono`: the Selmer module is monotone
  in the local conditions.
* {forward}`TauCeti.SelmerData.selmerModule_strict_le`,
  {forward}`TauCeti.SelmerData.le_selmerModule_relax`:
  $`\operatorname{Sel}_{\mathrm{strict}} \le \operatorname{Sel} \le \operatorname{Sel}_{\mathrm{relaxed}}`.
* {forward}`TauCeti.SelmerData.mem_selmerModule_relax_iff`,
  {forward}`TauCeti.SelmerData.mem_selmerModule_strict_iff`: membership in the relaxed and strict
  Selmer modules.
* {forward}`TauCeti.SelmerData.selmerModule_relax_univ`,
  {forward}`TauCeti.SelmerData.selmerModule_strict_univ`,
  {forward}`TauCeti.SelmerData.selmerModule_of_isEmpty`: relaxing everywhere gives $`H`, imposing
  strict conditions everywhere gives $`\bigcap_v \ker \operatorname{res}_v`, and with no places the
  Selmer module is $`H`.
* {forward}`TauCeti.SelmerData.map_selmerModule_le`,
  {forward}`TauCeti.SelmerData.selmerModule_eq_comap`,
  {forward}`TauCeti.SelmerData.selmerModule_withLocalConditions_comap`,
  {forward}`TauCeti.SelmerData.map_selmerModule_le_withLocalConditions_map`: a change of
  coefficients commuting with the localisations carries Selmer classes to Selmer classes;
  pulled-back local conditions give the preimage of the Selmer module, and pushing them forward
  gives a Selmer module containing the image.

## References

* B. Mazur and K. Rubin, _Kolyvagin systems_, Mem. Amer. Math. Soc. 168 (2004), arXiv v1,
  Definition 1.1 and Definition 2.1.
* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press,
  2000, I.5, Definition 5.1.
-/

public section

namespace TauCeti

section Semiring

variable (R : Type*) [Semiring R] (ι : Type*) (H : Type*) [AddCommMonoid H] [Module R H]
  (Hloc : ι → Type*) [∀ v, AddCommMonoid (Hloc v)] [∀ v, Module R (Hloc v)]

/-- *Selmer data* over {lean}`R` indexed by the places {lean}`ι`: an {lean}`R`-linear localisation
map from the global module {lean}`H` to the local module $`\operatorname{Hloc}(v)` at each place,
and a local condition, an {lean}`R`-submodule of $`\operatorname{Hloc}(v)`. -/
@[ext]
structure SelmerData where
  /-- The localisation map $`\operatorname{res}_v : H \to \operatorname{Hloc}(v)`. -/
  localization : ∀ v, H →ₗ[R] Hloc v
  /-- The local condition $`L_v`, a submodule of {lean}`Hloc v`. -/
  localCondition : ∀ v, Submodule R (Hloc v)

namespace SelmerData

variable {R ι H Hloc} (D : SelmerData R ι H Hloc)

/-! ### The Selmer module -/

/-- *The Selmer module* of Selmer data: the classes of {lean}`H` whose localisation at every place
lies in the local condition. -/
def selmerModule : Submodule R H :=
  ⨅ v, (D.localCondition v).comap (D.localization v)

/-- The Selmer module is the intersection of the preimages of the local conditions. -/
theorem selmerModule_def :
    D.selmerModule = ⨅ v, (D.localCondition v).comap (D.localization v) :=
  (rfl)

/-- A class is Selmer exactly when its localisation at every place satisfies the local
condition. -/
@[simp]
theorem mem_selmerModule_iff {c : H} :
    c ∈ D.selmerModule ↔ ∀ v, D.localization v c ∈ D.localCondition v := by
  simp only [selmerModule, Submodule.mem_iInf, Submodule.mem_comap]

/-- Every localisation of a Selmer class satisfies the corresponding local condition. -/
theorem localization_mem (c : D.selmerModule) (v : ι) :
    D.localization v c ∈ D.localCondition v :=
  D.mem_selmerModule_iff.mp c.property v

/-- The Selmer module is everything when every local condition is everything. -/
theorem selmerModule_eq_top (h : ∀ v, D.localCondition v = ⊤) : D.selmerModule = ⊤ := by
  simp [selmerModule, h]

/-- With no places the Selmer module is the whole global module. -/
@[simp]
theorem selmerModule_of_isEmpty [IsEmpty ι] : D.selmerModule = ⊤ :=
  D.selmerModule_eq_top isEmptyElim

/-- When every local condition is zero, the Selmer module is $`\bigcap_v \ker \operatorname{res}_v`.
-/
theorem selmerModule_eq_iInf_ker (h : ∀ v, D.localCondition v = ⊥) :
    D.selmerModule = ⨅ v, LinearMap.ker (D.localization v) := by
  simp only [selmerModule, h, Submodule.comap_bot]

/-! ### Replacing the local conditions -/

/-- Replace the local conditions of Selmer data, keeping the localisation maps. -/
def withLocalConditions (L : ∀ v, Submodule R (Hloc v)) : SelmerData R ι H Hloc :=
  { D with localCondition := L }

/-- Replacing the local conditions keeps the localisation maps. -/
@[simp]
theorem withLocalConditions_localization (L : ∀ v, Submodule R (Hloc v)) :
    (D.withLocalConditions L).localization = D.localization :=
  (rfl)

/-- The replaced Selmer data have the prescribed local conditions. -/
@[simp]
theorem withLocalConditions_localCondition (L : ∀ v, Submodule R (Hloc v)) :
    (D.withLocalConditions L).localCondition = L :=
  (rfl)

/-- The Selmer module is monotone in the local conditions. -/
theorem selmerModule_withLocalConditions_mono :
    Monotone fun L : ∀ v, Submodule R (Hloc v) => (D.withLocalConditions L).selmerModule :=
  fun _ _ hLL' => iInf_mono fun v => Submodule.comap_mono (hLL' v)

/-- Enlarging every local condition enlarges the Selmer module. -/
theorem selmerModule_le_withLocalConditions {L : ∀ v, Submodule R (Hloc v)}
    (h : ∀ v, D.localCondition v ≤ L v) :
    D.selmerModule ≤ (D.withLocalConditions L).selmerModule :=
  iInf_mono fun v => Submodule.comap_mono (h v)

/-! ### Relaxed and strict conditions on a set of places -/

/-- Relax the local conditions on the places of {lean}`B`: the condition at $`v \in B` becomes the
whole local module, and the others are unchanged. -/
def relax (B : Set ι) : SelmerData R ι H Hloc :=
  D.withLocalConditions fun v => D.localCondition v ⊔ ⨆ _ : v ∈ B, ⊤

/-- Impose the strict condition on the places of {lean}`A`: the condition at $`v \in A` becomes
zero, and the others are unchanged. -/
def strict (A : Set ι) : SelmerData R ι H Hloc :=
  D.withLocalConditions fun v => D.localCondition v ⊓ ⨅ _ : v ∈ A, ⊥

/-- Relaxing conditions keeps the localisation maps. -/
@[simp]
theorem relax_localization (B : Set ι) : (D.relax B).localization = D.localization :=
  (rfl)

/-- Imposing strict conditions keeps the localisation maps. -/
@[simp]
theorem strict_localization (A : Set ι) : (D.strict A).localization = D.localization :=
  (rfl)

/-- The relaxed condition at {lean}`v` is $`L_v` enlarged to everything when $`v \in B`. -/
theorem relax_localCondition (B : Set ι) (v : ι) :
    (D.relax B).localCondition v = D.localCondition v ⊔ ⨆ _ : v ∈ B, ⊤ :=
  (rfl)

/-- The strict condition at {lean}`v` is $`L_v` cut down to zero when $`v \in A`. -/
theorem strict_localCondition (A : Set ι) (v : ι) :
    (D.strict A).localCondition v = D.localCondition v ⊓ ⨅ _ : v ∈ A, ⊥ :=
  (rfl)

/-- At a relaxed place the local condition is the whole local module. -/
@[simp]
theorem relax_localCondition_of_mem {B : Set ι} {v : ι} (hv : v ∈ B) :
    (D.relax B).localCondition v = ⊤ := by
  simp [relax, hv]

/-- Away from the relaxed places the local condition is unchanged. -/
@[simp]
theorem relax_localCondition_of_notMem {B : Set ι} {v : ι} (hv : v ∉ B) :
    (D.relax B).localCondition v = D.localCondition v := by
  simp [relax, hv]

/-- At a strict place the local condition is zero. -/
@[simp]
theorem strict_localCondition_of_mem {A : Set ι} {v : ι} (hv : v ∈ A) :
    (D.strict A).localCondition v = ⊥ := by
  simp [strict, hv]

/-- Away from the strict places the local condition is unchanged. -/
@[simp]
theorem strict_localCondition_of_notMem {A : Set ι} {v : ι} (hv : v ∉ A) :
    (D.strict A).localCondition v = D.localCondition v := by
  simp [strict, hv]

/-- A class satisfies the conditions relaxed on {lean}`B` exactly when its localisations away from
{lean}`B` satisfy the original conditions. -/
theorem mem_selmerModule_relax_iff {B : Set ι} {c : H} :
    c ∈ (D.relax B).selmerModule ↔ ∀ v ∉ B, D.localization v c ∈ D.localCondition v := by
  rw [mem_selmerModule_iff]
  refine ⟨fun h v hv => by simpa [hv] using h v, fun h v => ?_⟩
  by_cases hv : v ∈ B <;> simp [hv, h]

/-- A class satisfies the conditions made strict on {lean}`A` exactly when it is a Selmer class
whose localisations at {lean}`A` vanish. -/
theorem mem_selmerModule_strict_iff {A : Set ι} {c : H} :
    c ∈ (D.strict A).selmerModule ↔
      c ∈ D.selmerModule ∧ ∀ v ∈ A, D.localization v c = 0 := by
  simp only [mem_selmerModule_iff, strict_localization, strict_localCondition, Submodule.mem_inf,
    Submodule.mem_iInf, Submodule.mem_bot, forall_and]

/-- Relaxing conditions enlarges the Selmer module. -/
theorem le_selmerModule_relax (B : Set ι) : D.selmerModule ≤ (D.relax B).selmerModule :=
  D.selmerModule_le_withLocalConditions fun _ => le_sup_left

/-- Imposing strict conditions shrinks the Selmer module. -/
theorem selmerModule_strict_le (A : Set ι) : (D.strict A).selmerModule ≤ D.selmerModule :=
  (D.strict A).selmerModule_le_withLocalConditions (L := D.localCondition) fun _ => inf_le_left

/-- $`\operatorname{Sel}_{\mathrm{strict}} \le \operatorname{Sel}_{\mathrm{relaxed}}`. -/
theorem selmerModule_strict_le_relax (A B : Set ι) :
    (D.strict A).selmerModule ≤ (D.relax B).selmerModule :=
  (D.selmerModule_strict_le A).trans (D.le_selmerModule_relax B)

/-- Relaxing the conditions at every place gives the whole global module. -/
@[simp]
theorem selmerModule_relax_univ : (D.relax Set.univ).selmerModule = ⊤ :=
  (D.relax Set.univ).selmerModule_eq_top fun _ => D.relax_localCondition_of_mem (Set.mem_univ _)

/-- Imposing the strict condition at every place gives $`\bigcap_v \ker \operatorname{res}_v`. -/
@[simp]
theorem selmerModule_strict_univ :
    (D.strict Set.univ).selmerModule = ⨅ v, LinearMap.ker (D.localization v) :=
  (D.strict Set.univ).selmerModule_eq_iInf_ker fun _ =>
    D.strict_localCondition_of_mem (Set.mem_univ _)

/-- Relaxing on no places changes nothing. -/
@[simp]
theorem relax_empty : D.relax ∅ = D := by
  simp [relax, withLocalConditions]

/-- Imposing strict conditions on no places changes nothing. -/
@[simp]
theorem strict_empty : D.strict ∅ = D := by
  simp [strict, withLocalConditions]

/-! ### Change of coefficients -/

section Map

variable {H' : Type*} [AddCommMonoid H'] [Module R H'] {Hloc' : ι → Type*}
  [∀ v, AddCommMonoid (Hloc' v)] [∀ v, Module R (Hloc' v)] (D' : SelmerData R ι H' Hloc')
  {g : H →ₗ[R] H'} {gloc : ∀ v, Hloc v →ₗ[R] Hloc' v}

/-- *Selmer classes map to Selmer classes.* If a global map {lean}`g` and local maps
$`\operatorname{gloc}(v)` commute with the localisations and carry each local condition of {lean}`D`
into that of {lean}`D'`, then {lean}`g` carries the Selmer module of {lean}`D` into that of
{lean}`D'`. -/
theorem map_selmerModule_le
    (hcomm : ∀ v, D'.localization v ∘ₗ g = gloc v ∘ₗ D.localization v)
    (hL : ∀ v, (D.localCondition v).map (gloc v) ≤ D'.localCondition v) :
    D.selmerModule.map g ≤ D'.selmerModule := by
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, mem_selmerModule_iff] at hc
  rw [mem_selmerModule_iff]
  intro v
  rw [← LinearMap.comp_apply, hcomm v, LinearMap.comp_apply]
  exact hL v (Submodule.mem_map_of_mem (hc v))

/-- *Pulled-back local conditions cut out the preimage of the Selmer module.* If a global map
{lean}`g` and local maps $`\operatorname{gloc}(v)` commute with the localisations and each local
condition of {lean}`D` is the preimage $`\operatorname{gloc}(v)^{-1}(L'_v)` of that of {lean}`D'`,
then the Selmer module of {lean}`D` is the preimage under {lean}`g` of the Selmer module of
{lean}`D'`. -/
theorem selmerModule_eq_comap
    (hcomm : ∀ v, D'.localization v ∘ₗ g = gloc v ∘ₗ D.localization v)
    (hL : ∀ v, D.localCondition v = (D'.localCondition v).comap (gloc v)) :
    D.selmerModule = D'.selmerModule.comap g := by
  ext c
  simp only [mem_selmerModule_iff, hL, Submodule.mem_comap]
  refine forall_congr' fun v => ?_
  rw [← LinearMap.comp_apply, ← hcomm v, LinearMap.comp_apply]

/-- *The pulled-back local conditions cut out the preimage of the Selmer module.* If a global map
{lean}`g` and local maps $`\operatorname{gloc}(v)` commute with the localisations, then replacing
the local conditions of {lean}`D` by the preimages $`\operatorname{gloc}(v)^{-1}(L'_v)` of those of
{lean}`D'` gives the preimage under {lean}`g` of the Selmer module of {lean}`D'`. This is the
propagation of local conditions to a source of coefficients, such as from $`V` to a lattice $`T`. -/
theorem selmerModule_withLocalConditions_comap
    (hcomm : ∀ v, D'.localization v ∘ₗ g = gloc v ∘ₗ D.localization v) :
    (D.withLocalConditions fun v => (D'.localCondition v).comap (gloc v)).selmerModule =
      D'.selmerModule.comap g :=
  (D.withLocalConditions _).selmerModule_eq_comap D' hcomm fun _ => rfl

/-- *Selmer classes map into the pushed-forward local conditions.* If a global map {lean}`g` and
local maps $`\operatorname{gloc}(v)` commute with the localisations, then {lean}`g` carries the
Selmer module of {lean}`D` into that of {lean}`D'` with its local conditions replaced by the images
$`\operatorname{gloc}(v, L_v)`. This is the propagation of local conditions to a target of
coefficients, such as from $`V` to $`A = V/T`. -/
theorem map_selmerModule_le_withLocalConditions_map
    (hcomm : ∀ v, D'.localization v ∘ₗ g = gloc v ∘ₗ D.localization v) :
    D.selmerModule.map g ≤
      (D'.withLocalConditions fun v => (D.localCondition v).map (gloc v)).selmerModule :=
  D.map_selmerModule_le _ hcomm fun _ => le_rfl

end Map

end SelmerData

end Semiring

section Ring

variable {R : Type*} [Ring R] {ι : Type*} {H : Type*} [AddCommGroup H] [Module R H]
  {Hloc : ι → Type*} [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  (D : SelmerData R ι H Hloc)

namespace SelmerData

/-! ### The Selmer module as a kernel -/

/-- *The singular localisation* $`H \to \prod_v \operatorname{Hloc}(v) / L_v`: localise at every
place and reduce modulo the local condition. -/
def singularLocalization : H →ₗ[R] ∀ v, Hloc v ⧸ D.localCondition v :=
  LinearMap.pi fun v => (D.localCondition v).mkQ ∘ₗ D.localization v

/-- The component at {lean}`v` of the singular localisation is $`\operatorname{res}_v(c)` modulo
$`L_v`. -/
@[simp]
theorem singularLocalization_apply (c : H) (v : ι) :
    D.singularLocalization c v = Submodule.Quotient.mk (D.localization v c) :=
  (rfl)

/-- *The Selmer module is the kernel of the singular localisation*
$`H \to \prod_v \operatorname{Hloc}(v) / L_v`. -/
@[simp]
theorem ker_singularLocalization : LinearMap.ker D.singularLocalization = D.selmerModule := by
  ext c
  simp [funext_iff, Submodule.Quotient.mk_eq_zero]

end SelmerData

end Ring

end TauCeti
