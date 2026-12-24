/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.FieldTheory.Relrank
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Group.ClosedSubgroup
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.FieldTheory.KrullTopology
public import Mathlib.FieldTheory.Galois.Profinite
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{Z}_p`-extensions and their layers

A *$`\mathbb{Z}_p`-extension* of a field $`K` is a Galois extension $`L / K` whose Galois group
$`\Gamma` is isomorphic, as a topological group, to the additive group of the $`p`-adic integers
({forward}`TauCeti.ZpExtension`). Here the isomorphism
$`\Gamma \simeq_{t*} \operatorname{Multiplicative}(\mathbb{Z}_p)` is part of the data. The open
subgroups of $`\mathbb{Z}_p` are the subgroups $`p^n \mathbb{Z}_p`, so the closed subgroups
$`\Gamma_n = \Gamma^{p^n}` of finite index ({forward}`TauCeti.ZpExtension.layerSubgroup`) form a
decreasing chain with trivial intersection. Their fixed fields are the *layers*
$`K = K_0 \subset K_1 \subset K_2 \subset \cdots \subset L` ({forward}`TauCeti.ZpExtension.layer`),
the finite Galois subextensions of the tower along which Iwasawa theory follows class groups and
units.

The subgroup $`\Gamma_n` consists of the $`p^n`-th powers in $`\Gamma`
({forward}`TauCeti.ZpExtension.mem_layerSubgroup_iff_exists_pow_eq`), so it does not depend on the
chosen isomorphism, and neither do the layers ({forward}`TauCeti.ZpExtension.layer_eq`). If
$`\gamma \in \Gamma` corresponds to $`1 \in \mathbb{Z}_p`, so that it is a topological generator,
then $`K_n` is the field fixed by the single automorphism $`\gamma^{p^n}`
({forward}`TauCeti.ZpExtension.mem_layer_iff_apply_eq`).

The layer $`K_n` has degree $`p^n` over $`K` and is Galois over it, the layers increase strictly,
and their union is $`L`. Reduction modulo $`p^n` identifies $`\operatorname{Gal}(K_n / K)` with
$`\mathbb{Z} / p^n \mathbb{Z}` ({forward}`TauCeti.ZpExtension.layerGaloisEquiv`): the class of the
restriction of $`\sigma \in \Gamma` is the reduction of the $`p`-adic integer corresponding to
$`\sigma`. These identifications for different $`n` are compatible with restriction of automorphisms
and reduction $`\mathbb{Z} / p^m \mathbb{Z} \to \mathbb{Z} / p^n \mathbb{Z}`.

Every proper intermediate field is finite over $`K` and is a unique layer. Its degree determines its
layer index, and $`[K_m : K_n] = p^{m - n}` for $`n \le m`. The ambient extension and every layer
are abelian Galois over $`K`. The prime $`p` is determined by the extension. A subextension lies in
$`K_n` exactly when $`\sigma^{p^n}` fixes it for every $`\sigma \in \Gamma`, i.e. when its Galois
group is killed by $`p^n`, and then it is one of $`K_0, \ldots, K_n`.

A character $`\chi` of $`\Gamma` factors through $`\operatorname{Gal}(K_n / K)` exactly when it is
trivial on $`\Gamma_n` ({forward}`TauCeti.ZpExtension.exists_comp_restrictNormalHom_eq_iff`). Its
*conductor exponent* ({forward}`TauCeti.ZpExtension.conductorExponent`) is $`0` for the trivial
character and $`n + 1` for a nontrivial character first factoring through
$`\operatorname{Gal}(K_n / K)`; a character factoring through no layer is assigned $`0`
({forward}`TauCeti.ZpExtension.conductorExponent_eq_zero_of_not_exists`). Splitting the characters
that factor through some layer by the parity of this exponent is how Burungale, Kobayashi and Ota
cut out the signed submodules of local units along the anticyclotomic $`\mathbb{Z}_p`-extension.
Since $`\Gamma_n` consists of the $`p^n`-th powers, $`\chi` is trivial on $`\Gamma_n` exactly when
$`\chi^{p^n} = 1`. So the characters that factor through some layer are those of finite order; these
have $`p`-power order, and a nontrivial character of exact order $`p^r` has conductor exponent
$`r + 1`. The parity of the conductor exponent is therefore not that of $`r`: a character of order
$`p` has conductor exponent $`2`.

A finite extension $`M` of $`K` inside $`L` is again the base of a $`\mathbb{Z}_p`-extension
$`L / M` ({forward}`TauCeti.ZpExtension.towerTopOfFinite`): its coordinate is the coordinate of the
restriction of an automorphism to $`L / K`, divided by $`p^n` where $`p^n = [M : K]`. The inclusion
of Galois groups multiplies that coordinate by $`p^n`
({forward}`TauCeti.ZpExtension.toAdd_galEquiv_towerTopOfFinite`), and the layers of $`L / M`, viewed
over $`K`, are the original layers shifted by $`n`
({forward}`TauCeti.ZpExtension.restrictScalars_layer_towerTopOfFinite`).

For $`n \le m` the layer $`K_m` is an algebra over $`K_n` through the inclusion
({forward}`TauCeti.ZpExtension.layerAlgebra`). Along it $`K_m / K_n` is Galois of degree
$`p^{m - n}`, and three layers form a scalar tower. This is the form in which the norms and
extensions between the arithmetic of the layers are stated.

## Main definitions

* {forward}`TauCeti.ZpExtension` for $`p`, $`K` and $`L`: a Galois extension $`L / K` with a
  topological group isomorphism
  $`\operatorname{Gal}(L/K) \simeq_{t*} \operatorname{Multiplicative}(\mathbb{Z}_p)`.
* {forward}`TauCeti.ZpExtension.ofAlgEquiv` applied to $`E` and $`e`: the $`\mathbb{Z}_p`-extension
  structure transported along an isomorphism $`e` of $`K`-algebras from $`L` to $`L'`.
* {forward}`TauCeti.ZpExtension.layerSubgroup` applied to $`E` and $`n`: the open normal subgroup
  $`\Gamma^{p^n}` of $`\operatorname{Gal}(L/K)`.
* {forward}`TauCeti.ZpExtension.layer` applied to $`E` and $`n`: the $`n`-th layer $`K_n`, the fixed
  field of $`\Gamma^{p^n}`.
* {forward}`TauCeti.ZpExtension.layerGaloisEquiv` applied to $`E` and $`n`: the isomorphism
  $`\operatorname{Gal}(K_n/K) \simeq_{*} \mathbb{Z} / p^n \mathbb{Z}`.
* {forward}`TauCeti.ZpExtension.layerAlgebra` applied to $`E` and $`h`: the algebra $`K_m` over
  $`K_n` for $`h : n \le m`.
* {forward}`TauCeti.ZpExtension.conductorExponent` applied to $`E` and $`\chi`: the conductor
  exponent of a character of $`\Gamma`.
* {forward}`TauCeti.ZpExtension.evenConductorCharacters` applied to $`E` and $`H`,
  {forward}`TauCeti.ZpExtension.oddConductorCharacters` applied to $`E` and $`H`: the characters
  factoring through some layer whose conductor exponent is even, respectively odd.
* {forward}`TauCeti.ZpExtension.towerIndex` applied to $`E` and $`M`: the layer index of a finite
  intermediate field $`M`.
* {forward}`TauCeti.ZpExtension.towerTopOfFinite` applied to $`E` and $`M`: the
  $`\mathbb{Z}_p`-extension $`L / M` for a finite extension $`M / K` inside $`L`.

## Main results

* {forward}`TauCeti.ZpExtension.layer_zero`, {forward}`TauCeti.ZpExtension.layer_strictMono`,
  {forward}`TauCeti.ZpExtension.finrank_layer`, {forward}`TauCeti.ZpExtension.iSup_layer`:
  $`K_0 = K`, the layers increase strictly, $`[K_n : K] = p^n`, and the union of the layers is $`L`.
* {forward}`TauCeti.ZpExtension.fixingSubgroup_layer`: the Galois group of $`L / K_n` is
  $`\Gamma^{p^n}`.
* {forward}`TauCeti.ZpExtension.layer_eq`: the layers do not depend on the isomorphism with
  $`\mathbb{Z}_p`.
* {forward}`TauCeti.ZpExtension.existsUnique_layer_eq`,
  {forward}`TauCeti.ZpExtension.layer_eq_iff_finrank_eq`: finite intermediate fields are unique
  layers, characterized by degree.
* {forward}`TauCeti.ZpExtension.finiteDimensional_iff_ne_top`: an intermediate field is finite
  exactly when it is proper.
* {forward}`TauCeti.ZpExtension.relfinrank_layer`: the relative degrees between layers.
* {forward}`TauCeti.ZpExtension.prime_eq`: the prime of a $`\mathbb{Z}_p`-extension is unique.
* {forward}`TauCeti.ZpExtension.mem_layer_iff_apply_eq`: $`K_n` is the field fixed by
  $`\gamma^{p^n}`.
* {forward}`TauCeti.ZpExtension.le_layer_iff`,
  {forward}`TauCeti.ZpExtension.le_layer_iff_exists_eq`: a subextension lies in $`K_n` exactly when
  its Galois group is killed by $`p^n`, and the subextensions of $`K_n` are $`K_0, \ldots, K_n`.
* {forward}`TauCeti.ZpExtension.layerGaloisEquiv_restrictNormal`,
  {forward}`TauCeti.ZpExtension.castHom_layerGaloisEquiv_restrictNormal`: the identification of
  $`\operatorname{Gal}(K_n/K)` with $`\mathbb{Z} / p^n \mathbb{Z}` on restrictions, and its
  compatibility between layers.
* {forward}`TauCeti.ZpExtension.finrank_layerAlgebra`,
  {forward}`TauCeti.ZpExtension.isGalois_layerAlgebra`: $`K_m / K_n` is Galois of degree
  $`p^{m - n}`.
* {forward}`TauCeti.ZpExtension.restrictNormal_pow_mul_pow_apply`,
  {forward}`TauCeti.ZpExtension.injOn_restrictNormal_pow_mul_pow`: the restrictions to $`K_m` of the
  $`\gamma^{i p^n}` fix $`K_n`, and for a topological generator $`\gamma` they are pairwise distinct
  for $`i < p^{m - n}`.
* {forward}`TauCeti.ZpExtension.image_restrictNormal_pow_mul_pow`: for a topological generator
  $`\gamma`, these restrictions are exactly $`\operatorname{Gal}(K_m / K_n)` inside
  $`\operatorname{Gal}(K_m / K)`.
* {forward}`TauCeti.ZpExtension.conductorExponent_eq_succ_iff`: a nontrivial character has conductor
  exponent $`n + 1` exactly when $`n` is the least index with $`\chi` trivial on $`\Gamma^{p^n}`.
* {forward}`TauCeti.ZpExtension.exists_layerSubgroup_le_ker_iff_isOfFinOrder`,
  {forward}`TauCeti.ZpExtension.conductorExponent_eq_of_orderOf_eq`: the characters factoring
  through some layer are those of finite order, and exact order $`p^r` with $`r \ne 0` gives
  conductor exponent $`r + 1`.
* {forward}`TauCeti.ZpExtension.disjoint_evenConductorCharacters_oddConductorCharacters`,
  {forward}`TauCeti.ZpExtension.evenConductorCharacters_union_oddConductorCharacters`: the two
  parities partition the characters factoring through some layer.
* {forward}`TauCeti.ZpExtension.conductorExponent_inv`,
  {forward}`TauCeti.ZpExtension.conductorExponent_comp`: the conductor exponent is unchanged by
  inversion and by injective coefficient maps.
* {forward}`TauCeti.ZpExtension.toAdd_galEquiv_towerTopOfFinite`,
  {forward}`TauCeti.ZpExtension.toAdd_galEquiv_symm_towerTopOfFinite`: the coordinate inclusion
  diagram between the tower over a finite intermediate field and the original tower.
* {forward}`TauCeti.ZpExtension.restrictScalars_layer_towerTopOfFinite`: the layers of the tower
  over a finite intermediate field are the shifted layers of the original tower.

## References

* R. Sharifi, _Iwasawa theory_ (lecture notes), Definition 3.1.1 and Definition 3.2.3.
* L. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., GTM 83, §13.1.
* A. Burungale, S. Kobayashi and K. Ota, *Rubin's conjecture on local units in the anticyclotomic
  tower at inert primes*, Ann. of Math. 194 (2021), 943–966, §2, p. 948, for the conductor
  exponent and its parity.

## Provenance

The construction of the tower over a finite intermediate field
({forward}`TauCeti.ZpExtension.towerTopOfFinite`) follows the corresponding construction in the
supplementary implementation [acmepjz/lean-iwasawa](https://github.com/acmepjz/lean-iwasawa),
which was consulted as an implementation guide; no code is copied from it.
-/

public section

open IntermediateField

namespace TauCeti

/-- A *$`\mathbb{Z}_p`-extension* of {lean}`K`: a Galois extension $`L / K` together with a
topological group isomorphism between its Galois group and the additive group of the {lean}`p`-adic
integers, written multiplicatively. -/
@[ext]
structure ZpExtension (p : ℕ) [Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L] where
  /-- The extension $`L / K` is Galois. -/
  isGalois : IsGalois K L
  /-- The identification of the Galois group of $`L / K` with the additive group of $`\mathbb{Z}_p`.
-/
  galEquiv : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L)

include E in
/-- A $`\mathbb{Z}_p`-extension is abelian Galois over its base. -/
theorem isAbelianGalois : IsAbelianGalois K L :=
  have := E.isGalois
  { is_comm.comm σ τ := E.galEquiv.injective (by simp [mul_comm]) }

/-- A $`\mathbb{Z}_p`-extension structure transported along an isomorphism {lean}`e : L ≃ₐ[K] L'` of
extensions of {lean}`K`: an automorphism of {lean}`L'` is identified with the {lean}`p`-adic integer
of its conjugate $`e^{-1} \circ \sigma \circ e`
({forward}`TauCeti.ZpExtension.galEquiv_ofAlgEquiv_apply`). -/
noncomputable def ofAlgEquiv {L' : Type*} [Field L'] [Algebra K L'] (e : L ≃ₐ[K] L') :
    ZpExtension p K L' where
  isGalois := have := E.isGalois; .of_algEquiv e
  galEquiv := e.symm.autCongrContinuousMulEquiv.trans E.galEquiv

/-- The {lean}`p`-adic integer of an automorphism {lean}`σ` of {lean}`L'` for the transported
structure is that of its conjugate $`e^{-1} \circ \sigma \circ e` for the original one. -/
@[simp]
theorem galEquiv_ofAlgEquiv_apply {L' : Type*} [Field L'] [Algebra K L'] (e : L ≃ₐ[K] L')
    (σ : Gal(L'/K)) : (E.ofAlgEquiv e).galEquiv σ = E.galEquiv (e.symm.autCongr σ) := by
  rw [ofAlgEquiv, ContinuousMulEquiv.trans_apply, AlgEquiv.autCongrContinuousMulEquiv_apply]

/-! ### The subgroups $`\Gamma^{p^n}` -/

/-- The open normal subgroup $`\Gamma_n = \Gamma^{p^n}` of the Galois group $`\Gamma` of a
$`\mathbb{Z}_p`-extension: the preimage of $`p^n \mathbb{Z}_p` under the identification of $`\Gamma`
with $`\mathbb{Z}_p`. -/
noncomputable def layerSubgroup (n : ℕ) : OpenNormalSubgroup Gal(L/K) :=
  (padicIntLevel p n).comap E.galEquiv.toMonoidHom (by exact E.galEquiv.continuous)

/-- The underlying subgroup of $`\Gamma^{p^n}` is the preimage of $`p^n \mathbb{Z}_p`. -/
theorem layerSubgroup_toSubgroup (n : ℕ) :
    (E.layerSubgroup n).toSubgroup =
      (padicIntLevel p n).toSubgroup.comap E.galEquiv.toMonoidHom := by
  rw [layerSubgroup]
  exact OpenNormalSubgroup.toSubgroup_comap _ _ _

/-- An automorphism lies in $`\Gamma^{p^n}` exactly when the corresponding {lean}`p`-adic integer is
divisible by $`p^n`. -/
theorem mem_layerSubgroup_iff {n : ℕ} {σ : Gal(L/K)} :
    σ ∈ E.layerSubgroup n ↔ (p : ℤ_[p]) ^ n ∣ (E.galEquiv σ).toAdd :=
  OpenNormalSubgroup.mem_comap.trans (mem_padicIntLevel_iff p n)

/-- *$`\Gamma^{p^n}` consists of the $`p^n`-th powers.* An automorphism lies in $`\Gamma^{p^n}`
exactly when it is a $`p^n`-th power in the Galois group. -/
theorem mem_layerSubgroup_iff_exists_pow_eq {n : ℕ} {σ : Gal(L/K)} :
    σ ∈ E.layerSubgroup n ↔ ∃ τ : Gal(L/K), τ ^ p ^ n = σ := by
  rw [mem_layerSubgroup_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨E.galEquiv.symm (Multiplicative.ofAdd z), E.galEquiv.injective ?_⟩
    rw [map_pow, ContinuousMulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    simp [hz]
  · rintro ⟨τ, rfl⟩
    exact ⟨(E.galEquiv τ).toAdd, by simp⟩

include E in
/-- *Every automorphism is an {lean}`m`-th power for $`p \nmid m`*: such an {lean}`m` is a unit of
$`\mathbb{Z}_p`. -/
theorem exists_pow_eq_of_not_dvd {m : ℕ} (hm : ¬p ∣ m) (σ : Gal(L/K)) :
    ∃ τ : Gal(L/K), τ ^ m = σ := by
  have hu : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_natCast_iff.mpr hm
  refine ⟨E.galEquiv.symm (Multiplicative.ofAdd (↑hu.unit⁻¹ * (E.galEquiv σ).toAdd)),
    E.galEquiv.injective <| Multiplicative.toAdd.injective ?_⟩
  simp only [map_pow, ContinuousMulEquiv.apply_symm_apply, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul,
    ← mul_assoc, hu.mul_val_inv, one_mul]

/-- The subgroups $`\Gamma^{p^n}` do not depend on the identification of the Galois group with
$`\mathbb{Z}_p`. -/
theorem layerSubgroup_eq (E' : ZpExtension p K L) (n : ℕ) :
    E.layerSubgroup n = E'.layerSubgroup n :=
  SetLike.ext fun _ ↦ by
    rw [mem_layerSubgroup_iff_exists_pow_eq, mem_layerSubgroup_iff_exists_pow_eq]

/-- $`\Gamma^{p^0}` is the whole Galois group. -/
@[simp]
theorem layerSubgroup_zero : (E.layerSubgroup 0).toSubgroup = ⊤ :=
  eq_top_iff.mpr fun σ _ ↦ E.mem_layerSubgroup_iff.mpr (by simp)

/-- The subgroups $`\Gamma^{p^n}` decrease. -/
theorem layerSubgroup_antitone : Antitone E.layerSubgroup := fun _ _ hmn _ hσ ↦
  E.mem_layerSubgroup_iff.mpr ((pow_dvd_pow _ hmn).trans (E.mem_layerSubgroup_iff.mp hσ))

/-- $`\Gamma^{p^n}` has index $`p^n` in the Galois group. -/
@[simp]
theorem index_layerSubgroup (n : ℕ) : (E.layerSubgroup n).toSubgroup.index = p ^ n := by
  rw [layerSubgroup_toSubgroup, Subgroup.index_comap_of_surjective _ E.galEquiv.surjective,
    index_padicIntLevel]

/-- The subgroups $`\Gamma^{p^n}` intersect trivially: a nonzero {lean}`p`-adic integer is not
divisible by every power of {lean}`p`. -/
theorem iInf_layerSubgroup : ⨅ n, (E.layerSubgroup n).toSubgroup = ⊥ := by
  refine eq_bot_iff.mpr fun σ hσ ↦ ?_
  have hdvd (n : ℕ) : (p : ℤ_[p]) ^ n ∣ (E.galEquiv σ).toAdd :=
    E.mem_layerSubgroup_iff.mp (Subgroup.mem_iInf.mp hσ n)
  have h0 : (E.galEquiv σ).toAdd = 0 := by
    by_contra hne
    have := (PadicInt.mem_span_pow_iff_le_valuation _ hne _).mp
      (Ideal.mem_span_singleton.mpr (hdvd ((E.galEquiv σ).toAdd.valuation + 1)))
    omega
  rw [Subgroup.mem_bot, ← map_eq_one_iff E.galEquiv E.galEquiv.injective]
  exact Multiplicative.toAdd.injective h0

/-! ### The layers -/

/-- The {lean}`n`-th *layer* $`K_n` of a $`\mathbb{Z}_p`-extension: the field fixed by
$`\Gamma^{p^n}`. It has degree $`p^n` over {lean}`K` ({forward}`finrank_layer`) and does not depend
on the identification of the Galois group with $`\mathbb{Z}_p` ({forward}`layer_eq`). -/
noncomputable def layer (n : ℕ) : IntermediateField K L :=
  fixedField (E.layerSubgroup n).toSubgroup

/-- An element lies in the {lean}`n`-th layer exactly when it is fixed by every automorphism whose
{lean}`p`-adic integer is divisible by $`p^n`. -/
theorem mem_layer_iff {n : ℕ} {x : L} :
    x ∈ E.layer n ↔ ∀ σ : Gal(L/K), (p : ℤ_[p]) ^ n ∣ (E.galEquiv σ).toAdd → σ x = x := by
  simp only [layer, mem_fixedField_iff]
  exact forall_congr' fun σ ↦ imp_congr_left E.mem_layerSubgroup_iff

/-- The layers of a $`\mathbb{Z}_p`-extension do not depend on the identification of the Galois
group with $`\mathbb{Z}_p`. -/
theorem layer_eq (E' : ZpExtension p K L) : E.layer = E'.layer :=
  funext fun n ↦ by rw [layer, layer, layerSubgroup_eq E E']

/-- *The Galois group of {lean}`L` over the {lean}`n`-th layer is $`\Gamma^{p^n}`.* -/
theorem fixingSubgroup_layer (n : ℕ) :
    (E.layer n).fixingSubgroup = (E.layerSubgroup n).toSubgroup :=
  have := E.isGalois
  fixingSubgroup_fixedField_of_isOpen (E.layerSubgroup n).isOpen

/-- The zeroth layer is the base field. -/
@[simp]
theorem layer_zero : E.layer 0 = ⊥ := by
  have := E.isGalois
  rw [layer, layerSubgroup_zero, InfiniteGalois.fixedField_bot]

/-- The layers increase. -/
theorem layer_mono : Monotone E.layer := fun _ _ hmn ↦
  fixedField_antitone (E.layerSubgroup_antitone hmn)

/-- Each layer is finite over the base field. -/
instance finiteDimensional_layer (n : ℕ) : FiniteDimensional K (E.layer n) :=
  have := E.isGalois
  finiteDimensional_fixedField_of_isOpen (E.layerSubgroup n).isOpen

/-- *The {lean}`n`-th layer has degree $`p^n`* over the base field. -/
@[simp]
theorem finrank_layer (n : ℕ) : Module.finrank K (E.layer n) = p ^ n := by
  have := E.isGalois
  rw [layer, finrank_fixedField_of_isOpen (E.layerSubgroup n).isOpen, index_layerSubgroup]

/-- The layers increase strictly. -/
theorem layer_strictMono : StrictMono E.layer :=
  E.layer_mono.strictMono_of_injective fun m n h ↦
    Nat.pow_right_injective (Fact.out : p.Prime).two_le <| by
      simpa only [finrank_layer] using
        congrArg (fun F : IntermediateField K L ↦ Module.finrank K F) h

/-- Each layer is Galois over the base field: its Galois group over it is the quotient of the
abelian group $`\Gamma` by $`\Gamma^{p^n}`. -/
instance isGalois_layer (n : ℕ) : IsGalois K (E.layer n) := by
  have := E.isGalois
  refine ((InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (E.layer n)).mp ?_).2
  rw [fixingSubgroup_layer]
  exact ⟨(E.layerSubgroup n).isOpen, inferInstance⟩

/-- Each layer is abelian Galois over the base field. -/
instance isAbelianGalois_layer (n : ℕ) : IsAbelianGalois K (E.layer n) :=
  have := E.isAbelianGalois
  { E.isGalois_layer n, (inferInstance : IsMulCommutative Gal(E.layer n/K)) with }

/-- The relative degree between two layers is the corresponding power of {lean}`p`. For $`m \le n`,
Mathlib's relative degree over the intersection is $`1`. -/
@[simp]
theorem relfinrank_layer (n m : ℕ) :
    (E.layer n).relfinrank (E.layer m) = p ^ (m - n) := by
  by_cases h : n ≤ m
  · have hdeg := finrank_bot_mul_relfinrank (E.layer_mono h)
    rw [finrank_layer, finrank_layer] at hdeg
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos n)
    rw [hdeg, ← pow_add, Nat.add_sub_of_le h]
  · rw [relfinrank_eq_one_of_le (E.layer_mono (le_of_not_ge h)),
      Nat.sub_eq_zero_of_le (le_of_not_ge h), pow_zero]

/-- *The union of the layers is the whole $`\mathbb{Z}_p`-extension.* -/
theorem iSup_layer : ⨆ n, E.layer n = ⊤ := by
  have := E.isGalois
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ n, E.layer n), fixingSubgroup_iSup]
  simp only [fixingSubgroup_layer, iInf_layerSubgroup, fixedField_bot]

/-! ### Classification of intermediate fields -/

/-- Every proper intermediate field of a $`\mathbb{Z}_p`-extension is a layer. -/
theorem exists_layer_eq_of_ne_top (F : IntermediateField K L) (hF : F ≠ ⊤) :
    ∃ n : ℕ, E.layer n = F := by
  have := E.isGalois
  let H := F.fixingSubgroup.comap E.galEquiv.symm.toMonoidHom
  have hclosed : IsClosed (H : Set (Multiplicative ℤ_[p])) :=
    (InfiniteGalois.fixingSubgroup_isClosed F).preimage E.galEquiv.symm.continuous
  have hne : H ≠ ⊥ := by
    intro hbot
    have hfix' : F.fixingSubgroup = ⊥ := by
      ext σ
      simpa [H] using SetLike.ext_iff.mp hbot (E.galEquiv σ)
    apply hF
    rw [← InfiniteGalois.fixedField_fixingSubgroup F, hfix', fixedField_bot]
  obtain ⟨n, hn⟩ := H.exists_eq_padicIntLevel_of_isClosed hclosed hne
  refine ⟨n, ?_⟩
  have hfix' : F.fixingSubgroup = (E.layerSubgroup n).toSubgroup := by
    ext σ
    simpa [H, E.layerSubgroup_toSubgroup] using SetLike.ext_iff.mp hn (E.galEquiv σ)
  rw [layer, ← hfix', InfiniteGalois.fixedField_fixingSubgroup]

include E in
/-- Every proper intermediate field is finite over the base. -/
theorem finiteDimensional_of_ne_top (F : IntermediateField K L) (hF : F ≠ ⊤) :
    FiniteDimensional K F := by
  obtain ⟨n, rfl⟩ := E.exists_layer_eq_of_ne_top F hF
  infer_instance

include E in
/-- The ambient field of a $`\mathbb{Z}_p`-extension is infinite-dimensional over the base. -/
theorem not_finiteDimensional : ¬ FiniteDimensional K L := by
  intro h
  have : Finite (Multiplicative ℤ_[p]) :=
    Finite.of_surjective E.galEquiv E.galEquiv.surjective
  have : Finite ℤ_[p] := Finite.of_surjective _ Multiplicative.toAdd.surjective
  have : Finite ℕ := Finite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  exact not_finite ℕ

include E in
/-- An intermediate field is finite precisely when it is proper. -/
theorem finiteDimensional_iff_ne_top (F : IntermediateField K L) :
    FiniteDimensional K F ↔ F ≠ ⊤ := by
  refine ⟨fun h htop ↦ ?_, E.finiteDimensional_of_ne_top F⟩
  subst F
  have := h
  exact E.not_finiteDimensional
    (topEquiv : (⊤ : IntermediateField K L) ≃ₐ[K] L).toLinearEquiv.finiteDimensional

/-- Every finite intermediate field is a unique layer. -/
theorem existsUnique_layer_eq (F : IntermediateField K L) [FiniteDimensional K F] :
    ∃! n : ℕ, E.layer n = F := by
  obtain ⟨n, hn⟩ := E.exists_layer_eq_of_ne_top F
    ((E.finiteDimensional_iff_ne_top F).mp inferInstance)
  exact ⟨n, hn, fun m hm ↦ E.layer_strictMono.injective (hm.trans hn.symm)⟩

/-- The finite intermediate fields are exactly the layers. -/
theorem finiteDimensional_iff_exists_layer_eq (F : IntermediateField K L) :
    FiniteDimensional K F ↔ ∃ n : ℕ, E.layer n = F := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have := h
    exact (E.existsUnique_layer_eq F).exists
  · rintro ⟨n, rfl⟩
    infer_instance

/-- An intermediate field is the {lean}`n`-th layer exactly when it has degree $`p^n`. -/
theorem layer_eq_iff_finrank_eq (F : IntermediateField K L)
    (n : ℕ) : E.layer n = F ↔ Module.finrank K F = p ^ n := by
  refine ⟨fun h ↦ h ▸ E.finrank_layer n, fun h ↦ ?_⟩
  have : FiniteDimensional K F := Module.finite_of_finrank_pos
    (by rw [h]; exact pow_pos (Fact.out : p.Prime).pos n)
  obtain ⟨m, rfl, -⟩ := E.existsUnique_layer_eq F
  rw [finrank_layer] at h
  exact congrArg E.layer (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm

/-- The layer index is determined by the intermediate field. -/
@[simp]
theorem layer_eq_layer_iff {n m : ℕ} : E.layer n = E.layer m ↔ n = m :=
  E.layer_strictMono.injective.eq_iff

/-- Layer inclusion is equivalent to comparison of the indices. -/
@[simp]
theorem layer_le_layer_iff {n m : ℕ} : E.layer n ≤ E.layer m ↔ n ≤ m :=
  E.layer_strictMono.le_iff_le

include E in
/-- The prime of a $`\mathbb{Z}_p`-extension is determined by the underlying field extension. -/
theorem prime_eq {q : ℕ} [Fact q.Prime] (E' : ZpExtension q K L) : p = q := by
  obtain ⟨n, hn, -⟩ := E'.existsUnique_layer_eq (E.layer 1)
  have hdegree : q ^ n = p := by
    rw [← E'.finrank_layer, hn, E.finrank_layer, pow_one]
  exact ((Fact.out : p.Prime).pow_eq_iff.mp hdegree).1.symm

/-- *The {lean}`n`-th layer is the field fixed by $`\gamma^{p^n}`*, where the automorphism
$`\gamma = \operatorname{galEquiv}^{-1}(1)` corresponds to the topological generator $`1` of
$`\mathbb{Z}_p`. -/
theorem mem_layer_iff_apply_eq {n : ℕ} {x : L} :
    x ∈ E.layer n ↔ E.galEquiv.symm (Multiplicative.ofAdd ((p : ℤ_[p]) ^ n)) x = x := by
  have := E.isGalois
  refine ⟨fun hx ↦ E.mem_layer_iff.mp hx _ (by simp), fun hx ↦ E.mem_layer_iff.mpr ?_⟩
  -- The stabilizer of `x` is open; pull it back to an open subgroup `U` of `ℤ_p`.
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hopen : IsOpen (MulAction.stabilizer Gal(L/K) x : Set Gal(L/K)) := by
    have := adjoin.finiteDimensional hint
    simpa using fixingSubgroup_isOpen K⟮x⟯
  let U : OpenSubgroup (Multiplicative ℤ_[p]) :=
    OpenSubgroup.comap E.galEquiv.symm.toMonoidHom (by exact E.galEquiv.symm.continuous)
      ⟨MulAction.stabilizer Gal(L/K) x, hopen⟩
  -- Membership in a preimage and in a stabilizer unfold to this by definition.
  have hU {y : Multiplicative ℤ_[p]} : y ∈ U ↔ E.galEquiv.symm y x = x := Iff.rfl
  -- `U` contains some `pᵐ ℤ_p` and `pⁿ`, hence all of `pⁿ ℤ_p = pⁿ ℤ + pⁿ⁺ᵐ ℤ_p`.
  obtain ⟨m, hm⟩ := exists_padicIntLevel_le p U
  intro σ ⟨z, hz⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec m z)
  have hσ : E.galEquiv σ = Multiplicative.ofAdd ((p : ℤ_[p]) ^ n) ^ z.appr m *
      Multiplicative.ofAdd ((p : ℤ_[p]) ^ m * ((p : ℤ_[p]) ^ n * w)) := by
    apply Multiplicative.toAdd.injective
    rw [hz, toAdd_mul, toAdd_pow, toAdd_ofAdd, toAdd_ofAdd, nsmul_eq_mul]
    linear_combination (p : ℤ_[p]) ^ n * hw
  have hmem : E.galEquiv σ ∈ U :=
    hσ ▸ U.mul_mem (U.pow_mem (hU.mpr hx) _) (hm ((mem_padicIntLevel_iff p m).mpr (by simp)))
  simpa using hU.mp hmem

/-! ### The subextensions of the layers -/

/-- *A subextension lies in the {lean}`n`-th layer exactly when it is fixed by all $`p^n`-th
powers*, that is, when its Galois group is killed by $`p^n`. -/
theorem le_layer_iff {M : IntermediateField K L} {n : ℕ} :
    M ≤ E.layer n ↔ ∀ σ : Gal(L/K), σ ^ p ^ n ∈ M.fixingSubgroup := by
  rw [layer, le_fixedField_iff_le_fixingSubgroup]
  refine ⟨fun h σ ↦ h (E.mem_layerSubgroup_iff_exists_pow_eq.mpr ⟨σ, rfl⟩), fun h σ hσ ↦ ?_⟩
  obtain ⟨τ, rfl⟩ := E.mem_layerSubgroup_iff_exists_pow_eq.mp hσ
  exact h τ

/-- *The subextensions of the {lean}`n`-th layer are the layers $`K_m` for $`m \le n`.* -/
theorem le_layer_iff_exists_eq {M : IntermediateField K L} {n : ℕ} :
    M ≤ E.layer n ↔ ∃ m ≤ n, M = E.layer m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hmn, hM⟩ ↦ hM ▸ E.layer_mono hmn⟩
  -- `M` is proper because the layer containing it is, so `M` is itself a layer.
  obtain ⟨m, rfl⟩ := E.exists_layer_eq_of_ne_top M
    (ne_top_of_le_ne_top ((E.finiteDimensional_iff_ne_top _).mp inferInstance) h)
  exact ⟨m, E.layer_le_layer_iff.mp h, rfl⟩

/-! ### The Galois groups of the layers -/

/-- The reduction modulo $`p^n` of the {lean}`p`-adic integer of an automorphism of a
$`\mathbb{Z}_p`-extension, as a homomorphism to $`\mathbb{Z} / p^n \mathbb{Z}` written
multiplicatively. Its kernel is $`\Gamma^{p^n}`. -/
private noncomputable def toZModPowHom (n : ℕ) : Gal(L/K) →* Multiplicative (ZMod (p ^ n)) :=
  ((PadicInt.toZModPow n).toAddMonoidHom.toMultiplicative).comp E.galEquiv.toMonoidHom

private theorem surjective_toZModPowHom (n : ℕ) : Function.Surjective (E.toZModPowHom n) :=
  (surjective_toMultiplicative_toZModPow p n).comp E.galEquiv.surjective

private theorem layerSubgroup_eq_ker_toZModPowHom (n : ℕ) :
    (E.layerSubgroup n).toSubgroup = (E.toZModPowHom n).ker := by
  rw [toZModPowHom, ← MonoidHom.comap_ker, ← padicIntLevel_toSubgroup, layerSubgroup_toSubgroup]

/-- The isomorphism $`\operatorname{Gal}(K_n / K) \simeq_{*} \mathbb{Z} / p^n \mathbb{Z}` of the
Galois group of the {lean}`n`-th layer with the integers modulo $`p^n`, written multiplicatively:
the restriction of $`\sigma \in \Gamma` to $`K_n` corresponds to the reduction modulo $`p^n` of the
{lean}`p`-adic integer of $`\sigma` ({forward}`layerGaloisEquiv_restrictNormal`). -/
noncomputable def layerGaloisEquiv (n : ℕ) :
    Gal(E.layer n/K) ≃* Multiplicative (ZMod (p ^ n)) :=
  letI := E.isGalois
  (InfiniteGalois.normalAutEquivQuotient
      ⟨(E.layerSubgroup n).toSubgroup, (E.layerSubgroup n).toOpenSubgroup.isClosed⟩).symm.trans <|
    QuotientGroup.liftEquiv _ (E.surjective_toZModPowHom n) (E.layerSubgroup_eq_ker_toZModPowHom n)

/-- *The Galois group of the {lean}`n`-th layer is $`\mathbb{Z} / p^n \mathbb{Z}`*: the restriction
of $`\sigma \in \operatorname{Gal}(L/K)` to the {lean}`n`-th layer corresponds to the reduction
modulo $`p^n` of the {lean}`p`-adic integer of {lean}`σ`. -/
@[simp]
theorem layerGaloisEquiv_restrictNormal (n : ℕ) (σ : Gal(L/K)) :
    E.layerGaloisEquiv n (σ.restrictNormal (E.layer n)) =
      Multiplicative.ofAdd (PadicInt.toZModPow n (E.galEquiv σ).toAdd) := by
  have := E.isGalois
  -- `InfiniteGalois.normalAutEquivQuotient` sends the class of `σ` to `σ.restrictNormal _`.
  have h := InfiniteGalois.normalAutEquivQuotient_apply
    ⟨(E.layerSubgroup n).toSubgroup, (E.layerSubgroup n).toOpenSubgroup.isClosed⟩ σ
  refine (MulEquiv.trans_apply _ _ _).trans <|
    (congrArg (QuotientGroup.liftEquiv _ _ _) ((MulEquiv.symm_apply_eq _).mpr h.symm)).trans ?_
  rw [QuotientGroup.liftEquiv_mk]
  simp [toZModPowHom]

/-- The Galois group of each layer over the base field is cyclic. -/
instance isCyclic_layer (n : ℕ) : IsCyclic Gal(E.layer n/K) :=
  (E.layerGaloisEquiv n).isCyclic.mpr inferInstance

/-- *The identifications of the Galois groups of the layers are compatible with restriction*: for
$`m \le n`, reducing modulo $`p^m` the class in $`\mathbb{Z} / p^n \mathbb{Z}` of the restriction of
{lean}`σ` to the {lean}`n`-th layer gives the class of its restriction to the {lean}`m`-th layer. -/
theorem castHom_layerGaloisEquiv_restrictNormal {m n : ℕ} (hmn : m ≤ n) (σ : Gal(L/K)) :
    ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))
        (E.layerGaloisEquiv n (σ.restrictNormal (E.layer n))).toAdd =
      (E.layerGaloisEquiv m (σ.restrictNormal (E.layer m))).toAdd := by
  simp only [layerGaloisEquiv_restrictNormal, toAdd_ofAdd, ZMod.castHom_apply]
  exact PadicInt.cast_toZModPow m n hmn _

/-! ### A layer as an extension of a lower layer -/

/-- The {lean}`m`-th layer $`K_m` as an algebra over the {lean}`n`-th layer $`K_n` for $`n \le m`,
through the inclusion $`K_n \subseteq K_m` of intermediate fields. It is not an instance, because it
depends on the proof of $`n \le m`; statements about $`K_m / K_n` install it with {tactic}`letI`. -/
noncomputable abbrev layerAlgebra {n m : ℕ} (h : n ≤ m) : Algebra (E.layer n) (E.layer m) :=
  (IntermediateField.inclusion (E.layer_mono h)).toRingHom.toAlgebra

/-- Along {name}`layerAlgebra`, an element of $`K_n` maps to the same element of {lean}`L`. -/
@[simp]
theorem coe_algebraMap_layerAlgebra {n m : ℕ} (h : n ≤ m) (x : E.layer n) :
    letI := E.layerAlgebra h
    ((algebraMap (E.layer n) (E.layer m) x : E.layer m) : L) = x :=
  (rfl)

/-- The base field, $`K_n` and $`K_m` form a scalar tower along {name}`layerAlgebra`. -/
theorem isScalarTower_layerAlgebra {n m : ℕ} (h : n ≤ m) :
    letI := E.layerAlgebra h
    IsScalarTower K (E.layer n) (E.layer m) :=
  letI := E.layerAlgebra h
  .of_algebraMap_eq fun _ ↦ (rfl)

/-- Three layers $`K_n \subseteq K_m \subseteq K_k` form a scalar tower along {name}`layerAlgebra`.
-/
theorem isScalarTower_layerAlgebra_layerAlgebra {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    letI := E.layerAlgebra hnm
    letI := E.layerAlgebra hmk
    letI := E.layerAlgebra (hnm.trans hmk)
    IsScalarTower (E.layer n) (E.layer m) (E.layer k) :=
  letI := E.layerAlgebra hnm
  letI := E.layerAlgebra hmk
  letI := E.layerAlgebra (hnm.trans hmk)
  .of_algebraMap_eq fun _ ↦ (rfl)

/-- *$`[K_m : K_n] = p^{m - n}`* for $`n \le m`, along {name}`layerAlgebra`. -/
theorem finrank_layerAlgebra {n m : ℕ} (h : n ≤ m) :
    letI := E.layerAlgebra h
    Module.finrank (E.layer n) (E.layer m) = p ^ (m - n) :=
  (relfinrank_eq_finrank_of_le (E.layer_mono h)).symm.trans (E.relfinrank_layer n m)

/-- $`K_m` is Galois over $`K_n` for $`n \le m`, along {name}`layerAlgebra`. -/
theorem isGalois_layerAlgebra {n m : ℕ} (h : n ≤ m) :
    letI := E.layerAlgebra h
    IsGalois (E.layer n) (E.layer m) :=
  letI := E.layerAlgebra h
  have := E.isScalarTower_layerAlgebra h
  IsGalois.tower_top_of_isGalois K (E.layer n) (E.layer m)

/-- For $`n \le m` and $`\gamma \in \operatorname{Gal}(L / K)`, the restriction of $`\gamma^{i p^n}`
to $`K_m` fixes $`K_n`. -/
theorem restrictNormal_pow_mul_pow_apply {n m : ℕ} (h : n ≤ m) (γ : Gal(L/K)) (i : ℕ)
    (x : E.layer n) :
    letI := E.layerAlgebra h
    (γ ^ (i * p ^ n)).restrictNormal (E.layer m) (algebraMap (E.layer n) (E.layer m) x) =
      algebraMap (E.layer n) (E.layer m) x := by
  let := E.layerAlgebra h
  have := E.isGalois
  apply Subtype.ext
  rw [← IntermediateField.algebraMap_apply, AlgEquiv.restrictNormal_commutes,
    IntermediateField.algebraMap_apply, coe_algebraMap_layerAlgebra]
  refine E.mem_layer_iff.mp x.property _ ⟨i * (E.galEquiv γ).toAdd, ?_⟩
  simp only [map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- For a topological generator {lean}`γ` of $`\operatorname{Gal}(L / K)` and $`n \le m`, the
restrictions of the $`\gamma^{i p^n}` to $`K_m` for $`i < p^{m - n}` are pairwise distinct. -/
theorem injOn_restrictNormal_pow_mul_pow {n m : ℕ} (h : n ≤ m) {γ : Gal(L/K)}
    (hγ : IsUnit (E.galEquiv γ).toAdd) :
    Set.InjOn (fun i : ℕ ↦ (γ ^ (i * p ^ n)).restrictNormal (E.layer m))
      (Finset.range (p ^ (m - n))) := by
  intro i hi j hj hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hu := hγ.map (PadicInt.toZModPow (p := p) (n + k))
  -- Compare the images of both sides in `ZMod (p ^ (n + k))` and cancel the unit.
  have hcast : (i : ZMod (p ^ (n + k))) * p ^ n = j * p ^ n := by
    have hσ := congrArg (fun σ ↦ (E.layerGaloisEquiv (n + k) σ).toAdd) hij
    rw [layerGaloisEquiv_restrictNormal, layerGaloisEquiv_restrictNormal] at hσ
    simp only [map_pow, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, map_mul, map_natCast] at hσ
    rw [hu.mul_left_inj] at hσ
    exact_mod_cast hσ
  have hmod : i * p ^ n ≡ j * p ^ n [MOD p ^ k * p ^ n] := by
    rw [← pow_add, add_comm, ← ZMod.natCast_eq_natCast_iff]
    exact_mod_cast hcast
  simp only [Finset.coe_range, Set.mem_Iio, Nat.add_sub_cancel_left] at hi hj
  exact (Nat.ModEq.mul_right_cancel' (pow_ne_zero n (Fact.out : p.Prime).ne_zero) hmod)
    |>.eq_of_lt_of_lt hi hj

/-- *The restricted powers of a topological generator are $`\operatorname{Gal}(K_m / K_n)`*: for a
topological generator {lean}`γ` of $`\operatorname{Gal}(L / K)` and $`n \le m`, the restrictions to
$`K_m` of the $`\gamma^{i p^n}` for $`i < p^{m - n}` are exactly the automorphisms of $`K_m` fixing
$`K_n`, viewed in $`\operatorname{Gal}(K_m / K)`. -/
theorem image_restrictNormal_pow_mul_pow {n m : ℕ} (h : n ≤ m) [DecidableEq Gal(E.layer m/K)]
    {γ : Gal(L/K)} (hγ : IsUnit (E.galEquiv γ).toAdd) :
    letI := E.layerAlgebra h
    haveI := E.isScalarTower_layerAlgebra h
    haveI : FiniteDimensional (E.layer n) (E.layer m) := .of_restrictScalars_finite K _ _
    (Finset.range (p ^ (m - n))).image
        (fun i : ℕ ↦ (γ ^ (i * p ^ n)).restrictNormal (E.layer m)) =
      Finset.univ.image (AlgEquiv.restrictScalarsHom K :
        Gal(E.layer m/E.layer n) →* Gal(E.layer m/K)) := by
  let := E.layerAlgebra h
  have := E.isScalarTower_layerAlgebra h
  have := E.isGalois_layerAlgebra h
  have : FiniteDimensional (E.layer n) (E.layer m) := .of_restrictScalars_finite K _ _
  have hg := E.injOn_restrictNormal_pow_mul_pow h hγ
  have hrs : Function.Injective (AlgEquiv.restrictScalarsHom K :
      Gal(E.layer m/E.layer n) →* Gal(E.layer m/K)) := AlgEquiv.restrictScalars_injective K
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  -- Each restriction of `γ ^ (i pⁿ)` fixes `Kₙ`, so it comes from `Gal(Kₘ / Kₙ)`.
  · simp only [Finset.image_subset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    exact fun i _ ↦ ⟨.ofCommutes ((γ ^ (i * p ^ n)).restrictNormal (E.layer m)).toRingEquiv
      (E.restrictNormal_pow_mul_pow_apply h γ i), AlgEquiv.ext fun _ ↦ by simp⟩
  -- Both images have `p ^ (m - n)` elements.
  · rw [Finset.card_image_of_injective _ hrs, Finset.card_image_of_injOn hg, Finset.card_univ,
      Finset.card_range, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank,
      E.finrank_layerAlgebra h]

/-! ### Conductor exponents of characters

A character of $`\Gamma` is a homomorphism $`\chi : \operatorname{Gal}(L/K) \to H` to a monoid. It
factors through the Galois group $`\operatorname{Gal}(K_n/K)` of the $`n`-th layer exactly when it
is trivial on $`\Gamma^{p^n}`. -/

section Conductor

variable {H H' : Type*} [Monoid H] [Monoid H']

/-- *A character factors through the {lean}`n`-th layer* exactly when it is trivial on
$`\Gamma^{p^n}`: $`\chi = \psi \circ \operatorname{res}` for a character $`\psi` of
$`\operatorname{Gal}(K_n/K)`, where $`\operatorname{res}` ({name}`AlgEquiv.restrictNormalHom`)
restricts automorphisms to $`K_n`. -/
theorem exists_comp_restrictNormalHom_eq_iff (χ : Gal(L/K) →* H) (n : ℕ) :
    (∃ ψ : Gal(E.layer n/K) →* H, ψ.comp (AlgEquiv.restrictNormalHom (E.layer n)) = χ) ↔
      (E.layerSubgroup n).toSubgroup ≤ χ.ker := by
  have := E.isGalois
  have hker : (AlgEquiv.restrictNormalHom (E.layer n)).ker = (E.layerSubgroup n).toSubgroup := by
    rw [IntermediateField.restrictNormalHom_ker, fixingSubgroup_layer]
  rw [← hker]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨ψ, rfl⟩ σ hσ
    simp [MonoidHom.mem_ker.mp hσ]
  -- `χ` is trivial on the kernel of the surjective restriction, so it factors through its image.
  let e := QuotientGroup.quotientKerEquivOfSurjective _
    (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E.layer n) L)
  -- `e` is `QuotientGroup.quotientKerEquivOfRightInverse`, whose forward map is
  -- `QuotientGroup.kerLift`, so it sends the class of `σ` to its restriction (`kerLift_mk`).
  have he (σ : Gal(L/K)) :
      e (QuotientGroup.mk σ) = AlgEquiv.restrictNormalHom (E.layer n) σ :=
    QuotientGroup.kerLift_mk (AlgEquiv.restrictNormalHom (E.layer n)) σ
  refine ⟨(QuotientGroup.lift _ χ h).comp e.symm.toMonoidHom, MonoidHom.ext fun σ ↦ ?_⟩
  simp only [MonoidHom.comp_apply, ← he, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    QuotientGroup.lift_mk]

open scoped Classical in
/-- The *conductor exponent* of a character {lean}`χ` of the Galois group $`\Gamma` of a
$`\mathbb{Z}_p`-extension with layers $`K_n`: it is $`0` for the trivial character, and $`n + 1` for
a nontrivial character when $`n` is the least index for which {lean}`χ` factors through
$`\operatorname{Gal}(K_n/K)` ({name}`exists_comp_restrictNormalHom_eq_iff`), that is, is trivial on
$`\Gamma^{p^n}` ({forward}`conductorExponent_eq_succ_iff`). A nontrivial character of exact order
$`p^r` has conductor exponent $`r + 1` ({forward}`conductorExponent_eq_of_orderOf_eq`). A character
that factors through no layer is assigned the value $`0`
({forward}`conductorExponent_eq_zero_of_not_exists`); for characters to a commutative monoid these
are the characters of infinite order ({forward}`exists_layerSubgroup_le_ker_iff_isOfFinOrder`). -/
noncomputable def conductorExponent (χ : Gal(L/K) →* H) : ℕ :=
  if h : χ ≠ 1 ∧ ∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker then Nat.find h.2 + 1 else 0

/-- The trivial character has conductor exponent $`0`. -/
@[simp]
theorem conductorExponent_one : E.conductorExponent (1 : Gal(L/K) →* H) = 0 := by
  simp [conductorExponent]

/-- *A nontrivial character has conductor exponent $`n + 1`* exactly when {lean}`n` is the least
index for which it is trivial on $`\Gamma^{p^n}`. -/
theorem conductorExponent_eq_succ_iff {χ : Gal(L/K) →* H} (hχ : χ ≠ 1) {n : ℕ} :
    E.conductorExponent χ = n + 1 ↔ (E.layerSubgroup n).toSubgroup ≤ χ.ker ∧
      ∀ m < n, ¬(E.layerSubgroup m).toSubgroup ≤ χ.ker := by
  classical
  by_cases h : ∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker
  · rw [conductorExponent, dite_eq_left ⟨hχ, h⟩, Nat.add_right_cancel_iff]
    exact Nat.find_eq_iff h
  · rw [conductorExponent, dite_eq_right fun h' ↦ h h'.2]
    exact ⟨fun h' ↦ absurd h' (Nat.succ_ne_zero n).symm, fun h' ↦ absurd ⟨n, h'.1⟩ h⟩

/-- For a character trivial on some $`\Gamma^{p^m}`, triviality on $`\Gamma^{p^n}` is the bound
{lean}`conductorExponent E χ ≤ n + 1`. -/
theorem layerSubgroup_le_ker_iff_conductorExponent_le {χ : Gal(L/K) →* H}
    (h : ∃ m, (E.layerSubgroup m).toSubgroup ≤ χ.ker) {n : ℕ} :
    (E.layerSubgroup n).toSubgroup ≤ χ.ker ↔ E.conductorExponent χ ≤ n + 1 := by
  classical
  rcases eq_or_ne χ 1 with rfl | hχ
  · simp
  rw [conductorExponent, dite_eq_left ⟨hχ, h⟩, Nat.add_le_add_iff_right]
  exact ⟨Nat.find_min' h, fun hn _ hσ ↦ Nat.find_spec h (E.layerSubgroup_antitone hn hσ)⟩

/-- *No character has conductor exponent $`1`*: a nontrivial character is not trivial on
$`\Gamma^{p^0} = \Gamma`. -/
theorem conductorExponent_ne_one (χ : Gal(L/K) →* H) : E.conductorExponent χ ≠ 1 := by
  intro h1
  have hχ : χ ≠ 1 := by
    rintro rfl
    simp at h1
  have := ((E.conductorExponent_eq_succ_iff hχ (n := 0)).mp h1).1
  rw [layerSubgroup_zero, top_le_iff, MonoidHom.ker_eq_top_iff] at this
  exact hχ this

/-- A character trivial on some $`\Gamma^{p^n}` has conductor exponent $`0` exactly when it is
trivial. -/
theorem conductorExponent_eq_zero_iff {χ : Gal(L/K) →* H}
    (h : ∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker) :
    E.conductorExponent χ = 0 ↔ χ = 1 := by
  classical
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ h1 ▸ E.conductorExponent_one⟩
  by_contra hχ
  rw [conductorExponent, dite_eq_left ⟨hχ, h⟩] at h0
  exact Nat.succ_ne_zero _ h0

/-- A character that factors through no layer has conductor exponent $`0`. -/
theorem conductorExponent_eq_zero_of_not_exists {χ : Gal(L/K) →* H}
    (h : ¬∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker) : E.conductorExponent χ = 0 := by
  classical
  rw [conductorExponent, dite_eq_right fun h' ↦ h h'.2]

/-- The conductor exponent of a character depends only on its kernel. -/
theorem conductorExponent_congr_ker {χ : Gal(L/K) →* H} {ψ : Gal(L/K) →* H'}
    (h : χ.ker = ψ.ker) : E.conductorExponent χ = E.conductorExponent ψ := by
  have h1 : χ = 1 ↔ ψ = 1 := by rw [← MonoidHom.ker_eq_top_iff, ← MonoidHom.ker_eq_top_iff, h]
  rcases eq_or_ne χ 1 with hχ | hχ
  · rw [hχ, h1.mp hχ, conductorExponent_one, conductorExponent_one]
  have key (n : ℕ) : E.conductorExponent χ = n + 1 ↔ E.conductorExponent ψ = n + 1 := by
    rw [E.conductorExponent_eq_succ_iff hχ, E.conductorExponent_eq_succ_iff (mt h1.mpr hχ), h]
  cases hc : E.conductorExponent χ with
  | succ n => exact ((key n).mp hc).symm
  | zero =>
    cases hc' : E.conductorExponent ψ with
    | zero => rfl
    | succ n => exact absurd ((key n).mpr hc') (by omega)

/-- *Coefficient embeddings preserve the conductor exponent.* -/
@[simp]
theorem conductorExponent_comp {G : Type*} [Monoid G] {f : G →* H} (hf : Function.Injective f)
    (χ : Gal(L/K) →* G) : E.conductorExponent (f.comp χ) = E.conductorExponent χ :=
  E.conductorExponent_congr_ker (χ.ker_comp_of_injective_of_monoid f hf)

/-- *A character and its inverse have the same conductor exponent.* -/
@[simp]
theorem conductorExponent_inv {G : Type*} [CommGroup G] (χ : Gal(L/K) →* G) :
    E.conductorExponent χ⁻¹ = E.conductorExponent χ :=
  E.conductorExponent_congr_ker (MonoidHom.ker_inv χ)

/-! #### Characters of finite order -/

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- *A character is trivial on $`\Gamma^{p^n}` exactly when its $`p^n`-th power is trivial*, because
$`\Gamma^{p^n}` consists of the $`p^n`-th powers. -/
theorem layerSubgroup_le_ker_iff_pow_eq_one (χ : Gal(L/K) →* M) (n : ℕ) :
    (E.layerSubgroup n).toSubgroup ≤ χ.ker ↔ χ ^ p ^ n = 1 := by
  refine ⟨fun h ↦ MonoidHom.ext fun σ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · rw [MonoidHom.pow_apply, ← map_pow, MonoidHom.one_apply]
    exact h (E.mem_layerSubgroup_iff_exists_pow_eq.mpr ⟨σ, rfl⟩)
  · obtain ⟨τ, rfl⟩ := E.mem_layerSubgroup_iff_exists_pow_eq.mp hσ
    rw [MonoidHom.mem_ker, map_pow, ← MonoidHom.pow_apply, h, MonoidHom.one_apply]

/-- *A character to a commutative monoid factors through some layer, that is, is trivial on
some $`\Gamma^{p^n}`, exactly when it has finite order.* -/
theorem exists_layerSubgroup_le_ker_iff_isOfFinOrder (χ : Gal(L/K) →* M) :
    (∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker) ↔ IsOfFinOrder χ := by
  simp_rw [layerSubgroup_le_ker_iff_pow_eq_one]
  refine ⟨fun ⟨n, hn⟩ ↦ isOfFinOrder_iff_pow_eq_one.mpr
    ⟨p ^ n, pow_pos (Fact.out : p.Prime).pos n, hn⟩, fun hχ ↦ ?_⟩
  obtain ⟨a, m, hpm, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hχ.orderOf_pos.ne' p
    (Fact.out : p.Prime).ne_one
  refine ⟨a, MonoidHom.ext fun σ ↦ ?_⟩
  -- Since every integer prime to `p` is a unit of `ℤ_p`, `σ` is an `m`-th power, so a character
  -- killed by `pᵃ m` is killed by `pᵃ`.
  obtain ⟨τ, rfl⟩ := E.exists_pow_eq_of_not_dvd hpm σ
  rw [map_pow, ← MonoidHom.pow_apply, ← pow_mul, ← hk, pow_orderOf_eq_one, MonoidHom.one_apply,
    MonoidHom.one_apply]

include E in
/-- *A character of finite order of the Galois group of a $`\mathbb{Z}_p`-extension has order a
power of {lean}`p`.* -/
theorem exists_orderOf_eq_prime_pow {χ : Gal(L/K) →* M} (hχ : IsOfFinOrder χ) :
    ∃ r, orderOf χ = p ^ r := by
  obtain ⟨n, hn⟩ := (E.exists_layerSubgroup_le_ker_iff_isOfFinOrder χ).mpr hχ
  exact exists_orderOf_eq_prime_pow_iff.mpr ⟨n, (E.layerSubgroup_le_ker_iff_pow_eq_one χ n).mp hn⟩

/-- A character of order $`p^r` is trivial on $`\Gamma^{p^r}`. -/
theorem layerSubgroup_le_ker_of_orderOf_eq {χ : Gal(L/K) →* M} {r : ℕ}
    (hχ : orderOf χ = p ^ r) : (E.layerSubgroup r).toSubgroup ≤ χ.ker :=
  (E.layerSubgroup_le_ker_iff_pow_eq_one χ r).mpr (hχ ▸ pow_orderOf_eq_one χ)

/-- A character of infinite order to a commutative monoid has conductor exponent $`0`. -/
theorem conductorExponent_eq_zero_of_not_isOfFinOrder {χ : Gal(L/K) →* M}
    (hχ : ¬IsOfFinOrder χ) : E.conductorExponent χ = 0 :=
  E.conductorExponent_eq_zero_of_not_exists
    (mt (E.exists_layerSubgroup_le_ker_iff_isOfFinOrder χ).mp hχ)

/-- *A nontrivial character of exact order $`p^r` has conductor exponent $`r + 1`*: it first
factors through the layer $`K_r`, of degree $`p^r`. -/
theorem conductorExponent_eq_of_orderOf_eq {χ : Gal(L/K) →* M} {r : ℕ} (hχ : orderOf χ = p ^ r)
    (hr : r ≠ 0) : E.conductorExponent χ = r + 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have hne : χ ≠ 1 := by
    rintro rfl
    rw [orderOf_one, eq_comm, Nat.pow_eq_one] at hχ
    omega
  rw [E.conductorExponent_eq_succ_iff hne]
  simp_rw [layerSubgroup_le_ker_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, hχ,
    Nat.pow_dvd_pow_iff_le_right hp]
  exact ⟨le_rfl, fun m hm h ↦ (not_le.mpr hm) h⟩

end CommMonoid

/-! #### Characters of even and odd conductor exponent -/

variable (H) in
/-- The characters of $`\Gamma` of *even conductor exponent*: those factoring through some layer
whose conductor exponent is even. It contains the trivial character, of conductor exponent $`0`. -/
def evenConductorCharacters : Set (Gal(L/K) →* H) :=
  {χ | (∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker) ∧ Even (E.conductorExponent χ)}

variable (H) in
/-- The characters of $`\Gamma` of *odd conductor exponent*: those factoring through some layer
whose conductor exponent is odd. -/
def oddConductorCharacters : Set (Gal(L/K) →* H) :=
  {χ | (∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker) ∧ Odd (E.conductorExponent χ)}

@[simp]
theorem mem_evenConductorCharacters_iff {χ : Gal(L/K) →* H} :
    χ ∈ E.evenConductorCharacters H ↔
      (∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker) ∧ Even (E.conductorExponent χ) :=
  Iff.rfl

@[simp]
theorem mem_oddConductorCharacters_iff {χ : Gal(L/K) →* H} :
    χ ∈ E.oddConductorCharacters H ↔
      (∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker) ∧ Odd (E.conductorExponent χ) :=
  Iff.rfl

/-- The trivial character has even conductor exponent. -/
theorem one_mem_evenConductorCharacters : (1 : Gal(L/K) →* H) ∈ E.evenConductorCharacters H :=
  ⟨⟨0, by simp⟩, by simp⟩

/-- *The characters of even and of odd conductor exponent are disjoint.* -/
theorem disjoint_evenConductorCharacters_oddConductorCharacters :
    Disjoint (E.evenConductorCharacters H) (E.oddConductorCharacters H) :=
  Set.disjoint_left.mpr fun _ he ho ↦ Nat.not_even_iff_odd.mpr ho.2 he.2

/-- The trivial character does not have odd conductor exponent. -/
theorem one_notMem_oddConductorCharacters : (1 : Gal(L/K) →* H) ∉ E.oddConductorCharacters H :=
  Set.disjoint_left.mp E.disjoint_evenConductorCharacters_oddConductorCharacters
    E.one_mem_evenConductorCharacters

/-- *The characters of even and of odd conductor exponent exhaust the characters factoring
through some layer.* -/
theorem evenConductorCharacters_union_oddConductorCharacters :
    E.evenConductorCharacters H ∪ E.oddConductorCharacters H =
      {χ | ∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker} := by
  ext χ
  simp only [Set.mem_union, mem_evenConductorCharacters_iff, mem_oddConductorCharacters_iff,
    Set.mem_ofPred_eq, ← and_or_left, Nat.even_or_odd, and_true]

/-- For characters to a commutative monoid, the characters of even and of odd conductor exponent
exhaust the characters of finite order. -/
theorem evenConductorCharacters_union_oddConductorCharacters_eq_setOf_isOfFinOrder
    {M : Type*} [CommMonoid M] :
    E.evenConductorCharacters M ∪ E.oddConductorCharacters M = {χ | IsOfFinOrder χ} := by
  rw [evenConductorCharacters_union_oddConductorCharacters]
  exact Set.ext fun χ ↦ E.exists_layerSubgroup_le_ker_iff_isOfFinOrder χ

/-- A character of exact order $`p^r` has even conductor exponent exactly when $`r = 0` or {lean}`r`
is odd. -/
theorem mem_evenConductorCharacters_iff_of_orderOf_eq {M : Type*} [CommMonoid M]
    {χ : Gal(L/K) →* M} {r : ℕ} (hχ : orderOf χ = p ^ r) :
    χ ∈ E.evenConductorCharacters M ↔ r = 0 ∨ Odd r := by
  have hfin : ∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker :=
    ⟨r, E.layerSubgroup_le_ker_of_orderOf_eq hχ⟩
  rcases eq_or_ne r 0 with rfl | hr
  · rw [pow_zero, orderOf_eq_one_iff] at hχ
    simp [hχ, E.one_mem_evenConductorCharacters]
  simp [hfin, E.conductorExponent_eq_of_orderOf_eq hχ hr, hr, Nat.even_add_one]

/-- A character of exact order $`p^r` has odd conductor exponent exactly when {lean}`r` is even and
positive. -/
theorem mem_oddConductorCharacters_iff_of_orderOf_eq {M : Type*} [CommMonoid M]
    {χ : Gal(L/K) →* M} {r : ℕ} (hχ : orderOf χ = p ^ r) :
    χ ∈ E.oddConductorCharacters M ↔ r ≠ 0 ∧ Even r := by
  have hfin : ∃ n, (E.layerSubgroup n).toSubgroup ≤ χ.ker :=
    ⟨r, E.layerSubgroup_le_ker_of_orderOf_eq hχ⟩
  rcases eq_or_ne r 0 with rfl | hr
  · rw [pow_zero, orderOf_eq_one_iff] at hχ
    simp [hχ]
  simp [hfin, E.conductorExponent_eq_of_orderOf_eq hχ hr, hr, Nat.odd_add_one]

/-- *Coefficient embeddings preserve characters of even conductor exponent.* -/
theorem comp_mem_evenConductorCharacters_iff {G : Type*} [Monoid G] {f : G →* H}
    (hf : Function.Injective f) {χ : Gal(L/K) →* G} :
    f.comp χ ∈ E.evenConductorCharacters H ↔ χ ∈ E.evenConductorCharacters G := by
  simp [χ.ker_comp_of_injective_of_monoid f hf, E.conductorExponent_comp hf]

/-- *Coefficient embeddings preserve characters of odd conductor exponent.* -/
theorem comp_mem_oddConductorCharacters_iff {G : Type*} [Monoid G] {f : G →* H}
    (hf : Function.Injective f) {χ : Gal(L/K) →* G} :
    f.comp χ ∈ E.oddConductorCharacters H ↔ χ ∈ E.oddConductorCharacters G := by
  simp [χ.ker_comp_of_injective_of_monoid f hf, E.conductorExponent_comp hf]

/-- *A character has even conductor exponent exactly when its inverse does.* -/
theorem inv_mem_evenConductorCharacters_iff {G : Type*} [CommGroup G] {χ : Gal(L/K) →* G} :
    χ⁻¹ ∈ E.evenConductorCharacters G ↔ χ ∈ E.evenConductorCharacters G := by
  simp only [mem_evenConductorCharacters_iff, conductorExponent_inv,
    exists_layerSubgroup_le_ker_iff_isOfFinOrder, isOfFinOrder_inv_iff]

/-- *A character has odd conductor exponent exactly when its inverse does.* -/
theorem inv_mem_oddConductorCharacters_iff {G : Type*} [CommGroup G] {χ : Gal(L/K) →* G} :
    χ⁻¹ ∈ E.oddConductorCharacters G ↔ χ ∈ E.oddConductorCharacters G := by
  simp only [mem_oddConductorCharacters_iff, conductorExponent_inv,
    exists_layerSubgroup_le_ker_iff_isOfFinOrder, isOfFinOrder_inv_iff]

end Conductor

/-! ### The tower over a finite intermediate field -/

section TowerTop

variable (M : Type*) [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L]

/-- The index of the layer of $`L / K` equal to the image of {lean}`M` in {lean}`L`, when {lean}`M`
is finite over {lean}`K`. It is characterized by {forward}`layer_towerIndex`. -/
noncomputable def towerIndex [FiniteDimensional K M] : ℕ :=
  have : FiniteDimensional K (IsScalarTower.toAlgHom K M L).fieldRange :=
    (AlgHom.equivFieldRange (IsScalarTower.toAlgHom K M L)).toLinearEquiv.finiteDimensional
  (E.existsUnique_layer_eq (IsScalarTower.toAlgHom K M L).fieldRange).choose

/-- The layer of index {name}`towerIndex` is the image of {lean}`M` in {lean}`L`. -/
theorem layer_towerIndex [FiniteDimensional K M] :
    E.layer (E.towerIndex M) = (IsScalarTower.toAlgHom K M L).fieldRange := by
  have : FiniteDimensional K (IsScalarTower.toAlgHom K M L).fieldRange :=
    (AlgHom.equivFieldRange (IsScalarTower.toAlgHom K M L)).toLinearEquiv.finiteDimensional
  exact (E.existsUnique_layer_eq (IsScalarTower.toAlgHom K M L).fieldRange).choose_spec.1

/-- The degree of {lean}`M` over {lean}`K` is the {lean}`p`-power indexed by {name}`towerIndex`. -/
theorem finrank_eq_pow_towerIndex [FiniteDimensional K M] :
    Module.finrank K M = p ^ E.towerIndex M := by
  rw [← E.finrank_layer (E.towerIndex M), E.layer_towerIndex]
  exact (AlgHom.equivFieldRange (IsScalarTower.toAlgHom K M L)).toLinearEquiv.finrank_eq

/-- The subgroup of $`\operatorname{Gal}(L/K)` fixing {lean}`M` is the layer subgroup of index
{name}`towerIndex`. -/
theorem embeddingSubgroup_eq_layerSubgroup [FiniteDimensional K M] :
    embeddingSubgroup K M L = (E.layerSubgroup (E.towerIndex M)).toSubgroup := by
  have := E.isGalois
  rw [embeddingSubgroup_def, ← E.layer_towerIndex M]
  exact E.fixingSubgroup_layer _

/-- The original coordinate identifies $`\operatorname{Gal}(L/M)` with the level
$`p^{\operatorname{towerIndex}} \mathbb{Z}_p`. -/
private noncomputable def towerTopLevelEquiv [FiniteDimensional K M] :
    Gal(L/M) ≃ₜ* padicIntLevel p (E.towerIndex M) := by
  have := E.isGalois
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  have : T2Space Gal(L/K) := krullTopology_t2
  let r : Gal(L/M) →ₜ* Gal(L/K) :=
    ⟨AlgEquiv.restrictScalarsHom K, AlgEquiv.continuous_restrictScalarsHom K M L⟩
  have hr : Topology.IsEmbedding r :=
    (r.continuous.isClosedEmbedding (AlgEquiv.restrictScalarsHom_injective K)).isEmbedding
  have hmap : (AlgEquiv.restrictScalarsHom K : Gal(L/M) →* Gal(L/K)).range.map
      E.galEquiv.toMonoidHom = (padicIntLevel p (E.towerIndex M)).toSubgroup := by
    rw [range_restrictScalarsHom_eq_embeddingSubgroup, E.embeddingSubgroup_eq_layerSubgroup M,
      E.layerSubgroup_toSubgroup, Subgroup.map_comap_eq_self_of_surjective E.galEquiv.surjective]
  exact (r.equivRangeOfIsEmbedding hr).trans (E.galEquiv.ofSubgroups _ _ hmap)

/-- *The tower over a finite intermediate field.* For a scalar tower $`K \to M \to L` with {lean}`M`
finite over {lean}`K` inside a $`\mathbb{Z}_p`-extension $`L / K`, the extension $`L / M` is again a
$`\mathbb{Z}_p`-extension, with coordinate the old coordinate divided by $`p^n` where
$`p^n = [M : K]`. -/
noncomputable def towerTopOfFinite [FiniteDimensional K M] : ZpExtension p M L where
  isGalois := by
    have := E.isGalois
    exact IsGalois.tower_top_of_isGalois K M L
  galEquiv := (E.towerTopLevelEquiv M).trans (padicIntLevelEquiv p (E.towerIndex M)).symm

/-- *The coordinate inclusion diagram.* Multiplying the new coordinate of an automorphism of
$`L / M` by $`p^n`, where $`p^n = [M : K]`, gives the old coordinate of its restriction to
$`L / K`. -/
theorem toAdd_galEquiv_towerTopOfFinite [FiniteDimensional K M] (σ : Gal(L/M)) :
    ((E.towerTopOfFinite M).galEquiv σ).toAdd * (p : ℤ_[p]) ^ E.towerIndex M =
      (E.galEquiv (σ.restrictScalars K)).toAdd := by
  simp only [towerTopOfFinite, ContinuousMulEquiv.trans_apply, toAdd_symm_padicIntLevelEquiv,
    towerTopLevelEquiv, ContinuousMonoidHom.equivRangeOfIsEmbedding_apply,
    ContinuousMonoidHom.coe_mk, AlgEquiv.restrictScalarsHom_apply]
  exact congrArg Multiplicative.toAdd (E.galEquiv.coe_ofSubgroups_apply _ _)

/-- The inverse coordinate diagram: an automorphism of the tower over {lean}`M` with coordinate
{lean}`z` restricts to an automorphism of $`L / K` whose coordinate is $`p^n \cdot z`. -/
theorem toAdd_galEquiv_symm_towerTopOfFinite [FiniteDimensional K M]
    (z : Multiplicative ℤ_[p]) :
    (E.galEquiv (((E.towerTopOfFinite M).galEquiv.symm z).restrictScalars K)).toAdd =
      (p : ℤ_[p]) ^ E.towerIndex M * z.toAdd := by
  have h := E.toAdd_galEquiv_towerTopOfFinite M ((E.towerTopOfFinite M).galEquiv.symm z)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  rw [← h, mul_comm]

/-- The image of the {lean}`m`-th layer subgroup of the tower over {lean}`M` under restriction of
scalars is the $`(n + m)`-th layer subgroup of the original tower, where
$`n = \operatorname{towerIndex}(M)`. -/
@[simp]
theorem map_restrictScalarsHom_layerSubgroup_towerTopOfFinite [FiniteDimensional K M]
    (m : ℕ) :
    Subgroup.map (AlgEquiv.restrictScalarsHom K : (L ≃ₐ[M] L) →* (L ≃ₐ[K] L))
        ((E.towerTopOfFinite M).layerSubgroup m).toSubgroup =
      (E.layerSubgroup (E.towerIndex M + m)).toSubgroup := by
  have hcomap : ((E.towerTopOfFinite M).layerSubgroup m).toSubgroup =
      (E.layerSubgroup (E.towerIndex M + m)).toSubgroup.comap
        (AlgEquiv.restrictScalarsHom K) := by
    refine SetLike.ext fun σ ↦ ?_
    rw [Subgroup.mem_comap, AlgEquiv.restrictScalarsHom_apply]
    refine ((E.towerTopOfFinite M).mem_layerSubgroup_iff (n := m) (σ := σ)).trans
      (Iff.trans ?_ (E.mem_layerSubgroup_iff (n := E.towerIndex M + m)
        (σ := σ.restrictScalars K)).symm)
    have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [← E.toAdd_galEquiv_towerTopOfFinite M σ, Nat.add_comm, pow_add,
      mul_dvd_mul_iff_right (pow_ne_zero _ hp)]
  rw [hcomap]
  apply Subgroup.map_comap_eq_self
  rw [range_restrictScalarsHom_eq_embeddingSubgroup, E.embeddingSubgroup_eq_layerSubgroup M,
    OpenNormalSubgroup.toSubgroup_le]
  exact E.layerSubgroup_antitone (Nat.le_add_right _ _)

/-- *The layers of the tower over a finite intermediate field are shifted layers of the original
tower.* The {lean}`m`-th layer of the tower over {lean}`M`, viewed over {lean}`K`, is the
$`(n + m)`-th layer of the original tower, where $`n = \operatorname{towerIndex}(M)`. -/
@[simp]
theorem restrictScalars_layer_towerTopOfFinite [FiniteDimensional K M] (m : ℕ) :
    ((E.towerTopOfFinite M).layer m).restrictScalars K =
      E.layer (E.towerIndex M + m) := by
  simp only [layer]
  rw [IntermediateField.restrictScalars_fixedField,
    E.map_restrictScalarsHom_layerSubgroup_towerTopOfFinite M m]

/-- The index of the layer {lean}`E.layer n` is {lean}`n`. -/
@[simp]
theorem towerIndex_layer (n : ℕ) : E.towerIndex (E.layer n) = n := by
  exact E.layer_strictMono.injective
    ((E.layer_towerIndex (E.layer n)).trans (E.layer n).fieldRange_val)

-- The tower over the `n`-th layer has the original layers shifted by `n`.
example (n m : ℕ) :
    ((E.towerTopOfFinite (E.layer n)).layer m).restrictScalars K = E.layer (n + m) := by
  simp only [restrictScalars_layer_towerTopOfFinite, towerIndex_layer]

end TowerTop

end ZpExtension

end TauCeti
