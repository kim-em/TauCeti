/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.PrimaryRay.Basic
import TauCeti.NumberTheory.NumberField.Global.RayClass.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Composita of primary ray class fields

For a family of moduli $`\mathfrak{q} i` of a number field $`K` and a prime $`p`,
{forward}`TauCeti.ClassFieldTheory.primaryRayCompositum` of $`\mathfrak{q}` and $`p` (𝔮 p) is the
compositum of the primary Hilbert class field $`K(1)` with the primary ray class fields
$`K(\mathfrak{q} i)`
({name (full := TauCeti.ClassFieldTheory.primaryRayClassField)}`primaryRayClassField`). For a
squarefree product $`r = q_1 \cdots q_k` of primes this is Rubin's field
$`K(r) = K(q_1) \cdots K(q_k)`, and $`\Gamma_r = \operatorname{Gal}(K(r)/K(1))`.

When the index type is finite and the $`\mathfrak{q} i` have empty infinite parts and pairwise
coprime finite parts, restriction identifies $`\Gamma_r` with the product of the groups
$`\Gamma_{\mathfrak{q} i} = \operatorname{Gal}(K(\mathfrak{q} i)/K(1))`
({forward (full := TauCeti.ClassFieldTheory.galPrimaryRayCompositumEquivPi)}`galPrimaryRayCompositumEquivPi`);
in particular the fields $`K(\mathfrak{q} i)` are linearly disjoint over $`K(1)`, and $`\#\Gamma_r`
is the product of the $`p`-parts of the orders of the kernels of
$`\operatorname{Cl}_{\mathfrak{q} i} \to \operatorname{Cl}`
({forward (full := TauCeti.ClassFieldTheory.card_gal_primaryRayClassField_one_primaryRayCompositum)}`card_gal_primaryRayClassField_one_primaryRayCompositum`).

Restriction is injective because $`K(1)` and the $`K(\mathfrak{q} i)` generate $`K(r)`. For
surjectivity, reciprocity
({name (full := TauCeti.ClassFieldTheory.kerRayClassToClassGroupPrimaryArtinEquiv)}`kerRayClassToClassGroupPrimaryArtinEquiv`)
writes each element of $`\Gamma_{\mathfrak{q} i}` as the Artin symbol of a class in the kernel of
$`\operatorname{Cl}_{\mathfrak{q} i} \to \operatorname{Cl}`. By the Chinese remainder theorem these
classes come from one class in the kernel of
$`\operatorname{Cl}_{\mathfrak{n}} \to \operatorname{Cl}` for a common multiple $`\mathfrak{n}` of
the $`\mathfrak{q} i`
({name (full := TauCeti.GlobalNumberFields.exists_mem_ker_rayClassToClassGroup_forall_classMap_eq)}`exists_mem_ker_rayClassToClassGroup_forall_classMap_eq`),
whose Artin symbol on $`K(\mathfrak{n})` restricts to the required automorphism of $`K(r)`.

Restriction over $`K(1)` uses {name}`AlgHom.restrictNormalHomOfNormal`, so the $`K(1)`-algebra
structures on $`K(r)` and on the $`K(\mathfrak{q} i)` may be any ones compatible with $`K`.

## References

* K. Rubin, _Euler Systems_, Annals of Mathematics Studies 147, Princeton University Press,
  2000, Chapter IV, §1.
-/

public noncomputable section

open NumberField IntermediateField TauCeti.GlobalNumberFields
open scoped Nat

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K] {ι : Type*}

/-! ### The compositum -/

section Compositum

variable (𝔮 : ι → Modulus K) (p : ℕ)

/-- The compositum of the primary Hilbert class field $`K(1)` and the primary ray class fields
$`K(\mathfrak{q} i)`, viewed in {lean}`SeparableClosure K`. For the primes $`q` dividing a
squarefree $`r` this is Rubin's $`K(r)`; for the empty family it is $`K(1)`. -/
def primaryRayCompositum : IntermediateField K (SeparableClosure K) :=
  primaryRayClassField (Modulus.one K) p ⊔ ⨆ i, primaryRayClassField (𝔮 i) p

/-- The compositum is the join of $`K(1)` with the fields $`K(\mathfrak{q} i)`. -/
theorem primaryRayCompositum_def :
    primaryRayCompositum 𝔮 p =
      primaryRayClassField (Modulus.one K) p ⊔ ⨆ i, primaryRayClassField (𝔮 i) p :=
  (rfl)

/-- The compositum is contained in {lean}`E` exactly when $`K(1)` and every $`K(\mathfrak{q} i)`
are. -/
theorem primaryRayCompositum_le_iff {E : IntermediateField K (SeparableClosure K)} :
    primaryRayCompositum 𝔮 p ≤ E ↔
      primaryRayClassField (Modulus.one K) p ≤ E ∧ ∀ i, primaryRayClassField (𝔮 i) p ≤ E := by
  rw [primaryRayCompositum_def, sup_le_iff, iSup_le_iff]

/-- The primary Hilbert class field is contained in the compositum. -/
theorem primaryRayClassField_one_le_primaryRayCompositum :
    primaryRayClassField (Modulus.one K) p ≤ primaryRayCompositum 𝔮 p :=
  ((primaryRayCompositum_le_iff 𝔮 p).mp le_rfl).1

/-- Each primary ray class field $`K(\mathfrak{q} i)` is contained in the compositum. -/
theorem primaryRayClassField_le_primaryRayCompositum (i : ι) :
    primaryRayClassField (𝔮 i) p ≤ primaryRayCompositum 𝔮 p :=
  ((primaryRayCompositum_le_iff 𝔮 p).mp le_rfl).2 i

/-- If every $`\mathfrak{q} i` divides {lean}`𝔫`, the compositum lies in the primary ray class field
of {lean}`𝔫`. -/
theorem primaryRayCompositum_le_primaryRayClassField {𝔫 : Modulus K} (h : ∀ i, 𝔮 i ∣ 𝔫) :
    primaryRayCompositum 𝔮 p ≤ primaryRayClassField 𝔫 p :=
  (primaryRayCompositum_le_iff 𝔮 p).mpr
    ⟨primaryRayClassField_mono (Modulus.one_dvd 𝔫) p, fun i ↦ primaryRayClassField_mono (h i) p⟩

/-- For the empty family the compositum is the primary Hilbert class field. -/
@[simp]
theorem primaryRayCompositum_of_isEmpty [IsEmpty ι] :
    primaryRayCompositum 𝔮 p = primaryRayClassField (Modulus.one K) p := by
  rw [primaryRayCompositum_def, iSup_of_empty, sup_bot_eq]

/-- The compositum is generated by $`K(1)` and the fields $`K(\mathfrak{q} i)`. -/
theorem primaryRayCompositum_eq_adjoin :
    primaryRayCompositum 𝔮 p = adjoin K ((primaryRayClassField (Modulus.one K) p : Set _) ∪
      ⋃ i, (primaryRayClassField (𝔮 i) p : Set (SeparableClosure K))) := by
  rw [adjoin_union, adjoin_self, ← iSup_eq_adjoin, primaryRayCompositum_def]

/-- The compositum of normal extensions is normal. -/
instance normal_primaryRayCompositum : Normal K (primaryRayCompositum 𝔮 p) := by
  rw [primaryRayCompositum_def]
  infer_instance

/-- The compositum of a finite family is finite over the base. -/
instance finiteDimensional_primaryRayCompositum [Finite ι] :
    FiniteDimensional K (primaryRayCompositum 𝔮 p) := by
  rw [primaryRayCompositum_def]
  infer_instance

end Compositum

/-! ### The Galois group over the primary Hilbert class field -/

section Galois

variable (𝔮 : ι → Modulus K) (p : ℕ)
  [Algebra (primaryRayClassField (Modulus.one K) p) (primaryRayCompositum 𝔮 p)]
  [IsScalarTower K (primaryRayClassField (Modulus.one K) p) (primaryRayCompositum 𝔮 p)]
  [∀ i, Algebra (primaryRayClassField (Modulus.one K) p) (primaryRayClassField (𝔮 i) p)]
  [∀ i, IsScalarTower K (primaryRayClassField (Modulus.one K) p) (primaryRayClassField (𝔮 i) p)]

/-- Restriction $`\Gamma_r \to \prod_i \Gamma_{\mathfrak{q} i}` (a monoid homomorphism) from the
compositum to the fields $`K(\mathfrak{q} i)`, over $`K(1)`. -/
private def galPrimaryRayCompositumToPi :
    Gal(primaryRayCompositum 𝔮 p/primaryRayClassField (Modulus.one K) p) →*
      ∀ i, Gal(primaryRayClassField (𝔮 i) p/primaryRayClassField (Modulus.one K) p) :=
  MonoidHom.pi fun i ↦ (inclusion (primaryRayClassField_le_primaryRayCompositum 𝔮 p i))
    |>.restrictNormalHomOfNormal _

/-- The {lean}`i`-th component of {name}`galPrimaryRayCompositumToPi` is restriction to
$`K(\mathfrak{q} i)`. -/
private theorem galPrimaryRayCompositumToPi_apply
    (σ : Gal(primaryRayCompositum 𝔮 p/primaryRayClassField (Modulus.one K) p)) (i : ι) :
    galPrimaryRayCompositumToPi 𝔮 p σ i =
      (inclusion (primaryRayClassField_le_primaryRayCompositum 𝔮 p i)).restrictNormalHomOfNormal
        _ σ := by
  rw [galPrimaryRayCompositumToPi, MonoidHom.pi_apply]

/-- An automorphism of $`K(r)/K(1)` whose restriction to every $`K(\mathfrak{q} i)` is trivial is
trivial, since $`K(1)` and the $`K(\mathfrak{q} i)` generate $`K(r)`. -/
private theorem galPrimaryRayCompositumToPi_injective :
    Function.Injective (galPrimaryRayCompositumToPi 𝔮 p) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  apply AlgEquiv.restrictScalarsHom_injective K
  rw [map_one]
  refine AlgEquiv.coe_toAlgHom_injective <|
    algHom_ext_of_eq_adjoin K (primaryRayCompositum_eq_adjoin 𝔮 p) fun x hx ↦ ?_
  simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalarsHom_apply,
    AlgEquiv.restrictScalars_apply, AlgEquiv.one_apply]
  -- In both cases the element is `inclusion _ ⟨x, hx⟩`, which is `⟨x, _⟩` by definition.
  rcases hx with hx | hx
  · -- `σ` fixes `K(1)`, whatever its `K(1)`-algebra structure.
    exact (AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom K _ _
      (inclusion (primaryRayClassField_one_le_primaryRayCompositum 𝔮 p)) _).1 ⟨σ, rfl⟩ ⟨x, hx⟩
  · -- `σ` fixes each `K(𝔮 i)`, because its restriction there is trivial.
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have h := (inclusion (primaryRayClassField_le_primaryRayCompositum 𝔮 p i))
      |>.restrictNormalHomOfNormal_commutes σ ⟨x, hi⟩
    have hi := congrFun hσ i
    rw [galPrimaryRayCompositumToPi_apply, Pi.one_apply] at hi
    rw [hi, AlgEquiv.one_apply] at h
    exact h.symm

/-- For purely finite moduli with pairwise coprime finite parts, every family of automorphisms of
the $`K(\mathfrak{q} i)` over $`K(1)` is the restriction of one automorphism of $`K(r)` over
$`K(1)`. -/
private theorem galPrimaryRayCompositumToPi_surjective [Finite ι]
    (hinf : ∀ i, (𝔮 i).infinitePart = ∅)
    (hcop : Pairwise fun i j ↦ IsCoprime (𝔮 i).finitePart (𝔮 j).finitePart) :
    Function.Surjective (galPrimaryRayCompositumToPi 𝔮 p) := by
  intro τ
  -- Each `τ i` is the Artin symbol of a class `z i` in the kernel of `Cl_{𝔮 i} → Cl`.
  have hz (i : ι) : ∃ z : (rayClassToClassGroup (𝔮 i)).ker,
      (τ i).restrictScalars K =
        rayClassArtinMap (𝔮 i) (isAdmissibleModulus_primaryRayClassField (𝔮 i) p) z := by
    obtain ⟨c, hc⟩ := (kerRayClassToClassGroupPrimaryArtinEquiv (𝔮 i) p).surjective (τ i)
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective c
    exact ⟨z, by rw [← hc, restrictScalars_kerRayClassToClassGroupPrimaryArtinEquiv_mk]⟩
  choose z hz using hz
  -- The `z i` come from one class `w` in the kernel of `Cl_𝔫 → Cl`.
  obtain ⟨𝔫, h𝔫⟩ := Modulus.exists_forall_dvd 𝔮
  obtain ⟨w, hw, hwz⟩ := exists_mem_ker_rayClassToClassGroup_forall_classMap_eq h𝔫 hinf hcop z
  -- Restrict the Artin symbol of `w` on `K(𝔫)` to `K(r)`.
  have hle := primaryRayCompositum_le_primaryRayClassField 𝔮 p h𝔫
  set σ𝔫 := rayClassArtinMap 𝔫 (isAdmissibleModulus_primaryRayClassField 𝔫 p) w
  set σ := (inclusion hle).restrictNormalHom σ𝔫
  have hres {𝔪 : Modulus K} (h𝔪 : 𝔪 ∣ 𝔫)
      (h𝔪r : primaryRayClassField 𝔪 p ≤ primaryRayCompositum 𝔮 p) :
      (inclusion h𝔪r).restrictNormalHom σ =
        rayClassArtinMap 𝔪 (isAdmissibleModulus_primaryRayClassField 𝔪 p) (classMap h𝔪 w) := by
    rw [restrictNormalHom_inclusion_restrictNormalHom_inclusion,
      algHom_restrictNormalHom_rayClassArtinMap h𝔪]
  -- The restriction is trivial on `K(1)`, because `w` has trivial ideal class.
  have hσ : σ ∈ (AlgEquiv.restrictScalarsHom
      (S := primaryRayClassField (Modulus.one K) p) K).range := by
    have h1 := hres (Modulus.one_dvd 𝔫) (primaryRayClassField_one_le_primaryRayCompositum 𝔮 p)
    rw [ker_rayClassToClassGroup_eq_ker_classMap_one_dvd] at hw
    rw [MonoidHom.mem_ker.mp hw, map_one, AlgHom.restrictNormalHom_eq_iff] at h1
    exact (AlgEquiv.mem_range_restrictScalarsHom_iff_of_algHom K _ _ _ σ).2 h1
  obtain ⟨σ', hσ'⟩ := hσ
  refine ⟨σ', funext fun i ↦ AlgEquiv.restrictScalars_injective K ?_⟩
  rw [galPrimaryRayCompositumToPi_apply, AlgHom.restrictScalars_restrictNormalHomOfNormal,
    ← AlgEquiv.restrictScalarsHom_apply, hσ', hres (h𝔫 i), hwz, hz]

variable [Finite ι] (hinf : ∀ i, (𝔮 i).infinitePart = ∅)
  (hcop : Pairwise fun i j ↦ IsCoprime (𝔮 i).finitePart (𝔮 j).finitePart)

/-- *$`\Gamma_r` is the product of the $`\Gamma_q`.* For finitely many purely finite moduli
$`\mathfrak{q} i` with pairwise coprime finite parts, restriction identifies
$`\operatorname{Gal}(K(r)/K(1))` for the compositum $`K(r)` of the $`K(\mathfrak{q} i)` with the
product of the groups $`\operatorname{Gal}(K(\mathfrak{q} i)/K(1))`
({forward}`restrictScalars_galPrimaryRayCompositumEquivPi_apply`). -/
def galPrimaryRayCompositumEquivPi :
    Gal(primaryRayCompositum 𝔮 p/primaryRayClassField (Modulus.one K) p) ≃*
      ∀ i, Gal(primaryRayClassField (𝔮 i) p/primaryRayClassField (Modulus.one K) p) :=
  MulEquiv.ofBijective (galPrimaryRayCompositumToPi 𝔮 p)
    ⟨galPrimaryRayCompositumToPi_injective 𝔮 p,
      galPrimaryRayCompositumToPi_surjective 𝔮 p hinf hcop⟩

/-- {name}`galPrimaryRayCompositumEquivPi` acts as {name}`galPrimaryRayCompositumToPi`. -/
private theorem galPrimaryRayCompositumEquivPi_apply
    (σ : Gal(primaryRayCompositum 𝔮 p/primaryRayClassField (Modulus.one K) p)) :
    galPrimaryRayCompositumEquivPi 𝔮 p hinf hcop σ = galPrimaryRayCompositumToPi 𝔮 p σ :=
  MulEquiv.ofBijective_apply _ _ σ

/-- Over {lean}`K`, the {lean}`i`-th component of {name}`galPrimaryRayCompositumEquivPi` is
restriction to $`K(\mathfrak{q} i)`. -/
@[simp]
theorem restrictScalars_galPrimaryRayCompositumEquivPi_apply
    (σ : Gal(primaryRayCompositum 𝔮 p/primaryRayClassField (Modulus.one K) p)) (i : ι) :
    (galPrimaryRayCompositumEquivPi 𝔮 p hinf hcop σ i).restrictScalars K =
      (inclusion (primaryRayClassField_le_primaryRayCompositum 𝔮 p i)).restrictNormalHom
        (σ.restrictScalars K) := by
  rw [galPrimaryRayCompositumEquivPi_apply, galPrimaryRayCompositumToPi_apply,
    AlgHom.restrictScalars_restrictNormalHomOfNormal]

/-- The {lean}`i`-th component of {lean}`galPrimaryRayCompositumEquivPi 𝔮 p hinf hcop σ` acts on
$`K(\mathfrak{q} i)` as {lean}`σ` does. -/
@[simp]
theorem coe_galPrimaryRayCompositumEquivPi_apply_apply
    (σ : Gal(primaryRayCompositum 𝔮 p/primaryRayClassField (Modulus.one K) p)) (i : ι)
    (x : primaryRayClassField (𝔮 i) p) :
    (galPrimaryRayCompositumEquivPi 𝔮 p hinf hcop σ i x : SeparableClosure K) =
      σ (inclusion (primaryRayClassField_le_primaryRayCompositum 𝔮 p i) x) := by
  rw [galPrimaryRayCompositumEquivPi_apply, galPrimaryRayCompositumToPi_apply,
    ← coe_inclusion (primaryRayClassField_le_primaryRayCompositum 𝔮 p i),
    AlgHom.restrictNormalHomOfNormal_commutes]

include hinf hcop in
omit [Finite ι] in
/-- *The order of $`\Gamma_r`* is the product over $`i` of the {lean}`p`-parts of the orders of the
kernels of $`\operatorname{Cl}_{\mathfrak{q} i} \to \operatorname{Cl}`. -/
theorem card_gal_primaryRayClassField_one_primaryRayCompositum [Fintype ι] :
    Nat.card Gal(primaryRayCompositum 𝔮 p/primaryRayClassField (Modulus.one K) p) =
      ∏ i, ordProj[p] (Nat.card (rayClassToClassGroup (𝔮 i)).ker) := by
  rw [Nat.card_congr (galPrimaryRayCompositumEquivPi 𝔮 p hinf hcop).toEquiv, Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ ↦ card_gal_primaryRayClassField_one_primaryRayClassField _ p

end Galois

end TauCeti.ClassFieldTheory
