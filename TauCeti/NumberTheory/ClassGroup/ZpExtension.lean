/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.ZpExtension
public import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
public import TauCeti.RingTheory.ClassGroup.RelNorm
import TauCeti.RingTheory.ClassGroup.Galois
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm and extension of ideal classes between the layers of a $`\mathbb{Z}_p`-extension

Let $`L / K` be a $`\mathbb{Z}_p`-extension of a number field $`K`, with layers
$`K = K_0 \subset K_1 \subset \cdots`, where $`[K_n : K] = p^n`. Each layer is a number field. For
$`n \le m` the inclusion $`K_n \subseteq K_m` induces two homomorphisms between the ideal class
groups of the rings of integers:

* the *layer norm* monoid homomorphism from $`\operatorname{ClassGroup}(\mathcal{O} K_m)` to
  $`\operatorname{ClassGroup}(\mathcal{O} K_n)` ({forward}`TauCeti.ZpExtension.layerNorm`), the
  relative ideal norm {name}`Ideal.relNorm` on ideal classes;
* the *layer extension* monoid homomorphism from $`\operatorname{ClassGroup}(\mathcal{O} K_n)` to
  $`\operatorname{ClassGroup}(\mathcal{O} K_m)` ({forward}`TauCeti.ZpExtension.layerExtend`),
  extension of ideals $`I \mapsto I \mathcal{O} K_m` on ideal classes.

Norms go down the tower and extensions go up. Iwasawa theory follows the $`p`-parts of these class
groups along the tower: their inverse limit along the norms and their direct limit along the
extensions are its basic arithmetic modules. The two maps are related by

* $`\operatorname{norm} \circ \operatorname{extend} = p^{m - n}`
  ({forward}`TauCeti.ZpExtension.layerNorm_layerExtend`), and
* $`\operatorname{extend} \circ \operatorname{norm} = \nu_{m,n}`
  ({forward}`TauCeti.ZpExtension.layerExtend_layerNorm_eq_prod_pow`), where, for a topological
  generator $`\gamma` of $`\Gamma = \operatorname{Gal}(L / K)`, the norm element
  $`\nu_{m,n} = \sum_{i < p^{m-n}} \gamma^{i p^n}` of the group ring acts on
  $`\operatorname{ClassGroup}(\mathcal{O} K_m)` through the restrictions of $`\gamma^{i p^n}` to
  $`K_m`. Written multiplicatively, $`\nu_{m,n}` is a product.

Both maps are the identity for $`n = m` and transitive along $`K_n \subseteq K_m \subseteq K_k`.

## Main definitions

* {forward}`TauCeti.ZpExtension.layerNorm`: the norm monoid homomorphism from
  $`\operatorname{ClassGroup}(\mathcal{O} K_m)` to $`\operatorname{ClassGroup}(\mathcal{O} K_n)`.
* {forward}`TauCeti.ZpExtension.layerExtend`: the extension monoid homomorphism from
  $`\operatorname{ClassGroup}(\mathcal{O} K_n)` to $`\operatorname{ClassGroup}(\mathcal{O} K_m)`.

## Main results

* {forward}`TauCeti.ZpExtension.layerNorm_mk0`, {forward}`TauCeti.ZpExtension.layerExtend_mk0`: the
  two maps on the class of a nonzero ideal are the relative norm and the extension of that ideal.
* {forward}`TauCeti.ZpExtension.layerNorm_layerExtend`: norming an extended class raises it to the
  power $`p^{m - n}`.
* {forward}`TauCeti.ZpExtension.layerExtend_layerNorm`: extending the norm of a class gives the
  product of its conjugates under $`\operatorname{Gal}(K_m / K_n)`.
* {forward}`TauCeti.ZpExtension.layerExtend_layerNorm_eq_prod_pow`: the same product, indexed by the
  powers $`\gamma^{i p^n}`, $`i < p^{m - n}`, of a topological generator $`\gamma`.
* {forward}`TauCeti.ZpExtension.layerNorm_self`, {forward}`TauCeti.ZpExtension.layerExtend_self`:
  from a layer to itself both maps are the identity.
* {forward}`TauCeti.ZpExtension.layerNorm_layerNorm`,
  {forward}`TauCeti.ZpExtension.layerExtend_layerExtend`: transitivity.

## References

* R. Sharifi, _Iwasawa theory_ (lecture notes), Definition 3.2.3 and Remark 2.4.3.
* L. Washington, _Introduction to Cyclotomic Fields_, 2nd ed., GTM 83, §13.1.
-/

public section

open NumberField
open scoped nonZeroDivisors

namespace TauCeti

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Field L] [Algebra K L]
  (E : ZpExtension p K L)

variable [NumberField K]

/-- Each layer of a $`\mathbb{Z}_p`-extension of a number field is a number field. -/
instance numberField_layer (n : ℕ) : NumberField (E.layer n) :=
  .of_module_finite K _

/-- The *layer norm* monoid homomorphism from $`\operatorname{ClassGroup}(\mathcal{O} K_m)` to
$`\operatorname{ClassGroup}(\mathcal{O} K_n)` for $`n \le m`: the relative norm on ideal classes
along the inclusion $`K_n \subseteq K_m` ({name}`TauCeti.ZpExtension.layerAlgebra`).
-/
noncomputable def layerNorm {n m : ℕ} (h : n ≤ m) :
    ClassGroup (𝓞 (E.layer m)) →* ClassGroup (𝓞 (E.layer n)) :=
  letI := E.layerAlgebra h
  ClassGroup.relNorm (𝓞 (E.layer n))

/-- The *layer extension* monoid homomorphism from $`\operatorname{ClassGroup}(\mathcal{O} K_n)` to
$`\operatorname{ClassGroup}(\mathcal{O} K_m)` for $`n \le m`: extension of ideals on ideal classes
along the inclusion $`K_n \subseteq K_m` ({name}`TauCeti.ZpExtension.layerAlgebra`). -/
noncomputable def layerExtend {n m : ℕ} (h : n ≤ m) :
    ClassGroup (𝓞 (E.layer n)) →* ClassGroup (𝓞 (E.layer m)) :=
  letI := E.layerAlgebra h
  ClassGroup.extendedHom (𝓞 (E.layer n)) (𝓞 (E.layer m))

/-- The layer norm sends the class of a nonzero ideal {lean}`I` of $`\mathcal{O} K_m` to the class
of its relative norm $`\operatorname{relNorm}_{\mathcal{O} K_n}(I)` ({name}`Ideal.relNorm`). -/
@[simp]
theorem layerNorm_mk0 {n m : ℕ} (h : n ≤ m) (I : (Ideal (𝓞 (E.layer m)))⁰) :
    letI := E.layerAlgebra h
    E.layerNorm h (ClassGroup.mk0 I) = ClassGroup.mk0 (Ideal.relNorm0 (𝓞 (E.layer n)) I) :=
  letI := E.layerAlgebra h
  ClassGroup.relNorm_mk0 I

/-- The layer extension sends the class of a nonzero ideal {lean}`I` of $`\mathcal{O} K_n` to the
class of its extension $`I \mathcal{O} K_m`. -/
@[simp]
theorem layerExtend_mk0 {n m : ℕ} (h : n ≤ m) (I : (Ideal (𝓞 (E.layer n)))⁰) :
    letI := E.layerAlgebra h
    E.layerExtend h (ClassGroup.mk0 I) =
      ClassGroup.mk0 (ClassGroup.extendedIdeal (𝓞 (E.layer n)) (𝓞 (E.layer m)) I) :=
  letI := E.layerAlgebra h
  ClassGroup.extendedHom_mk0 _ _ I

/-- The layer extension from a layer to itself is the identity. -/
@[simp]
theorem layerExtend_self (n : ℕ) (c : ClassGroup (𝓞 (E.layer n))) :
    E.layerExtend (le_refl n) c = c := by
  let := E.layerAlgebra (le_refl n)
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [layerExtend_mk0]
  congr 1
  ext1
  -- Along `Kₙ ⊆ Kₙ`, the algebra map of `𝓞 Kₙ` is the identity.
  exact (congrArg (Ideal.map · I.val) (RingHom.ext fun _ ↦ rfl)).trans (Ideal.map_id _)

/-- *Norming an extended class is the power $`p^{m - n}`*: for $`n \le m` and an ideal class
{lean}`c` of $`\mathcal{O} K_n`, the norm from $`K_m` of the extension of {lean}`c` to $`K_m` is
$`c^{p^{m - n}}`. -/
@[simp]
theorem layerNorm_layerExtend {n m : ℕ} (h : n ≤ m) (c : ClassGroup (𝓞 (E.layer n))) :
    E.layerNorm h (E.layerExtend h c) = c ^ p ^ (m - n) := by
  let := E.layerAlgebra h
  rw [layerNorm, layerExtend, ClassGroup.relNorm_extendedHom,
    ← IsFractionRing.finrank_eq _ (E.layer n) _ (E.layer m), E.finrank_layerAlgebra h]

/-- The layer norm from a layer to itself is the identity. -/
@[simp]
theorem layerNorm_self (n : ℕ) (c : ClassGroup (𝓞 (E.layer n))) :
    E.layerNorm (le_refl n) c = c := by
  conv_lhs => rw [← E.layerExtend_self n c]
  rw [layerNorm_layerExtend, Nat.sub_self, pow_zero, pow_one]

/-- *Extending the norm of a class gives the product of its conjugates*: for $`n \le m` and an ideal
class {lean}`c` of $`\mathcal{O} K_m`, the extension to $`K_m` of the norm of {lean}`c` to $`K_n` is
the product of the images of {lean}`c` under $`\operatorname{Gal}(K_m / K_n)`. -/
theorem layerExtend_layerNorm {n m : ℕ} (h : n ≤ m) (c : ClassGroup (𝓞 (E.layer m))) :
    letI := E.layerAlgebra h
    E.layerExtend h (E.layerNorm h c) =
      ∏ σ : Gal(E.layer m/E.layer n), classGroupAction _ (E.layer m) σ c := by
  let := E.layerAlgebra h
  have := E.isGalois_layerAlgebra h
  rw [layerNorm, layerExtend, ClassGroup.extendedHom_relNorm _ Gal(E.layer m/E.layer n)]
  simp only [classGroupAction_eq_mulEquiv]

/-- *Extending the norm of a class is the action of the norm element $`\nu_{m,n}`*: let {lean}`γ` be
a topological generator of $`\operatorname{Gal}(L / K)`, that is, its {lean}`p`-adic integer is a
unit. For $`n \le m` and an ideal class {lean}`c` of $`\mathcal{O} K_m`, the extension to $`K_m` of
the norm of {lean}`c` to $`K_n` is the product of the images of {lean}`c` under the restrictions to
$`K_m` of $`\gamma^{i p^n}` for $`i < p^{m - n}`. -/
theorem layerExtend_layerNorm_eq_prod_pow {n m : ℕ} (h : n ≤ m) {γ : Gal(L/K)}
    (hγ : IsUnit (E.galEquiv γ).toAdd) (c : ClassGroup (𝓞 (E.layer m))) :
    E.layerExtend h (E.layerNorm h c) = ∏ i ∈ Finset.range (p ^ (m - n)),
      classGroupAction Gal(E.layer m/K) (E.layer m)
        ((γ ^ (i * p ^ n)).restrictNormal (E.layer m)) c := by
  classical
  let := E.layerAlgebra h
  have := E.isScalarTower_layerAlgebra h
  have := E.isGalois_layerAlgebra h
  -- Compare both products over their images in `Gal(Kₘ / K)`.
  let rs : Gal(E.layer m/E.layer n) →* Gal(E.layer m/K) := AlgEquiv.restrictScalarsHom K
  let g : ℕ → Gal(E.layer m/K) := fun i ↦ (γ ^ (i * p ^ n)).restrictNormal (E.layer m)
  have hrs : Function.Injective rs := AlgEquiv.restrictScalars_injective K
  have hg := E.injOn_restrictNormal_pow_mul_pow h hγ
  let F : Gal(E.layer m/K) → ClassGroup (𝓞 (E.layer m)) := fun τ ↦
    classGroupAction Gal(E.layer m/K) (E.layer m) τ c
  calc E.layerExtend h (E.layerNorm h c)
      = ∏ σ : Gal(E.layer m/E.layer n), F (rs σ) := by
        rw [layerExtend_layerNorm]
        -- `σ` and its restriction of scalars act on `Kₘ` by the same ring automorphism.
        exact Finset.prod_congr rfl fun σ _ ↦
          congrArg (· c) (classGroupAction_congr (g' := rs σ) fun _ ↦ by simp [rs])
    _ = ∏ τ ∈ Finset.univ.image rs, F τ := (Finset.prod_image fun σ _ τ _ h ↦ hrs h).symm
    -- The restricted powers of `γ` are the image of `Gal(Kₘ / Kₙ)` in `Gal(Kₘ / K)`.
    _ = ∏ τ ∈ (Finset.range (p ^ (m - n))).image g, F τ := by
        rw [E.image_restrictNormal_pow_mul_pow h hγ]
    _ = _ := Finset.prod_image hg

/-- *Transitivity of the layer norm* along $`K_n \subseteq K_m \subseteq K_k`. -/
@[simp]
theorem layerNorm_layerNorm {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (c : ClassGroup (𝓞 (E.layer k))) :
    E.layerNorm hnm (E.layerNorm hmk c) = E.layerNorm (hnm.trans hmk) c := by
  let := E.layerAlgebra hnm
  let := E.layerAlgebra hmk
  let := E.layerAlgebra (hnm.trans hmk)
  have := E.isScalarTower_layerAlgebra_layerAlgebra hnm hmk
  exact ClassGroup.relNorm_relNorm (𝓞 (E.layer m)) c

/-- *Transitivity of the layer extension* along $`K_n \subseteq K_m \subseteq K_k`. -/
@[simp]
theorem layerExtend_layerExtend {n m k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k)
    (c : ClassGroup (𝓞 (E.layer n))) :
    E.layerExtend hmk (E.layerExtend hnm c) = E.layerExtend (hnm.trans hmk) c := by
  let := E.layerAlgebra hnm
  let := E.layerAlgebra hmk
  let := E.layerAlgebra (hnm.trans hmk)
  have := E.isScalarTower_layerAlgebra_layerAlgebra hnm hmk
  exact ClassGroup.extendedHom_comp_apply _ _ _ c

end ZpExtension

end TauCeti
