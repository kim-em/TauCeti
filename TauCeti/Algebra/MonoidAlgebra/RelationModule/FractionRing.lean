/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.MonoidAlgebra.Maschke
public import TauCeti.Algebra.MonoidAlgebra.RelationModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import TauCeti.RingTheory.Flat.FractionRing
import TauCeti.RingTheory.KrullSchmidt.Localization
import scripts.DocRoles

set_option doc.verso true

/-!
# The rational representation of a relation module

Let $`R` be a domain with field of fractions $`Q`, let $`G` be a finite group whose order is nonzero
in $`R`, and let $`g : \iota \to G` be a generating family with $`n + 1` members. The relation
module of $`g` is the kernel of $`R[G]^{\iota} \to I_G`, $`e_i \mapsto g_i - 1`, so it sits in
Lyndon's exact sequence

$`0 \to \operatorname{relationModule}(R, G, g) \to R[G]^\iota \to I_G \to 0`.

After tensoring with $`Q` this sequence and the augmentation sequence
$`0 \to I_G \to R[G] \to R \to 0` split (Maschke's theorem,
{name}`TauCeti.MonoidAlgebra.nonempty_tensor_linearEquiv_prod_of_exact`), and cancelling the
rational regular representation gives

$`\operatorname{relationModule}(R, G, g) \otimes Q \simeq (R[G]^n \oplus R) \otimes Q`,

that is, the rationalized relation module is $`Q[G]^n \oplus Q`: $`n` copies of the regular
representation and one trivial representation. Its rational representation depends only on the
number of generators, not on the group-theoretic relations among them.

For $`R = \mathbb{Z}_p` and $`n + 1 = [K : \mathbb{Q}_p] + 2` this is the rational shape of
$`R^{\mathrm{ab}}(p)` for a finite Galois layer of a $`p`-adic field $`K`. Comparing it with the
rational decomposition of the $`p`-adic completion of the units of that layer computes the rational
representation of the kernel of a surjection between them, which is how that kernel is identified
integrally in the proof of NSW (7.4.2)(i).

## Main results

* {forward}`TauCeti.MonoidAlgebra.nonempty_relationModule_tensor_linearEquiv`: for a generating
  family of size $`n + 1`,
  $`\operatorname{relationModule}(R, G, g) \otimes_R Q \simeq (R[G]^n \times R[G] / I_G) \otimes_R Q`
  as $`R[G]`-modules.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, second edition, (5.6.6)
  and the proof of (7.4.2).
* W. Gaschütz, *Über modulare Darstellungen endlicher Gruppen, die von freien Gruppen induziert
  werden*, Math. Z. 60 (1954), 274–286.
-/

public section

open scoped TensorProduct

namespace TauCeti.MonoidAlgebra

open _root_.MonoidAlgebra

variable {R : Type*} [CommRing R] (Q : Type*) [Field Q] [Algebra R Q] [IsFractionRing R Q]
  {G : Type*} [Group G] [Finite G] {ι : Type*} [Fintype ι]

local notation "Λ" => _root_.MonoidAlgebra R G

/-- *The rational representation of a relation module* (Gaschütz). Let {lean}`R` be a domain with
field of fractions {lean}`Q` and {lean}`G` a finite group whose order is nonzero in {lean}`R`. For a
generating family {lean}`g` of {lean}`G` with $`n + 1` members, the rationalized relation module of
{lean}`g` is $`R[G]`-linearly isomorphic to $`(R[G]^n \times R[G] / I_G) \otimes_{R} Q`, that is, to
$`Q[G]^n \oplus Q`. -/
theorem nonempty_relationModule_tensor_linearEquiv [NeZero (Nat.card G : R)] {g : ι → G}
    (hg : Subgroup.closure (Set.range g) = ⊤) {n : ℕ} (hι : Fintype.card ι = n + 1) :
    Nonempty ((relationModule R G g ⊗[R] Q) ≃ₗ[Λ]
      (((Fin n → Λ) × (Λ ⧸ RingHom.ker (augmentation R G))) ⊗[R] Q)) := by
  set I := RingHom.ker (augmentation R G)
  set c := Fintype.linearCombination Λ fun i ↦ single (g i) (1 : R) - 1
  -- Lyndon's sequence `0 → relationModule R G g → R[G]^ι → I_G → 0`.
  let c' : (ι → Λ) →ₗ[Λ] I := c.codRestrict I fun x ↦
    range_linearCombination_le_ker_augmentation g (LinearMap.mem_range_self c x)
  have hc' : Function.Exact (relationModule R G g).subtype c' := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, relationModule_def,
      LinearMap.ker_codRestrict]
  have hc'' : Function.Surjective c' := by
    rw [← LinearMap.range_eq_top, LinearMap.range_codRestrict,
      range_linearCombination_eq_ker_augmentation hg, Submodule.comap_subtype_self]
  -- Rationally, `R[G]^ι ≃ relationModule R G g ⊕ I_G` and `R[G] ≃ I_G ⊕ R[G] ⧸ I_G`.
  have : NeZero (Nat.card G : Q) := NeZero.nat_of_injective (IsFractionRing.injective R Q)
  obtain ⟨e₁⟩ := nonempty_tensor_linearEquiv_prod_of_exact Q hc'
    (Submodule.injective_subtype _) hc''
  obtain ⟨e₂⟩ := nonempty_tensor_linearEquiv_prod_of_exact Q
    (LinearMap.exact_subtype_mkQ I) (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
  -- Integrally, `R[G]^ι × R[G] ⧸ I_G ≃ (R[G]^n × R[G] ⧸ I_G) × R[G]`, splitting off one
  -- coordinate of `R[G]^ι`.
  let e₃ : ((ι → Λ) × (Λ ⧸ I)) ≃ₗ[Λ] ((Fin n → Λ) × (Λ ⧸ I)) × Λ :=
    ((LinearEquiv.funCongrLeft Λ Λ (Fintype.equivFinOfCardEq hι).symm ≪≫ₗ
      (Fin.consLinearEquiv Λ fun _ : Fin (n + 1) ↦ Λ).symm).prodCongr (.refl Λ _)) ≪≫ₗ
      LinearEquiv.prodAssoc Λ _ _ _ ≪≫ₗ LinearEquiv.prodComm Λ _ _
  -- So `(relationModule R G g × R[G]) ⊗ Q ≃ ((R[G]^n × R[G] ⧸ I_G) × R[G]) ⊗ Q`; cancel `R[G]`,
  -- which is finitely generated over `R`.
  exact IsLocalization.nonempty_tensor_linearEquiv_of_prod_tensor_linearEquiv (nonZeroDivisors R) Q
    ⟨TensorProduct.prodLeft _ _ _ _ _ ≪≫ₗ
      (LinearEquiv.refl Λ _).prodCongr (e₂ ≪≫ₗ TensorProduct.prodLeft _ _ _ _ _) ≪≫ₗ
      (LinearEquiv.prodAssoc Λ _ _ _).symm ≪≫ₗ
      ((TensorProduct.prodLeft _ _ _ _ _).symm ≪≫ₗ e₁.symm).prodCongr (.refl Λ _) ≪≫ₗ
      (TensorProduct.prodLeft _ _ _ _ _).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr e₃ (.refl R Q)⟩

end TauCeti.MonoidAlgebra
