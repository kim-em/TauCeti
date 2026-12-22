/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor.Basic

import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.CategoryTheory.Abelian.Projective.Dimension.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Projective dimension under $`\operatorname{Tor}`-acyclic base change and homological epimorphisms

For a commutative $`R`-algebra $`S` and an $`R`-module $`M`, flat base change satisfies
$`pd_S (S \otimes_{R} M) \le pd_R M`
({name (scope := "TauCeti.RingTheory.Flat.ProjectiveDimension")}`ModuleCat.projectiveDimension_tensorProduct_le`).
Flatness of $`S` over $`R` is only used to keep projective presentations exact after tensoring with
$`S`, so for a fixed module $`M` of projective dimension at most $`d` it suffices that
$`\operatorname{Tor}_{i+1}^R(M, S) = 0` for $`i < d`
({forward}`ModuleCat.hasProjectiveDimensionLE_tensorProduct_of_isZero_Tor`): along a projective
presentation $`0 \to K \to P \to M \to 0`, vanishing of $`\operatorname{Tor}_1^R(M, S)` makes
$`0 \to S \otimes_{R} K \to S \otimes_{R} P \to S \otimes_{R} M \to 0` exact, while vanishing of the
higher $`\operatorname{Tor}` groups shifts to $`K`.

The $`\operatorname{Tor}`-vanishing hypothesis cannot be dropped in general: over $`R = \mathbb{Z}`
and $`S = \mathbb{Z} / 4\mathbb{Z}`, the module $`M = \mathbb{Z} / 2\mathbb{Z}` has projective
dimension $`1` over $`\mathbb{Z}`,
$`\operatorname{Tor}_1^{\mathbb{Z}}(\mathbb{Z} / 2\mathbb{Z}, \mathbb{Z} / 4\mathbb{Z}) \ne 0`, and
$`S \otimes_{\mathbb{Z}} M \simeq \mathbb{Z} / 2\mathbb{Z}` has infinite projective dimension over
$`\mathbb{Z} / 4\mathbb{Z}`.

Combining this base-change bound with the homological epimorphism criterion for
$`\operatorname{Tor}` ({name}`ModuleCat.isZero_Tor_succ_restrictScalars`) transports projective
dimension bounds forward along any ring homomorphism $`f` from $`A` to $`B` whose restriction of
scalars is full, such as a surjection or a localization: if $`\operatorname{Tor}_{i+1}^A(B, B) = 0`
for $`i < d`, then every $`B`-module $`M` has $`B \otimes_{A} M \simeq M` and
$`\operatorname{Tor}_{i+1}^A(M, B) = 0` for $`i < d`, so $`pd_B M \le pd_A M` when $`pd_A M \le d`
({forward}`ModuleCat.hasProjectiveDimensionLE_of_restrictScalars`,
{forward}`ModuleCat.projectiveDimension_le_restrictScalars`).

Dimension shifting along projective presentations in the first variable also shows that
$`\operatorname{Tor}_i^R(M, N) = 0` for $`i > d` whenever $`M` has projective dimension at most $`d`
({forward}`ModuleCat.isZero_Tor_of_hasProjectiveDimensionLE`).

## Main results

* {forward}`ModuleCat.isZero_Tor_of_hasProjectiveDimensionLE`: $`\operatorname{Tor}_i^R(M, N)`
  vanishes for $`i` above the projective dimension of $`M`.
* {forward}`ModuleCat.hasProjectiveDimensionLE_tensorProduct_of_isZero_Tor`,
  {forward}`ModuleCat.hasProjectiveDimensionLT_tensorProduct_of_isZero_Tor`,
  {forward}`ModuleCat.projectiveDimension_tensorProduct_le_of_isZero_Tor`:
  $`\operatorname{Tor}`-acyclic base change does not increase projective dimension.
* {forward}`ModuleCat.hasProjectiveDimensionLT_of_restrictScalars`,
  {forward}`ModuleCat.hasProjectiveDimensionLE_of_restrictScalars`,
  {forward}`ModuleCat.projectiveDimension_le_restrictScalars`: projective dimension bounds descend
  from restriction of scalars along a homological epimorphism of commutative rings.

## References

* W. Geigle and H. Lenzing, *Perpendicular categories with applications to representations and
  sheaves*, J. Algebra 144 (1991), Proposition 4.4.
* B. Bhatt and P. Scholze, _Projectivity of the Witt vector affine Grassmannian_,
  Invent. Math. 209 (2017), proof of Proposition 11.31.
-/

public section

universe u

open CategoryTheory Limits
open scoped TensorProduct

namespace ModuleCat

section Tor

variable {R : Type u} [CommRing R]

/-- *{name}`Tor` vanishes above the projective dimension.* If {lean}`M` has projective dimension at
most {lean}`d`, then $`\operatorname{Tor}_i^R(M, N) = 0` for every $`i > d` and every module
{lean}`N`. -/
theorem isZero_Tor_of_hasProjectiveDimensionLE (M : Type u) [AddCommGroup M] [Module R M]
    (N : ModuleCat.{u} R) {d i : ℕ} (h : HasProjectiveDimensionLE (of R M) d) (hi : d < i) :
    IsZero (((Tor (ModuleCat.{u} R) i).obj (of R M)).obj N) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  induction d generalizing M j with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective] at h
    have : Module.Flat R M := Module.Flat.of_projective
    exact isZero_Tor_succ_of_flat (of R M) N j
  | succ d ih =>
    -- Shift along the canonical projective presentation `0 → ker f → P → M → 0`.
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    let P := Projective.over (of R M)
    let f := (Projective.π (of R M)).hom
    have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective _).mp inferInstance
    rw [f.hasProjectiveDimensionLE_succ_iff_ker hf] at h
    have : Module.Flat R P := Module.Flat.of_projective
    exact (f.shortExact_shortComplexKer hf).isZero_Tor_succ_X₃ N
      (isZero_Tor_succ_of_flat _ N (j + 1)) (ih _ h j (by omega))

end Tor

section TensorProduct

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

/-- For a surjection $`f : P \to M` with $`\operatorname{Tor}_1^R(M, S) = 0`, tensoring with
{lean}`S` identifies $`S \otimes_{R} \ker f` with $`\ker (1_S \otimes f)` in {lean}`ModuleCat S`. -/
private noncomputable def tensorKerIsoOfIsZeroTorOne {P M : Type u} [AddCommGroup P] [Module R P]
    [AddCommGroup M] [Module R M] {f : P →ₗ[R] M} (hf : Function.Surjective f)
    (hTor : IsZero (((Tor (ModuleCat.{u} R) 1).obj (of R M)).obj (of R S))) :
    of S (S ⊗[R] LinearMap.ker f) ≅
      of S (LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor S S f)) := by
  let ι : S ⊗[R] LinearMap.ker f →ₗ[S] S ⊗[R] P :=
    TensorProduct.AlgebraTensorModule.lTensor S S (LinearMap.ker f).subtype
  have hinj : Function.Injective ι := by
    rw [TensorProduct.AlgebraTensorModule.coe_lTensor]
    exact (LinearMap.lTensor_inj_iff_rTensor_inj S (LinearMap.ker f).subtype).mpr
      ((f.shortExact_shortComplexKer hf).rTensor_injective_of_isZero_Tor_one (of R S) hTor)
  have hex : Function.Exact ι (TensorProduct.AlgebraTensorModule.lTensor S S f) := by
    simp only [ι, TensorProduct.AlgebraTensorModule.coe_lTensor]
    exact lTensor_exact S f.exact_subtype_ker_map hf
  let e := (LinearEquiv.ofInjective ι hinj).trans
    (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hex).symm)
  exact
    { hom := ofHom e.toLinearMap
      inv := ofHom e.symm.toLinearMap
      hom_inv_id := hom_ext (LinearMap.ext e.symm_apply_apply)
      inv_hom_id := hom_ext (LinearMap.ext e.apply_symm_apply) }

/-- *{name}`Tor`-acyclic base change of projective dimension.* If {lean}`M` has projective dimension
at most {lean}`d` over {lean}`R` and $`\operatorname{Tor}_{i+1}^R(M, S) = 0` for all $`i < d`, then
$`S \otimes_{R} M` has projective dimension at most {lean}`d` over {lean}`S`. -/
theorem hasProjectiveDimensionLE_tensorProduct_of_isZero_Tor (M : Type u) [AddCommGroup M]
    [Module R M] {d : ℕ} (h : HasProjectiveDimensionLE (of R M) d)
    (hTor : ∀ i < d, IsZero (((Tor (ModuleCat.{u} R) (i + 1)).obj (of R M)).obj (of R S))) :
    HasProjectiveDimensionLE (of S (S ⊗[R] M)) d := by
  induction d generalizing M with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective] at h ⊢
    infer_instance
  | succ d ih =>
    -- Shift along the canonical projective presentation `0 → ker f → P → M → 0`.
    let P := Projective.over (of R M)
    let f := (Projective.π (of R M)).hom
    have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective _).mp inferInstance
    have hS := f.shortExact_shortComplexKer hf
    rw [f.hasProjectiveDimensionLE_succ_iff_ker hf] at h
    have : Module.Flat R P := Module.Flat.of_projective
    have : HasProjectiveDimensionLE (of S (S ⊗[R] LinearMap.ker f)) d :=
      ih (LinearMap.ker f) h fun i hi ↦ hS.isZero_Tor_X₁ (of R S)
        (hTor (i + 1) (Nat.succ_lt_succ hi)) (isZero_Tor_succ_of_flat _ (of R S) i)
    have := hasProjectiveDimensionLT_of_iso
      (tensorKerIsoOfIsZeroTorOne S hf (hTor 0 d.zero_lt_succ)) (d + 1)
    exact ((TensorProduct.AlgebraTensorModule.lTensor S S f).hasProjectiveDimensionLE_succ_iff_ker
      (LinearMap.lTensor_surjective S hf) d).mpr this

/-- *{name}`Tor`-acyclic base change of projective dimension ($`<` form).* If {lean}`M` has
projective dimension less than {lean}`n` over {lean}`R` and $`\operatorname{Tor}_{i+1}^R(M, S) = 0`
whenever $`i + 1 < n`, then $`S \otimes_{R} M` has projective dimension less than {lean}`n` over
{lean}`S`. -/
theorem hasProjectiveDimensionLT_tensorProduct_of_isZero_Tor (M : Type u) [AddCommGroup M]
    [Module R M] {n : ℕ} (h : HasProjectiveDimensionLT (of R M) n)
    (hTor : ∀ i, i + 1 < n →
      IsZero (((Tor (ModuleCat.{u} R) (i + 1)).obj (of R M)).obj (of R S))) :
    HasProjectiveDimensionLT (of S (S ⊗[R] M)) n := by
  cases n with
  | zero =>
    rw [hasProjectiveDimensionLT_zero_iff_isZero, ModuleCat.isZero_iff_subsingleton] at h ⊢
    infer_instance
  | succ d =>
    exact hasProjectiveDimensionLE_tensorProduct_of_isZero_Tor S M h
      fun i hi ↦ hTor i (Nat.succ_lt_succ hi)

/-- If $`\operatorname{Tor}_{i+1}^R(M, S) = 0` for all $`i`, then
$`pd_S (S \otimes_{R} M) \le pd_R M`. -/
theorem projectiveDimension_tensorProduct_le_of_isZero_Tor (M : Type u) [AddCommGroup M]
    [Module R M]
    (hTor : ∀ i, IsZero (((Tor (ModuleCat.{u} R) (i + 1)).obj (of R M)).obj (of R S))) :
    projectiveDimension (of S (S ⊗[R] M)) ≤ projectiveDimension (of R M) :=
  projectiveDimension_le_projectiveDimension_iff.2 fun _ h ↦
    hasProjectiveDimensionLT_tensorProduct_of_isZero_Tor S M h fun i _ ↦ hTor i

end TensorProduct

section RestrictScalars

variable {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) [(restrictScalars.{u} f).Full]

/-- *Projective dimension along a homological epimorphism ($`<` form).* Let {lean}`f : A →+* B` be a
ring homomorphism whose restriction of scalars is full, for instance a surjective homomorphism or a
localization. If {lean}`M` has projective dimension less than {lean}`n` as an {lean}`A`-module and
$`\operatorname{Tor}_{i+1}^A(B, B) = 0` whenever $`i + 1 < n`, then {lean}`M` has projective
dimension less than {lean}`n` as a {lean}`B`-module. -/
theorem hasProjectiveDimensionLT_of_restrictScalars (M : ModuleCat.{u} B) {n : ℕ}
    (h : HasProjectiveDimensionLT ((restrictScalars f).obj M) n)
    (hTor : ∀ i, i + 1 < n → IsZero (((Tor (ModuleCat.{u} A) (i + 1)).obj
      ((restrictScalars f).obj (of B B))).obj ((restrictScalars f).obj (of B B)))) :
    HasProjectiveDimensionLT M n := by
  let := f.toAlgebra
  let N : ModuleCat.{u} A := (restrictScalars f).obj M
  have hTorN (i : ℕ) (hi : i + 1 < n) :
      IsZero (((Tor (ModuleCat.{u} A) (i + 1)).obj N).obj (of A B)) := by
    refine IsZero.of_iso (isZero_Tor_succ_restrictScalars f M fun k hk ↦
      hTor k (Nat.lt_of_le_of_lt (Nat.succ_le_succ hk) hi)) ?_
    exact (((Tor (ModuleCat.{u} A) (i + 1)).obj N).mapIso
      (restrictScalarsAlgebraMapIso (R := A) (S := B) B).symm)
  exact @hasProjectiveDimensionLT_of_iso _ _ _ _ _
    ((extendScalarsAlgebraMapIso (R := A) (S := B) N).symm ≪≫
      asIso ((extendRestrictScalarsAdj f).counit.app M)) n
    (hasProjectiveDimensionLT_tensorProduct_of_isZero_Tor B N h hTorN)

/-- *Projective dimension along a homological epimorphism.* Let {lean}`f : A →+* B` be a ring
homomorphism whose restriction of scalars is full. If {lean}`M` has projective dimension at most
{lean}`d` as an {lean}`A`-module and $`\operatorname{Tor}_{i+1}^A(B, B) = 0` for all $`i < d`, then
{lean}`M` has projective dimension at most {lean}`d` as a {lean}`B`-module. -/
theorem hasProjectiveDimensionLE_of_restrictScalars (M : ModuleCat.{u} B) {d : ℕ}
    (h : HasProjectiveDimensionLE ((restrictScalars f).obj M) d)
    (hTor : ∀ i < d, IsZero (((Tor (ModuleCat.{u} A) (i + 1)).obj
      ((restrictScalars f).obj (of B B))).obj ((restrictScalars f).obj (of B B)))) :
    HasProjectiveDimensionLE M d :=
  hasProjectiveDimensionLT_of_restrictScalars f M h fun i hi ↦ hTor i (Nat.lt_of_succ_lt_succ hi)

/-- Along a homological epimorphism {lean}`f : A →+* B`, meaning {lean}`(restrictScalars f).Full`
and $`\operatorname{Tor}_{i+1}^A(B, B) = 0` for all $`i`, every {lean}`B`-module {lean}`M` satisfies
$`pd_B M \le pd_A M`. -/
theorem projectiveDimension_le_restrictScalars (M : ModuleCat.{u} B)
    (hTor : ∀ i, IsZero (((Tor (ModuleCat.{u} A) (i + 1)).obj
      ((restrictScalars f).obj (of B B))).obj ((restrictScalars f).obj (of B B)))) :
    projectiveDimension M ≤ projectiveDimension ((restrictScalars f).obj M) :=
  projectiveDimension_le_projectiveDimension_iff.2 fun _ h ↦
    hasProjectiveDimensionLT_of_restrictScalars f M h fun i _ ↦ hTor i

end RestrictScalars

end ModuleCat
