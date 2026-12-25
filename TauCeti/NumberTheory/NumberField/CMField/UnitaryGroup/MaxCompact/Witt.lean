/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MaxCompact
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Witt
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Witt's theorem in the infinite compact factor

Let $`E` be a CM field and $`s` a sign vector. Two matrices $`X`, $`Y` over the infinite adeles
$`E_{\infty}` with the same Gram matrices for the identity form and for $`\operatorname{diag}(s)`
differ by an element of the infinite compact factor
$`K_{\infty}(s) = U(n) \cap U(\operatorname{diag}(s))` of $`G_{\infty}(s)`
({forward}`TauCeti.infiniteAdelicUnitaryGroup.exists_mem_maxCompact_mul_eq`). In particular two
isotropic frames with orthonormal columns are carried to each other by $`K_{\infty}(s)`.

At each infinite place this is Witt's theorem in $`U(n) \cap U(\operatorname{diag}(s))` over
$`\mathbb{C}`
({name}`TauCeti.exists_mem_unitarySubgroup_subgroupOf_unitaryGroupOf_diagonal_mul_eq`), and the
components are assembled by {name}`TauCeti.infiniteAdelicUnitaryGroup.ofPlaces`.

This is the archimedean transitivity step of the Iwasawa decomposition theorem of the source, where
the source's auxiliary lemma on maximal compact subgroups acting on frames chooses the component at
each infinite place and glues them, in
[src/Lib/Adelic/Witt/IwasawaDecomposition.lean][IwasawaDecomposition] of grh-lean at commit
[72fead1][grhlean-72fead1] (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC).

[IwasawaDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Witt/IwasawaDecomposition.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open NumberField Matrix

namespace TauCeti.infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E] {ι p : Type*}
  [Fintype ι] [DecidableEq ι]

/-- An element of $`G_{\infty}(s)` lies in $`K_{\infty}(s)` exactly when its component at every
infinite place lies in $`U(n) \cap U(\operatorname{diag}(s))`. -/
theorem mem_maxCompact_iff_forall_proj {s : ι → ℤˣ} (g : infiniteAdelicUnitaryGroup E s) :
    g ∈ maxCompact E s ↔ ∀ w, proj s w g ∈ (unitarySubgroup (GL ι ℂ)).subgroupOf
      (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) := by
  refine (mem_maxCompact_iff_forall_place g).trans (forall_congr' fun w ↦ ?_)
  simp only [Subgroup.mem_subgroupOf, mem_unitarySubgroup_iff, mem_unitary_units_iff, coe_proj,
    ← infiniteAdeleToComplex_apply]

/-- *Witt's theorem in $`K_{\infty}(s)`.* Two matrices over $`E_{\infty}` with the same Gram
matrices for the identity form and for $`\operatorname{diag}(s)` differ by an element of the
infinite compact factor $`K_{\infty}(s)`. -/
theorem exists_mem_maxCompact_mul_eq {s : ι → ℤˣ} {X Y : Matrix ι p (InfiniteAdeleRing E)}
    (h₁ : Xᴴ * X = Yᴴ * Y)
    (h₂ : Xᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * X =
      Yᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * Y) :
    ∃ κ ∈ maxCompact E s, ((κ : GL ι (InfiniteAdeleRing E)) : Matrix ι ι _) * X = Y := by
  have hw (w : InfinitePlace E) := by
    have hd : diagonal (fun i ↦ ((s i : ℤ) : ℂ)) =
        (diagonal fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)).map
          (infiniteAdeleToComplex E w) := by
      simp [diagonal_map]
    refine exists_mem_unitarySubgroup_subgroupOf_unitaryGroupOf_diagonal_mul_eq s
      (X := X.map (infiniteAdeleToComplex E w)) (Y := Y.map (infiniteAdeleToComplex E w)) ?_ ?_
    · rw [← conjTranspose_map _ (infiniteAdeleToComplex_star w),
        ← conjTranspose_map _ (infiniteAdeleToComplex_star w), ← Matrix.map_mul,
        ← Matrix.map_mul, h₁]
    · rw [hd, conjTranspose_map_mul_mul (infiniteAdeleToComplex_star w),
        conjTranspose_map_mul_mul (infiniteAdeleToComplex_star w), h₂]
  choose κ hκ hκXY using hw
  refine ⟨ofPlaces s κ, (mem_maxCompact_iff_forall_proj _).2 fun w ↦ ?_,
    Matrix.ext_map_infiniteAdeleToComplex fun w ↦ ?_⟩
  · rw [proj_ofPlaces]
    exact hκ w
  · rw [Matrix.map_mul, ← coe_proj, proj_ofPlaces, hκXY w]

end TauCeti.infiniteAdelicUnitaryGroup
