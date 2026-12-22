/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Lie.Ideal
import scripts.DocRoles

set_option doc.verso true

/-!
# Ideals of a product of Lie algebras

For Lie algebras $`L` and $`L'`, this file records some facts about the ideals of $`L \times L'`.

## Main results

* {forward}`LieIdeal.isAtom_comap_inf_ker`: if $`f : M \to L` maps $`\ker g` onto $`L` and
  $`\ker f \sqcap \ker g = \bot`, then a simple ideal $`I` of $`L` gives the simple ideal
  $`f^{-1}(I) \sqcap \ker g` of $`M`.
* {forward}`LieIdeal.isAtom_comap_fst_inf_ker_snd`,
  {forward}`LieIdeal.isAtom_comap_snd_inf_ker_fst`: a simple ideal $`I` of $`L` gives the simple
  ideal $`I \times 0` of $`L \times L'`, and likewise $`0 \times I'`.
* {forward}`LieIdeal.comap_fst_inf_comap_snd_le_iff`: the product ideal $`I \times I'` lies in an
  ideal $`X` of $`L \times L'` exactly when $`I \times 0` and $`0 \times I'` do.
* {forward}`LieIdeal.comap_fst_inf_comap_snd_sup_eq_top`: if $`A \sqcup B = \top` in $`L` and
  $`A' \sqcup B' = \top` in $`L'`, then $`(A \times A') \sqcup (B \times B') = \top` in
  $`L \times L'`.
-/

public section

namespace LieIdeal

variable {R M L L' : Type*} [CommRing R] [LieRing M] [LieAlgebra R M] [LieRing L]
  [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- If every element of {lean}`L` is $`f(p)` for some $`p \in \ker g`, and
$`\ker f \sqcap \ker g = \bot`, then a simple ideal {lean}`I` of {lean}`L` gives the simple ideal
$`f^{-1}(I) \sqcap \ker g` of {lean}`M`. -/
theorem isAtom_comap_inf_ker {f : M →ₗ⁅R⁆ L} {g : M →ₗ⁅R⁆ L'}
    (hf : ∀ x, ∃ p, f p = x ∧ g p = 0) (hfg : ∀ p, f p = 0 → g p = 0 → p = 0)
    {I : LieIdeal R L} (hI : IsAtom I) : IsAtom (I.comap f ⊓ g.ker) := by
  refine ⟨fun h ↦ hI.1 (eq_bot_iff.mpr fun x hx ↦ ?_), fun J hJ ↦ ?_⟩
  · obtain ⟨p, rfl, hp⟩ := hf x
    have hp' : p ∈ I.comap f ⊓ g.ker :=
      (LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hx, LieHom.mem_ker.mpr hp⟩
    rw [h, LieSubmodule.mem_bot] at hp'
    rw [hp', map_zero]
    exact LieSubmodule.zero_mem _
  have hJle : J.map f ≤ I := LieIdeal.map_le_iff_le_comap.mpr (hJ.le.trans inf_le_left)
  have hJg : ∀ p ∈ J, g p = 0 := fun p hp ↦
    LieHom.mem_ker.mp ((LieSubmodule.mem_inf ..).mp (hJ.le hp)).2
  rcases hI.le_iff.mp hJle with h | h
  · refine eq_bot_iff.mpr fun p hp ↦ (LieSubmodule.mem_bot p).mpr (hfg p ?_ (hJg p hp))
    exact (LieSubmodule.mem_bot _).mp (h ▸ LieIdeal.mem_map hp)
  · refine absurd (fun p hp ↦ ?_) hJ.not_ge
    obtain ⟨hpI, hpg⟩ := (LieSubmodule.mem_inf ..).mp hp
    obtain ⟨q, hqp⟩ := LieIdeal.mem_map_of_surjective
      (fun x ↦ (hf x).imp fun _ h ↦ h.1) (h.symm ▸ LieIdeal.mem_comap.mp hpI : f p ∈ J.map f)
    have hpq : p = q := by
      refine sub_eq_zero.mp (hfg _ ?_ ?_)
      · rw [map_sub, hqp, sub_self]
      · rw [map_sub, LieHom.mem_ker.mp hpg, hJg q q.property, sub_self]
    exact hpq ▸ q.property

/-- A simple ideal {lean}`I` of {lean}`L` gives the simple ideal $`I \times 0` of $`L \times L'`. -/
theorem isAtom_comap_fst_inf_ker_snd {I : LieIdeal R L} (hI : IsAtom I) :
    IsAtom (I.comap (LieHom.fst R L L') ⊓ (LieHom.snd R L L').ker) :=
  isAtom_comap_inf_ker (fun x ↦ ⟨(x, 0), rfl, rfl⟩) (fun _ h₁ h₂ ↦ Prod.ext h₁ h₂) hI

/-- A simple ideal {lean}`I'` of {lean}`L'` gives the simple ideal $`0 \times I'` of $`L \times L'`.
-/
theorem isAtom_comap_snd_inf_ker_fst {I' : LieIdeal R L'} (hI' : IsAtom I') :
    IsAtom (I'.comap (LieHom.snd R L L') ⊓ (LieHom.fst R L L').ker) :=
  isAtom_comap_inf_ker (fun x ↦ ⟨(0, x), rfl, rfl⟩) (fun _ h₁ h₂ ↦ Prod.ext h₂ h₁) hI'

/-- The product ideal $`I \times I'` lies in an ideal {lean}`X` of $`L \times L'` exactly when
$`I \times 0` and $`0 \times I'` do. -/
theorem comap_fst_inf_comap_snd_le_iff {X : LieIdeal R (L × L')} {I : LieIdeal R L}
    {I' : LieIdeal R L'} :
    I.comap (LieHom.fst R L L') ⊓ I'.comap (LieHom.snd R L L') ≤ X ↔
      I ≤ X.comap (LieHom.inl R L L') ∧ I' ≤ X.comap (LieHom.inr R L L') := by
  refine ⟨fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun ⟨h, h'⟩ p hp ↦ ?_⟩
  · exact h ((LieSubmodule.mem_inf ..).mpr
      ⟨LieIdeal.mem_comap.mpr hx, LieIdeal.mem_comap.mpr I'.zero_mem⟩)
  · exact h ((LieSubmodule.mem_inf ..).mpr
      ⟨LieIdeal.mem_comap.mpr I.zero_mem, LieIdeal.mem_comap.mpr hx⟩)
  obtain ⟨hp₁, hp₂⟩ := (LieSubmodule.mem_inf ..).mp hp
  simpa using X.add_mem (h (LieIdeal.mem_comap.mp hp₁)) (h' (LieIdeal.mem_comap.mp hp₂))

/-- If $`A \sqcup B = \top` in {lean}`L` and $`A' \sqcup B' = \top` in {lean}`L'`, then the product
ideals $`A \times A'` and $`B \times B'` of $`L \times L'` also have supremum
{lean}`(⊤ : LieIdeal R (L × L'))`. -/
theorem comap_fst_inf_comap_snd_sup_eq_top {A B : LieIdeal R L} {A' B' : LieIdeal R L'}
    (h : A ⊔ B = ⊤) (h' : A' ⊔ B' = ⊤) :
    A.comap (LieHom.fst R L L') ⊓ A'.comap (LieHom.snd R L L') ⊔
      B.comap (LieHom.fst R L L') ⊓ B'.comap (LieHom.snd R L L') = ⊤ := by
  refine eq_top_iff.mpr fun p _ ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := (LieSubmodule.mem_sup ..).mp (h ▸ LieSubmodule.mem_top p.1)
  obtain ⟨a', ha', b', hb', hab'⟩ := (LieSubmodule.mem_sup ..).mp (h' ▸ LieSubmodule.mem_top p.2)
  refine (LieSubmodule.mem_sup ..).mpr ⟨(a, a'), ?_, (b, b'), ?_, Prod.ext hab hab'⟩
  · exact (LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr ha, LieIdeal.mem_comap.mpr ha'⟩
  · exact (LieSubmodule.mem_inf ..).mpr ⟨LieIdeal.mem_comap.mpr hb, LieIdeal.mem_comap.mpr hb'⟩

end LieIdeal
