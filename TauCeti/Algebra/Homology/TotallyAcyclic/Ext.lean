/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotallyAcyclic.Projective
public import TauCeti.Algebra.Homology.Ext.Presentation
import scripts.DocRoles

set_option doc.verso true

/-!
# Gorenstein-projective modules have no higher extensions by projectives

Let $`A` be a ring and $`M` a Gorenstein-projective $`A`-module, the degree-zero cycles of a totally
acyclic complex $`P` of finitely generated projective modules. Then
$`\operatorname{Ext}^{n+1}(M, Q) = 0` for every projective module $`Q`.

The cycles of $`P` fit into short exact sequences
$`0 \longrightarrow Z^i \longrightarrow P^i \longrightarrow Z^{i+1} \longrightarrow 0` with
projective middle terms, and every map $`Z^i \longrightarrow Q` extends to $`P^i`
({name}`CochainComplex.IsTotallyAcyclic.exists_extend_iCycles`), so
{name}`TauCeti.ext_X₃_eq_zero_of_forall_exists_f_comp_eq` applies. This is the module counterpart of
{name (scope := "TauCeti.Algebra.Homology.TotallyAcyclic.Abelian.Ext")}`CategoryTheory.isGorensteinProjective.ext_eq_zero`,
whose complete resolutions are tested against all projective objects rather than the regular module.

## Main results

* {forward}`CochainComplex.IsTotallyAcyclic.ext_cycles_eq_zero`: the cycles of a totally acyclic
  complex have no higher extensions by projective modules.
* {forward}`TauCeti.IsGorensteinProjective.ext_eq_zero`: $`\operatorname{Ext}^{n+1}(M, Q) = 0` for
  $`M` Gorenstein-projective and $`Q` projective.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v u

namespace CochainComplex.IsTotallyAcyclic

variable {A : Type u} [Ring A] {P : CochainComplex (ModuleCat.{v} A) ℤ}
  (hP : P.IsTotallyAcyclic) [HasExt.{w} (ModuleCat.{v} A)]
include hP

/-- The cycles of a totally acyclic complex have no higher extensions by projective modules. -/
theorem ext_cycles_eq_zero (Q : ModuleCat.{v} A) [Module.Projective A Q] (n : ℕ) (m : ℤ)
    (e : Ext.{w} (P.cycles m) Q (n + 1)) : e = 0 := by
  have := hP.projective
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by lia⟩
  exact TauCeti.ext_X₃_eq_zero_of_forall_exists_f_comp_eq
    (S := fun m ↦ ShortComplex.mk (P.iCycles m) (P.toCycles m (m + 1)) (P.iCycles_toCycles _ _))
    (fun m ↦ P.shortExact_mk_iCycles_toCycles m (m + 1) (by simp) (hP.acyclic (m + 1)))
    (fun _ ↦ Iso.refl _) (fun m φ ↦ let ⟨g, hg⟩ := hP.exists_extend_iCycles m φ.hom
      ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩) n k e

end CochainComplex.IsTotallyAcyclic

namespace TauCeti

variable {A : Type u} [Ring A] [HasExt.{w} (ModuleCat.{v} A)]

/-- *Gorenstein-projective modules have no higher extensions by projectives*:
$`\operatorname{Ext}^{n+1}(M, Q) = 0` for a Gorenstein-projective module {lean}`M` and a projective
module {lean}`Q`. -/
theorem IsGorensteinProjective.ext_eq_zero {M : ModuleCat.{v} A} (hM : IsGorensteinProjective A M)
    (Q : ModuleCat.{v} A) [Module.Projective A Q] {n : ℕ} (e : Ext.{w} M Q (n + 1)) : e = 0 := by
  obtain ⟨P, hP, ⟨i⟩⟩ := (isGorensteinProjective_iff M).1 hM
  exact ext_eq_zero_of_iso i.symm (hP.ext_cycles_eq_zero Q n 0) e

end TauCeti
