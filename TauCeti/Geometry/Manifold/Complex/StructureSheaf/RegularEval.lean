/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LocalRing
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular meromorphic germs and their value at the centre

Let $`a : \mathbb{C}`. The holomorphic germs at $`a` embed in the field
{forward_lean (ns := TauCeti.holomorphicStructureSheaf)}`meromorphicGerms ℂ a` of punctured
meromorphic germs by {forward_lean}`TauCeti.holomorphicStructureSheaf.toMeromorphicGerms a`. Call a
meromorphic germ _regular_ when it lies in the image of this embedding. This file identifies the
subring of regular germs with the stalk $`\mathcal{O}_a` and transports evaluation at $`a` to a ring
homomorphism
{forward_lean (ns := TauCeti.holomorphicStructureSheaf)}`(regularEval a : (toMeromorphicGerms a).range →+* ℂ)`.

A meromorphic germ lives on punctured neighbourhoods of $`a`, so it has no value at $`a`, and the
value of a representative at $`a` is never used. Instead, a meromorphic germ is regular exactly when
it has a limit at $`a` along $`\mathcal{N}[\ne] a`
({name (full := TauCeti.holomorphicStructureSheaf.mem_range_toMeromorphicGerms_iff_exists_tendsto)}`mem_range_toMeromorphicGerms_iff_exists_tendsto`),
and then its value is that limit. Equivalently, a germ is regular exactly when its principal part
vanishes
({name (full := TauCeti.holomorphicStructureSheaf.mem_range_toMeromorphicGerms_iff_principalPart_eq_zero)}`mem_range_toMeromorphicGerms_iff_principalPart_eq_zero`),
and then its value is the value at $`a` of its regular part. Both regularity criteria are in
{module}`TauCeti.Geometry.Manifold.Complex.StructureSheaf.MeromorphicGerm`. The value is unchanged
by pullback along analytic maps which preserve punctured neighbourhoods, in particular along local
biholomorphisms. A regular germ is a unit of the regular subring exactly when its value is nonzero,
so the nonunits of the regular subring form the kernel of its value homomorphism.

## Main declarations

* {forward}`TauCeti.holomorphicStructureSheaf.rangeToMeromorphicGermsEquiv`: the holomorphic stalk
  at $`a` is isomorphic to the subring of regular meromorphic germs.
* {forward}`TauCeti.holomorphicStructureSheaf.regularEval`: the value at $`a` of a regular germ.
* {forward}`TauCeti.holomorphicStructureSheaf.regularEval_eq_iff_tendsto`: the value of a regular
  germ is its limit at $`a`.
* {forward}`TauCeti.holomorphicStructureSheaf.regularEval_eq_eval_regularPart`: the value of a
  regular germ is the value at $`a` of its regular part.
* {forward}`TauCeti.holomorphicStructureSheaf.regularEval_pullback`: pullback preserves the value.
* {forward}`TauCeti.holomorphicStructureSheaf.isUnit_iff_regularEval_ne_zero`: the units of the
  regular subring are the germs with nonzero value.
* {forward}`TauCeti.holomorphicStructureSheaf.nonunits_eq_ker_regularEval`: the nonunits of the
  regular subring are the kernel of
  {forward (full := TauCeti.holomorphicStructureSheaf.regularEval)}`regularEval`.

## References

* Otto Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  §1.
-/

public noncomputable section

open Filter Function Topology
open scoped Manifold ContDiff

namespace TauCeti.holomorphicStructureSheaf

variable (a : ℂ)

/-- The holomorphic germs at $`a : \mathbb{C}` are isomorphic to the regular meromorphic germs at
{lean}`a`, the image of {lean}`toMeromorphicGerms a`. -/
def rangeToMeromorphicGermsEquiv :
    (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk a ≃+* (toMeromorphicGerms a).range :=
  RingEquiv.ofLeftInverse (leftInverse_invFun (toMeromorphicGerms_injective a))

@[simp]
theorem coe_rangeToMeromorphicGermsEquiv
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk a) :
    (rangeToMeromorphicGermsEquiv a s : meromorphicGerms ℂ a) = toMeromorphicGerms a s :=
  (rfl)

@[simp]
theorem toMeromorphicGerms_rangeToMeromorphicGermsEquiv_symm (φ : (toMeromorphicGerms a).range) :
    toMeromorphicGerms a ((rangeToMeromorphicGermsEquiv a).symm φ) = φ := by
  rw [← coe_rangeToMeromorphicGermsEquiv, RingEquiv.apply_symm_apply]

/-- The value at $`a : \mathbb{C}` of a regular meromorphic germ at {lean}`a`: the value at
{lean}`a` of the holomorphic germ it comes from. It is the limit at {lean}`a` of the germ
({forward}`regularEval_eq_iff_tendsto`). -/
def regularEval : (toMeromorphicGerms a).range →+* ℂ :=
  (eval 𝓘(ℂ) ℂ a).comp (rangeToMeromorphicGermsEquiv a).symm.toRingHom

/-- The value of the regular germ of a holomorphic germ is the value of the holomorphic germ. -/
@[simp]
theorem regularEval_rangeToMeromorphicGermsEquiv
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk a) :
    regularEval a (rangeToMeromorphicGermsEquiv a s) = eval 𝓘(ℂ) ℂ a s := by
  simp [regularEval]

/-- The value of the regular germ of a holomorphic germ, given with any proof of its regularity,
is the value of the holomorphic germ. -/
@[simp]
theorem regularEval_mk_toMeromorphicGerms
    (s : (holomorphicStructureSheaf 𝓘(ℂ) ℂ).presheaf.stalk a)
    (hs : toMeromorphicGerms a s ∈ (toMeromorphicGerms a).range) :
    regularEval a ⟨toMeromorphicGerms a s, hs⟩ = eval 𝓘(ℂ) ℂ a s := by
  have h : (⟨toMeromorphicGerms a s, hs⟩ : (toMeromorphicGerms a).range) =
      rangeToMeromorphicGermsEquiv a s :=
    Subtype.ext (coe_rangeToMeromorphicGermsEquiv a s).symm
  rw [h, regularEval_rangeToMeromorphicGermsEquiv]

/-- Every complex number is the value of a regular germ. -/
theorem regularEval_surjective : Surjective (regularEval a) :=
  (eval_surjective 𝓘(ℂ) ℂ a).comp (rangeToMeromorphicGermsEquiv a).symm.surjective

variable {a}

/-- A regular meromorphic germ tends to its value at {lean}`a`. -/
theorem tendsto_regularEval (φ : (toMeromorphicGerms a).range) :
    ((φ : meromorphicGerms ℂ a) : Germ (𝓝[≠] a) ℂ).Tendsto (𝓝 (regularEval a φ)) := by
  obtain ⟨s, rfl⟩ := (rangeToMeromorphicGermsEquiv a).surjective φ
  obtain ⟨f, hf, hfs⟩ := exists_toFilterGerm_eq a s
  rw [regularEval_rangeToMeromorphicGermsEquiv, eval_eq_of_toFilterGerm_eq (hfs _ le_rfl),
    coe_rangeToMeromorphicGermsEquiv, coe_toMeromorphicGerms, hfs, Germ.coe_tendsto]
  exact hf.self_of_nhds.continuousAt.continuousWithinAt.tendsto

/-- *The value of a regular germ is its limit.* A regular meromorphic germ at {lean}`a` has value
{lean}`c` exactly when it tends to {lean}`c` along the punctured neighbourhoods of {lean}`a`. -/
theorem regularEval_eq_iff_tendsto (φ : (toMeromorphicGerms a).range) {c : ℂ} :
    regularEval a φ = c ↔ ((φ : meromorphicGerms ℂ a) : Germ (𝓝[≠] a) ℂ).Tendsto (𝓝 c) := by
  refine ⟨fun h ↦ h ▸ tendsto_regularEval φ, fun h ↦ ?_⟩
  have hφ := tendsto_regularEval φ
  obtain ⟨f, -, hf⟩ := mem_meromorphicGerms_iff.1 (φ : meromorphicGerms ℂ a).property
  rw [← hf, Germ.coe_tendsto] at h hφ
  exact tendsto_nhds_unique hφ h

/-- The value of a regular meromorphic germ at {lean}`a` represented by a function continuous at
{lean}`a` is the value of the function at {lean}`a`. Regularity of such a germ follows from
{name}`mem_range_toMeromorphicGerms_iff_exists_tendsto`. -/
theorem regularEval_eq_of_continuousAt (φ : (toMeromorphicGerms a).range) {f : ℂ → ℂ}
    (hf : ContinuousAt f a) (hφ : ((φ : meromorphicGerms ℂ a) : Germ (𝓝[≠] a) ℂ) = f) :
    regularEval a φ = f a := by
  rw [regularEval_eq_iff_tendsto, hφ, Germ.coe_tendsto]
  exact hf.continuousWithinAt.tendsto

/-- The value of a regular germ is the value at {lean}`a` of its regular part. -/
theorem regularEval_eq_eval_regularPart (φ : (toMeromorphicGerms a).range) :
    regularEval a φ = eval 𝓘(ℂ) ℂ a (regularPart a φ) := by
  obtain ⟨s, rfl⟩ := (rangeToMeromorphicGermsEquiv a).surjective φ
  rw [regularEval_rangeToMeromorphicGermsEquiv, coe_rangeToMeromorphicGermsEquiv,
    regularPart_toMeromorphicGerms]

/-- *Pullback preserves the value.* If {lean}`g` is analytic at {lean}`a`, sends {lean}`a` to
{lean}`b` and punctured neighbourhoods of {lean}`a` to punctured neighbourhoods of {lean}`b`, then
the pullback along {lean}`g` of a regular germ at {lean}`b` is a regular germ at {lean}`a` with the
same value. Regularity of the pullback is {name}`exists_toMeromorphicGerms_pullback`; any proof of
it may be used. -/
theorem regularEval_pullback {b : ℂ} (g : ℂ → ℂ) (hg : AnalyticAt ℂ g a) (hga : g a = b)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] b)) (φ : (toMeromorphicGerms b).range)
    (hφ : meromorphicGerms.pullback g hg hga ht φ ∈ (toMeromorphicGerms a).range) :
    regularEval a ⟨meromorphicGerms.pullback g hg hga ht φ, hφ⟩ = regularEval b φ := by
  rw [regularEval_eq_iff_tendsto, meromorphicGerms.coe_pullback]
  have h := tendsto_regularEval φ
  obtain ⟨f, -, hf⟩ := mem_meromorphicGerms_iff.1 (φ : meromorphicGerms ℂ b).property
  rw [← hf, Germ.coe_tendsto] at h
  rw [← hf, Germ.coe_compTendsto, Germ.coe_tendsto]
  exact h.comp ht

/-- A regular germ is a unit of the regular subring exactly when its value is nonzero. -/
@[simp]
theorem isUnit_iff_regularEval_ne_zero (φ : (toMeromorphicGerms a).range) :
    IsUnit φ ↔ regularEval a φ ≠ 0 := by
  obtain ⟨s, rfl⟩ := (rangeToMeromorphicGermsEquiv a).surjective φ
  rw [MulEquiv.isUnit_map (rangeToMeromorphicGermsEquiv a), isUnit_stalk_iff,
    regularEval_rangeToMeromorphicGermsEquiv]

variable (a) in
/-- The nonunits of the regular subring are exactly the kernel of its value homomorphism. -/
theorem nonunits_eq_ker_regularEval :
    nonunits (toMeromorphicGerms a).range = RingHom.ker (regularEval a) := by
  ext φ
  simp [mem_nonunits_iff]

end TauCeti.holomorphicStructureSheaf
