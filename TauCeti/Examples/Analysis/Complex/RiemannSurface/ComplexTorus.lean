/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.OrbitRelQuotient
public import TauCeti.Algebra.Module.ZLattice.Rank
public import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair.Homothety
public import Mathlib.NumberTheory.Real.Irrational

set_option doc.verso true

/-!
# Lattices of one-dimensional complex tori

Two checks on lattices in $`\mathbb{C}` and the maps of complex tori they allow:

* for $`\tau` in the upper half-plane, the lattice $`\mathbb{Z} + \tau\mathbb{Z}` of the complex
  torus $`\mathbb{C} / (\mathbb{Z} + \tau\mathbb{Z})` is free of rank two over $`\mathbb{Z}`,
  isomorphic to $`\mathbb{Z}^2`, twice the complex dimension of $`\mathbb{C}`
  ({name}`TauCeti.ZLattice.finrank_eq_two_mul_finrank_complex`), not a rank-one lattice;
* multiplication by $`\sqrt{2}` does not preserve the Gaussian lattice $`\mathbb{Z} i + \mathbb{Z}`
  (the lattice of {name}`UpperHalfPlane.periodPair` at $`i`), so no map of the torus
  $`\mathbb{C} / (\mathbb{Z} i + \mathbb{Z})` to itself is induced by $`z \mapsto \sqrt{2} z + b`:
  such a map would identify the images of $`0` and $`1`, forcing
  $`\sqrt{2} \in \mathbb{Z} i + \mathbb{Z}`. Holomorphic maps of complex tori are induced by affine
  maps whose linear part preserves the lattices
  ({name (scope := "TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus")}`ContMDiff.exists_apply_mk_eq_mul_add`),
  so $`\sqrt{2}` is not the linear part of any of them.
-/

public section

open Complex

namespace TauCeti.Examples.ComplexTorusLattice

/-! ## The lattice $`\mathbb{Z} + \tau\mathbb{Z}` -/

-- For `τ` in the upper half-plane, `ℤ τ + ℤ` is a full lattice in `ℂ` ...
example (τ : UpperHalfPlane) : IsZLattice ℝ (UpperHalfPlane.periodPair τ).lattice :=
  inferInstance

-- ... isomorphic to `ℤ²` ...
noncomputable example (τ : UpperHalfPlane) : (UpperHalfPlane.periodPair τ).lattice ≃ₗ[ℤ] ℤ × ℤ :=
  (UpperHalfPlane.periodPair τ).latticeEquivProd

-- ... of rank two, twice the complex dimension of `ℂ`, not one.
example (τ : UpperHalfPlane) :
    Module.finrank ℤ (UpperHalfPlane.periodPair τ).lattice = 2 * Module.finrank ℂ ℂ :=
  ZLattice.finrank_eq_two_mul_finrank_complex _

example (τ : UpperHalfPlane) : Module.finrank ℤ (UpperHalfPlane.periodPair τ).lattice ≠ 1 := by
  simp

/-! ### Multiplication by $`\sqrt{2}` on $`\mathbb{C} / (\mathbb{Z} i + \mathbb{Z})` -/

/-- $`\sqrt{2} \notin \mathbb{Z} i + \mathbb{Z}`: its real part $`\sqrt{2}` is irrational. -/
theorem sqrt_two_notMem_lattice_periodPair_I :
    ((√2 : ℝ) : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice := by
  rintro h
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.1 h
  exact irrational_sqrt_two.ne_int n (by simpa using (congrArg re h).symm)

/-- *Multiplication by $`\sqrt{2}` does not preserve $`\mathbb{Z} i + \mathbb{Z}`*: $`\sqrt{2}` is
not in the multiplier order of the lattice, since it sends $`1` outside the lattice. -/
theorem sqrt_two_notMem_leftOrder_lattice_periodPair_I :
    ((√2 : ℝ) : ℂ) ∉ UpperHalfPlane.I.periodPair.lattice.leftOrder := fun h ↦
  sqrt_two_notMem_lattice_periodPair_I (UpperHalfPlane.mem_leftOrder_lattice_periodPair_iff.1 h).1

/-- *Multiplication by $`\sqrt{2}` does not descend to $`\mathbb{C} / (\mathbb{Z} i + \mathbb{Z})`*:
no self-map of the torus is induced by $`z \mapsto \sqrt{2} z + b`, since it would send $`[0] = [1]`
to both $`[b]` and $`[\sqrt{2} + b]`. -/
theorem not_exists_apply_mk_eq_sqrt_two_mul_add (b : ℂ) :
    ¬ ∃ f : AddAction.orbitRel.Quotient UpperHalfPlane.I.periodPair.lattice ℂ →
        AddAction.orbitRel.Quotient UpperHalfPlane.I.periodPair.lattice ℂ,
      ∀ z, f (Quotient.mk _ z) =
        Quotient.mk (AddAction.orbitRel UpperHalfPlane.I.periodPair.lattice ℂ)
          ((√2 : ℝ) * z + b) := by
  rintro ⟨f, hf⟩
  have h01 : Quotient.mk (AddAction.orbitRel UpperHalfPlane.I.periodPair.lattice ℂ) (1 : ℂ) =
      Quotient.mk _ 0 :=
    UpperHalfPlane.I.periodPair.lattice.orbitRelQuotient_mk_eq_mk_iff.2
      (by simpa using UpperHalfPlane.I.periodPair.ω₂_mem_lattice)
  have h := (hf 1).symm.trans ((congrArg f h01).trans (hf 0))
  rw [UpperHalfPlane.I.periodPair.lattice.orbitRelQuotient_mk_eq_mk_iff] at h
  exact sqrt_two_notMem_lattice_periodPair_I (by simpa using h)

end TauCeti.Examples.ComplexTorusLattice
