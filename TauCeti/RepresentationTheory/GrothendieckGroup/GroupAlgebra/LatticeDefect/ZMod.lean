/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.LatticeDefect.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Reduction classes of {forward_lean}`ZMod n`-representations

A representation $`\rho` of $`G` over {forward_lean}`ZMod n` is in particular a representation on an
abelian group, {name}`Representation.restrictScalars` ℤ of ρ (the restriction of scalars of $`\rho`
to $`\mathbb{Z}`). Its reduction $`\operatorname{ZMod}(n) \otimes_{\mathbb{Z}} W` is $`W` again:
since every element of {forward_lean}`ZMod n` is the image of an integer, Mathlib's
{name}`TensorProduct.lidOfCompatibleSMul` identifies
$`\operatorname{ZMod}(n) \otimes_{\mathbb{Z}} W` with $`W` by $`r \otimes w \mapsto r \cdot w`, and
this identification is $`G`-equivariant ({name}`Representation.baseChangeRestrictScalarsIntEquiv`,
in {module}`TauCeti.RepresentationTheory.BaseChange`). Hence the reduction class of $`\rho` with
scalars restricted to $`\mathbb{Z}` in $`G_0(\operatorname{ZMod}(n)[G])` is the class of $`\rho`
itself ({forward}`TauCeti.reductionK0_restrictScalars`).

This is how the reduction classes computed for groups such as $`L^x / (L^x)^{\mathcal{l}}`, which
are naturally {forward_lean}`ZMod ℓ`-modules, are compared with the classes of the corresponding
{forward_lean}`ZMod ℓ`-representations.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

variable {n : ℕ} {G : Type} [Monoid G] {W : Type} [AddCommGroup W] [Module (ZMod n) W]

namespace TauCeti

/-- *The reduction class of a {lean}`ZMod n`-representation is its class.* In
$`G_0(\operatorname{ZMod}(n)[G])`, the class of $`\operatorname{ZMod}(n) \otimes_{\mathbb{Z}} W` is
the class of the {lean}`(ZMod n)[G]`-module of {lean}`ρ`. -/
theorem reductionK0_restrictScalars [Module.Finite (ZMod n) W]
    (ρ : Representation (ZMod n) G W) :
    haveI : Module.Finite (ZMod n) (ZMod n ⊗[ℤ] W) :=
      Module.Finite.equiv (ρ.baseChangeRestrictScalarsIntEquiv).toLinearEquiv.symm
    haveI : Module.Finite (ZMod n)[G] ρ.asModule :=
      Module.Finite.of_restrictScalars_finite (ZMod n) (ZMod n)[G] _
    reductionK0 (ZMod n) (ρ.restrictScalars ℤ) =
      ExactK0.of (FGModuleCat.of (ZMod n)[G] ρ.asModule) := by
  have : Module.Finite (ZMod n) (ZMod n ⊗[ℤ] W) :=
    Module.Finite.equiv (ρ.baseChangeRestrictScalarsIntEquiv).toLinearEquiv.symm
  have : Module.Finite (ZMod n)[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod n) (ZMod n)[G] _
  rw [reductionK0_def]
  exact ExactK0.of_congr
    (Representation.asModuleLinearEquivOfEquiv (ρ.baseChangeRestrictScalarsIntEquiv)
      ).toFGModuleCatIso

end TauCeti
