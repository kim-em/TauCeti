/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Split.Witt
import TauCeti.Algebra.Ring.Prod

set_option doc.verso true

/-!
# Regression examples: a split hermitian space of rank three is $`H \bot \langle1\rangle`

Over the split algebra $`E = F \times F` of a field $`F`, with the involution
$`\sigma (a, b) = (b, a)`, every hermitian space of rank three is isometric to
$`H \bot \langle1\rangle`, a hyperbolic plane plus the line $`\langle1\rangle = E` with form
$`\sigma(x) \cdot y` ({name}`TauCeti.SignedHermitianSpace.equivalent_hyperbolic_prod_split`). That
such a space has Witt index $`\lfloor3 / 2\rfloor = 1` follows from the general
{name}`TauCeti.SignedHermitianSpace.wittIndex_split`; the example $`\langle1, 1, 1\rangle` over
$`\mathbb{Q} \times \mathbb{Q}` is checked in
{module -checked}`TauCeti.Examples.LinearAlgebra.SesquilinearForm.WittDecomposition`.
-/

public section

open Module TauCeti SignedHermitianSpace

namespace TauCeti.Examples.SplitHyperbolicProdLine

variable {F : Type*} [Field F]

/-- The involution $`(a, b) \mapsto (b, a)` of $`F \times F`. -/
abbrev swapHom : F × F →+* F × F := (RingEquiv.prodComm : F × F ≃+* F × F)

/-- The involution {name}`swapHom` swaps the two coordinates. -/
theorem swapHom_apply (x : F × F) : swapHom x = x.swap := by
  rw [RingHom.coe_coe, RingEquiv.coe_prodComm]

/-- The involution $`(a, b) \mapsto (b, a)` is its own inverse. -/
local instance instRingHomInvPairSwapHom : RingHomInvPair (swapHom (F := F)) swapHom :=
  RingHomInvPair.of_forall_eq_swap swapHom_apply

variable (F) in
/-- The split hermitian line $`\langle1\rangle` over $`F \times F`, with form
$`h(x, y) = \sigma(x(0)) \cdot y(0)`. -/
noncomputable abbrev line : SignedHermitianSpace (F × F) (Fin 1 → F × F) swapHom 1 :=
  diagonal _ 1 ![1] (fun i ↦ by fin_cases i; simp) (fun i ↦ by fin_cases i; exact one_mem _)

variable (F) in
/-- The hermitian space $`H \bot \langle1\rangle` of rank three over $`F \times F`. -/
noncomputable abbrev hyperbolicProdLine :
    SignedHermitianSpace (F × F) (((Fin 1 → F × F) × (Fin 1 → F × F)) × (Fin 1 → F × F))
      swapHom 1 :=
  (hyperbolic (F × F) swapHom 1 (Fin 1)).prod (line F)

variable {V : Type*} [AddCommGroup V] [Module (F × F) V] [Module.Free (F × F) V]
  [Module.Finite (F × F) V]

/-- *Every hermitian space of rank three over $`F \times F` is isometric to
$`H \bot \langle1\rangle`.* -/
theorem equivalent_hyperbolicProdLine (H : SignedHermitianSpace (F × F) V swapHom 1)
    (hV : finrank (F × F) V = 3) : Equivalent H (hyperbolicProdLine F) := by
  have h := H.equivalent_hyperbolic_prod_split swapHom_apply (line F) (by simp [hV])
  rw [hV] at h
  simp only [Nat.reduceDiv] at h
  exact h

end TauCeti.Examples.SplitHyperbolicProdLine

end
