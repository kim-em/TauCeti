/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Transferring a conjugated power along conjugation

Let $`\varphi` be an endomorphism of a group $`G` and $`\operatorname{pow} : G \to G` a map
commuting with conjugation by $`q` at $`x`,
$`\operatorname{pow}(q \cdot x \cdot q^{-1}) = q \cdot \operatorname{pow}(x) \cdot q^{-1}`; the
motivating example is a $`p`-adic or profinite power on a profinite group. If $`\varphi` carries
$`x` to the conjugate $`c^{-1} \cdot \operatorname{pow}(x) \cdot c`, then it carries
$`y = q \cdot x \cdot q^{-1}` to a conjugate of $`\operatorname{pow}(y)`, and the conjugator is
computed:

$`\varphi(y) = d^{-1} \cdot \operatorname{pow}(y) \cdot d` with
$`d = q \cdot c \cdot \varphi(q)^{-1}`.

The conjugator involves $`\varphi q`; it is not obtained by multiplying $`c` by $`q` on one side.
This is the step that moves a statement about the image of one peripheral element under an
automorphism of a free group to a statement about another choice of that element in its conjugacy
class, such as the two conventions $`(P \cdot T)^{-1}` and $`(T \cdot P)^{-1}` for the third
peripheral element of a free group on $`P` and $`T`.

## Main results

* {forward}`TauCeti.map_conj_eq_conj_of_map_eq_conj`: the conjugation-transfer lemma.
-/

public section

namespace TauCeti

/-- *The conjugation-transfer lemma.* Let {lean}`φ` be an endomorphism of a group {lean}`G` and
{lean}`pow` a self map of {lean}`G` commuting with conjugation by {lean}`q` at {lean}`x`. If
{lean}`φ x = c⁻¹ * pow x * c`, then the image of the conjugate $`q \cdot x \cdot q^{-1}` is the
conjugate of {lean}`pow (q * x * q⁻¹)` by {lean}`q * c * (φ q)⁻¹`. -/
theorem map_conj_eq_conj_of_map_eq_conj {G M : Type*} [Group G] [FunLike M G G]
    [MonoidHomClass M G G] (φ : M) (pow : G → G) {x c q : G}
    (hpow : pow (q * x * q⁻¹) = q * pow x * q⁻¹) (hx : φ x = c⁻¹ * pow x * c) :
    φ (q * x * q⁻¹) = (q * c * (φ q)⁻¹)⁻¹ * pow (q * x * q⁻¹) * (q * c * (φ q)⁻¹) := by
  rw [map_mul, map_mul, map_inv, hx, hpow]
  group

end TauCeti
