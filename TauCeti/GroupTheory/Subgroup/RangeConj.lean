/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.End
import scripts.DocRoles

set_option doc.verso true

/-!
# Ranges of conjugate homomorphisms

If two group homomorphisms $`f` from $`G` to $`K` and $`g` from $`H` to $`K` agree up to conjugation
by $`c : K` after reparametrising the source along a surjective homomorphism $`e` from $`G` to $`H`,
that is $`f(z) = c \cdot g(e(z)) \cdot c^{-1}` for all $`z`, then the range of $`f` is the conjugate
of the range of $`g` by $`c`.

## Main results

* {forward}`MonoidHom.range_eq_map_conj`: the range of $`f` is the image of the range of $`g` under
  conjugation by $`c`.
-/

public section

namespace MonoidHom

/-- If $`f(z) = c \cdot g(e(z)) \cdot c^{-1}` for a surjective homomorphism {lean}`e`, then the
range of {lean}`f` is the conjugate of the range of {lean}`g` by {lean}`c`. -/
theorem range_eq_map_conj {G H K : Type*} [Group G] [Group H] [Group K] (f : G →* K)
    (g : H →* K) (e : G →* H) (he : Function.Surjective e) (c : K)
    (h : ∀ z, f z = c * g (e z) * c⁻¹) :
    f.range = g.range.map (MulAut.conj c).toMonoidHom := by
  have hf : f = ((MulAut.conj c).toMonoidHom.comp g).comp e := by
    ext z
    simp [h]
  rw [hf, MonoidHom.range_comp, MonoidHom.range_eq_top.2 he, ← MonoidHom.range_eq_map,
    MonoidHom.range_comp]

end MonoidHom
