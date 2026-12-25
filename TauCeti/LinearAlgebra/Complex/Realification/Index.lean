/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Complex.Realification

set_option doc.verso true

/-!
# Positions of the real and imaginary parts in the interleaved index

Under the interleaved index equivalence {name}`TauCeti.complexRealIndexEquiv`, the real part of the
complex coordinate $`i` sits at position $`2 \cdot i` and its imaginary part at position
$`2 \cdot i + 1`. These forms let statements written with explicit positions
$`\langle 2 \cdot i, \_ \rangle` and $`\langle 2 \cdot i + 1, \_ \rangle` be proved through the
equivalence.
-/

public section

namespace TauCeti

/-- Under {name}`TauCeti.complexRealIndexEquiv`, the real part of the coordinate {lean}`i` sits at
$`2 \cdot i`. -/
theorem complexRealIndexEquiv_apply_zero (n : ℕ) (i : Fin n) :
    complexRealIndexEquiv n (i, 0) = ⟨2 * i, by omega⟩ :=
  Fin.ext (by simp)

/-- Under {name}`TauCeti.complexRealIndexEquiv`, the imaginary part of the coordinate {lean}`i` sits
at $`2 \cdot i + 1`. -/
theorem complexRealIndexEquiv_apply_one (n : ℕ) (i : Fin n) :
    complexRealIndexEquiv n (i, 1) = ⟨2 * i + 1, by omega⟩ :=
  Fin.ext (by simp)

end TauCeti
