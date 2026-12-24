/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglySheafy
import TauCeti.RingTheory.Huber.Normed
import TauCeti.RingTheory.Huber.Restricted.Noetherian

set_option doc.verso true

/-!
# Tests for strongly sheafy Huber rings

The field $`\mathbb{Q}_p` and its Tate algebras $`\mathbb{Q}_p\langle X_1, \ldots, X_m\rangle` are
strongly sheafy, being strongly noetherian Tate rings; in particular they are sheafy. Stably sheafy
rings are strongly sheafy.
-/

namespace TauCeti.Huber

variable (p : ℕ) [Fact p.Prime]

/-- _test_field_: the complete nonarchimedean field `ℚ_[p]` is strongly sheafy. -/
example : IsStronglySheafy ℚ_[p] :=
  .of_isStronglyNoetherian

/-- _test_field_, sheafiness: strong sheafiness of `ℚ_[p]` recovers its sheafiness. -/
example : IsSheafyRing ℚ_[p] :=
  IsStronglySheafy.of_isStronglyNoetherian.isSheafyRing

/-- _test_tateAlgebra_: every Tate algebra `ℚ_p⟨X₁, …, Xₘ⟩` is strongly sheafy. -/
example (m : ℕ) : IsStronglySheafy (restrictedMvPowerSeriesCompletion m ℚ_[p]) :=
  (IsStronglySheafy.of_isStronglyNoetherian (A := ℚ_[p])).restrictedMvPowerSeriesCompletion m

/-- _test_of_isStablySheafyRing_: a stably sheafy Huber ring is strongly sheafy. -/
example {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsHuberRing A] (h : IsStablySheafyRing.{0, 0} A) : IsStronglySheafy A :=
  .of_isStablySheafyRing h

end TauCeti.Huber
