/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Cyclic
import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.PowerMap

set_option doc.verso true

/-!
# Regression examples: inverse and power maps on class data

These downstream kernel checks exercise the {attr}`@[expose]`d definitions in
{module}`TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.PowerMap` across module
boundaries on $`\operatorname{cyclicClassData}(4)`:

* $`\operatorname{cyclicClassData}(4)` has non-real classes ({name}`TauCeti.ClassData.invIndex`
  swaps $`1` and $`3`), and a proper square map ($`\operatorname{powIndex}(2)` sends both $`1` and
  $`3` to $`2`);
* $`\operatorname{zpowIndex}(-1)` agrees with {name}`TauCeti.ClassData.invIndex` on
  $`\operatorname{cyclicClassData}(4)`.
-/

namespace TauCeti.Examples

/-- The inverse-class map on `C₄` swaps the two generator classes `1` and `3`. -/
example :
    ((List.finRange (cyclicClassData 4).numClasses).map fun i =>
      ((cyclicClassData 4).invIndex i).val) = [0, 3, 2, 1] := by
  decide

/-- The square map on `C₄` sends both generator classes `1` and `3` to the order-2 class `2`. -/
example :
    ((List.finRange (cyclicClassData 4).numClasses).map fun i =>
      ((cyclicClassData 4).powIndex 2 i).val) = [0, 2, 0, 2] := by
  decide

/-- The `-1`-st integer power map on `C₄` agrees with the inverse-class map in the kernel. -/
example :
    ((List.finRange (cyclicClassData 4).numClasses).map fun i =>
      ((cyclicClassData 4).zpowIndex (-1) i).val) = [0, 3, 2, 1] := by
  decide

end TauCeti.Examples
