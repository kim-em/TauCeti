/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Commuter.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Examples.Rel.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Commuters in the double category of relations

In {name}`TauCeti.RelDbl` every companion of a function $`f` has the graph
$`(x, y) \mapsto (f(x) = y)` as its loose arrow ({name}`TauCeti.RelDbl.companion_loose_eq_graphRel`,
in the module {module}`TauCeti.CategoryTheory.DoubleCategory.Examples.Rel.Basic`). Hence the slide
of a cell $`\alpha : \operatorname{Cell}(R, S, f, g)` along companions compares $`R \odot g_!`,
relating $`x` to $`w` when $`R(x, y)` and $`g(y) = w` for some $`y`, with $`f_! \odot S`, relating
$`x` to $`w` when $`S(f(x), w)`. Since {forward_lean (ns := TauCeti.RelDbl)}`RelDbl` is flat and the
comparison $`R \odot g_! \longrightarrow f_! \odot S` always exists, $`\alpha` is a commuter iff
every $`w` with $`S(f(x), w)` is the image under $`g` of some $`y` with $`R(x, y)`
({forward}`TauCeti.RelDbl.isCommuter_iff`).

## References

* E. Patterson, _Transposing cartesian and other structure in double categories_, Journal of Pure
  and Applied Algebra *230* (2026), no. 4, 108233
  ([arXiv:2404.08835v3](https://arxiv.org/abs/2404.08835v3)), Definition A.6 (arXiv version 3
  numbering).
-/

public section

universe u

namespace TauCeti

open _root_.CategoryTheory PseudoDoubleCategoryStruct
open scoped PseudoDoubleCategoryStruct

namespace RelDbl

/-- A cell {lean}`α : Cell R S f g` of relations is a commuter iff every $`w` with $`S(f(x), w)` is
$`g(y)` for some $`y` with $`R(x, y)`. -/
theorem isCommuter_iff {X Y Z W : RelDbl.{u}} {R : Loose X Y} {S : Loose Z W} {f : X ⟶ Z}
    {g : Y ⟶ W} (α : Cell R S f g) :
    IsCommuter α ↔ ∀ x w, S (f x) w → ∃ y, R x y ∧ g y = w := by
  rw [TauCeti.isCommuter_iff (Companion.choose f) (Companion.choose g) α,
    isIsoCell_iff_nonempty_inv, nonempty_cell_iff, companion_loose_eq_graphRel,
    companion_loose_eq_graphRel]
  simp only [IsIso.inv_id, id_apply, looseComp_apply, graphRel_apply, exists_eq_left']

end RelDbl

end TauCeti
