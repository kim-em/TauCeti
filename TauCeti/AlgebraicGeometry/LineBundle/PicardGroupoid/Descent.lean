/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
public import TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid.Pseudofunctor
public import TauCeti.CategoryTheory.Sites.Descent.Core
import scripts.DocRoles

set_option doc.verso true

/-!
# The fpqc and fppf stack of Picard groupoids

This module gives the fpqc and fppf stack instances for
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`picardGroupoidPseudofunctor`. The fpqc instance
follows from the fpqc stack of invertible modules by
{name (full := CategoryTheory.Pseudofunctor.core_isStack)}`Pseudofunctor.core_isStack`; the fppf
instance follows by restriction of the topology. The fibre equivalence
{forward_lean (ns := TauCeti.AlgebraicGeometry)}`picardGroupoidPseudofunctorEquiv` is defined in
{module}`TauCeti.AlgebraicGeometry.LineBundle.PicardGroupoid.Pseudofunctor`.

## References

* The Stacks Project, Proposition 35.5.2 (023T) and Lemma 35.7.6 (05B2).
-/

public section

open CategoryTheory Opposite Bicategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- In the Picard stack, both line bundles and their isomorphisms have fpqc descent. -/
instance picardGroupoidPseudofunctor_isStack_fpqcTopology :
    picardGroupoidPseudofunctor.{u}.IsStack Scheme.fpqcTopology := by
  rw [picardGroupoidPseudofunctor_def]
  infer_instance

/-- Effective descent also holds for fppf covers. -/
instance picardGroupoidPseudofunctor_isStack_fppfTopology :
    picardGroupoidPseudofunctor.{u}.IsStack Scheme.fppfTopology :=
  Pseudofunctor.IsStack.of_le Scheme.fppfTopology_le_fpqcTopology

end TauCeti.AlgebraicGeometry
