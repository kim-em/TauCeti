/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.IntermediateValue
import scripts.DocRoles

set_option doc.verso true

/-!
# Open preconnected sets are open intervals

In a densely ordered conditionally complete linear order without endpoints, such as $`\mathbb{R}`, a
preconnected set is an interval with endpoints $`\operatorname{sInf}(s)` and
$`\operatorname{sSup}(s)` ({name}`IsPreconnected.mem_intervals`). When the set is also open, the
endpoints it contains lie in its interior, so it is an open interval:

* {forward}`IsPreconnected.eq_Ioo_csInf_csSup_of_isOpen`: a nonempty bounded one is
  $`(\operatorname{sInf}(s), \operatorname{sSup}(s))`;
* {forward}`IsPreconnected.eq_Ioi_csInf_of_isOpen`: one bounded below but not above is
  $`(\operatorname{sInf}(s), \infty)`;
* {forward}`IsPreconnected.eq_Iio_csSup_of_isOpen`: one bounded above but not below is
  $`(-\infty, \operatorname{sSup}(s))`.

An unbounded preconnected set is the whole space ({name}`IsPreconnected.eq_univ_of_unbounded`).
-/

public section

open Set

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α] {s : Set α}

/-- A nonempty bounded open preconnected set is the open interval {lean}`(sInf s, sSup s)`. -/
theorem IsPreconnected.eq_Ioo_csInf_csSup_of_isOpen (hs : IsPreconnected s) (ho : IsOpen s)
    (hne : s.Nonempty) (hb : BddBelow s) (ha : BddAbove s) : s = Ioo (sInf s) (sSup s) :=
  ((interior_maximal (subset_Icc_csInf_csSup hb ha) ho).trans_eq interior_Icc).antisymm
    (IsConnected.Ioo_csInf_csSup_subset ⟨hne, hs⟩ hb ha)

omit [NoMaxOrder α] in
/-- An open preconnected set bounded below but not above is the open ray
$`(\operatorname{sInf}(s), \infty)`. -/
theorem IsPreconnected.eq_Ioi_csInf_of_isOpen (hs : IsPreconnected s) (ho : IsOpen s)
    (hb : BddBelow s) (ha : ¬BddAbove s) : s = Ioi (sInf s) :=
  ((interior_maximal (fun _ hx => csInf_le hb hx) ho).trans_eq interior_Ici).antisymm
    (hs.Ioi_csInf_subset hb ha)

omit [NoMinOrder α] in
/-- An open preconnected set bounded above but not below is the open ray
$`(-\infty, \operatorname{sSup}(s))`. -/
theorem IsPreconnected.eq_Iio_csSup_of_isOpen (hs : IsPreconnected s) (ho : IsOpen s)
    (hb : ¬BddBelow s) (ha : BddAbove s) : s = Iio (sSup s) :=
  ((interior_maximal (fun _ hx => le_csSup ha hx) ho).trans_eq interior_Iic).antisymm
    (hs.Iio_csSup_subset hb ha)
