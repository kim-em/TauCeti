/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# Fixed points and orbits of larger least period

All points of a periodic orbit have the same least period
({name}`Function.minimalPeriod_apply_iterate`), and the fixed points of $`f` are the points of least
period $`1` ({name}`Function.minimalPeriod_eq_one_iff_isFixedPt`). So a fixed point of $`f` never
lies on the orbit of a point of least period greater than $`1`. Likewise, the orbit of a periodic
point $`y` meets another orbit only if that orbit passes through $`y`.

## Main results

* {forward}`Function.iterate_apply_ne_of_isFixedPt`: no point of the orbit of a point of least
  period $`> 1` is fixed.
* {forward}`Function.setOf_iterate_eq_singleton`: a fixed point $`p` is the only point fixed by
  $`f^k` among points that are $`p` or have least period $`m > k`.
* {forward}`Function.setOf_iterate_eq_singleton_of_orbit`: the same when the points fixed by $`f^m`
  are $`p` and one orbit of least period $`m`.
* {forward}`Function.iterate_apply_ne_iterate_apply_of_mem_periodicPts`: the orbit of a periodic
  point $`y` is disjoint from every orbit that does not pass through $`y`.
-/

public section

namespace Function

variable {α : Type*} {f : α → α} {x p : α}

/-- *A fixed point does not lie on an orbit of least period greater than $`1`.* If {lean}`x` has
least period $`> 1` under {lean}`f` and {lean}`p` is a fixed point of {lean}`f`, then no iterate
$`f^i x` is {lean}`p`. -/
theorem iterate_apply_ne_of_isFixedPt (hx : 1 < minimalPeriod f x) (hp : IsFixedPt f p) (i : ℕ) :
    f^[i] x ≠ p := by
  rintro rfl
  have h := minimalPeriod_eq_one_iff_isFixedPt.2 hp
  rw [minimalPeriod_apply_iterate (minimalPeriod_pos_iff_mem_periodicPts.1 (by omega))] at h
  omega

/-- *The only point fixed by a smaller iterate.* Let $`p \in U` be a fixed point of {lean}`f` and
let every point of {lean}`U` fixed by $`f^m` be {lean}`p` or have least period {lean}`m`. If
$`0 < k < m` and every point of {lean}`U` fixed by $`f^k` is fixed by $`f^m`, then {lean}`p` is the
only point of {lean}`U` fixed by $`f^k`: a point of least period {lean}`m` is not fixed by $`f^k`,
since {lean}`m` does not divide {lean}`k`. -/
theorem setOf_iterate_eq_singleton {U : Set α} {m k : ℕ} (hk : 0 < k) (hkm : k < m)
    (hp : IsFixedPt f p) (hpU : p ∈ U)
    (hU : ∀ z ∈ U, f^[m] z = z → z = p ∨ minimalPeriod f z = m)
    (h : ∀ z ∈ U, f^[k] z = z → f^[m] z = z) :
    {z | z ∈ U ∧ f^[k] z = z} = {p} := by
  refine Set.Subset.antisymm (fun z ⟨hz, hzk⟩ ↦ ?_)
    (Set.singleton_subset_iff.2 ⟨hpU, iterate_fixed hp k⟩)
  exact (hU z hz (h z hz hzk)).resolve_right fun hzm ↦
    not_isPeriodicPt_of_pos_of_lt_minimalPeriod hk.ne' (by omega) hzk

/-- *The only point fixed by a smaller iterate, next to one orbit.* If the points of {lean}`U` fixed
by $`f^m` are a fixed point {lean}`p` and the orbit of a point {lean}`q` of least period {lean}`m`,
and every point of {lean}`U` fixed by $`f^k` is fixed by $`f^m`, for some $`0 < k < m`, then
{lean}`p` is the only point of {lean}`U` fixed by $`f^k`
({name}`Function.setOf_iterate_eq_singleton`): the points of the orbit have least period {lean}`m`.
-/
theorem setOf_iterate_eq_singleton_of_orbit {U : Set α} {m k : ℕ} {q : α} (hk : 0 < k)
    (hkm : k < m) (hp : IsFixedPt f p) (hq : minimalPeriod f q = m)
    (hU : {z | z ∈ U ∧ f^[m] z = z} = insert p (Set.range fun i : Fin m ↦ f^[i] q))
    (h : ∀ z ∈ U, f^[k] z = z → f^[m] z = z) :
    {z | z ∈ U ∧ f^[k] z = z} = {p} := by
  refine setOf_iterate_eq_singleton hk hkm hp ((Set.ext_iff.1 hU p).2 (Set.mem_insert _ _)).1
    (fun z hz hzm ↦ ?_) h
  obtain rfl | ⟨i, rfl⟩ : z = p ∨ z ∈ Set.range fun i : Fin m ↦ f^[i] q :=
    (Set.ext_iff.1 hU z).1 ⟨hz, hzm⟩
  · exact .inl rfl
  · exact .inr ((minimalPeriod_apply_iterate
      (minimalPeriod_pos_iff_mem_periodicPts.1 (by omega)) i).trans hq)

/-- *The orbit of a periodic point meets only the orbits passing through it.* If {lean}`y` is
periodic and no iterate $`f^i x` is {lean}`y`, then no iterate $`f^i x` is a point $`f^j y` of the
orbit of {lean}`y`: otherwise, with $`n` the least period of {lean}`y` and {lean}`j` reduced modulo
$`n`, $`f^{n - j + i} x = f^n y = y`. -/
theorem iterate_apply_ne_iterate_apply_of_mem_periodicPts {y : α} (hy : y ∈ periodicPts f)
    (hxy : ∀ i, f^[i] x ≠ y) (i j : ℕ) : f^[i] x ≠ f^[j] y := fun h ↦ by
  set n := minimalPeriod f y
  have hj : j % n ≤ n := (Nat.mod_lt j (minimalPeriod_pos_of_mem_periodicPts hy)).le
  rw [← iterate_mod_minimalPeriod_eq (x := y)] at h
  refine hxy (n - j % n + i) ?_
  rw [iterate_add_apply, h, ← iterate_add_apply, Nat.sub_add_cancel hj, iterate_minimalPeriod]

end Function
