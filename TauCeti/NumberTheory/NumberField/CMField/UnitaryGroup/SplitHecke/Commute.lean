/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.DisjointPlaces
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.HeckeOperator.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Commutation of the split Hecke operators

Let $`w` be a split finite place of a CM field $`E`, $`\iota_w : \operatorname{GL}_n(E_w) \to G_f`
the embedding into the finite adelic unitary group
({name}`TauCeti.finiteAdelicUnitaryGroup.ofSplitPlace`) and $`T_{w,j}` the Hecke operators
({name}`Representation.splitHeckeOperator`) of a representation $`\rho` of $`G_f`. On vectors $`v`
spherical at $`w`:

* the double coset operators of $`\rho \circ \iota_w` for $`\operatorname{GL}_n(\mathcal{O}_w)`
  commute with each other (Gelfand's trick,
  {name}`Representation.doubleCosetOperator_apply_comm_integralGL`);
* $`T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v` for every split place $`u`. For
  $`u \in \{w, \operatorname{conj}(w)\}` both operators are double coset operators of
  $`\rho \circ \iota_w`, since $`\iota_w` and $`\iota_{\operatorname{conj}(w)}` have the same image
  and $`K_w = K_{\operatorname{conj}(w)}`; for $`u` outside $`\{w, \operatorname{conj}(w)\}` the
  operators commute on all of $`W` ({name}`Representation.commute_splitHeckeOperator_of_disjoint`).

## Main results

* {forward}`Representation.splitSphericalVectors_eq_of_pair_eq`
* {forward}`Representation.doubleCosetOperator_comp_ofSplitPlace_apply`
* {forward}`Representation.doubleCosetOperator_comp_ofSplitPlace_apply_comm`
* {forward}`Representation.exists_splitHeckeOperator_apply_eq_doubleCosetOperator_of_pair_eq`
* {forward}`Representation.splitHeckeOperator_apply_splitHeckeOperator_apply_comm`
* {forward}`Representation.commute_splitHeckeOperatorRestrict`: the operators $`T_{w,j}` restricted
  to the vectors of a level $`K` that contains $`K_w` and is integral at $`w` and
  $`\operatorname{conj}(w)` ({name}`Representation.splitHeckeOperatorRestrict`) commute.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press (1971), §3.2.
* J. Tits, _Reductive groups over local fields_, Proc. Sympos. Pure Math. 33 (1979), 3.3.3.

## Attribution

{forward}`Representation.splitHeckeOperator_apply_splitHeckeOperator_apply_comm` is ported from
the source's lemma New.heckeSplit\_comm in [src/Lib/Weil/Unramified/SplitHecke.lean][SplitHecke] of
leanprover-community/riemann-hypothesis at [bc0e48a9c6][riemannhypothesis-bc0e48a]
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean).

[SplitHecke]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Unramified/SplitHecke.lean
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField HeckeRing.GLn
open TauCeti TauCeti.finiteAdelicUnitaryGroup

namespace Representation

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {w : HeightOneSpectrum (𝓞 E)} (hw : w.conjPlace ≠ w)
  {A W : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W]
  {ρ : Representation A (finiteAdelicUnitaryGroup E (Fin n)) W} {v : W}

/-- The vectors spherical at {lean}`u` and at {lean}`w` agree when
$`\{u, \operatorname{conj}(u)\} = \{w, \operatorname{conj}(w)\}`. -/
theorem splitSphericalVectors_eq_of_pair_eq {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hP : ({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace}) :
    ρ.splitSphericalVectors u hu = ρ.splitSphericalVectors w hw := by
  ext x
  simp only [mem_splitSphericalVectors_iff, sphericalSubgroup_eq, hP]

/-- On vectors spherical at {lean}`w`, the double coset operator $`[K g K]` of
$`\rho \circ \iota_w`, for $`K = \operatorname{GL}_n(\mathcal{O}_w)`, is the double coset operator
$`[K_w \iota_w(g) K_w]` of {lean}`ρ`. -/
theorem doubleCosetOperator_comp_ofSplitPlace_apply (hv : v ∈ ρ.splitSphericalVectors w hw)
    (g : GL (Fin n) (w.adicCompletion E)) :
    doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g v =
      ρ.doubleCosetOperator (sphericalSubgroup E (Fin n) w hw)
        (ofSplitPlace E (Fin n) w hw g) v := by
  have hK : (sphericalSubgroup E (Fin n) w hw).comap (ofSplitPlace E (Fin n) w hw) =
      integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n) :=
    Subgroup.ext fun _ ↦ ofSplitPlace_mem_sphericalSubgroup_iff hw
  have hrange : sphericalSubgroup E (Fin n) w hw ≤ (ofSplitPlace E (Fin n) w hw).range :=
    (sphericalSubgroup_eq hw).trans_le
      (inf_le_right.trans (range_ofSplitPlace_eq_supportedOn hw).ge)
  have hv' : v ∈ weightSpace (ρ.comp (sphericalSubgroup E (Fin n) w hw).subtype) 1 :=
    mem_weightSpace.2 fun k ↦ by simpa using (mem_splitSphericalVectors_iff hw).1 hv k k.property
  rw [← hK]
  exact doubleCosetOperator_comp_apply _ hrange g hv'

/-- *Gelfand's trick at a split place.* On vectors spherical at {lean}`w`, the double coset
operators $`[K g K]` and $`[K g' K]` of $`\rho \circ \iota_w`, for
$`K = \operatorname{GL}_n(\mathcal{O}_w)`, commute. -/
theorem doubleCosetOperator_comp_ofSplitPlace_apply_comm (hv : v ∈ ρ.splitSphericalVectors w hw)
    (g g' : GL (Fin n) (w.adicCompletion E)) :
    doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g
        (doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
          (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g' v) =
      doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g'
        (doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
          (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g v) :=
  doubleCosetOperator_apply_comm_integralGL (w.adicCompletionIntegers E)
    (fun _ hk ↦ (mem_splitSphericalVectors_iff hw).1 hv _
      ((ofSplitPlace_mem_sphericalSubgroup_iff hw).2 hk)) g g'

/-- *$`T_{u,j}` at a place of the pair of {lean}`w`.* If
$`\{u, \operatorname{conj}(u)\} = \{w, \operatorname{conj}(w)\}`, then on vectors spherical at
{lean}`w` the operator $`T_{u,j}` is a double coset operator of $`\rho \circ \iota_w` for
$`\operatorname{GL}_n(\mathcal{O}_w)`: $`K_u = K_w`, and $`\iota_u` has the same image as
$`\iota_w`. -/
theorem exists_splitHeckeOperator_apply_eq_doubleCosetOperator_of_pair_eq
    {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hP : ({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace}) (j : ℕ) :
    ∃ g, ∀ x ∈ ρ.splitSphericalVectors w hw, ρ.splitHeckeOperator u hu j x =
      doubleCosetOperator (ρ.comp (ofSplitPlace E (Fin n) w hw))
        (integralGL (w.adicCompletionIntegers E) (w.adicCompletion E) (Fin n)) g x := by
  have hK : sphericalSubgroup E (Fin n) u hu = sphericalSubgroup E (Fin n) w hw := by
    rw [sphericalSubgroup_eq, sphericalSubgroup_eq, hP]
  obtain ⟨_, π, _, _, hT⟩ := ρ.exists_splitHeckeOperator_eq hu
  obtain ⟨g', hg'⟩ : ofSplitPlace E (Fin n) u hu (minusculeDiag π n j) ∈
      (ofSplitPlace E (Fin n) w hw).range := by
    rw [range_ofSplitPlace_eq_supportedOn hw, ← hP]
    exact ofSplitPlace_mem_supportedOn hu _
  refine ⟨g', fun x hx ↦ ?_⟩
  have hx' : x ∈ ρ.splitSphericalVectors u hu := by
    rwa [splitSphericalVectors_eq_of_pair_eq hw hu hP]
  rw [hT,
    doubleCosetOperator_comp_ofSplitPlace_apply hu hx', hK, ← hg',
    doubleCosetOperator_comp_ofSplitPlace_apply hw hx]

/-- *Commutation of split Hecke operators.* For split places {lean}`w` and {lean}`u` and a vector
{lean}`v` spherical at {lean}`w`, $`T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v`. -/
theorem splitHeckeOperator_apply_splitHeckeOperator_apply_comm {u : HeightOneSpectrum (𝓞 E)}
    (hu : u.conjPlace ≠ u) (hv : v ∈ ρ.splitSphericalVectors w hw) (i j : ℕ) :
    ρ.splitHeckeOperator w hw i (ρ.splitHeckeOperator u hu j v) =
      ρ.splitHeckeOperator u hu j (ρ.splitHeckeOperator w hw i v) := by
  by_cases hwu : u ∈ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E)))
  · -- on vectors spherical at `w`, `T_{u,j}` and `T_{w,i}` are double coset operators of `ρ ∘ ι_w`
    have hP : ({u, u.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) = {w, w.conjPlace} := by
      rcases hwu with rfl | rfl
      · rfl
      · rw [conjPlace_conjPlace, Set.pair_comm]
    obtain ⟨g, hg⟩ :=
      exists_splitHeckeOperator_apply_eq_doubleCosetOperator_of_pair_eq (ρ := ρ) hw hu hP j
    obtain ⟨g', hg'⟩ :=
      exists_splitHeckeOperator_apply_eq_doubleCosetOperator_of_pair_eq (ρ := ρ) hw hw rfl i
    have hsph := splitSphericalVectors_eq_of_pair_eq (ρ := ρ) hw hu hP
    have hvu : v ∈ ρ.splitSphericalVectors u hu := by rwa [hsph]
    have hu_sph : ρ.splitHeckeOperator u hu j v ∈ ρ.splitSphericalVectors w hw := by
      rw [← hsph]
      exact splitHeckeOperator_apply_mem_splitSphericalVectors hu hvu j
    have hw_sph := splitHeckeOperator_apply_mem_splitSphericalVectors hw hv i
    rw [hg' _ hu_sph, hg _ hw_sph, hg v hv, hg' v hv]
    exact doubleCosetOperator_comp_ofSplitPlace_apply_comm hw hv g' g
  · -- `u` and `conj u` both lie outside `{w, conj w}`
    have hwu' : u.conjPlace ∉ ({w, w.conjPlace} : Set (HeightOneSpectrum (𝓞 E))) := by
      rwa [← Set.mem_preimage (f := conjPlace), preimage_conjPlace_pair]
    exact LinearMap.congr_fun (commute_splitHeckeOperator_of_disjoint ρ hw hu
      (Set.disjoint_insert_right.2 ⟨hwu, Set.disjoint_singleton_right.2 hwu'⟩) i j).eq v

variable {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))}

/-- The split Hecke operators at two split places commute on the vectors of a level {lean}`K` that
contains $`K_w` and $`K_u` and is integral at {lean}`w`, $`\operatorname{conj}(w)`, {lean}`u` and
$`\operatorname{conj}(u)`. -/
theorem commute_splitHeckeOperatorRestrict {u : HeightOneSpectrum (𝓞 E)} (hu : u.conjPlace ≠ u)
    (hKw : sphericalSubgroup E (Fin n) w hw ≤ K) (hK : K ≤ integralOn E (Fin n) {w, w.conjPlace})
    (hKu : sphericalSubgroup E (Fin n) u hu ≤ K) (hK' : K ≤ integralOn E (Fin n) {u, u.conjPlace})
    (i j : ℕ) :
    Commute (ρ.splitHeckeOperatorRestrict hw hKw hK i)
      (ρ.splitHeckeOperatorRestrict hu hKu hK' j) :=
  LinearMap.ext fun v ↦ Subtype.ext <| by
    simpa using splitHeckeOperator_apply_splitHeckeOperator_apply_comm hw hu
      (weightSpace_le_splitSphericalVectors_of_sphericalSubgroup_le hw hKw v.property) i j

end Representation
