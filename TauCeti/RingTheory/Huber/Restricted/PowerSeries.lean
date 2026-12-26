/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Data.Finsupp.Encodable
import TauCeti.Topology.LiftTendstoCofinite
import TauCeti.RingTheory.Huber.Bounded
import TauCeti.Topology.Algebra.Module.Submodule
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted Power Series

This file defines restricted power series $`A\langle T_1, \ldots, T_k\rangle`, following Wedhorn's
_Adic Spaces_, where the convergent/restricted power series ring is (5.6.1) in §5.6.

## Main definitions

* {forward (full := TauCeti.Huber.IsRestricted)}`IsRestricted`: A power series is *restricted* if
  its coefficients converge to $`0` along the cofinite filter on multi-indices. The coefficients are
  asked only for a $`0` and a topology, so the same predicate serves ring and module coefficients.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubring)}`restrictedMvPowerSeriesSubring`:
  The subring of restricted power series in $`k`
  variables over $`A`, denoted $`A\langle T_1, \ldots, T_k\rangle`.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodule)}`restrictedMvPowerSeriesSubmodule`:
  the $`A`-submodule of restricted power series with
  coefficients in a topological $`A`-module $`M`, denoted $`M\langle T_1, \ldots, T_k\rangle`. This
  is the object Wedhorn's Remark 8.29 compares with
  $`M \otimes_{A} A\langle T_1, \ldots, T_k\rangle`. It _is_ Mathlib's
  {name}`Filter.zeroAtFilterSubmodule` at the cofinite filter, under the Huber-theoretic name.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubringVal)}`restrictedMvPowerSeriesSubringVal`:
  the inclusion of $`A\langle T_1, \ldots, T_k\rangle` into
  {forward_lean}`MvPowerSeries (Fin k) A` as an $`A`-algebra map.
  $`A\langle T\rangle` is a {name}`Subring` carrying an {forward_lean}`Algebra A` instance rather
  than a {name}`Subalgebra`, so {name}`Subalgebra.val` does not apply.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodule.instAddCommGroup)}`restrictedMvPowerSeriesSubmodule.instAddCommGroup`:
  restricted module series have additive inverses whenever their coefficients do and negation is
  continuous, even over semiring scalars.
* {forward (full := TauCeti.Huber.isRestricted_of_hasFiniteSupport)}`isRestricted_of_hasFiniteSupport`:
  the introduction rule at module coefficients — finitely many nonzero coefficients suffice.
* {forward (full := TauCeti.Huber.isRestricted_pi_iff)}`isRestricted_pi_iff`: restrictedness of a
  series with coefficients in a product is componentwise.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubringLinearEquiv)}`restrictedMvPowerSeriesSubringLinearEquiv`:
  at $`M = A` the subring and the submodule of restricted series are $`A`-linearly isomorphic.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap)}`restrictedMvPowerSeriesSubmoduleMap`:
  $`M \mapsto M\langle T_1, \ldots, T_k\rangle` is functorial in zero-continuous $`A`-linear maps,
  with {forward (full := TauCeti.Huber.IsRestricted.map)}`IsRestricted.map` at the predicate level
  and the two functor laws.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_surjective)}`restrictedMvPowerSeriesSubmoduleMap_surjective`:
  that functor preserves *open* surjections out of a module with a countable neighbourhood basis at
  $`0` — the lifted coefficients can then be chosen to still tend to $`0`, which lifting them one at
  a time does not give. This is what lets Wedhorn's Remark 8.29 descend from a presentation.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff)}`restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff`
  and
  {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_injective)}`restrictedMvPowerSeriesSubmoduleMap_injective`:
  the kernel of the induced map is detected coefficientwise, so the functor preserves injectivity.
  Together with
  {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_surjective)}`restrictedMvPowerSeriesSubmoduleMap_surjective`
  these are the exactness inputs Remark 8.29 needs at the two ends.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_range_eq_ker)}`restrictedMvPowerSeriesSubmoduleMap_range_eq_ker`:
  and the input it needs *in the middle* — for $`\operatorname{range} u = \ker p` with $`u`
  open onto its image, the induced row is exact at $`N\langle T_1, \ldots, T_k\rangle`.
  With the two above, Remark 8.29's row is exact everywhere.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodule_ext)}`restrictedMvPowerSeriesSubmodule_ext`:
  coefficientwise agreement is equality in $`M\langle T_1, \ldots, T_k\rangle` — the elimination
  rule {name}`MvPowerSeries.ext` cannot supply at module coefficients.
* {forward (full := TauCeti.Huber.coeff_coe_smul_restrictedMvPowerSeriesSubring)}`coeff_coe_smul_restrictedMvPowerSeriesSubring`:
  the scalar action on $`A\langle T_1, \ldots, T_k\rangle` is coefficientwise multiplication — the
  subring's action is {name}`Algebra.smul_def`, not pointwise.
* {forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodulePiEquiv)}`restrictedMvPowerSeriesSubmodulePiEquiv`:
  that criterion as an $`A`-linear equivalence,
  $`(\prod_i M_i)\langle T_1, \ldots, T_k\rangle \simeq \prod_i M_i\langle T_1, \ldots, T_k\rangle`.

## Provenance

This module is a port of AINTLIB's
[projects/AdicSpaces/Adic spaces/RestrictedPowerSeries.lean][AINTLIB-RPS],
a prior formalisation of this material. The declarations fall into groups according to how much
of each is AINTLIB's.

*AINTLIB's in definition, statement and proof.*
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubring)}`restrictedMvPowerSeriesSubring`,
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubring.instAlgebra)}`restrictedMvPowerSeriesSubring.instAlgebra`,
{forward (full := TauCeti.Huber.IsRestricted.finite_coeff_notMem)}`IsRestricted.finite_coeff_notMem`,
the private helpers {forward (full := TauCeti.Huber.finite_shift_bad_set)}`finite_shift_bad_set` and
{forward (full := TauCeti.Huber.coeff_mul_mem_of_forall_mem)}`coeff_mul_mem_of_forall_mem`, and
{forward (full := TauCeti.Huber.IsRestricted.mul)}`IsRestricted.mul` — the convolution argument this
file exists for. That convolution argument is AINTLIB's; what differs here is three call sites
renamed to {forward (full := TauCeti.Huber.isRestricted_iff_coeff)}`isRestricted_iff_coeff`, and the
choice of absorbing neighbourhood, which now comes from Mathlib's
{name}`exists_mem_nhds_zero_mul_subset` on the left and {name}`TauCeti.Huber.isBounded_finite` on
the right, in place of AINTLIB's inline $`A^{mop}` transport.

*AINTLIB's in statement, with proofs rewritten here.* Five:
{forward (full := TauCeti.Huber.isRestricted_zero)}`isRestricted_zero`,
{forward (full := TauCeti.Huber.IsRestricted.add)}`IsRestricted.add` and
{forward (full := TauCeti.Huber.IsRestricted.neg)}`IsRestricted.neg`, which now delegate to
Mathlib's {name}`Filter.ZeroAtFilter` API instead of reproving convergence; and
{forward (full := TauCeti.Huber.isRestricted_one)}`isRestricted_one` and
{forward (full := TauCeti.Huber.isRestricted_algebraMap)}`isRestricted_algebraMap`, which were
near-identical {name}`tendsto_nhds`/{name (full := Filter.mem_cofinite)}`mem_cofinite` arguments and
are now special cases of
{forward (full := TauCeti.Huber.isRestricted_of_hasFiniteSupport)}`isRestricted_of_hasFiniteSupport`.
{forward (full := TauCeti.Huber.IsRestricted)}`IsRestricted` itself is AINTLIB's statement at weaker
coefficient binders — {lean}`[Zero]` and a topology, where the original asked for a semiring.

*Original here.* {forward (full := TauCeti.Huber.isRestricted_monomial)}`isRestricted_monomial`,
{forward (full := TauCeti.Huber.isRestricted_of_hasFiniteSupport)}`isRestricted_of_hasFiniteSupport`,
{forward (full := TauCeti.Huber.IsRestricted.smul)}`IsRestricted.smul`,
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodule)}`restrictedMvPowerSeriesSubmodule`,
{forward (full := TauCeti.Huber.mem_restrictedMvPowerSeriesSubmodule)}`mem_restrictedMvPowerSeriesSubmodule`,
{forward (full := TauCeti.Huber.isRestricted_pi_iff)}`isRestricted_pi_iff`,
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodulePiEquiv)}`restrictedMvPowerSeriesSubmodulePiEquiv`
and
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubringLinearEquiv)}`restrictedMvPowerSeriesSubringLinearEquiv`,
each with its computation lemmas, together with
{forward (full := TauCeti.Huber.IsRestricted.map)}`IsRestricted.map`,
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap)}`restrictedMvPowerSeriesSubmoduleMap`
with its laws,
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_surjective)}`restrictedMvPowerSeriesSubmoduleMap_surjective`,
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff)}`restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff`
and
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_injective)}`restrictedMvPowerSeriesSubmoduleMap_injective`,
and
{forward (full := TauCeti.Huber.coeff_coe_smul_restrictedMvPowerSeriesSubring)}`coeff_coe_smul_restrictedMvPowerSeriesSubring`.

*None of those has an AINTLIB counterpart*, for three different reasons.

{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_surjective)}`restrictedMvPowerSeriesSubmoduleMap_surjective`
has none for the same reason as the rest of the induced-map material: AINTLIB states restricted
series over a coefficient _ring_ only, so it has no induced map at module coefficients and a
fortiori no surjectivity statement about one. Wedhorn Remark 8.29 is credited for the mathematics;
the lifting construction it delegates to ({name}`TauCeti.exists_lift_tendsto_cofinite_nhds`) is
original here too.
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff)}`restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff`
and
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_injective)}`restrictedMvPowerSeriesSubmoduleMap_injective`
are the same statement at the other end of the exactness, and have no counterpart there for the same
reason.

The two product statements —
{forward (full := TauCeti.Huber.isRestricted_pi_iff)}`isRestricted_pi_iff` and
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodulePiEquiv)}`restrictedMvPowerSeriesSubmodulePiEquiv`
— have none because the source states restrictedness only for a single coefficient module and never
for a product, so neither the criterion nor the equivalence packaging it appears there. Of those
two, {forward (full := TauCeti.Huber.isRestricted_pi_iff)}`isRestricted_pi_iff`'s content is
Mathlib's {name}`tendsto_pi_nhds`, so what is original in it is the statement rather than the
argument, while the equivalence is original in both.

{forward (full := TauCeti.Huber.IsRestricted.map)}`IsRestricted.map`,
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap)}`restrictedMvPowerSeriesSubmoduleMap`
and its laws have none because the source states restricted series only over a coefficient _ring_:
there is no module argument there to be functorial in, so no map to credit. The general filter
content of {forward (full := TauCeti.Huber.IsRestricted.map)}`IsRestricted.map` is
{name}`Filter.ZeroAtFilter.comp`, which this repo supplies.

{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubringLinearEquiv)}`restrictedMvPowerSeriesSubringLinearEquiv`
has none because the source never introduces the submodule at all, so the subring is the only object
it has to identify. The same holds of
{forward (full := TauCeti.Huber.coeff_coe_smul_restrictedMvPowerSeriesSubring)}`coeff_coe_smul_restrictedMvPowerSeriesSubring`,
which computes an action the source never states.

*AINTLIB's mathematics, generalised in statement and rebuilt on this file's API.*
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmoduleMap_range_eq_ker)}`restrictedMvPowerSeriesSubmoduleMap_range_eq_ker`
is AINTLIB's [muMap\_middle\_exact][AINTLIB-TA-1855] (TateAlgebra.lean, line 1855), Wedhorn's own
middle-exactness step, and the argument is that one: corestrict $`u` to its image, lift the
coefficients of a series killed by $`p` along the corestriction, compose back. Three things differ.
The source fixes the row to $`A^n \to A^m \to M` and carries Wedhorn's bundle —
{name}`CompleteSpace`, {name (scope := "TauCeti.RingTheory.Huber.Basic")}`TauCeti.Huber.IsTateRing`
and {name (scope := "Mathlib.RingTheory.Noetherian.Defs")}`IsNoetherianRing` instances on $`A` — so
as to _derive_ strictness of $`u` from its own
[wedhorn\_6\_18\_open\_onto\_image][AINTLIB-WBT-1437]; the row here is between arbitrary
topological modules with strictness hypothesised, so none of that bundle appears. The source works
at ring coefficients through its own [restrictedModule][AINTLIB-RM-57] and lifts with
[restrictedModule\_map\_surjective][AINTLIB-RM-155]; both come from this file's
module-coefficient functor here. And the continuity of the action on $`\operatorname{range} u`,
which the source establishes inline, is Mathlib's {name}`ContinuousConstSMul` instance on
subobjects.

The name {forward (full := TauCeti.Huber.isRestricted_iff)}`isRestricted_iff` needs care: the port
introduced it for the {name}`MvPowerSeries.coeff`-form unfolding lemma, which is now
{forward (full := TauCeti.Huber.isRestricted_iff_coeff)}`isRestricted_iff_coeff`. The statement the
name carries here — unfolding through {name}`Filter.ZeroAtFilter` at coefficients asking only for a
$`0` and a topology — is new.

That originality claim holds against AINTLIB's other development of this material too, not only
[RestrictedPowerSeries.lean][AINTLIB-RPS]. AINTLIB's [TateAlgebra.lean][AINTLIB-TA],
[TateAlgebraTopology.lean][AINTLIB-TAT] and
[TateAlgebraWedhorn.lean][AINTLIB-TAW] build [TateAlgebra][AINTLIB-TA-76] of $`A` for a _ring_ $`A`
({name}`CommRing`, {name}`TopologicalSpace` and {name}`NonarchimedeanRing` instances on $`A`)
throughout; their {name}`Submodule`
occurrences are ideals of that ring viewed as submodules, not coefficients in a module. There is no
$`M\langle X\rangle` there, so restricted series with coefficients in a topological module have no
AINTLIB counterpart to credit.

The port additionally moves the declarations into the TauCeti.Huber namespace, opts into the Lean
module system with the definition bodies unexposed — hence the added
{forward (full := TauCeti.Huber.isRestricted_iff_coeff)}`isRestricted_iff_coeff`,
{forward (full := TauCeti.Huber.mem_restrictedMvPowerSeriesSubring)}`mem_restrictedMvPowerSeriesSubring`
and
{forward (full := TauCeti.Huber.coe_algebraMap_restrictedMvPowerSeriesSubring)}`coe_algebraMap_restrictedMvPowerSeriesSubring`
— tracks the Mathlib rename of {name}`Set.mem_setOf_eq` to {name}`Set.mem_ofPred_eq`, renames the
predicate from AINTLIB's [IsRestrictedAdic][AINTLIB-RPS-68] (nothing here is adic), and drops
hypotheses that the individual proofs never used.

This is _not_ Mathlib's
{name (scope := "Mathlib.RingTheory.MvPowerSeries.Restricted")}`MvPowerSeries.IsRestricted`
which is stated over a normed ring and relative to a polyradius $`c : \sigma \to \mathbb{R}`,
asking that $`\lVert \operatorname{coeff}_t(f) \rVert \cdot \prod_i c_i^{t_i}` tend to $`0` along
the cofinite filter. The two conditions agree over a normed ring at $`c = 1`, but
neither is more general: Mathlib's varies the radius, while
{forward (full := TauCeti.Huber.IsRestricted)}`IsRestricted` here needs no norm — indeed no
multiplication, asking the coefficients for nothing beyond a $`0` and a topology. It is the
norm-free form that Huber theory requires: Huber ring topologies are defined using an ideal of
definition and need not be induced by a norm. The nonarchimedean hypothesis enters only for closure
under multiplication, and hence for the subring but not for the submodule.

## Implementation notes

The restricted power series ring is defined as a subring of {forward_lean}`MvPowerSeries (Fin k) A`
(the formal power series ring), cut out by the condition that coefficients tend to $`0`.
This is the canonical concrete definition. $`M\langle T_1, \ldots, T_k\rangle` is cut out of
{forward_lean}`MvPowerSeries (Fin k) M` by the same condition, as an $`A`-submodule.

*{forward (full := TauCeti.Huber.IsRestricted)}`IsRestricted` is Mathlib's
{name}`Filter.ZeroAtFilter` at the cofinite filter*, applied to the coefficient function — see
{forward (full := TauCeti.Huber.isRestricted_iff)}`isRestricted_iff`, which is {name}`Iff.rfl`. The
closure lemmas delegate to {name (full := Filter.zero_zeroAtFilter)}`zero_zeroAtFilter` and
{name (full := Filter.ZeroAtFilter.add)}`ZeroAtFilter.add`,
{name (full := Filter.ZeroAtFilter.neg)}`ZeroAtFilter.neg` and
{name (full := Filter.ZeroAtFilter.smul)}`ZeroAtFilter.smul`, and
{forward (full := TauCeti.Huber.restrictedMvPowerSeriesSubmodule)}`restrictedMvPowerSeriesSubmodule`
_is_ {name}`Filter.zeroAtFilterSubmodule` at that filter rather than a reconstruction of it. The
Huber-specific names are kept because $`M\langle T_1, \ldots, T_k\rangle` is the object Huber theory
works with, but no closure property is proved here that Mathlib already has.

{forward (full := TauCeti.Huber.isRestricted_iff)}`isRestricted_iff` unfolds the predicate through
{name}`Filter.ZeroAtFilter`, which is the form the delegations use and what module coefficients
admit; {forward (full := TauCeti.Huber.isRestricted_iff_coeff)}`isRestricted_iff_coeff` unfolds it
through {name}`MvPowerSeries.coeff`, the accessor to prefer wherever the coefficients form a
semiring. The two agree definitionally, because {name}`MvPowerSeries.coeff` is projection.

{forward (full := TauCeti.Huber.isRestricted_of_hasFiniteSupport)}`isRestricted_of_hasFiniteSupport`
delegates separately, through {name}`tendsto_cofinite_pure_iff`, and
{forward (full := TauCeti.Huber.isRestricted_one)}`isRestricted_one` and
{forward (full := TauCeti.Huber.isRestricted_algebraMap)}`isRestricted_algebraMap` are its special
cases at $`1` and at a constant.

The closure of the restricted power series under multiplication (convolution) requires
that $`A` is a topological ring. The proof that the convolution of two sequences tending
to $`0` also tends to $`0` uses the nonarchimedean property to ensure that
arbitrary finite sums of elements in an open additive subgroup remain in the subgroup.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], (5.6.1) in §5.6, and Remark 8.29.
* [AINTLIB](https://github.com/CBirkbeck/AINTLIB), branch [dev/adic-spaces][AINTLIB-dev],
  [projects/AdicSpaces/Adic spaces/RestrictedPowerSeries.lean][AINTLIB-dev-RPS] and, at commit
  [37bbdaeb9][AINTLIB-37bbdae], [projects/AdicSpaces/Adic spaces/TateAlgebra.lean][AINTLIB-TA].

[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[AINTLIB-RPS]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/RestrictedPowerSeries.lean
[AINTLIB-TAT]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/TateAlgebraTopology.lean
[AINTLIB-TAW]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/TateAlgebraWedhorn.lean
[AINTLIB-TA]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/TateAlgebra.lean
[AINTLIB-TA-76]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/TateAlgebra.lean#L76
[AINTLIB-TA-1855]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/TateAlgebra.lean#L1855
[AINTLIB-WBT-1437]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/WedhornBanachTheorem.lean#L1437
[AINTLIB-RM-57]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/RestrictedModule.lean#L57
[AINTLIB-RM-155]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/RestrictedModule.lean#L155
[AINTLIB-RPS-68]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/RestrictedPowerSeries.lean#L68
[AINTLIB-dev]: https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces
[AINTLIB-dev-RPS]: https://github.com/CBirkbeck/AINTLIB/blob/dev/adic-spaces/projects/AdicSpaces/Adic%20spaces/RestrictedPowerSeries.lean
-/

public section

open Filter

universe u

namespace TauCeti.Huber

/-! # Restricted power series -/

/-- An element {lean}`f` of the multivariate power series ring $`M[[X_1, \ldots, X_k]]` is
*restricted* if its coefficients converge to $`0` along the cofinite filter on multi-indices. That
is, for every open neighborhood $`U` of $`0` in {lean}`M`, all but finitely many coefficients of
{lean}`f` lie in $`U`. This is the defining property of elements of
$`M\langle T_1, \ldots, T_k\rangle`, and of $`A\langle T_1, \ldots, T_k\rangle` in the case of ring
coefficients.

The coefficients need carry no algebraic structure beyond a distinguished $`0`: the condition is
about a family of points converging in {lean}`M`. Stronger binders appear below wherever the
_statement_ names an operation, because that is where Mathlib's {name}`MvPowerSeries` instances put
the floor — $`f + g` needs {lean}`[AddMonoid M]` and $`c \cdot f` needs an $`R`-module structure on
$`M` for the expression to be well-formed at all, not because the convergence argument needs them.
The module coefficients used for $`M\langle X\rangle` are not a semiring, which is why the predicate
itself must not ask for one.

See Wedhorn, (5.6.1) and §6.7. -/
def IsRestricted {k : ℕ} {M : Type*} [Zero M] [TopologicalSpace M]
    (f : MvPowerSeries (Fin k) M) : Prop :=
  Tendsto (fun s : Fin k →₀ ℕ => (f : (Fin k →₀ ℕ) → M) s) cofinite (nhds 0)

/-- *{name}`IsRestricted` is {name}`Filter.ZeroAtFilter` at the cofinite filter*, on the coefficient
function. Mathlib's predicate is the general notion — a function tending to $`0` along a filter —
and restrictedness is its instance at {name}`cofinite`. The body is not exposed, so this is how a
consumer at module coefficients recovers the defining condition. -/
theorem isRestricted_iff {k : ℕ} {M : Type*} [Zero M] [TopologicalSpace M]
    {f : MvPowerSeries (Fin k) M} :
    IsRestricted f ↔ Filter.ZeroAtFilter cofinite (f : (Fin k →₀ ℕ) → M) := (Iff.rfl)

/-- Unfolding lemma for {name}`TauCeti.Huber.IsRestricted` over a semiring, through
{name}`MvPowerSeries.coeff`. The body is not exposed, so this is how consumers recover the defining
convergence condition where the coefficients form a semiring. -/
theorem isRestricted_iff_coeff {k : ℕ} {A : Type*} [Semiring A] [TopologicalSpace A]
    {f : MvPowerSeries (Fin k) A} :
    IsRestricted f ↔
      Tendsto (fun s : Fin k →₀ ℕ => MvPowerSeries.coeff s f) cofinite (nhds 0) := (Iff.rfl)

/-- A series with coefficients in a product is restricted exactly when each of its components is. No
finiteness of {lean}`ι` is needed: the product topology is the topology of pointwise convergence, so
the criterion holds for an arbitrary product.

The two sides are *equivalent, not identical* — unlike {name}`isRestricted_iff_coeff` and
{forward}`mem_restrictedMvPowerSeriesSubmodule`, whose {lean}`(Iff.rfl)` proofs mark a genuine
defeq, this one is not a definitional unfolding.

Deliberately *not* {attr}`@[simp]`: the right-hand side is a componentwise form that no other lemma
in this file can act on, so tagging it would rewrite {name}`IsRestricted` goals at product
coefficients into a dead end for anything beyond the lemmas that already close them. -/
theorem isRestricted_pi_iff {k : ℕ} {ι : Type*} {M : ι → Type*} [∀ i, Zero (M i)]
    [∀ i, TopologicalSpace (M i)] {f : MvPowerSeries (Fin k) (∀ i, M i)} :
    IsRestricted f ↔ ∀ i, IsRestricted
      (show MvPowerSeries (Fin k) (M i) from fun s ↦ (f : (Fin k →₀ ℕ) → ∀ i, M i) s i) :=
  -- The content is Mathlib's `tendsto_pi_nhds`, which rests on `nhds_pi` — a proved lemma, not
  -- `rfl`, which is why the equivalence above is not a definitional one. It typechecks against
  -- this statement through three defeqs, none of them unfolded by a rewrite: `IsRestricted`'s
  -- unexposed body is the `Tendsto … cofinite (nhds 0)` of `isRestricted_iff_coeff`;
  -- `MvPowerSeries (Fin k) M` is `(Fin k →₀ ℕ) → M`, which is why the `show` ascription above is
  -- needed to state the component series at all; and the `0` of the product is the pointwise `0`,
  -- so `nhds 0` on either side is the same filter.
  tendsto_pi_nhds

/-- $`0` is restricted: its coefficients are constantly $`0`. -/
@[simp]
theorem isRestricted_zero (k : ℕ) (M : Type*) [Zero M] [TopologicalSpace M] :
    IsRestricted (0 : MvPowerSeries (Fin k) M) :=
  -- `(0 : MvPowerSeries (Fin k) M)` *is* the `Pi` zero: the instance is `inferInstanceAs`, so no
  -- coercion step is needed and none is available — Mathlib states no such lemma at `[Zero M]`.
  zero_zeroAtFilter _

/-- *A series with finite support is restricted.*

A sufficient condition, and the convenient introduction rule at module coefficients, where the
closure lemmas only combine existing members. {forward}`isRestricted_monomial` is its case at a
single index, and {forward}`isRestricted_one` and {forward}`isRestricted_algebraMap` follow from
that. -/
theorem isRestricted_of_hasFiniteSupport {k : ℕ} {M : Type*} [Zero M] [TopologicalSpace M]
    {f : MvPowerSeries (Fin k) M}
    (hf : Function.HasFiniteSupport (f : (Fin k →₀ ℕ) → M)) : IsRestricted f :=
  (tendsto_cofinite_pure_iff.mpr hf).mono_right (pure_le_nhds 0)

/-- *A monomial is restricted*: its support is contained in $`\{n\}`, and is empty when $`a = 0`.

The constant series are the case $`n = 0`: {forward}`isRestricted_one` and
{forward}`isRestricted_algebraMap` follow from $`\operatorname{monomial}(0, 1)` and
$`\operatorname{monomial}(0, a)`. Unlike {forward}`isRestricted_algebraMap` this needs no
commutativity, so it also covers {lean}`(MvPowerSeries.C a : MvPowerSeries (Fin k) A)` over a
noncommutative semiring. -/
@[simp]
theorem isRestricted_monomial {k : ℕ} {A : Type*} [Semiring A] [TopologicalSpace A]
    (n : Fin k →₀ ℕ) (a : A) : IsRestricted (MvPowerSeries.monomial n a) :=
  isRestricted_of_hasFiniteSupport <| (Set.finite_singleton n).subset fun s hs ↦ by
    have h : MvPowerSeries.coeff s (MvPowerSeries.monomial n a) ≠ 0 := by
      rwa [MvPowerSeries.coeff_apply]
    exact Set.mem_singleton_iff.mpr (MvPowerSeries.eq_of_coeff_monomial_ne_zero h)

/-- $`1` is restricted: every coefficient but the $`0`-th vanishes. -/
@[simp]
theorem isRestricted_one (k : ℕ) (A : Type*) [Semiring A] [TopologicalSpace A] :
    IsRestricted (1 : MvPowerSeries (Fin k) A) := by
  simpa using isRestricted_monomial (0 : Fin k →₀ ℕ) (1 : A)

/-- A sum of restricted series is restricted. -/
theorem IsRestricted.add {k : ℕ} {M : Type*} [AddMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f g : MvPowerSeries (Fin k) M}
    (hf : IsRestricted f) (hg : IsRestricted g) : IsRestricted (f + g) :=
  -- `(f + g)`'s coefficient function is the pointwise sum by definition: `MvPowerSeries`'
  -- `AddMonoid` instance is `inferInstanceAs` of the `Pi` one, so this is `rfl` and not a step.
  (isRestricted_iff.mp hf).add (isRestricted_iff.mp hg)

/-- The negation of a restricted series is restricted. -/
theorem IsRestricted.neg {k : ℕ} {M : Type*} [AddGroup M] [TopologicalSpace M]
    [ContinuousNeg M] {f : MvPowerSeries (Fin k) M}
    (hf : IsRestricted f) : IsRestricted (-f) :=
  -- As in `IsRestricted.add`: the `AddGroup` instance is the `Pi` one, so negation is pointwise
  -- by definition.
  (isRestricted_iff.mp hf).neg

/-- Scaling a restricted series by a constant leaves it restricted.

{lean}`R` need not be the coefficients' own ring: any semiring acting on {lean}`M` will do, and what
the scaling asks beyond that module structure is continuity of each $`c \cdot \cdot` in the vector
variable, which is {name}`ContinuousConstSMul`. Stated so that consumers holding
{name}`IsRestricted` can use it directly, as they can {name}`IsRestricted.add` and
{name}`IsRestricted.neg`. -/
theorem IsRestricted.smul {k : ℕ} {R M : Type*} [Semiring R] [AddCommMonoid M]
    [TopologicalSpace M] [Module R M] [ContinuousConstSMul R M] {f : MvPowerSeries (Fin k) M}
    (hf : IsRestricted f) (c : R) : IsRestricted (c • f) :=
  -- As in `IsRestricted.add`: the `Module` instance is the `Pi` one, so the scalar action is
  -- pointwise by definition.
  (isRestricted_iff.mp hf).smul c

/-- A zero-preserving map that is continuous *at $`0`* pushes restricted series forward:
$`\varphi \circ f` is restricted whenever {lean}`f` is. Restrictedness is convergence of the
coefficients to $`0` along {name}`cofinite`, so only the behaviour of {lean}`φ` at $`0` is involved;
global continuity is not needed.

{forward}`restrictedMvPowerSeriesSubmoduleMap` takes the same hypothesis, and not the stronger one,
because they do *not* coincide here: continuity at $`0` upgrades to global continuity for a linear
map only when the topology is translation-invariant, and these modules carry {name}`ContinuousAdd`
rather than {name}`IsTopologicalAddGroup`. A caller holding {lean}`Continuous φ` passes
{name}`Continuous.continuousAt` applied to its continuity hypothesis hφ.

The {tactic}`show` fixes the elaboration of the coefficient function as a {name}`MvPowerSeries`:
that type is a plain {lit}`def` for {lean}`(Fin k →₀ ℕ) → N`, so without the ascription the lambda
elaborates at the bare function type and {name}`IsRestricted` does not apply to it. -/
theorem IsRestricted.map {k : ℕ} {M N : Type*} [Zero M] [TopologicalSpace M] [Zero N]
    [TopologicalSpace N] {φ : M → N} (hφ : ContinuousAt φ 0) (h0 : φ 0 = 0)
    {f : MvPowerSeries (Fin k) M} (hf : IsRestricted f) :
    IsRestricted (show MvPowerSeries (Fin k) N from fun s ↦ φ ((f : (Fin k →₀ ℕ) → M) s)) :=
  isRestricted_iff.mpr (Filter.ZeroAtFilter.comp (isRestricted_iff.mp hf) hφ h0)

/-- Restrictedness, restated: for every open additive subgroup {lean}`W`, all but finitely many
coefficients lie in {lean}`W`. This is the form the convolution argument actually consumes. -/
theorem IsRestricted.finite_coeff_notMem {k : ℕ} {A : Type*} [Ring A]
    [TopologicalSpace A] {f : MvPowerSeries (Fin k) A} (hf : IsRestricted f)
    (W : OpenAddSubgroup A) : {s | MvPowerSeries.coeff s f ∉ (W : Set A)}.Finite := by
  have := (tendsto_nhds.mp (isRestricted_iff_coeff.mp hf)) _ W.isOpen
    (SetLike.mem_coe.mpr W.zero_mem)
  rwa [Filter.mem_cofinite] at this

/-- The "bad" indices contributed by one side of a coefficient convolution form a finite set: for
each $`a` in a finite {lean}`S`, only finitely many $`n` have $`c (n - a) \notin T`, and
$`n \mapsto n - a` is injective on $`\{n \mid a \le n\}`. Both halves of
{forward}`IsRestricted.mul`'s bad set have this shape, with the roles of the two series swapped. -/
private theorem finite_shift_bad_set {k : ℕ} {A : Type*}
    (S : Finset (Fin k →₀ ℕ)) (T : Set A) (c : (Fin k →₀ ℕ) → A)
    (hcT : {s | c s ∉ T}.Finite) : {n | ∃ a ∈ S, a ≤ n ∧ c (n - a) ∉ T}.Finite := by
  apply Set.Finite.subset (S.finite_toSet.biUnion (fun a _ => hcT.image (· + a)))
  intro n ⟨a, ha, han, hng⟩
  simp only [Set.mem_iUnion, Set.mem_image, Finset.mem_coe]
  exact ⟨a, ha, n - a, hng, tsub_add_cancel_of_le han⟩

/-- Each term of the coefficient convolution lands in {lean}`V`. The trichotomy is on where the two
factors sit relative to {lean}`W`: if either is outside {lean}`W` then the _other_ is in {lean}`T`
by the bad-set hypotheses, and {lean}`hT_left` / {lean}`hT_right` apply; if both are inside
{lean}`W` then {lean}`hWV` does. -/
private theorem coeff_mul_mem_of_forall_mem {k : ℕ} {A : Type*} [Ring A] [TopologicalSpace A]
    {f g : MvPowerSeries (Fin k) A} (V W : OpenAddSubgroup A) (T : Set A)
    (hWV : ∀ x ∈ (W : Set A), ∀ y ∈ (W : Set A), x * y ∈ (V : Set A))
    (hT_left : ∀ a, MvPowerSeries.coeff a f ∉ (W : Set A) →
      ∀ y ∈ T, MvPowerSeries.coeff a f * y ∈ (V : Set A))
    (hT_right : ∀ b, MvPowerSeries.coeff b g ∉ (W : Set A) →
      ∀ x ∈ T, x * MvPowerSeries.coeff b g ∈ (V : Set A))
    (n : Fin k →₀ ℕ)
    (hnB1 : ∀ a, MvPowerSeries.coeff a f ∉ (W : Set A) → a ≤ n →
      MvPowerSeries.coeff (n - a) g ∈ T)
    (hnB2 : ∀ b, MvPowerSeries.coeff b g ∉ (W : Set A) → b ≤ n →
      MvPowerSeries.coeff (n - b) f ∈ T) :
    MvPowerSeries.coeff n (f * g) ∈ (V : Set A) := by
  classical
  rw [SetLike.mem_coe]
  rw [MvPowerSeries.coeff_mul]
  apply V.toAddSubgroup.sum_mem
  intro ⟨a, b⟩ hab
  rw [Finset.mem_antidiagonal] at hab
  by_cases haS : MvPowerSeries.coeff a f ∉ (W : Set A)
  · have hab_le : a ≤ n := hab ▸ le_add_right le_rfl
    have hb_eq : b = n - a := by rw [← hab]; exact (add_tsub_cancel_left a b).symm
    have hgT_b : MvPowerSeries.coeff b g ∈ T := by rw [hb_eq]; exact hnB1 a haS hab_le
    exact SetLike.mem_coe.mp (hT_left a haS _ hgT_b)
  · by_cases hbS : MvPowerSeries.coeff b g ∉ (W : Set A)
    · have hb_le : b ≤ n := hab ▸ le_add_left le_rfl
      have ha_eq : a = n - b := by rw [← hab]; exact (add_tsub_cancel_right a b).symm
      have hfT_a : MvPowerSeries.coeff a f ∈ T := by rw [ha_eq]; exact hnB2 b hbS hb_le
      exact SetLike.mem_coe.mp (hT_right b hbS _ hfT_a)
    · exact SetLike.mem_coe.mp (hWV _ (not_not.mp haS) _ (not_not.mp hbS))


/-- A product of restricted series is restricted. This is the only field of
{forward}`restrictedMvPowerSeriesSubring` that needs {lean}`A` nonarchimedean: the coefficient
convolution is a finite sum, and it is nonarchimedeanness that keeps such a sum inside an open
subgroup. -/
theorem IsRestricted.mul {k : ℕ} {A : Type*} [Ring A] [TopologicalSpace A]
    [NonarchimedeanRing A] {f g : MvPowerSeries (Fin k) A}
    (hf : IsRestricted f) (hg : IsRestricted g) : IsRestricted (f * g) := by
  classical
  rw [isRestricted_iff_coeff]
  rw [tendsto_nhds]
  intro U hU h0U
  rw [Filter.mem_cofinite]
  obtain ⟨V, hVU⟩ := NonarchimedeanAddGroup.is_nonarchimedean U (hU.mem_nhds h0U)
  obtain ⟨W, hWV⟩ := NonarchimedeanRing.mul_subset V
  set Sf := {s | MvPowerSeries.coeff s f ∉ (W : Set A)}
  set Sg := {s | MvPowerSeries.coeff s g ∉ (W : Set A)}
  have hSf : Sf.Finite := hf.finite_coeff_notMem W
  have hSg : Sg.Finite := hg.finite_coeff_notMem W
  -- One neighbourhood of `0` absorbing the finitely many large coefficients of both factors:
  -- `f`'s on the left, from Mathlib, and `g`'s on the right, from `isBounded_finite`.
  have hVnhds : (V : Set A) ∈ nhds (0 : A) := V.isOpen.mem_nhds V.zero_mem
  obtain ⟨T₁, hT₁mem, hT₁⟩ := exists_mem_nhds_zero_mul_subset
    (hSf.image fun a => MvPowerSeries.coeff a f).isCompact hVnhds
  have hBg := isBounded_finite (hSg.image fun b => MvPowerSeries.coeff b g)
  obtain ⟨T₂, hT₂mem, hT₂⟩ := isBounded_iff.mp hBg _ hVnhds
  set T := T₁ ∩ T₂
  have hT_nhds : T ∈ nhds (0 : A) := Filter.inter_mem hT₁mem hT₂mem
  have hgT : {s | MvPowerSeries.coeff s g ∉ T}.Finite :=
    (Filter.mem_cofinite.mp (isRestricted_iff_coeff.mp hg hT_nhds)).subset (fun s hs => hs)
  have hfT : {s | MvPowerSeries.coeff s f ∉ T}.Finite :=
    (Filter.mem_cofinite.mp (isRestricted_iff_coeff.mp hf hT_nhds)).subset (fun s hs => hs)
  set B := {n | ∃ a ∈ hSf.toFinset, a ≤ n ∧ MvPowerSeries.coeff (n - a) g ∉ T} ∪
           {n | ∃ b ∈ hSg.toFinset, b ≤ n ∧ MvPowerSeries.coeff (n - b) f ∉ T}
  have hB_finite : B.Finite :=
    (finite_shift_bad_set _ _ _ hgT).union (finite_shift_bad_set _ _ _ hfT)
  apply hB_finite.subset
  intro n hn
  simp only [Set.mem_compl_iff, Set.mem_preimage] at hn
  by_contra hnB
  apply hn; clear hn
  simp only [B, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hnB
  obtain ⟨hnB1, hnB2⟩ := hnB
  exact hVU (coeff_mul_mem_of_forall_mem V W T
    (fun x hx y hy => hWV ⟨x, hx, y, hy, rfl⟩)
    (fun a ha y hy => hT₁ (Set.mul_mem_mul (Set.mem_image_of_mem _ ha) hy.1))
    (fun b hb x hx => hT₂ (Set.mul_mem_mul hx.2 (Set.mem_image_of_mem _ hb)))
    n
    (fun a ha han => not_not.mp (hnB1 a (hSf.mem_toFinset.mpr ha) han))
    (fun b hb hbn => not_not.mp (hnB2 b (hSg.mem_toFinset.mpr hb) hbn)))

/-- The set of restricted power series forms a subring of {lean}`MvPowerSeries (Fin k) A`.

The closure under multiplication (convolution of tendsto-0 coefficient sequences)
requires that {lean}`A` is a nonarchimedean topological ring (so that finite sums of elements in an
open additive subgroup remain in the subgroup). This is the canonical definition of
$`A\langle T_1, \ldots, T_k\rangle` (Wedhorn, (5.6.1)/§5.6). -/
def restrictedMvPowerSeriesSubring (k : ℕ) (A : Type*) [Ring A] [TopologicalSpace A]
    [NonarchimedeanRing A] : Subring (MvPowerSeries (Fin k) A) where
  carrier := {f | IsRestricted f}
  zero_mem' := isRestricted_zero k A
  one_mem' := isRestricted_one k A
  add_mem' := IsRestricted.add
  neg_mem' := IsRestricted.neg
  mul_mem' := IsRestricted.mul

/-- Membership in $`A\langle T_1, \ldots, T_k\rangle` is restrictedness. -/
@[simp]
theorem mem_restrictedMvPowerSeriesSubring {k : ℕ} {A : Type*} [Ring A] [TopologicalSpace A]
    [NonarchimedeanRing A] {f : MvPowerSeries (Fin k) A} :
    f ∈ restrictedMvPowerSeriesSubring k A ↔ IsRestricted f := (Iff.rfl)

/-- The variable $`X_i` of $`A\langle X_1, \ldots, X_k\rangle`, as an element of the restricted
subring. -/
noncomputable def restrictedX {k : ℕ} {A : Type*} [Ring A] [TopologicalSpace A]
    [NonarchimedeanRing A] (i : Fin k) : restrictedMvPowerSeriesSubring k A :=
  ⟨MvPowerSeries.X i, mem_restrictedMvPowerSeriesSubring.mpr <| by
    rw [MvPowerSeries.X_def]
    exact isRestricted_monomial _ _⟩

/-- {lean}`(restrictedX i : restrictedMvPowerSeriesSubring k A)` is the power series $`X_i`
underneath. -/
@[simp]
theorem coe_restrictedX {k : ℕ} {A : Type*} [Ring A] [TopologicalSpace A] [NonarchimedeanRing A]
    (i : Fin k) :
    ((restrictedX i : restrictedMvPowerSeriesSubring k A) : MvPowerSeries (Fin k) A) =
      MvPowerSeries.X i := (rfl)

/-! # Algebra instance -/

/-- Constant power series are restricted: the {name}`algebraMap` image of any $`a : A` has
coefficient {lean}`a` at multi-index $`0` and $`0` elsewhere, so it trivially tends to $`0`. -/
@[simp]
theorem isRestricted_algebraMap {k : ℕ} {A : Type*} [CommSemiring A]
    [TopologicalSpace A] (a : A) :
    IsRestricted (algebraMap A (MvPowerSeries (Fin k) A) a) := by
  rw [MvPowerSeries.algebraMap_apply, ← MvPowerSeries.monomial_zero_eq_C_apply]
  exact isRestricted_monomial 0 a

/-- The restricted power series subring inherits an {lean}`A`-algebra structure from the
{name}`MvPowerSeries` algebra instance, since constant power series are restricted. -/
noncomputable instance restrictedMvPowerSeriesSubring.instAlgebra (k : ℕ) (A : Type*)
    [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] :
    Algebra A (restrictedMvPowerSeriesSubring k A) :=
  RingHom.toAlgebra
    { toFun := fun a => ⟨algebraMap A (MvPowerSeries (Fin k) A) a,
        mem_restrictedMvPowerSeriesSubring.mpr (isRestricted_algebraMap a)⟩
      map_one' := by ext; simp only [map_one, OneMemClass.coe_one]
      map_mul' := by intros; ext; simp only [map_mul, Subring.coe_mul]
      map_zero' := by ext; simp only [map_zero, ZeroMemClass.coe_zero]
      map_add' := by intros; ext; simp only [map_add, Subring.coe_add] }

/-- The algebra structure on $`A\langle T_1, \ldots, T_k\rangle` is the one inherited from
{name}`MvPowerSeries`: a constant is sent to the constant power series. This characterises the
instance, whose body is not exposed. -/
@[simp]
theorem coe_algebraMap_restrictedMvPowerSeriesSubring {k : ℕ} {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] (a : A) :
    ((algebraMap A (restrictedMvPowerSeriesSubring k A) a :
        restrictedMvPowerSeriesSubring k A) : MvPowerSeries (Fin k) A) =
      algebraMap A (MvPowerSeries (Fin k) A) a := (rfl)

/-- The inclusion $`A\langle T_1, \ldots, T_k\rangle \to` {lean}`MvPowerSeries (Fin k) A` as an
{lean}`A`-algebra map. $`A\langle T\rangle` is a {name}`Subring` carrying an {lean}`Algebra A`
instance rather than a {name}`Subalgebra`, so {name}`Subalgebra.val` does not apply. -/
noncomputable def restrictedMvPowerSeriesSubringVal {k : ℕ} {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] :
    restrictedMvPowerSeriesSubring k A →ₐ[A] MvPowerSeries (Fin k) A :=
  { (restrictedMvPowerSeriesSubring k A).subtype with
    commutes' := fun a ↦ by simp [coe_algebraMap_restrictedMvPowerSeriesSubring] }

/-- {name}`restrictedMvPowerSeriesSubringVal` is the underlying series. Its body is not exposed, so
this is how a consumer computes with it. -/
@[simp]
theorem restrictedMvPowerSeriesSubringVal_apply {k : ℕ} {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] (f : restrictedMvPowerSeriesSubring k A) :
    restrictedMvPowerSeriesSubringVal f = (f : MvPowerSeries (Fin k) A) := (rfl)

/-! # Module coefficients -/

/-- $`M\langle T_1, \ldots, T_k\rangle`: the restricted power series with coefficients in a
topological {lean}`A`-module {lean}`M`, as an {lean}`A`-submodule of $`M[[T_1, \ldots, T_k]]`.

This is the module-coefficient counterpart of {name}`restrictedMvPowerSeriesSubring`, and it is what
Wedhorn's Remark 8.29 compares with $`M \otimes_{A} A\langle T_1, \ldots, T_k\rangle`. No
multiplication is involved, so {lean}`M` needs no ring structure and the nonarchimedean hypothesis
that {name}`restrictedMvPowerSeriesSubring` carries is absent here: closure under the scalar action
follows from continuity of each $`a \cdot \cdot` alone. -/
def restrictedMvPowerSeriesSubmodule (k : ℕ) (A M : Type*) [Semiring A] [AddCommMonoid M]
    [TopologicalSpace M] [Module A M] [ContinuousAdd M] [ContinuousConstSMul A M] :
    Submodule A (MvPowerSeries (Fin k) M) :=
  Filter.zeroAtFilterSubmodule A (Filter.cofinite : Filter (Fin k →₀ ℕ))

/-- Membership in $`M\langle T_1, \ldots, T_k\rangle` is restrictedness. -/
@[simp]
theorem mem_restrictedMvPowerSeriesSubmodule {k : ℕ} {A M : Type*} [Semiring A] [AddCommMonoid M]
    [TopologicalSpace M] [Module A M] [ContinuousAdd M] [ContinuousConstSMul A M]
    {f : MvPowerSeries (Fin k) M} :
    f ∈ restrictedMvPowerSeriesSubmodule k A M ↔ IsRestricted f := (Iff.rfl)

/-- Restricted series with additive-group coefficients and continuous negation have additive
inverses even over semiring scalars. The usual submodule instance takes precedence when the
scalars form a ring. -/
instance (priority := 100) restrictedMvPowerSeriesSubmodule.instAddCommGroup
    (k : ℕ) (A M : Type*) [Semiring A] [AddCommGroup M] [TopologicalSpace M]
    [Module A M] [ContinuousAdd M] [ContinuousNeg M] [ContinuousConstSMul A M] :
    AddCommGroup (restrictedMvPowerSeriesSubmodule k A M) :=
  -- Reuse the submodule's additive submonoid directly so the group operations also match
  -- the native ring-scalar instance at typeclass-search transparency.
  AddSubgroupClass.toAddCommGroup
    ({ (restrictedMvPowerSeriesSubmodule k A M).toAddSubmonoid with
        neg_mem' := fun hf ↦ mem_restrictedMvPowerSeriesSubmodule.mpr
          (mem_restrictedMvPowerSeriesSubmodule.mp hf).neg } :
      AddSubgroup (MvPowerSeries (Fin k) M))

/-- Negation of a restricted series is coefficientwise negation. -/
@[simp]
theorem coe_neg_restrictedMvPowerSeriesSubmodule {k : ℕ} {A M : Type*} [Semiring A]
    [AddCommGroup M] [TopologicalSpace M] [Module A M] [ContinuousAdd M] [ContinuousNeg M]
    [ContinuousConstSMul A M] (f : restrictedMvPowerSeriesSubmodule k A M) :
    ((-f : restrictedMvPowerSeriesSubmodule k A M) : MvPowerSeries (Fin k) M) =
      -(f : MvPowerSeries (Fin k) M) := (rfl)

/-- Subtraction of restricted series is coefficientwise subtraction. -/
@[simp]
theorem coe_sub_restrictedMvPowerSeriesSubmodule {k : ℕ} {A M : Type*} [Semiring A]
    [AddCommGroup M] [TopologicalSpace M] [Module A M] [ContinuousAdd M] [ContinuousNeg M]
    [ContinuousConstSMul A M] (f g : restrictedMvPowerSeriesSubmodule k A M) :
    ((f - g : restrictedMvPowerSeriesSubmodule k A M) : MvPowerSeries (Fin k) M) =
      (f : MvPowerSeries (Fin k) M) - (g : MvPowerSeries (Fin k) M) := (rfl)

/-- *Coefficientwise extensionality* for $`M\langle T_1, \ldots, T_k\rangle`. Mathlib's
{name}`MvPowerSeries.ext` is stated in a {name}`Semiring` section, so it does not apply at module
coefficients; without this a consumer has to reach for {name}`Subtype.ext` applied to a
{name}`funext` argument and cross the {name}`MvPowerSeries`-is-a-{lit}`def` gap by hand. -/
@[ext]
theorem restrictedMvPowerSeriesSubmodule_ext {k : ℕ} {A M : Type*} [Semiring A] [AddCommMonoid M]
    [TopologicalSpace M] [Module A M] [ContinuousAdd M] [ContinuousConstSMul A M]
    {f g : restrictedMvPowerSeriesSubmodule k A M}
    (h : ∀ s, ((f : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) s =
      ((g : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) s) : f = g :=
  Subtype.ext (funext h)

/-- The monomial $`m T^s` with coefficient $`m \in M`, as an {lean}`A`-linear map
$`M \to M\langle T_1, \ldots, T_k\rangle`. -/
noncomputable def restrictedMvPowerSeriesSubmoduleMonomial {k : ℕ} {A M : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] (s : Fin k →₀ ℕ) :
    M →ₗ[A] restrictedMvPowerSeriesSubmodule k A M :=
  (LinearMap.single A (fun _ : Fin k →₀ ℕ ↦ M) s).codRestrict _ fun _ ↦
    mem_restrictedMvPowerSeriesSubmodule.mpr <| isRestricted_of_hasFiniteSupport <|
      (Set.finite_singleton s).subset Pi.support_single_subset

/-- The coefficients of the monomial $`m T^s`: {lean}`m` at {lean}`s` and $`0` elsewhere. -/
@[simp]
theorem coeff_restrictedMvPowerSeriesSubmoduleMonomial {k : ℕ} {A M : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] (s : Fin k →₀ ℕ) (m : M) (t : Fin k →₀ ℕ) :
    (((restrictedMvPowerSeriesSubmoduleMonomial (A := A) s m :
        restrictedMvPowerSeriesSubmodule k A M) : MvPowerSeries (Fin k) M) :
      (Fin k →₀ ℕ) → M) t = (Pi.single s m : (Fin k →₀ ℕ) → M) t := (rfl)

/-- *$`M \mapsto M\langle T_1, \ldots, T_k\rangle` is functorial*: an {lean}`A`-linear map
continuous *at $`0`* induces one on restricted series, coefficientwise. Only continuity at $`0` is
used — see {name}`IsRestricted.map`. -/
noncomputable def restrictedMvPowerSeriesSubmoduleMap {k : ℕ} {A M N : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] [AddCommMonoid N] [TopologicalSpace N] [Module A N]
    [ContinuousAdd N] [ContinuousConstSMul A N] (φ : M →ₗ[A] N) (hφ : ContinuousAt φ 0) :
    restrictedMvPowerSeriesSubmodule k A M →ₗ[A] restrictedMvPowerSeriesSubmodule k A N :=
  (φ.compLeft (Fin k →₀ ℕ)).restrict fun _ hf ↦
    mem_restrictedMvPowerSeriesSubmodule.mpr
      ((mem_restrictedMvPowerSeriesSubmodule.mp hf).map hφ (map_zero φ))

/-- {name}`restrictedMvPowerSeriesSubmoduleMap` is {lean}`φ` coefficientwise. Its body is not
exposed, so this is how a consumer computes with it. -/
@[simp]
theorem coeff_restrictedMvPowerSeriesSubmoduleMap {k : ℕ} {A M N : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] [AddCommMonoid N] [TopologicalSpace N] [Module A N]
    [ContinuousAdd N] [ContinuousConstSMul A N] (φ : M →ₗ[A] N) (hφ : ContinuousAt φ 0)
    (f : restrictedMvPowerSeriesSubmodule k A M) (s : Fin k →₀ ℕ) :
    (((restrictedMvPowerSeriesSubmoduleMap (k := k) φ hφ f :
        restrictedMvPowerSeriesSubmodule k A N) : MvPowerSeries (Fin k) N) :
      (Fin k →₀ ℕ) → N) s = φ (((f : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) s) := (rfl)

/-- The map induced on restricted series by a linear map {lean}`φ` sends $`m T^s` to
$`\varphi(m) T^s`. -/
@[simp]
theorem restrictedMvPowerSeriesSubmoduleMap_monomial {k : ℕ} {A M N : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] [AddCommMonoid N] [TopologicalSpace N] [Module A N]
    [ContinuousAdd N] [ContinuousConstSMul A N] (φ : M →ₗ[A] N) (hφ : ContinuousAt φ 0)
    (s : Fin k →₀ ℕ) (m : M) :
    restrictedMvPowerSeriesSubmoduleMap φ hφ (restrictedMvPowerSeriesSubmoduleMonomial s m) =
      restrictedMvPowerSeriesSubmoduleMonomial s (φ m) := by
  ext t
  by_cases ht : t = s <;> simp [ht]

/-- The identity induces the identity. -/
@[simp]
theorem restrictedMvPowerSeriesSubmoduleMap_id {k : ℕ} {A M : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] :
    restrictedMvPowerSeriesSubmoduleMap (k := k) (LinearMap.id (R := A) (M := M))
      continuousAt_id = LinearMap.id :=
  LinearMap.ext fun _ ↦ restrictedMvPowerSeriesSubmodule_ext fun _ ↦ by
    simp [coeff_restrictedMvPowerSeriesSubmoduleMap]

/-- The induced maps compose. -/
@[simp]
theorem restrictedMvPowerSeriesSubmoduleMap_comp {k : ℕ} {A M N P : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] [AddCommMonoid N] [TopologicalSpace N] [Module A N]
    [ContinuousAdd N] [ContinuousConstSMul A N] [AddCommMonoid P] [TopologicalSpace P]
    [Module A P] [ContinuousAdd P] [ContinuousConstSMul A P]
    (ψ : N →ₗ[A] P) (hψ : ContinuousAt ψ 0) (φ : M →ₗ[A] N) (hφ : ContinuousAt φ 0) :
    (restrictedMvPowerSeriesSubmoduleMap ψ hψ).comp
        (restrictedMvPowerSeriesSubmoduleMap (k := k) φ hφ) =
      restrictedMvPowerSeriesSubmoduleMap (ψ.comp φ) (hψ.comp_of_eq hφ (map_zero φ)) :=
  LinearMap.ext fun _ ↦ restrictedMvPowerSeriesSubmodule_ext fun _ ↦ by
    simp [coeff_restrictedMvPowerSeriesSubmoduleMap]

/-- *A strict surjection stays surjective on restricted series.* If {lean}`φ` is a surjective
{lean}`A`-linear map which is continuous at $`0` and carries the neighbourhoods of $`0` onto
neighbourhoods of $`0`, and {lean}`M` has a countable neighbourhood basis at $`0`, then every
restricted series with coefficients in {lean}`N` is the image of one with coefficients in {lean}`M`.

Countability of $`\mathcal{N} (0 : M)` is what supplies the antitone basis the lifted coefficients
are drawn from, so it is a genuine restriction on {lean}`M` and not bookkeeping.

Surjectivity coefficientwise is immediate from surjectivity of {lean}`φ`; what is not, and what
openness supplies, is that the chosen preimages can be made to _converge_. Lifting each coefficient
independently can leave the lifts spread out even though the original coefficients tend to $`0`, in
which case the lift is a power series but not a restricted one. See
{name}`TauCeti.exists_lift_tendsto_cofinite_nhds`, where the choice is made.

This is the step Wedhorn's Remark 8.29 needs in order to descend from a presentation: applied to a
presentation $`A^m \twoheadrightarrow M`, together with the finite free case, it is what makes the
comparison map for a finitely generated {lean}`M` surjective.

The hypothesis is the filter inequality the proof actually consumes rather than {lean}`IsOpenMap φ`,
which is strictly stronger here: these modules carry {name}`ContinuousAdd` rather than
{name}`IsTopologicalAddGroup`, so without translation invariance global openness does not follow
from openness at $`0`. A caller holding {lean}`IsOpenMap φ` — over a Tate ring, from
{name (scope := "TauCeti.RingTheory.Huber.OpenMapping")}`LinearMap.isOpenMap_of_isTateRing` — passes
{name}`IsOpenMap.nhds_le` of that hypothesis hopen at $`0`, transported along {name}`map_zero` for
{lean}`φ`. -/
theorem restrictedMvPowerSeriesSubmoduleMap_surjective {k : ℕ} {A M N : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] [(nhds (0 : M)).IsCountablyGenerated]
    [AddCommMonoid N] [TopologicalSpace N] [Module A N] [ContinuousAdd N]
    [ContinuousConstSMul A N] (φ : M →ₗ[A] N) (hφ : ContinuousAt φ 0)
    (hsurj : Function.Surjective φ)
    (hopen : nhds (0 : N) ≤ Filter.map φ (nhds (0 : M))) :
    Function.Surjective (restrictedMvPowerSeriesSubmoduleMap (k := k) φ hφ) := by
  intro g
  obtain ⟨f, hfg, hf⟩ := TauCeti.exists_lift_tendsto_cofinite_nhds φ hopen
    (fun s ↦ ((g : MvPowerSeries (Fin k) N) : (Fin k →₀ ℕ) → N) s) (fun _ ↦ hsurj _)
    (isRestricted_iff.mp (mem_restrictedMvPowerSeriesSubmodule.mp g.property))
  -- `MvPowerSeries (Fin k) M` is a plain `def` for `(Fin k →₀ ℕ) → M`, and the lift `f` is produced
  -- at the bare function type. The `show` is what makes it elaborate as a series so that
  -- `IsRestricted` applies — the file's standing idiom, documented at `IsRestricted.map`.
  refine ⟨⟨show MvPowerSeries (Fin k) M from f,
      mem_restrictedMvPowerSeriesSubmodule.mpr (isRestricted_iff.mpr hf)⟩,
    restrictedMvPowerSeriesSubmodule_ext fun s ↦ ?_⟩
  rw [coeff_restrictedMvPowerSeriesSubmoduleMap]
  exact hfg s

/-- *The kernel is coefficientwise*: a restricted series is killed by {lean}`φ` exactly when every
one of its coefficients is.

Stated as $`\ldots = 0` rather than as membership in {name}`LinearMap.ker`, because
{name}`LinearMap.mem_ker` is itself a {tactic}`simp` lemma: it rewrites the membership away first,
so a {name}`mem_ker` phrasing could not be {attr}`@[simp]` — the two chain together, and
$`f \in \ker \ldots` still reduces coefficientwise. -/
@[simp]
theorem restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff {k : ℕ} {A M N : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] [AddCommMonoid N] [TopologicalSpace N] [Module A N]
    [ContinuousAdd N] [ContinuousConstSMul A N] (φ : M →ₗ[A] N) (hφ : ContinuousAt φ 0)
    {f : restrictedMvPowerSeriesSubmodule k A M} :
    restrictedMvPowerSeriesSubmoduleMap (k := k) φ hφ f = 0 ↔
      ∀ s, φ (((f : MvPowerSeries (Fin k) M) : (Fin k →₀ ℕ) → M) s) = 0 := by
  constructor
  · intro h s
    rw [← coeff_restrictedMvPowerSeriesSubmoduleMap φ hφ f s, h]
    rfl
  · intro h
    ext s
    rw [coeff_restrictedMvPowerSeriesSubmoduleMap]
    exact h s

/-- *$`M \mapsto M\langle T_1, \ldots, T_k\rangle` preserves injectivity.* -/
theorem restrictedMvPowerSeriesSubmoduleMap_injective {k : ℕ} {A M N : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M]
    [ContinuousConstSMul A M] [AddCommMonoid N] [TopologicalSpace N] [Module A N]
    [ContinuousAdd N] [ContinuousConstSMul A N] (φ : M →ₗ[A] N) (hφ : ContinuousAt φ 0)
    (hinj : Function.Injective φ) :
    Function.Injective (restrictedMvPowerSeriesSubmoduleMap (k := k) φ hφ) := fun f g h ↦
  restrictedMvPowerSeriesSubmodule_ext fun s ↦ hinj <| by
    rw [← coeff_restrictedMvPowerSeriesSubmoduleMap φ hφ f s,
      ← coeff_restrictedMvPowerSeriesSubmoduleMap φ hφ g s, h]

/-- *$`M \mapsto M\langle T_1, \ldots, T_k\rangle` is exact in the middle.* For {lean}`A`-linear
maps {lean}`u : M →ₗ[A] N` and {lean}`p : N →ₗ[A] P`, each continuous at $`0`, with
{lean}`LinearMap.range u = LinearMap.ker p`, the induced row
$`M\langle T_1, \ldots, T_k\rangle \to N\langle T_1, \ldots, T_k\rangle \to P\langle T_1, \ldots, T_k\rangle`
is exact at the middle — provided {lean}`u` is *strict*, carrying the neighbourhoods of $`0` onto
neighbourhoods of $`0` in its image, and {lean}`M` has a countable neighbourhood basis at $`0`.

This is the middle-exactness step of Wedhorn's Remark 8.29: applied to a presentation
$`A^n \to u A^m \to p M \to 0` it makes the restricted-series row exact at
$`A^m\langle T_1, \ldots, T_k\rangle`, which is the input the injective half of that remark runs a
diagram chase against. {name}`restrictedMvPowerSeriesSubmoduleMap_injective` and
{name}`restrictedMvPowerSeriesSubmoduleMap_surjective` are the same statement at the two ends.

Strictness does not follow from continuity and is not derived here. It is Wedhorn's
Proposition 6.18(2) that supplies it in the setting Remark 8.29 is stated in — over a complete
noetherian Tate ring a linear map of finitely generated modules is open onto its image — and that
derivation needs hypotheses this file does not carry. So strictness is taken as a hypothesis, in
the filter-inequality form {name}`restrictedMvPowerSeriesSubmoduleMap_surjective` also takes it: a
caller holding h of type {lean}`IsOpenMap u.rangeRestrict` passes
{name}`IsOpenMap.nhds_le` of h at $`0`, rewritten by {name}`map_zero`.

Only {lean}`u` need be strict. Nothing is asked of {lean}`p` beyond continuity at $`0`, and nothing
at all of {lean}`N` or {lean}`P` beyond what $`N\langle T_1, \ldots, T_k\rangle` and
$`P\langle T_1, \ldots, T_k\rangle` need to exist: exactness at the middle lifts the coefficients of
a series killed by {lean}`p` along {lean}`u`, and the countable basis that lifting consumes is a
property of the source.

Stated as the equality of submodules rather than through Mathlib's
{name (scope := "Mathlib.Algebra.Exact.Basic")}`Function.Exact`, whose file this one does not
import; {name (scope := "Mathlib.Algebra.Exact.Basic")}`LinearMap.exact_iff` converts in either
direction where it is wanted. -/
theorem restrictedMvPowerSeriesSubmoduleMap_range_eq_ker {k : ℕ} {A M N P : Type*} [Semiring A]
    [AddCommMonoid M] [TopologicalSpace M] [Module A M] [ContinuousAdd M] [ContinuousConstSMul A M]
    [(nhds (0 : M)).IsCountablyGenerated] [AddCommMonoid N] [TopologicalSpace N] [Module A N]
    [ContinuousAdd N] [ContinuousConstSMul A N] [AddCommMonoid P] [TopologicalSpace P] [Module A P]
    [ContinuousAdd P] [ContinuousConstSMul A P] (u : M →ₗ[A] N) (hu : ContinuousAt u 0)
    (p : N →ₗ[A] P) (hp : ContinuousAt p 0) (hexact : LinearMap.range u = LinearMap.ker p)
    (hstrict : nhds (0 : LinearMap.range u) ≤ Filter.map u.rangeRestrict (nhds 0)) :
    LinearMap.range (restrictedMvPowerSeriesSubmoduleMap (k := k) u hu) =
      LinearMap.ker (restrictedMvPowerSeriesSubmoduleMap (k := k) p hp) := by
  refine le_antisymm ?_ fun c hc ↦ ?_
  · rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker, restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff]
    intro s
    rw [coeff_restrictedMvPowerSeriesSubmoduleMap]
    exact LinearMap.mem_ker.mp (hexact ▸ LinearMap.mem_range_self u _)
  · rw [LinearMap.mem_ker, restrictedMvPowerSeriesSubmoduleMap_eq_zero_iff] at hc
    have hcoef : ∀ s, ((c : MvPowerSeries (Fin k) N) : (Fin k →₀ ℕ) → N) s ∈ LinearMap.range u :=
      fun s ↦ hexact ▸ LinearMap.mem_ker.mpr (hc s)
    -- The coefficients of `c` lie in `range u`, so `c` is a restricted series over `↥(range u)`
    -- — restrictedness transfers because the subspace topology is induced. Lift that series
    -- along the corestriction of `u`, surjective by construction and strict by hypothesis.
    obtain ⟨b, hb⟩ := restrictedMvPowerSeriesSubmoduleMap_surjective (k := k) u.rangeRestrict
      (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hu)
      (LinearMap.surjective_rangeRestrict u) hstrict
      ⟨show MvPowerSeries (Fin k) ↥(LinearMap.range u) from fun s ↦ ⟨_, hcoef s⟩,
        mem_restrictedMvPowerSeriesSubmodule.mpr (isRestricted_iff.mpr
          (tendsto_subtype_rng.mpr (isRestricted_iff.mp c.property)))⟩
    -- `u = (range u).subtype ∘ u.rangeRestrict`, so reading `hb` coefficientwise and forgetting
    -- the membership proof is already the required equality.
    refine ⟨b, restrictedMvPowerSeriesSubmodule_ext fun s ↦ ?_⟩
    rw [coeff_restrictedMvPowerSeriesSubmoduleMap]
    exact congrArg Subtype.val (congrFun (congrArg Subtype.val hb) s)

/-- *$`A\langle T_1, \ldots, T_k\rangle` as a submodule over itself*: at $`M = A` the subring and
the submodule cut out the same series, so they are {lean}`A`-linearly isomorphic.

They are different structures over one carrier — {name}`restrictedMvPowerSeriesSubring` is a
{name}`Subring` carrying an {lean}`Algebra A` instance, {name}`restrictedMvPowerSeriesSubmodule` is
a {lean}`Submodule A` — so the identification is not a coercion. It is what lets a statement about
$`M\langle T\rangle` at $`M = A` meet the tensor-product API, which produces the subring. -/
noncomputable def restrictedMvPowerSeriesSubringLinearEquiv (k : ℕ) (A : Type*) [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] :
    restrictedMvPowerSeriesSubring k A ≃ₗ[A] restrictedMvPowerSeriesSubmodule k A A where
  toFun f := ⟨f.val, mem_restrictedMvPowerSeriesSubmodule.mpr
    (mem_restrictedMvPowerSeriesSubring.mp f.property)⟩
  invFun g := ⟨g.val, mem_restrictedMvPowerSeriesSubring.mpr
    (mem_restrictedMvPowerSeriesSubmodule.mp g.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  -- The subring's scalar action is `Algebra.smul_def`, the submodule's is pointwise; they agree
  -- on the underlying series but not syntactically, so this one field is not `rfl`.
  map_smul' a x := Subtype.ext <| by
    simp only [Algebra.smul_def, Subring.coe_mul, RingHom.id_apply,
      coe_algebraMap_restrictedMvPowerSeriesSubring, SetLike.val_smul]

/-- {name}`restrictedMvPowerSeriesSubringLinearEquiv` is the identity on the underlying series. Its
body is not exposed, so this is how a consumer computes with it. -/
@[simp]
theorem coe_restrictedMvPowerSeriesSubringLinearEquiv {k : ℕ} {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] (f : restrictedMvPowerSeriesSubring k A) :
    ((restrictedMvPowerSeriesSubringLinearEquiv k A f : restrictedMvPowerSeriesSubmodule k A A) :
      MvPowerSeries (Fin k) A) = (f : MvPowerSeries (Fin k) A) := (rfl)

/-- The scalar action on $`A\langle T_1, \ldots, T_k\rangle` is coefficientwise multiplication.

The subring carries an {lean}`Algebra A` instance, so $`a \cdot f` is
{lean}`algebraMap A (restrictedMvPowerSeriesSubring k A) a * f` rather than a pointwise action; this
is the lemma that gets a consumer from one to the other. -/
@[simp]
theorem coeff_coe_smul_restrictedMvPowerSeriesSubring {k : ℕ} {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] (a : A)
    (f : restrictedMvPowerSeriesSubring k A) (s : Fin k →₀ ℕ) :
    (((a • f : restrictedMvPowerSeriesSubring k A) : MvPowerSeries (Fin k) A) :
        (Fin k →₀ ℕ) → A) s =
      a * (((f : MvPowerSeries (Fin k) A) : (Fin k →₀ ℕ) → A) s) := by
  simp only [Algebra.smul_def, Subring.coe_mul, coe_algebraMap_restrictedMvPowerSeriesSubring,
    ← MvPowerSeries.coeff_apply]
  rw [← Algebra.smul_def, MvPowerSeries.coeff_smul]

/-- Its inverse is likewise the identity on the underlying series. -/
@[simp]
theorem coe_restrictedMvPowerSeriesSubringLinearEquiv_symm {k : ℕ} {A : Type*} [CommRing A]
    [TopologicalSpace A] [NonarchimedeanRing A] (g : restrictedMvPowerSeriesSubmodule k A A) :
    (((restrictedMvPowerSeriesSubringLinearEquiv k A).symm g :
      restrictedMvPowerSeriesSubring k A) : MvPowerSeries (Fin k) A) =
      (g : MvPowerSeries (Fin k) A) := (rfl)
/-- *$`\left(\prod_i M(i)\right)\langle T_1, \ldots, T_k\rangle` is
$`\prod_i M(i)\langle T_1, \ldots, T_k\rangle`*: a restricted series valued in a product is the
tuple of its componentwise restricted series, {lean}`A`-linearly.

No finiteness of the index is needed. This is the target half of Wedhorn's Remark 8.29 in the
finite free case, where {lean}`M` is {forward_lean}`Fin n → A`. -/
noncomputable def restrictedMvPowerSeriesSubmodulePiEquiv (k : ℕ) (A : Type*) {ι : Type*}
    (M : ι → Type*) [Semiring A] [∀ i, AddCommMonoid (M i)] [∀ i, TopologicalSpace (M i)]
    [∀ i, Module A (M i)] [∀ i, ContinuousAdd (M i)] [∀ i, ContinuousConstSMul A (M i)] :
    restrictedMvPowerSeriesSubmodule k A (∀ i, M i) ≃ₗ[A]
      ∀ i, restrictedMvPowerSeriesSubmodule k A (M i) where
  toFun f i := ⟨fun s ↦ f.val s i, isRestricted_pi_iff.mp f.property i⟩
  invFun g := ⟨fun s i ↦ (g i).val s, isRestricted_pi_iff.mpr fun i ↦ (g i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- {name}`restrictedMvPowerSeriesSubmodulePiEquiv` reads off the {lean}`i`-th component. Its body
is not exposed, so this is how a consumer computes with it. -/
@[simp]
theorem restrictedMvPowerSeriesSubmodulePiEquiv_apply {k : ℕ} {A : Type*} {ι : Type*}
    {M : ι → Type*} [Semiring A] [∀ i, AddCommMonoid (M i)] [∀ i, TopologicalSpace (M i)]
    [∀ i, Module A (M i)] [∀ i, ContinuousAdd (M i)] [∀ i, ContinuousConstSMul A (M i)]
    (f : restrictedMvPowerSeriesSubmodule k A (∀ i, M i)) (i : ι) (s : Fin k →₀ ℕ) :
    ((restrictedMvPowerSeriesSubmodulePiEquiv k A M f i :
      MvPowerSeries (Fin k) (M i)) : (Fin k →₀ ℕ) → M i) s =
      ((f : MvPowerSeries (Fin k) (∀ i, M i)) : (Fin k →₀ ℕ) → ∀ i, M i) s i := (rfl)

/-- The inverse of {name}`restrictedMvPowerSeriesSubmodulePiEquiv` assembles a tuple of restricted
series into one. -/
@[simp]
theorem restrictedMvPowerSeriesSubmodulePiEquiv_symm_apply {k : ℕ} {A : Type*} {ι : Type*}
    {M : ι → Type*} [Semiring A] [∀ i, AddCommMonoid (M i)] [∀ i, TopologicalSpace (M i)]
    [∀ i, Module A (M i)] [∀ i, ContinuousAdd (M i)] [∀ i, ContinuousConstSMul A (M i)]
    (g : ∀ i, restrictedMvPowerSeriesSubmodule k A (M i)) (s : Fin k →₀ ℕ) (i : ι) :
    ((((restrictedMvPowerSeriesSubmodulePiEquiv k A M).symm g :
        restrictedMvPowerSeriesSubmodule k A (∀ i, M i)) :
      MvPowerSeries (Fin k) (∀ i, M i)) : (Fin k →₀ ℕ) → ∀ i, M i) s i =
      ((g i : MvPowerSeries (Fin k) (M i)) : (Fin k →₀ ℕ) → M i) s := (rfl)

end TauCeti.Huber
