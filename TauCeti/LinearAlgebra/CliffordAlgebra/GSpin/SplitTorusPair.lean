/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.StandardWeights
public import TauCeti.LinearAlgebra.CliffordAlgebra.GSpin.LowRank
import TauCeti.LinearAlgebra.QuadraticForm.Hyperbolic
import scripts.DocRoles

set_option doc.verso true

/-!
# The split-torus pair of a character of $`\operatorname{GSpin}_2`

For a hyperbolic pair $`e, f` (isotropic vectors with $`\operatorname{polar}(Q, e, f) = 1`), the
torus $`(c, t) \mapsto c u(t)`, $`u(t) = t e f + f e`, of the general spin group
$`\operatorname{GSpin}(Q)` ({name}`CliffordAlgebra.hyperbolicPlaneTorus`) is the product of two
cocharacters: the central cocharacter $`e_0\lor : c \mapsto c`
({name}`CliffordAlgebra.scalarSpecialCliffordGroup`) and $`e_1\lor : t \mapsto u(t)`, whose vector
action is the torus $`\operatorname{diag}(t, t^{-1})` of the pair. On a hyperbolic plane over a
field this torus is all of $`\operatorname{GSpin}_2 \cong \mathbb{G}_m \times \mathbb{G}_m`
({name}`CliffordAlgebra.hyperbolicPlaneSpecialCliffordGroupEquiv`), so a character $`\pi` of
$`\operatorname{GSpin}_2` is determined by the two characters $`\sigma = \pi \circ e_1\lor` and
$`\chi_{\pi} = \pi \circ e_0\lor` of the units:
$`\pi (e_0\lor(x) e_1\lor(y)) = \chi_{\pi}(x) \sigma(y)`. The character $`\chi_{\pi}` is the
restriction of $`\pi` along the central cocharacter.

The _split-torus pair_ of $`\pi` is the unordered pair $`\{\sigma, \sigma^{-1} \chi_{\pi}\}`. These
are the characters $`\pi \circ \lambda` for $`\lambda` running over the weights $`\varepsilon_1` and
$`\varepsilon_0 - \varepsilon_1` of the standard representation of the dual group
$`\operatorname{GSO}_2` ({lean}`TauCeti.gsoStandardWeights 1`), read as cocharacters of the torus:
under the correspondence for split tori they are the eigencharacters of the standard transfer of
$`\pi` to $`\operatorname{GL}_2`. Their product is $`\chi_{\pi}`, the determinant rule
$`\chi_{\pi}^n` for the standard transfer of $`\operatorname{GSpin}_{2n}` at $`n = 1`. Swapping $`e`
and $`f` replaces $`\sigma` by $`\sigma^{-1} \chi_{\pi}`; the pair, being unordered, does not depend
on any choice: over a field, every hyperbolic pair of the plane gives the same pair.

## Main definitions

* {forward}`CliffordAlgebra.hyperbolicPlaneCocharacter`: the cocharacter $`t \mapsto t^m u(t^y 0)`
  of the torus of a hyperbolic plane attached to
  $`(y, m) \in \mathbb{Z}\varepsilon_1 \oplus \mathbb{Z}\varepsilon_0`.
* {forward}`CliffordAlgebra.specialCliffordGroupSplitTorusPair`: the pair
  $`\{\sigma, \sigma^{-1} \chi_{\pi}\}` of a character $`\pi` of $`\operatorname{GSpin}(Q)`.

## Main results

* {forward}`CliffordAlgebra.apply_hyperbolicPlaneTorus`: $`\pi (c u(t)) = \chi_{\pi}(c) \sigma(t)`.
* {forward}`CliffordAlgebra.prod_specialCliffordGroupSplitTorusPair`: the product of the pair is
  $`\chi_{\pi}`.
* {forward}`CliffordAlgebra.specialCliffordGroupSplitTorusPair_eq_map_gsoStandardWeights`: the pair
  consists of the characters $`\pi \circ \lambda` for the standard weights $`\lambda` of
  $`\operatorname{GSO}_2`.
* {forward}`CliffordAlgebra.specialCliffordGroupSplitTorusPair_swap`,
  {forward}`CliffordAlgebra.specialCliffordGroupSplitTorusPair_smul`: the pair does not change when
  the hyperbolic pair is swapped or rescaled.
* {forward}`CliffordAlgebra.specialCliffordGroupSplitTorusPair_eq_of_finrank_eq_two`: on a
  hyperbolic plane over a field, the pair does not depend on the hyperbolic pair.

## References

* Y. Cai, S. Friedberg, E. Kaplan, *Doubling constructions: local and global theory, with an
  application to global functoriality for non-generic cuspidal representations*, Ann. of Math.,
  §1, pp. 6–7, and §3.2.
* M. Asgari, _Local L-functions for split spinor groups_, Canad. J. Math. 54 (2002), §2.
-/

public section

open QuadraticMap

namespace CliffordAlgebra

variable {R M G : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
  {e f : M}

/-- *On the torus of a hyperbolic plane, a homomorphism from $`\operatorname{GSpin}(Q)`* is the
product of its restrictions along the central cocharacter $`c \mapsto c` and the cocharacter
$`t \mapsto u(t) = t e f + f e`: $`\pi (c u(t)) = \pi(c) \pi(u(t))`. -/
theorem apply_hyperbolicPlaneTorus [Monoid G] (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
    (π : specialCliffordGroup Q →* G) (x : Rˣ × Rˣ) :
    π (hyperbolicPlaneTorus Q he hf hef x) =
      π.comp (scalarSpecialCliffordGroup Q) x.1 *
        π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)) x.2 := by
  rw [← hyperbolicPlaneTorus_comp_inl he hf hef]
  conv_lhs => rw [show x = (x.1, 1) * (1, x.2) by simp, map_mul, map_mul]
  rfl

/-! ### Cocharacters of the torus of a hyperbolic plane -/

variable (Q) in
/-- The cocharacter of the torus of a hyperbolic plane attached to $`(y, m)` ∈
{lean}`(Fin 1 → ℤ) × ℤ`, the cocharacter lattice
$`\mathbb{Z}\varepsilon_1 \oplus \mathbb{Z}\varepsilon_0` in which
{lean}`TauCeti.gsoStandardWeights 1` lives: $`t \mapsto t^m u(t^y 0)`, where $`u(t) = t e f + f e`.
The cocharacter $`\varepsilon_0` is the central cocharacter $`t \mapsto t`, and $`\varepsilon_1` is
$`t \mapsto u(t)`. -/
noncomputable def hyperbolicPlaneCocharacter (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (w : (Fin 1 → ℤ) × ℤ) : Rˣ →* specialCliffordGroup Q :=
  (hyperbolicPlaneTorus Q he hf hef).comp ((zpowGroupHom w.2).prod (zpowGroupHom (w.1 0)))

/-- The cocharacter attached to $`(y, m)` is $`t \mapsto t^m u(t^y 0)`. -/
@[simp]
theorem hyperbolicPlaneCocharacter_apply (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1)
    (w : (Fin 1 → ℤ) × ℤ) (t : Rˣ) :
    hyperbolicPlaneCocharacter Q he hf hef w t =
      hyperbolicPlaneTorus Q he hf hef (t ^ w.2, t ^ w.1 0) :=
  (rfl)

/-! ### The split-torus pair -/

variable [CommGroup G]

/-- *The split-torus pair of a character of $`\operatorname{GSpin}_2`.* For a hyperbolic pair
$`e, f` and a character {lean}`π` of $`\operatorname{GSpin}(Q)`, write $`\sigma = \pi \circ e_1\lor`
for its restriction along $`t \mapsto u(t)`, where $`u(t) = t e f + f e`, and
$`\chi_{\pi} = \pi \circ e_0\lor` for its restriction along the central cocharacter $`c \mapsto c`.
The split-torus pair of {lean}`π` is the unordered pair $`\{\sigma, \sigma^{-1} \chi_{\pi}\}` of
characters of the units. -/
noncomputable def specialCliffordGroupSplitTorusPair (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (π : specialCliffordGroup Q →* G) : Multiset (Rˣ →* G) :=
  {π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)),
    (π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)))⁻¹ *
      π.comp (scalarSpecialCliffordGroup Q)}

/-- The split-torus pair of {lean}`π` is $`\{\sigma, \sigma^{-1} \chi_{\pi}\}`. -/
theorem specialCliffordGroupSplitTorusPair_def (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair he hf hef π =
      {π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)),
        (π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)))⁻¹ *
          π.comp (scalarSpecialCliffordGroup Q)} :=
  (rfl)

/-- *The product of the split-torus pair of a character of $`\operatorname{GSpin}_2` is its
restriction along the central cocharacter*: $`\sigma \cdot \sigma^{-1} \chi_{\pi} = \chi_{\pi}`. -/
@[simp]
theorem prod_specialCliffordGroupSplitTorusPair (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (π : specialCliffordGroup Q →* G) :
    (specialCliffordGroupSplitTorusPair he hf hef π).prod =
      π.comp (scalarSpecialCliffordGroup Q) := by
  rw [specialCliffordGroupSplitTorusPair_def, Multiset.prod_pair, mul_inv_cancel_left]

/-- *The split-torus pair is indexed by the standard weights of $`\operatorname{GSO}_2`*: it
consists of the characters $`\pi \circ \lambda`, for $`\lambda` running over the weights
$`\varepsilon_1` and $`\varepsilon_0 - \varepsilon_1` of the standard representation of the dual
group $`\operatorname{GSO}_2`, read as cocharacters of the torus of the hyperbolic plane. -/
theorem specialCliffordGroupSplitTorusPair_eq_map_gsoStandardWeights (he : Q e = 0)
    (hf : Q f = 0) (hef : polar Q e f = 1) (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair he hf hef π =
      (TauCeti.gsoStandardWeights 1).val.map
        (fun w => π.comp (hyperbolicPlaneCocharacter Q he hf hef w)) := by
  symm
  have hw : TauCeti.gsoStandardWeights 1 = {(Pi.single 0 1, 0), (-Pi.single 0 1, 1)} := by
    ext x
    simp [TauCeti.mem_gsoStandardWeights, Fin.exists_fin_one]
  rw [hw]
  simp only [Finset.insert_val, Finset.singleton_val, Multiset.mem_singleton, Prod.mk.injEq,
    zero_ne_one, and_false, not_false_eq_true, Multiset.ndinsert_of_notMem, Multiset.map_cons,
    Multiset.map_singleton, specialCliffordGroupSplitTorusPair_def, Multiset.insert_eq_cons]
  congr 2 <;> ext t
  · simp
  · rw [MonoidHom.comp_apply, hyperbolicPlaneCocharacter_apply,
      apply_hyperbolicPlaneTorus he hf hef π]
    simp [-MonoidHom.coe_comp, mul_comm]

/-- *The split-torus pair does not depend on the order of the hyperbolic pair*: swapping {lean}`e`
and {lean}`f` replaces $`\sigma` by $`\sigma^{-1} \chi_{\pi}`, which exchanges the two characters of
the pair. -/
theorem specialCliffordGroupSplitTorusPair_swap (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (hfe : polar Q f e = 1) (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair hf he hfe π =
      specialCliffordGroupSplitTorusPair he hf hef π := by
  have h : π.comp ((hyperbolicPlaneTorus Q hf he hfe).comp (MonoidHom.inr Rˣ Rˣ)) =
      (π.comp ((hyperbolicPlaneTorus Q he hf hef).comp (MonoidHom.inr Rˣ Rˣ)))⁻¹ *
        π.comp (scalarSpecialCliffordGroup Q) :=
    MonoidHom.ext fun t => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.inr_apply,
        hyperbolicPlaneTorus_swap he hf hef hfe, apply_hyperbolicPlaneTorus he hf hef]
      simp [-MonoidHom.coe_comp, mul_comm]
  rw [specialCliffordGroupSplitTorusPair_def, specialCliffordGroupSplitTorusPair_def, h,
    mul_inv_rev, inv_inv, inv_mul_cancel_comm, Multiset.pair_comm]

/-- The split-torus pair does not change when the hyperbolic pair $`e, f` is rescaled to
$`a e, a^{-1} f`. -/
theorem specialCliffordGroupSplitTorusPair_smul (he : Q e = 0) (hf : Q f = 0)
    (hef : polar Q e f = 1) (a : Rˣ) (he' : Q ((a : R) • e) = 0)
    (hf' : Q (((a⁻¹ : Rˣ) : R) • f) = 0) (hef' : polar Q ((a : R) • e) (((a⁻¹ : Rˣ) : R) • f) = 1)
    (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair he' hf' hef' π =
      specialCliffordGroupSplitTorusPair he hf hef π := by
  rw [specialCliffordGroupSplitTorusPair_def, specialCliffordGroupSplitTorusPair_def,
    hyperbolicPlaneTorus_smul he hf hef a he' hf' hef']

/-- *The split-torus pair of a character of $`\operatorname{GSpin}_2` is intrinsic*: on a hyperbolic
plane over a field, in every characteristic, any two hyperbolic pairs give the same pair. -/
theorem specialCliffordGroupSplitTorusPair_eq_of_finrank_eq_two {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (hV : Module.finrank K V = 2)
    {e f e' f' : V} (he : Q e = 0) (hf : Q f = 0) (hef : polar Q e f = 1) (he' : Q e' = 0)
    (hf' : Q f' = 0) (hef' : polar Q e' f' = 1) (π : specialCliffordGroup Q →* G) :
    specialCliffordGroupSplitTorusPair he' hf' hef' π =
      specialCliffordGroupSplitTorusPair he hf hef π := by
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ :=
    QuadraticForm.exists_eq_smul_of_polar_eq_one hV he hf hef he' hf' hef'
  · exact specialCliffordGroupSplitTorusPair_smul he hf hef a he' hf' hef' π
  · rw [specialCliffordGroupSplitTorusPair_smul hf he (by rwa [polar_comm]) a he' hf' hef' π,
      specialCliffordGroupSplitTorusPair_swap he hf hef]

end CliffordAlgebra
