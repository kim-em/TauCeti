/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Laurent.EulerDerivation
public import TauCeti.Algebra.MvPolynomial.Laurent.NewtonPolytope
import Mathlib.Data.Finset.CastCard
import scripts.DocRoles

set_option doc.verso true

/-!
# The Newton filtration of the twisted de Rham complex of a torus

Let $`\varphi` be a Laurent polynomial in the variables $`K`. The twisted de Rham complex
$`(\Omega^\bullet(T), d + d\varphi \land)` of the torus $`T = G_m^K` is written in the basis
$`\operatorname{dlog}(x_J) = \operatorname{dlog}(x_{j_1}) \land \cdots \land \operatorname{dlog}(x_{j_q})`:
a form is a family $`\omega : \operatorname{Finset}(K) \to R[x^{\pm 1}]` of Laurent polynomials, and
the differential is the Koszul differential
$`\operatorname{koszulCochainDifferential}(\operatorname{twistedEuler}(\varphi))` of the twisted
Euler operators $`\theta_i + \theta_i(\varphi)`, where $`\theta_i = x_i \partial/\partial x_i` (see
{module}`TauCeti.Algebra.MvPolynomial.Laurent.EulerDerivation`).

The Newton filtration $`F_a` of the Laurent ring ({name}`TauCeti.LaurentRing.newtonFiltration`) is
the span of the monomials $`x^m` with $`m` in the cone over the Newton polytope $`\Delta(\varphi)`
and Newton height $`h(m) \le a`. It induces the decreasing *Newton filtration of the twisted de Rham
complex*, indexed by a real number $`c` ({forward}`TauCeti.LaurentRing.newtonFormFiltration`):
$`F^c` consists of the forms $`\sum_J \omega_J \operatorname{dlog}(x_J)` with
$`\omega_J \in F_{\#J - c}` for every $`J`. In degree $`q` it vanishes for $`q < c`, and a monomial
form $`x^m \operatorname{dlog}(x_J)` with $`\#J = q` lies in it exactly when $`q \ge c`, $`m` is in
the cone and $`h(m) \le q - c`.

The Euler derivations act diagonally on monomials, so they preserve each $`F_a`, and every exponent
of $`\varphi` has height at most $`1`, so $`\theta_i(\varphi) \in F_1`. Hence each twisted Euler
operator maps $`F_a` into $`F_{a+1}`
({forward}`TauCeti.LaurentRing.twistedEuler_mem_newtonFiltration`), and the twisted de Rham
differential $`d + d\varphi \land`, which raises the form degree by one, preserves every $`F^c`
({forward}`TauCeti.LaurentRing.koszulCochainDifferential_twistedEuler_mem_newtonFormFiltration`):
the $`F^c` are subcomplexes. The untwisted part $`d` of the differential even maps $`F^c` into
$`F^{c+1}`, so on the associated graded complex the differential is the Koszul differential of the
multiplications by the logarithmic derivatives $`\theta_i(\varphi)`
({forward}`TauCeti.LaurentRing.koszulCochainDifferential_twistedEuler_sub_mem_newtonFormFiltration`).
This is the complex whose cohomology Kouchnirenko's graded acyclicity theorem computes. For finitely
many variables the filtration exhausts the forms with coefficients in the cone algebra
({forward}`TauCeti.LaurentRing.iSup_newtonFormFiltration`).

## Main definitions

* $`\operatorname{newtonFormFiltration}(\varphi, c)`: the forms whose coefficient on
  $`\operatorname{dlog}(x_J)` lies in the Newton filtration step $`F_{\#J - c}`.

## Main results

* {forward}`TauCeti.LaurentRing.eulerDerivation_mem_newtonFiltration`:
  $`\theta_i F_a \subseteq F_a`.
* {forward}`TauCeti.LaurentRing.twistedEuler_mem_newtonFiltration`:
  $`(\theta_i + \theta_i(\varphi)) F_a \subseteq F_{a+1}`.
* {forward}`TauCeti.LaurentRing.pi_single_single_mem_newtonFormFiltration_iff`:
  $`x^m \operatorname{dlog}(x_J)` lies in $`F^c` exactly when $`c \le \#J`, $`m` lies in the cone
  and $`h(m) \le \#J - c`.
* {forward}`TauCeti.LaurentRing.koszulCochainDifferential_mem_newtonFormFiltration`: a Koszul
  differential whose operators map $`F_a` into $`F_{a+s}` maps $`F^c` into $`F^{c+1-s}`.
* {forward}`TauCeti.LaurentRing.koszulCochainDifferential_twistedEuler_mem_newtonFormFiltration`:
  $`d + d\varphi \land` preserves $`F^c`.
* {forward}`TauCeti.LaurentRing.koszulCochainDifferential_twistedEuler_sub_mem_newtonFormFiltration`:
  modulo $`F^{c+1}`, $`d + d\varphi \land` agrees on $`F^c` with $`d\varphi \land`.
* {forward}`TauCeti.LaurentRing.iSup_newtonFormFiltration`: the filtration exhausts the forms with
  coefficients in the cone algebra.

## References

* A. G. Kouchnirenko, _Polyèdres de Newton et nombres de Milnor_, Invent. Math. 32 (1976), §2.
* A. Adolphson and S. Sperber, _On twisted de Rham cohomology_, Nagoya Math. J. 146 (1997), §4,
  for the filtration of the twisted de Rham complex by the weight function of the Newton polytope.
* J.-D. Yu, _Irregular Hodge filtration on twisted de Rham cohomology_, Manuscripta Math. 144
  (2014), §4(a), (24)–(25), for the Newton filtration of the twisted de Rham complex.
-/


public section

open AddMonoidAlgebra Finset

namespace TauCeti.LaurentRing

variable {R K : Type*} {a c : ℝ}

/-! ### The Newton filtration of the twisted de Rham complex -/

section Semiring

variable [Semiring R] {φ : LaurentRing R K}

/-- The *Newton filtration of the twisted de Rham complex* of the torus: for real {lean}`c`, the
forms $`\sum_J \omega_J \operatorname{dlog}(x_J)`, written as families $`\omega` :
{lean}`Finset K → LaurentRing R K`, whose coefficient $`\omega_J` lies in the Newton filtration step
$`F_{\#J - c}` for every $`J`. It is decreasing in {lean}`c`, and the twisted de Rham differential
preserves it. -/
noncomputable def newtonFormFiltration (φ : LaurentRing R K) (c : ℝ) :
    Submodule R (Finset K → LaurentRing R K) :=
  Submodule.pi Set.univ fun J ↦ newtonFiltration φ (#J - c)

theorem newtonFormFiltration_def (φ : LaurentRing R K) (c : ℝ) :
    newtonFormFiltration φ c = Submodule.pi Set.univ fun J ↦ newtonFiltration φ (#J - c) :=
  (rfl)

variable {ω : Finset K → LaurentRing R K}

@[simp]
theorem mem_newtonFormFiltration_iff :
    ω ∈ newtonFormFiltration φ c ↔ ∀ J, ω J ∈ newtonFiltration φ (#J - c) := by
  simp [newtonFormFiltration_def]

/-- The Newton filtration of the twisted de Rham complex is decreasing. -/
theorem newtonFormFiltration_antitone (φ : LaurentRing R K) :
    Antitone (newtonFormFiltration φ) :=
  fun _ _ h ↦ Submodule.pi_mono fun _ _ ↦ newtonFiltration_mono φ (by linarith)

/-- The forms in $`F^c` have no component of degree less than {lean}`c`. -/
theorem apply_eq_zero_of_mem_newtonFormFiltration (hω : ω ∈ newtonFormFiltration φ c)
    {J : Finset K} (hJ : (#J : ℝ) < c) : ω J = 0 := by
  have h := mem_newtonFormFiltration_iff.1 hω J
  rwa [newtonFiltration_eq_bot_of_neg (by linarith), Submodule.mem_bot] at h

/-- The form $`f \operatorname{dlog}(x_J)` lies in $`F^c` exactly when {lean}`f` lies in
$`F_{\#J - c}`. -/
theorem pi_single_mem_newtonFormFiltration_iff [DecidableEq K] {J : Finset K}
    {f : LaurentRing R K} :
    Pi.single J f ∈ newtonFormFiltration φ c ↔ f ∈ newtonFiltration φ (#J - c) :=
  (Set.update_mem_pi_iff_of_mem (zero_mem (newtonFormFiltration φ c))).trans (by simp)

/-- The monomial form $`r x^m \operatorname{dlog}(x_J)` with $`r \ne 0` lies in $`F^c` exactly when
{lean}`c ≤ #J`, the exponent {lean}`m` lies in the cone over the Newton polytope, and its Newton
height is at most {lean}`#J - c`. -/
theorem pi_single_single_mem_newtonFormFiltration_iff [DecidableEq K] {J : Finset K}
    {m : K →₀ ℤ} {r : R} (hr : r ≠ 0) :
    Pi.single J (single m r) ∈ newtonFormFiltration φ c ↔
      c ≤ #J ∧ latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ) ∧
        gauge (newtonPolytope φ) (latticePoint m) ≤ #J - c := by
  rw [pi_single_mem_newtonFormFiltration_iff, single_mem_newtonFiltration_iff hr]
  refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
  linarith [(gauge_nonneg (latticePoint m)).trans h.2]

/-- For finitely many variables, the Newton filtration of the twisted de Rham complex exhausts
the forms whose coefficients lie in the cone algebra, spanned by the monomials with exponent in
the cone over the Newton polytope. -/
theorem iSup_newtonFormFiltration [Finite K] (φ : LaurentRing R K) :
    ⨆ c, newtonFormFiltration φ c = Submodule.pi Set.univ fun _ ↦
      supported R R {m | latticePoint m ∈ ConvexCone.hull ℝ (newtonPolytope φ)} := by
  have : Fintype (Finset K) := Fintype.ofFinite _
  refine le_antisymm (iSup_le fun c ↦ Submodule.pi_mono fun J _ ↦
    (le_iSup (newtonFiltration φ) _).trans (iSup_newtonFiltration φ).le) fun ω hω ↦ ?_
  -- each coefficient lies in some step of the filtration, and there are finitely many of them
  have h (J : Finset K) : ∃ a, ω J ∈ newtonFiltration φ a :=
    (Submodule.mem_iSup_of_directed _ (newtonFiltration_mono φ).directed_le).1
      ((iSup_newtonFiltration φ).ge (hω J trivial))
  choose b hb using h
  refine Submodule.mem_iSup_of_mem (-∑ J, |b J|) (mem_newtonFormFiltration_iff.2 fun J ↦ ?_)
  refine newtonFiltration_mono φ ?_ (hb J)
  have := single_le_sum (f := fun J ↦ |b J|) (fun _ _ ↦ abs_nonneg _) (mem_univ J)
  linarith [le_abs_self (b J), (#J).cast_nonneg (α := ℝ)]

end Semiring

/-! ### Koszul differentials and the Newton filtration -/

section Ring

variable [Ring R] [LinearOrder K] {φ : LaurentRing R K} {ω : Finset K → LaurentRing R K}

/-- If every $`D(j)` raises the Newton filtration of the Laurent ring by {lean}`s`, mapping $`F_a`
into $`F_{a+s}`, then the Koszul differential of the $`D(j)`, which raises the form degree by one,
maps $`F^c` into $`F^{c+1-s}`. -/
theorem koszulCochainDifferential_mem_newtonFormFiltration
    (D : K → Module.End R (LaurentRing R K)) {s : ℝ}
    (hD : ∀ j a f, f ∈ newtonFiltration φ a → D j f ∈ newtonFiltration φ (a + s))
    (hω : ω ∈ newtonFormFiltration φ c) :
    koszulCochainDifferential D ω ∈ newtonFormFiltration φ (c + 1 - s) := by
  refine koszulCochainDifferential_mem_pi D (fun J j hj f hf ↦ ?_) hω
  convert hD j _ f hf using 2
  rw [cast_card_erase_of_mem hj]
  ring

end Ring

section CommRing

variable [CommRing R] {φ f : LaurentRing R K}

/-! ### The Euler operators and the Newton filtration of the Laurent ring -/

/-- The Euler derivation $`\theta_i` preserves each step $`F_a` of the Newton filtration, since it
multiplies every monomial by a scalar. -/
theorem eulerDerivation_mem_newtonFiltration (i : K) (hf : f ∈ newtonFiltration φ a) :
    eulerDerivation i f ∈ newtonFiltration φ a := by
  rw [mem_newtonFiltration_iff] at hf ⊢
  refine fun m hm ↦ hf m (Finsupp.mem_support_iff.2 fun h ↦ Finsupp.mem_support_iff.1 hm ?_)
  rw [coeff_eulerDerivation, h, mul_zero]

/-- The logarithmic derivative $`\theta_i(\varphi)` of {lean}`φ` lies in $`F_1`. -/
theorem eulerDerivation_self_mem_newtonFiltration_one (φ : LaurentRing R K) (i : K) :
    eulerDerivation i φ ∈ newtonFiltration φ 1 :=
  eulerDerivation_mem_newtonFiltration i (self_mem_newtonFiltration_one φ)

/-- The twisted Euler operator $`\theta_i + \theta_i(\varphi)` raises the Newton filtration by one:
it maps $`F_a` into $`F_{a+1}`. -/
theorem twistedEuler_mem_newtonFiltration (i : K) (hf : f ∈ newtonFiltration φ a) :
    twistedEuler φ i f ∈ newtonFiltration φ (a + 1) := by
  rw [twistedEuler_apply]
  refine add_mem (newtonFiltration_mono φ (by linarith)
    (eulerDerivation_mem_newtonFiltration i hf)) ?_
  rw [add_comm a]
  exact mul_mem_newtonFiltration (eulerDerivation_self_mem_newtonFiltration_one φ i) hf


/-! ### The twisted de Rham differential preserves the Newton filtration -/

variable [LinearOrder K] {ω : Finset K → LaurentRing R K}

/-- *The twisted de Rham differential $`d + d\varphi \land` preserves the Newton filtration*: each
$`F^c` is a subcomplex of the twisted de Rham complex of the torus. -/
theorem koszulCochainDifferential_twistedEuler_mem_newtonFormFiltration
    (hω : ω ∈ newtonFormFiltration φ c) :
    koszulCochainDifferential (twistedEuler φ) ω ∈ newtonFormFiltration φ c := by
  simpa only [add_sub_cancel_right] using koszulCochainDifferential_mem_newtonFormFiltration _
    (fun j _ _ ↦ twistedEuler_mem_newtonFiltration j) hω

/-- The untwisted de Rham differential $`d`, the Koszul differential of the Euler derivations,
maps $`F^c` into $`F^{c+1}`. -/
theorem koszulCochainDifferential_eulerDerivation_mem_newtonFormFiltration
    (hω : ω ∈ newtonFormFiltration φ c) :
    koszulCochainDifferential
        (fun i ↦ (eulerDerivation (R := R) i : Module.End R (LaurentRing R K))) ω ∈
      newtonFormFiltration φ (c + 1) := by
  simpa only [sub_zero] using koszulCochainDifferential_mem_newtonFormFiltration _ (s := 0)
    (fun j a _ hf ↦ by rw [add_zero]; exact eulerDerivation_mem_newtonFiltration j hf) hω

/-- The Koszul differential $`d\varphi \land` of the multiplications by the logarithmic derivatives
$`\theta_i(\varphi)` preserves the Newton filtration. -/
theorem koszulCochainDifferential_mulLeft_mem_newtonFormFiltration
    (hω : ω ∈ newtonFormFiltration φ c) :
    koszulCochainDifferential (fun i ↦ LinearMap.mulLeft R (eulerDerivation i φ)) ω ∈
      newtonFormFiltration φ c := by
  refine add_sub_cancel_right c 1 ▸ koszulCochainDifferential_mem_newtonFormFiltration _
    (fun j a _ hf ↦ ?_) hω
  rw [LinearMap.mulLeft_apply, add_comm a]
  exact mul_mem_newtonFiltration (eulerDerivation_self_mem_newtonFiltration_one φ j) hf

/-- *The graded twisted de Rham differential.* On $`F^c`, the twisted de Rham differential
$`d + d\varphi \land` agrees modulo $`F^{c+1}` with the Koszul differential $`d\varphi \land` of the
multiplications by the logarithmic derivatives $`\theta_i(\varphi)`. Hence on the associated graded
complex of the Newton filtration the differential is induced by multiplication by the
$`\theta_i(\varphi)`. -/
theorem koszulCochainDifferential_twistedEuler_sub_mem_newtonFormFiltration
    (hω : ω ∈ newtonFormFiltration φ c) :
    koszulCochainDifferential (twistedEuler φ) ω -
        koszulCochainDifferential (fun i ↦ LinearMap.mulLeft R (eulerDerivation i φ)) ω ∈
      newtonFormFiltration φ (c + 1) := by
  have h : twistedEuler φ =
      (fun i ↦ (eulerDerivation (R := R) i : Module.End R (LaurentRing R K))) +
        fun i ↦ LinearMap.mulLeft R (eulerDerivation i φ) :=
    funext fun i ↦ LinearMap.ext fun g ↦ by simp
  rw [h, koszulCochainDifferential_add, LinearMap.add_apply, add_sub_cancel_right]
  exact koszulCochainDifferential_eulerDerivation_mem_newtonFormFiltration hω

end CommRing

end TauCeti.LaurentRing
