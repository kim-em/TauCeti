/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal

import TauCeti.Algebra.Algebra.Hom
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Charpoly.Family
import TauCeti.RepresentationTheory.GroupAlgebra.MatrixCoordinates

set_option doc.verso true

/-!
# Trace ideals and common Ribet elements

Let $`O` be a commutative ring, $`L` a commutative $`O`-algebra, $`J` and $`Y` types, and
$`u_x : G \to M_\sigma(L)` ($`x \in Y`) a family of maps, typically matrix representations of a
group $`G` read over $`L`. Ribet's method to first order works with families, indexed by
$`x \in Y`, of polynomials over $`L` in variables $`X_j` ($`j \in J`): an $`O`-subalgebra $`S` of
$`Y \to L[X_j]` and an $`S`-submodule $`\mathcal{J}`.

* $`\mathcal{J}` is a *trace ideal* ({forward}`TauCeti.IsTraceIdeal`) for $`p \in O`, elements
  $`\tau_i, \varphi_i \in G`, indices $`k(i) \in J` and polynomials $`\varepsilon_j \in O[X]` if
  $`S` contains the constant families $`X_j` and the coefficients of the characteristic
  polynomials of the $`u_x(g)`, and $`\mathcal{J}` contains the families
  $`p \cdot \operatorname{tr} u_x(g)` and
  $`\operatorname{tr}((u_x(\tau_i) - 1) u_x(g)) - X_{k(i)} \cdot \operatorname{tr}(((X - 1) \varepsilon_{k(i)})(u_x(\varphi_i)) u_x(g))`:
  the traces of $`p` and of the ties
  $`\tau_i - 1 - X_{k(i)} \varepsilon_{k(i)}(\varphi_i) (\varphi_i - 1)` against every group
  element.
* For functions $`\beta_i : Y \to L`, a set $`\mathcal{X} \subseteq Y`, a point
  $`\pi \in \mathcal{X}` and $`c \in L`, an element $`f \in S` is a *common Ribet element*
  ({forward}`TauCeti.IsCommonRibetElement`) if the families $`x \mapsto C(\beta_i(x))` of constant
  polynomials lie in $`S`, the $`\beta_i` vanish on $`\mathcal{X}`, every $`f \cdot \beta_i` lies
  in $`\mathcal{J}`, $`f` has at every $`x \in \mathcal{X}` coefficient $`0` at every monomial
  properly dividing $`\prod_j X_j`, and $`f(\pi)` has coefficient $`c` at $`\prod_j X_j`.

The families $`\beta` of interest are the determinants
$`x \mapsto \det(\sum_g \omega_g (u_x(g) - 1))`. When the $`u_x` are monoid homomorphisms, the
families $`x \mapsto C(\det(\sum_g \omega_g (u_x(g) - 1)))` lie in $`S` as soon as $`S` contains
the families of the characteristic coefficients of the $`u_x(g)`
({name}`TauCeti.algebraMap_det_linearCombination_sub_one_mem`, in
{module}`TauCeti.LinearAlgebra.Matrix.Charpoly.Family`).

## Main definitions

* {forward}`TauCeti.IsTraceIdeal` (of $`\mathcal{J}`, $`u`, $`p`, $`\tau`, $`\varphi`, $`k`,
  $`\varepsilon`): $`\mathcal{J}` is a trace ideal.
* {forward}`TauCeti.IsCommonRibetElement` (of $`\mathcal{J}`, $`\beta`, $`\pi`, $`c`, $`f`):
  $`f` is a common Ribet element for $`\beta` at $`\pi` with coefficient $`c`.

## Main results

* {forward}`TauCeti.IsTraceIdeal.C_smul_trace_linearCombination_mem`,
  {forward}`TauCeti.IsTraceIdeal.tie_linearCombination_mem`: a trace ideal contains the traces of
  $`p` and of the ties against every $`O`-linear combination of the $`u_x(g)`.
* {forward}`TauCeti.IsTraceIdeal.map_mem`: the algebra of a trace ideal contains the constant
  families of the polynomials over $`O`, read over $`L`.
* {forward}`TauCeti.IsTraceIdeal.exists_mvPolynomial_subalgebra_submodule`: hence the algebra and
  the module of a trace ideal can be read over $`R_J = O[X_j]`.
* {forward}`TauCeti.IsTraceIdeal.map_charpoly_coeff_mem`: for algebra maps
  $`U(x) : R_J[G] \to M_\sigma(R_J)` extending matrices $`u(x, g)` over $`O`, the algebra of a
  trace ideal for the $`u(x, g)` read over $`L` contains the characteristic coefficients of the
  $`U(x, g)`, read over $`L`.
* {forward}`TauCeti.IsTraceIdeal.tieIdeal_le`: for algebra maps
  $`U(x) : R_J[G] \to M_\sigma(R_J)`, $`R_J = O[X_j]`, extending matrices $`u(x, g)` over $`O`,
  and a trace ideal for the $`u(x, g)` read over $`L`, every element of the tie ideal
  ({name}`TauCeti.tieIdeal`) of the $`U(x)` for $`\rho_0` is the sum of an element of the left
  ideal spanned by the $`w` whose trace families, read over $`L`, lie in the trace ideal, and of
  $`r \rho_0` for some $`r` in the augmentation ideal.
* {forward}`TauCeti.isCommonRibetElement_det`: for the determinant families, the conditions in
  $`S` and on $`\mathcal{X}` hold as soon as $`S` contains the characteristic coefficients and
  every $`u_x`, $`x \in \mathcal{X}`, fixes one basis vector; only the conditions on $`f` remain.
* {forward}`TauCeti.IsCommonRibetElement.add`, {forward}`TauCeti.IsCommonRibetElement.smul`:
  common Ribet elements for $`\beta` at $`\pi` add, and scale, with their coefficients.

## References

* K. A. Ribet, _A modular construction of unramified p-extensions of Q(μ\_p)_, Invent. Math. 34
  (1976), 151–162.
* J. Bellaïche and G. Chenevier, _Families of Galois representations and Selmer groups_,
  Astérisque 324 (2009), Chapter 1.
* The definitions follow [New.Selmer.IsTraceIdeal][grh-FittingBlock-232] and
  [New.Selmer.IsCommonRibetElement][grh-FittingBlock-299] in the file
  [src/New/Congruences/FirstOrder/FittingBlock.lean][grh-FittingBlock] of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC);
  {forward}`TauCeti.IsTraceIdeal.map_mem` follows
  [New.Selmer.exists\_ringHom\_comp\_eq\_algebraMap][grh-RibetLemma-144] in
  [src/New/Congruences/FirstOrder/RibetLemma.lean][grh-RibetLemma], and
  {forward}`TauCeti.IsTraceIdeal.tieIdeal_le` follows
  [New.Selmer.tieIdeal\_le][grh-RibetMatrices-475] in
  [src/New/Congruences/FirstOrder/RibetMatrices.lean][grh-RibetMatrices], at commit
  [72fead102f663d5c7a407964a13dc0cf9d977207][grh-commit].

[grh-commit]: https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207
[grh-FittingBlock]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean
[grh-FittingBlock-232]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean#L232
[grh-FittingBlock-299]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/FittingBlock.lean#L299
[grh-RibetLemma]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetLemma.lean
[grh-RibetLemma-144]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetLemma.lean#L144
[grh-RibetMatrices]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetMatrices.lean
[grh-RibetMatrices-475]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Congruences/FirstOrder/RibetMatrices.lean#L475
-/

public section

open Matrix

namespace TauCeti

section Families

variable {O L Y J G σ : Type*} [CommRing O] [CommRing L] [Algebra O L] [Fintype σ] [DecidableEq σ]
  {S : Subalgebra O (Y → MvPolynomial J L)}

/-- The {lean}`S`-submodule {lean}`𝒥` of the families $`Y \to L[X_j]` is a *trace ideal* for the
matrices $`u(x, g)`, $`p \in O`, the elements $`\tau i`, $`\varphi i` of {lean}`G`, the indices
$`k(i)` and the polynomials $`\varepsilon j \in O[X]`: the algebra {lean}`S` contains the constant
families $`X_j` and the families of the coefficients of the characteristic polynomials of the
$`u(x, g)`, and {lean}`𝒥` contains the families $`x \mapsto p \cdot \operatorname{tr}(u(x, g))` and
$`x \mapsto \operatorname{tr}((u(x, \tau(i)) - 1) \cdot u(x, g)) - X_{k(i)} \cdot \operatorname{tr}(((X - 1) \cdot \varepsilon(k(i)))(u(x, \varphi(i))) \cdot u(x, g))`.
-/
structure IsTraceIdeal (𝒥 : Submodule S (Y → MvPolynomial J L)) {K : Type*}
    (u : Y → G → Matrix σ σ L) (p : O) (τ φ : K → G) (k : K → J) (ε : J → Polynomial O) :
    Prop where
  /-- The algebra {lean}`S` contains the constant families $`X_j`. -/
  X_mem (j : J) : (fun _ : Y ↦ MvPolynomial.X j) ∈ S
  /-- The algebra {lean}`S` contains the families of the coefficients of the characteristic
  polynomials of the $`u(x, g)`. -/
  C_charpoly_coeff_mem (g : G) (n : ℕ) : (fun x ↦ MvPolynomial.C ((u x g).charpoly.coeff n)) ∈ S
  /-- The module {lean}`𝒥` contains the families of the traces of $`p \cdot u x g`. -/
  C_smul_trace_mem (g : G) : (fun x ↦ MvPolynomial.C (p • (u x g).trace)) ∈ 𝒥
  /-- The module {lean}`𝒥` contains the families of the traces of the ties against $`u(x, g)`. -/
  tie_mem (g : G) (i : K) :
    (fun x ↦ MvPolynomial.C ((u x (τ i) - 1) * u x g).trace - MvPolynomial.X (k i) *
      MvPolynomial.C ((Polynomial.aeval (u x (φ i)) ((Polynomial.X - 1) * ε (k i)) *
        u x g).trace)) ∈ 𝒥

namespace IsTraceIdeal

variable {𝒥 𝒥' : Submodule S (Y → MvPolynomial J L)} {K : Type*} {u : Y → G → Matrix σ σ L}
  {p : O} {τ φ : K → G} {k : K → J} {ε : J → Polynomial O}

/-- A submodule containing a trace ideal is a trace ideal. -/
theorem mono (h : IsTraceIdeal 𝒥 u p τ φ k ε) (h𝒥 : 𝒥 ≤ 𝒥') : IsTraceIdeal 𝒥' u p τ φ k ε where
  X_mem := h.X_mem
  C_charpoly_coeff_mem := h.C_charpoly_coeff_mem
  C_smul_trace_mem g := h𝒥 (h.C_smul_trace_mem g)
  tie_mem g i := h𝒥 (h.tie_mem g i)

/-- The algebra of a trace ideal contains the constant families of the polynomials over {lean}`O`,
read over {lean}`L`. -/
theorem map_mem (h : IsTraceIdeal 𝒥 u p τ φ k ε) (c : MvPolynomial J O) :
    (fun _ : Y ↦ MvPolynomial.map (algebraMap O L) c) ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.algebraMap_eq, Pi.algebraMap_def] using S.algebraMap_mem a
  | add c c' hc hc' => simpa only [map_add, Pi.add_def] using add_mem hc hc'
  | mul_X c j hc =>
    simpa only [map_mul, MvPolynomial.map_X, Pi.mul_def] using mul_mem hc (h.X_mem j)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The algebra {lean}`S` and the module {lean}`𝒥` of a trace ideal can be read over
$`R_J = O[X_j]`, which acts on $`L[X_j]` through {name}`MvPolynomial.map`
({name}`MvPolynomial.algebraMvPolynomial`): some $`R_J`-subalgebra $`S'` has the members of
{lean}`S`, and some $`S'`-submodule $`\mathcal{J}'` has the members of {lean}`𝒥`. -/
theorem exists_mvPolynomial_subalgebra_submodule (h : IsTraceIdeal 𝒥 u p τ φ k ε) :
    ∃ (S' : Subalgebra (MvPolynomial J O) (Y → MvPolynomial J L))
      (𝒥' : Submodule S' (Y → MvPolynomial J L)),
      (∀ v, v ∈ S' ↔ v ∈ S) ∧ ∀ v, v ∈ 𝒥' ↔ v ∈ 𝒥 := by
  let S' : Subalgebra (MvPolynomial J O) (Y → MvPolynomial J L) :=
    { S with
      algebraMap_mem' c := by
        rw [Pi.algebraMap_def, MvPolynomial.algebraMap_def]
        exact h.map_mem c }
  -- `c ∈ S'` and `⟨c, c.property⟩ ∈ S` both act as `c`.
  let 𝒥' : Submodule S' (Y → MvPolynomial J L) :=
    { 𝒥.toAddSubmonoid with
      smul_mem' c v hv := by
        rw [Subalgebra.smul_def, ← Subalgebra.smul_def (⟨c, c.property⟩ : S)]
        exact 𝒥.smul_mem _ hv }
  exact ⟨S', 𝒥', fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩

/-- A trace ideal contains the families of the traces of $`p \cdot \sum_g \theta_g \cdot u x g`, for
every finitely supported {lean}`θ`. -/
theorem C_smul_trace_linearCombination_mem (h : IsTraceIdeal 𝒥 u p τ φ k ε) (θ : G →₀ O) :
    (fun x ↦ MvPolynomial.C (p • (Finsupp.linearCombination O (u x) θ).trace)) ∈ 𝒥 := by
  let F (_ : Y) : Matrix σ σ L →ₗ[O] MvPolynomial J L :=
    (IsScalarTower.toAlgHom O L (MvPolynomial J L)).toLinearMap ∘ₗ
      (p • Matrix.traceLinearMap σ O L)
  have hF (x : Y) (M : Matrix σ σ L) : F x M = MvPolynomial.C (p • M.trace) := by
    simp [F, MvPolynomial.algebraMap_eq]
  simpa only [hF] using
    𝒥.pi_linearCombination_mem F (fun g ↦ by simpa [hF] using h.C_smul_trace_mem g) θ

/-- A trace ideal contains the families of the traces of the ties against every
$`\sum_g \theta_g \cdot u x g`, for finitely supported {lean}`θ`. -/
theorem tie_linearCombination_mem (h : IsTraceIdeal 𝒥 u p τ φ k ε) (θ : G →₀ O) (i : K) :
    (fun x ↦ MvPolynomial.C ((u x (τ i) - 1) * Finsupp.linearCombination O (u x) θ).trace -
      MvPolynomial.X (k i) * MvPolynomial.C ((Polynomial.aeval (u x (φ i))
        ((Polynomial.X - 1) * ε (k i)) * Finsupp.linearCombination O (u x) θ).trace)) ∈ 𝒥 := by
  let F (x : Y) : Matrix σ σ L →ₗ[O] MvPolynomial J L :=
    (IsScalarTower.toAlgHom O L (MvPolynomial J L)).toLinearMap ∘ₗ
        (Matrix.traceLinearMap σ O L ∘ₗ LinearMap.mulLeft O (u x (τ i) - 1)) -
      (MvPolynomial.X (k i) : MvPolynomial J L) •
        ((IsScalarTower.toAlgHom O L (MvPolynomial J L)).toLinearMap ∘ₗ
          (Matrix.traceLinearMap σ O L ∘ₗ LinearMap.mulLeft O
            (Polynomial.aeval (u x (φ i)) ((Polynomial.X - 1) * ε (k i)))))
  have hF (x : Y) (M : Matrix σ σ L) : F x M = MvPolynomial.C ((u x (τ i) - 1) * M).trace -
      MvPolynomial.X (k i) * MvPolynomial.C ((Polynomial.aeval (u x (φ i))
        ((Polynomial.X - 1) * ε (k i)) * M).trace) := by
    simp [F, MvPolynomial.algebraMap_eq, mul_assoc]
  simpa only [hF] using
    𝒥.pi_linearCombination_mem F (fun g ↦ by simpa [hF] using h.tie_mem g i) θ

end IsTraceIdeal

/-- $`f \in S` is a *common Ribet element* for the functions $`\beta i : Y \to L` at the point
{lean}`π` of $`\mathcal{X} \subseteq Y`, with coefficient {lean}`c`: the families
$`x \mapsto C(\beta(i, x))` of constant polynomials lie in {lean}`S`, the $`\beta i` vanish on
{lean}`𝓧`, every $`f \cdot \beta(i)` lies in {lean}`𝒥`, at every $`x \in \mathcal{X}` the polynomial
$`f(x)` has coefficient $`0` at every monomial properly dividing $`\prod_j X_j`, and $`f \pi` has
coefficient {lean}`c` at $`\prod_j X_j`. -/
structure IsCommonRibetElement [Fintype J] (𝒥 : Submodule S (Y → MvPolynomial J L)) {I : Type*}
    (β : I → Y → L) {𝓧 : Set Y} (π : 𝓧) (c : L) (f : S) : Prop where
  /-- The families $`x \mapsto C(\beta(i, x))` of constant polynomials lie in {lean}`S`. -/
  C_mem (i : I) : (fun x ↦ MvPolynomial.C (β i x)) ∈ S
  /-- The functions {lean}`β i` vanish on {lean}`𝓧`. -/
  eq_zero (i : I) (x : 𝓧) : β i x = 0
  /-- The element {lean}`f` multiplies every {lean}`β i` into {lean}`𝒥`. -/
  mul_mem (i : I) : (f : Y → MvPolynomial J L) * (fun x ↦ MvPolynomial.C (β i x)) ∈ 𝒥
  /-- On {lean}`𝓧`, {lean}`f` has no monomial properly dividing $`\prod_j X_j`. -/
  coeff_eq_zero (x : 𝓧) (d : J →₀ ℕ) (hd : d < ∑ j, Finsupp.single j 1) :
    ((f : Y → MvPolynomial J L) x).coeff d = 0
  /-- The coefficient of $`\prod_j X_j` in $`f \pi` is {lean}`c`. -/
  coeff_eq : ((f : Y → MvPolynomial J L) π).coeff (∑ j, Finsupp.single j 1) = c

namespace IsCommonRibetElement

variable [Fintype J] {𝒥 𝒥' : Submodule S (Y → MvPolynomial J L)} {I : Type*} {β : I → Y → L}
  {𝓧 : Set Y} {π : 𝓧} {c c' : L} {f f' : S}

/-- A common Ribet element for {lean}`𝒥` is one for every larger submodule. -/
theorem mono (h : IsCommonRibetElement 𝒥 β π c f) (h𝒥 : 𝒥 ≤ 𝒥') :
    IsCommonRibetElement 𝒥' β π c f where
  C_mem := h.C_mem
  eq_zero := h.eq_zero
  mul_mem i := h𝒥 (h.mul_mem i)
  coeff_eq_zero := h.coeff_eq_zero
  coeff_eq := h.coeff_eq

/-- A common Ribet element for {lean}`β` is one for every reindexed family $`\beta \circ e`. -/
theorem comp (h : IsCommonRibetElement 𝒥 β π c f) {I' : Type*} (e : I' → I) :
    IsCommonRibetElement 𝒥 (β ∘ e) π c f where
  C_mem i := h.C_mem (e i)
  eq_zero i := h.eq_zero (e i)
  mul_mem i := h.mul_mem (e i)
  coeff_eq_zero := h.coeff_eq_zero
  coeff_eq := h.coeff_eq

/-- The sum of two common Ribet elements for {lean}`β` at {lean}`π` is one, with the sum of the
coefficients. -/
theorem add (h : IsCommonRibetElement 𝒥 β π c f) (h' : IsCommonRibetElement 𝒥 β π c' f') :
    IsCommonRibetElement 𝒥 β π (c + c') (f + f') where
  C_mem := h.C_mem
  eq_zero := h.eq_zero
  mul_mem i := by simpa [add_mul] using 𝒥.add_mem (h.mul_mem i) (h'.mul_mem i)
  coeff_eq_zero x d hd := by simp [h.coeff_eq_zero x d hd, h'.coeff_eq_zero x d hd]
  coeff_eq := by simp [h.coeff_eq, h'.coeff_eq]

/-- A multiple $`r \cdot f`, $`r \in O`, of a common Ribet element {lean}`f` is one, with
coefficient $`r \cdot c`. -/
theorem smul (h : IsCommonRibetElement 𝒥 β π c f) (r : O) :
    IsCommonRibetElement 𝒥 β π (r • c) (r • f) where
  C_mem := h.C_mem
  eq_zero := h.eq_zero
  mul_mem i := by simpa [smul_mul_assoc] using 𝒥.smul_of_tower_mem r (h.mul_mem i)
  coeff_eq_zero x d hd := by simp [h.coeff_eq_zero x d hd]
  coeff_eq := by simp [h.coeff_eq]

end IsCommonRibetElement

/-- *Common Ribet elements for determinants.* Let {lean}`S` contain the families of the coefficients
of the characteristic polynomials of the $`u(x, g)`, and let every $`u(x)`, $`x \in \mathcal{X}`,
fix some basis vector $`e_{j_0}` (depending on $`x`), so that the column $`j_0` of every
$`u(x, g) - 1` vanishes. Then an $`f \in S` that multiplies every family
$`x \mapsto \det(\sum_g \theta_g (u(x, g) - 1))` into {lean}`𝒥`, has at every $`x \in \mathcal{X}`
no monomial properly dividing $`\prod_j X_j`, and has coefficient {lean}`c` at $`\prod_j X_j` in
$`f \pi`, is a common Ribet element for these determinants.
-/
theorem isCommonRibetElement_det [Fintype J] [Monoid G] {𝒥 : Submodule S (Y → MvPolynomial J L)}
    (u : Y → G →* Matrix σ σ L)
    (hS : ∀ g n, (fun x ↦ MvPolynomial.C ((u x g).charpoly.coeff n)) ∈ S) {𝓧 : Set Y}
    (hfix : ∀ x ∈ 𝓧, ∃ j₀, ∀ g i, u x g i j₀ = (1 : Matrix σ σ L) i j₀) (π : 𝓧) {c : L}
    {f : S}
    (hmul : ∀ θ : G →₀ O, (f : Y → MvPolynomial J L) *
      (fun x ↦ MvPolynomial.C (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det) ∈ 𝒥)
    (hcoeff : ∀ x : 𝓧, ∀ d < ∑ j, Finsupp.single j 1,
      ((f : Y → MvPolynomial J L) x).coeff d = 0)
    (hπ : ((f : Y → MvPolynomial J L) π).coeff (∑ j, Finsupp.single j 1) = c) :
    IsCommonRibetElement 𝒥
      (fun (θ : G →₀ O) x ↦ (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det) π c f where
  C_mem θ := by
    simpa only [MvPolynomial.algebraMap_eq] using
      algebraMap_det_linearCombination_sub_one_mem (S := S) u
        (by simpa only [MvPolynomial.algebraMap_eq] using hS) θ
  eq_zero θ x := by
    obtain ⟨j₀, hj₀⟩ := hfix x.val x.property
    refine det_eq_zero_of_column_eq_zero j₀ fun i ↦ ?_
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Matrix.sum_apply, hj₀ _ i]
  mul_mem := hmul
  coeff_eq_zero := hcoeff
  coeff_eq := hπ

end Families

/-! # The tie ideal against a trace ideal -/

section TieIdeal

open _root_.MonoidAlgebra

variable {O L Y G J K σ : Type*} [CommRing O] [CommRing L] [Algebra O L] [Monoid G]
  [Fintype σ] [DecidableEq σ] {S : Subalgebra O (Y → MvPolynomial J L)}
  {𝒥 : Submodule S (Y → MvPolynomial J L)} {u : Y → G → Matrix σ σ O} {p : O} {κ : K → J}
  {τ φ : K → G} {ε : J → Polynomial O}
  {U : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] Matrix σ σ (MvPolynomial J O)}

namespace IsTraceIdeal

variable {u' : Y → G → Matrix σ σ L}

/-- The trace families $`x \mapsto tr U x v`, read over {lean}`L`, that lie in a trace ideal are
stable under multiplication by $`R_J`. -/
private theorem map_trace_smul_mem (h : IsTraceIdeal 𝒥 u' p τ φ κ ε) (c : MvPolynomial J O)
    {v : (MvPolynomial J O)[G]}
    (hv : (fun x ↦ MvPolynomial.map (algebraMap O L) (U x v).trace) ∈ 𝒥) :
    (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (c • v)).trace) ∈ 𝒥 := by
  have hcv : (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (c • v)).trace) =
      (⟨_, h.map_mem c⟩ : S) • fun x ↦ MvPolynomial.map (algebraMap O L) (U x v).trace := by
    ext1 x
    simp [Matrix.trace_smul, Subalgebra.smul_def]
  rw [hcv]
  exact 𝒥.smul_mem _ hv

/-- A trace ideal contains the trace families of the $`p v`, $`v \in R_J[G]`. -/
private theorem map_trace_p_smul_mem
    (h : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ κ ε)
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O)))
    (v : (MvPolynomial J O)[G]) :
    (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (p • v)).trace) ∈ 𝒥 := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp [← Pi.zero_def]
  | add v v' hv hv' => simpa [smul_add, ← Pi.add_def] using add_mem hv hv'
  | single g c =>
    rw [← MonoidAlgebra.smul_of, MonoidAlgebra.of_apply, smul_comm]
    refine h.map_trace_smul_mem c ?_
    have hg : (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (p • single g 1)).trace) =
        fun x ↦ MvPolynomial.C (p • ((u x g).map (algebraMap O L)).trace) := by
      ext1 x
      rw [AlgHom.map_smul_of_tower, hU, Matrix.trace_smul, ← AddMonoidHom.map_trace,
        ← AddMonoidHom.map_trace]
      simp [MvPolynomial.algebraMap_eq, Algebra.smul_def]
    rw [hg]
    exact h.C_smul_trace_mem g

/-- A trace ideal contains the trace families of the ties times the $`g \in G`. -/
private theorem map_trace_tie_mul_mem
    (h : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ κ ε)
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O))) (k : K)
    (g : G) :
    (fun x ↦ MvPolynomial.map (algebraMap O L) (U x ((single (τ k) 1 - 1 -
      (MvPolynomial.X (κ k) : MvPolynomial J O) • (Polynomial.aeval
        (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) * (single (φ k) 1 - 1))) *
          single g 1)).trace) ∈ 𝒥 := by
  set t : (MvPolynomial J O)[G] := single (τ k) 1 - 1 - (MvPolynomial.X (κ k) : MvPolynomial J O) •
    (Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) * (single (φ k) 1 - 1))
    with ht
  -- The image of the tie times `g` is that of an identity of matrices over `O`.
  let Φ : Matrix σ σ O →ₐ[O] Matrix σ σ (MvPolynomial J O) :=
    (Algebra.ofId O (MvPolynomial J O)).mapMatrix
  have hΦ (x : Y) (g : G) : U x (single g 1) = Φ (u x g) := map_single_one_eq_mapMatrix hU x g
  have haeval (x : Y) (P : Polynomial O) (h : G) :
      U x (Polynomial.aeval (single h 1) P) = Φ (Polynomial.aeval (u x h) P) := by
    rw [← AlgHom.restrictScalars_apply O, ← Polynomial.aeval_algHom_apply,
      AlgHom.restrictScalars_apply, hΦ, Polynomial.aeval_algHom_apply]
  have hcomm (x : Y) : Polynomial.aeval (u x (φ k)) ((Polynomial.X - 1) * ε (κ k)) =
      Polynomial.aeval (u x (φ k)) (ε (κ k)) * (u x (φ k) - 1) := by
    rw [mul_comm, Polynomial.aeval_mul, map_sub, Polynomial.aeval_X, map_one]
  have himage (x : Y) : U x (t * single g 1) =
      Φ ((u x (τ k) - 1) * u x g) - (MvPolynomial.X (κ k) : MvPolynomial J O) •
        Φ (Polynomial.aeval (u x (φ k)) ((Polynomial.X - 1) * ε (κ k)) * u x g) := by
    rw [ht, hcomm]
    simp only [map_mul, map_sub, map_one, map_smul, haeval, hΦ, sub_mul, smul_mul_assoc]
  have hF_Φ (A : Matrix σ σ O) :
      MvPolynomial.map (algebraMap O L) (Φ A).trace =
        MvPolynomial.C (A.map (algebraMap O L)).trace := by
    simp [Φ, ← AddMonoidHom.map_trace, MvPolynomial.algebraMap_eq]
  have htie : (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (t * single g 1)).trace) =
      fun x ↦ MvPolynomial.C (((u x (τ k)).map (algebraMap O L) - 1) *
          (u x g).map (algebraMap O L)).trace -
        MvPolynomial.X (κ k) * MvPolynomial.C ((Polynomial.aeval
          ((u x (φ k)).map (algebraMap O L)) ((Polynomial.X - 1) * ε (κ k)) *
            (u x g).map (algebraMap O L)).trace) := by
    ext1 x
    -- Read the two traces over `L`, then compare the matrices over `L`.
    simp only [himage, Matrix.trace_sub, Matrix.trace_smul, map_sub, smul_eq_mul,
      map_mul (MvPolynomial.map (algebraMap O L)), MvPolynomial.map_X, hF_Φ]
    simp only [← Algebra.coe_ofId, ← AlgHom.mapMatrix_apply, map_mul, map_sub, map_one,
      Polynomial.aeval_algHom_apply]
  rw [htie]
  exact h.tie_mem g k

/-- The algebra of a trace ideal for the $`u(x, g)` read over {lean}`L` contains the families of the
coefficients of the characteristic polynomials of the $`U(x, g)`, read over {lean}`L`. -/
theorem map_charpoly_coeff_mem
    (h : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ κ ε)
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O))) (g : G)
    (n : ℕ) :
    (fun x ↦ MvPolynomial.map (algebraMap O L) ((U x (single g 1)).charpoly.coeff n)) ∈ S := by
  simpa [hU, Matrix.charpoly_map, MvPolynomial.algebraMap_eq] using h.C_charpoly_coeff_mem g n

/-- *The tie ideal against a trace ideal.* Let $`U x : R_J[G] \to M_{\sigma}(R_J)` extend the
matrices $`u(x, g)` over {lean}`O`, and let {lean}`𝒥` be a trace ideal for the $`u(x, g)` read over
{lean}`L`, for {lean}`p`, the $`\tau k`, $`\varphi k`, the indices $`\kappa k` and the
$`\varepsilon j`. Then every element of the tie ideal of the $`U(x)` for {lean}`ρ₀` is the sum of an
element of the left ideal spanned by the $`w` whose trace families
$`x \mapsto \operatorname{tr}(U(x)(w g))`, read over {lean}`L`, lie in {lean}`𝒥` for every
$`g \in G`, and of $`r \rho_0` for some $`r` in the augmentation ideal. -/
theorem tieIdeal_le (h : IsTraceIdeal 𝒥 (fun x g ↦ (u x g).map (algebraMap O L)) p τ φ κ ε)
    (hU : ∀ x g, U x (single g 1) = (u x g).map (algebraMap O (MvPolynomial J O)))
    (ρ₀ : (MvPolynomial J O)[G]) :
    tieIdeal U p κ τ φ ε ρ₀ ≤ Submodule.span (MvPolynomial J O)[G]
        {w | ∀ g : G,
          (fun x ↦ MvPolynomial.map (algebraMap O L) (U x (w * single g 1)).trace) ∈ 𝒥} ⊔
      Submodule.map (LinearMap.mulRight _ ρ₀)
        (RingHom.ker (augmentation (MvPolynomial J O) G)) := by
  refine tieIdeal_le_iff.2 ⟨fun w hw ↦ ?_, fun r _ ↦ ?_, fun k ↦ ?_, fun r hr ↦ ?_⟩
  · refine Submodule.mem_sup_left (Submodule.subset_span fun g ↦ ?_)
    have hw' (x : Y) : U x w = 0 := RingHom.mem_ker.1 (Submodule.mem_iInf _ |>.1 hw x)
    simp [hw', ← Pi.zero_def]
  · refine Submodule.mem_sup_left (Submodule.subset_span fun g ↦ ?_)
    rw [smul_mul_assoc]
    exact h.map_trace_p_smul_mem hU _
  · exact Submodule.mem_sup_left (Submodule.subset_span (h.map_trace_tie_mul_mem hU k))
  · exact Submodule.mem_sup_right ⟨r, hr, rfl⟩

end IsTraceIdeal

end TieIdeal

end TauCeti
