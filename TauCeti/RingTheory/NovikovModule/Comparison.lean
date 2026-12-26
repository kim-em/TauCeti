/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovModule.Tensor.Basic
public import TauCeti.Algebra.Homology.SquareZero.Graded
import scripts.DocRoles

set_option doc.verso true

/-!
# Comparing a kernel product with a product transported along chain maps

Let $`\star` be the product of completed combinations given by a supported product kernel
$`n(p_1, p_2, p_0)` on generators $`S_l` ({name}`TauCeti.NovikovModule.kernelProduct`), and let
$`\star_q` be the product given by a second product kernel $`q(t_1, t_2, t_0)` on generators $`T_l`.
Let $`\varphi_1`, $`\varphi_2`, $`\varphi_0` be kernels from each $`T_l` to $`S_l`, and let
$`\psi_0` be a kernel from $`S_0` back to $`T_0`. Applying $`\varphi_1` and $`\varphi_2`,
multiplying with $`\star` and returning with $`\psi_0` is a kernel map out of the completed tensor
product $`a \otimes b`, with the kernel
$`\sum_p (\varphi_1 \otimes \varphi_2)(t, p) \sum_s n(p_1, p_2, s) \psi_0(s, t_0)`.

In Floer theory the $`S_l` are capped orbits and $`\star` is the pair-of-pants product, the $`T_l`
are critical points of Morse functions with Novikov coefficients and $`\star_q` is the Morse quantum
product, $`\varphi_l` count Piunikhin–Salamon–Schwarz (PSS) half-cylinders from Morse to Floer
complexes, and $`\psi_0` counts PSS half-cylinders in the opposite direction. Attaching PSS planes
to the three ends of a pair of pants and deforming the Hamiltonian perturbation to zero gives a
one-parameter family of three-pointed spheres. One end of the family is the broken configuration
counted by $`\psi_0(\varphi_1(a) \star \varphi_2(b))`; the other is the unperturbed three-pointed
genus-zero problem counted by $`a \star_q b`. The remaining codimension-one boundary points of its
one-dimensional moduli spaces are breakings at the three Morse ends, so counting all boundary points
gives the kernel identity

$`\sum_p (\varphi_1 \otimes \varphi_2)(t, p) \sum_s n(p_1, p_2, s) \psi_0(s, t_0) - q(t_1, t_2, t_0) = (k \eta_0 + D k)(t, t_0)`

for the kernel $`k` counting rigid elements of the family, the output differential $`\eta_0` and the
differential $`D` of the tensor product of the inputs. It gives the chain homotopy

$`\psi_0(\varphi_1(a) \star \varphi_2(b)) - a \star_q b = \eta_0(K(x)) + K(D(x))`,
$`x = a \otimes b`

({forward (full := TauCeti.NovikovModule.kernelMap_kernelProduct_kernelMap_sub_kernelProduct)}`NovikovModule.kernelMap_kernelProduct_kernelMap_sub_kernelProduct`).
This compares the products through the inverse $`\psi_0`, whereas a comparison of products should
move the Morse product forward with $`\varphi_0`. If $`h_0` is a kernel homotopy
$`\varphi_0 \psi_0 - 1 = \delta_0 h_0 + h_0 \delta_0` for the output differential $`\delta_0`, which
a module inverse of the PSS map supplies, then writing $`T = \varphi_1(a) \star \varphi_2(b)`,

$`T - \varphi_0(a \star_q b) = \delta_0(\varphi_0(K(x)) - h_0(T)) + (\varphi_0(K(D(x))) - h_0(\delta_0(T)))`

for homogeneous $`a` and $`b`, when $`\varphi_0` is a chain map of degree zero and $`K` has degree
$`\varepsilon - 1`
({forward (full := TauCeti.NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct)}`NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct`).
When $`T` is itself a chain map, $`\delta_0 T = T D`, this is the chain homotopy
$`T - \varphi_0 Q = \delta_0 (\varphi_0 K - h_0 T) + (\varphi_0 K - h_0 T) D` between the two maps
out of the tensor product. On cocycles both $`D(x)` and $`\delta_0 T` vanish, so the difference is a
coboundary
({forward (full := TauCeti.NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct_mem_coboundaries)}`NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct_mem_coboundaries`),
and the maps induced on degree-wise cohomology by $`\varphi_1`, $`\varphi_2`, $`\varphi_0`
intertwine $`\star_q` with $`\star`
({forward (full := TauCeti.NovikovModule.cohomologyMap_cohomologyProduct_kernelProduct_of_homotopy_inverse)}`NovikovModule.cohomologyMap_cohomologyProduct_kernelProduct_of_homotopy_inverse`).
This is the algebraic form of the multiplicativity of the PSS map. Only the output needs the inverse
kernel $`\psi_0` and the homotopy $`h_0`; the input maps $`\varphi_1` and $`\varphi_2` need no
inverses. Neither product is defined by transporting the other: $`\star` and $`\star_q` are both
given by their own kernels. The kernel identities and potential bounds remain hypotheses: they are
the geometric input from the compactified moduli spaces, and the module inverse of the PSS map.

On finite unions of torsors with invariant kernels, the products are given by matrices $`Q`, $`M` of
Novikov series relative to reference generators
({name (full := TauCeti.NovikovModule.novikovProductOfMatrix)}`NovikovModule.novikovProductOfMatrix`),
the maps by matrices $`\Phi_1`, $`\Phi_2`, $`\Phi_0`, $`\Psi_0` and the differentials by matrices
$`E_1`, $`E_2`, $`E_0`, $`D_0`
({name (full := TauCeti.NovikovModule.novikovMapOfMatrix)}`NovikovModule.novikovMapOfMatrix`). The
kernel identity becomes the identity

$`\sum_i \sum_j \Phi_{1,si} \Phi_{2,tj} \sum_k Q_{ijk} \Psi_{0,kl} - M_{stl} = \sum_m K_{stm} E_{0,ml} + \sum_m E_{1,sm} K_{mtl} + (-1)^{e_1(s_1(s))} \sum_m E_{2,tm} K_{sml}`

between finite sums of Novikov series, which gives the same two homotopies for the products and maps
of the matrices, provided degrees change by even amounts within each orbit of the first input
({forward (full := TauCeti.NovikovModule.novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovProductOfMatrix)}`novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovProductOfMatrix`,
{forward (full := TauCeti.NovikovModule.novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovMapOfMatrix_novikovProductOfMatrix)}`novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovMapOfMatrix_novikovProductOfMatrix`).
This is the form in which counts indexed by classes of a period group enter.

## Main results

* {forward (full := TauCeti.NovikovModule.kernelMap_kernelProduct_kernelMap_sub_kernelProduct)}`NovikovModule.kernelMap_kernelProduct_kernelMap_sub_kernelProduct`:
  a kernel homotopy between the transported kernel and $`q` gives a chain homotopy between
  $`\psi_0(\varphi_1(a) \star \varphi_2(b))` and $`a \star_q b`.
* {forward (full := TauCeti.NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct)}`NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct`:
  combined with a homotopy $`\varphi_0 \psi_0 - 1 = \delta_0 h_0 + h_0 \delta_0`, it gives a
  homotopy between $`\varphi_1(a) \star \varphi_2(b)` and $`\varphi_0(a \star_q b)`.
* {forward (full := TauCeti.NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct_mem_coboundaries)}`NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct_mem_coboundaries`:
  on cocycles the two differ by a coboundary.
* {forward (full := TauCeti.NovikovModule.cohomologyMap_cohomologyProduct_kernelProduct_of_homotopy_inverse)}`NovikovModule.cohomologyMap_cohomologyProduct_kernelProduct_of_homotopy_inverse`:
  the maps induced on cohomology by $`\varphi_1`, $`\varphi_2`, $`\varphi_0` intertwine the two
  products.
* {forward (full := TauCeti.NovikovModule.novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovProductOfMatrix)}`novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovProductOfMatrix`
  and
  {forward (full := TauCeti.NovikovModule.novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovMapOfMatrix_novikovProductOfMatrix)}`novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovMapOfMatrix_novikovProductOfMatrix`:
  the two homotopies for matrices of Novikov series.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  comparison of the pair-of-pants product with the quantum product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, the chapter on Floer
  homology and the Piunikhin–Salamon–Schwarz isomorphism.
-/

public section

noncomputable section

namespace TauCeti

namespace NovikovModule

variable {R S₁ S₂ S₀ T₁ T₂ T₀ : Type*} [CommRing R]
  {F₁ : S₁ → ℝ} {F₂ : S₂ → ℝ} {F₀ : S₀ → ℝ} {G₁ : T₁ → ℝ} {G₂ : T₂ → ℝ} {G₀ : T₀ → ℝ}
  {C Cq C₁ C₂ C₀ Cψ Ck Ch Cδ Cη : ℝ}
  {n : S₁ → S₂ → S₀ → R} {q : T₁ → T₂ → T₀ → R}
  {φ₁ : T₁ → S₁ → R} {φ₂ : T₂ → S₂ → R} {φ₀ : T₀ → S₀ → R} {ψ₀ : S₀ → T₀ → R}
  {k : T₁ × T₂ → T₀ → R} {h₀ : S₀ → S₀ → R} {δ₀ : S₀ → S₀ → R} {η₀ : T₀ → T₀ → R}
  (hn : ∀ p₁ p₂ p₀, n p₁ p₂ p₀ ≠ 0 → F₀ p₀ ≤ F₁ p₁ + F₂ p₂ + C)
  (hfin : ∀ p₁ p₂, n p₁ p₂ ∈ NovikovModule R F₀)
  (hq : ∀ t₁ t₂ t₀, q t₁ t₂ t₀ ≠ 0 → G₀ t₀ ≤ G₁ t₁ + G₂ t₂ + Cq)
  (hqfin : ∀ t₁ t₂, q t₁ t₂ ∈ NovikovModule R G₀)
  (hφ₁ : ∀ t p, φ₁ t p ≠ 0 → F₁ p ≤ G₁ t + C₁) (hφ₁fin : ∀ t, φ₁ t ∈ NovikovModule R F₁)
  (hφ₂ : ∀ t p, φ₂ t p ≠ 0 → F₂ p ≤ G₂ t + C₂) (hφ₂fin : ∀ t, φ₂ t ∈ NovikovModule R F₂)
  (hφ₀ : ∀ t p, φ₀ t p ≠ 0 → F₀ p ≤ G₀ t + C₀) (hφ₀fin : ∀ t, φ₀ t ∈ NovikovModule R F₀)
  (hψ₀ : ∀ p t, ψ₀ p t ≠ 0 → G₀ t ≤ F₀ p + Cψ) (hψ₀fin : ∀ p, ψ₀ p ∈ NovikovModule R G₀)
  (hk : ∀ (t : T₁ × T₂) t₀, k t t₀ ≠ 0 → G₀ t₀ ≤ G₁ t.1 + G₂ t.2 + Ck)
  (hkfin : ∀ t, k t ∈ NovikovModule R G₀)
  (hh₀ : ∀ p p', h₀ p p' ≠ 0 → F₀ p' ≤ F₀ p + Ch) (hh₀fin : ∀ p, h₀ p ∈ NovikovModule R F₀)
  (hδ₀ : ∀ p p', δ₀ p p' ≠ 0 → F₀ p' ≤ F₀ p + Cδ) (hδ₀fin : ∀ p, δ₀ p ∈ NovikovModule R F₀)
  (hη₀ : ∀ t t', η₀ t t' ≠ 0 → G₀ t' ≤ G₀ t + Cη) (hη₀fin : ∀ t, η₀ t ∈ NovikovModule R G₀)

section Homotopy

/-- *Comparison through the inverse, up to homotopy.* Let {lean}`n` and {lean}`q` be product
kernels, let {lean}`φ₁`, {lean}`φ₂` be kernels from the input generators of {lean}`q` to those of
{lean}`n`, let {lean}`ψ₀` be a kernel from the output generators of {lean}`n` to those of {lean}`q`,
let {lean}`η₀` be a kernel on the output generators of {lean}`q`, and let {lean}`D` be a kernel on
pairs of input generators of {lean}`q`. If a kernel {lean}`k` is a kernel homotopy,

$`\sum_p (\varphi_1 \otimes \varphi_2)(t, p) \sum_s n(p_1, p_2, s) \psi_0(s, t_0) - q(t_1, t_2, t_0) = (k \eta_0 + D k)(t, t_0)`,

then its kernel map $`K` is a homotopy between the two maps out of the tensor product: for
$`x = a \otimes b`,
$`\psi_0(\varphi_1(a) \star \varphi_2(b)) - a \star_q b = \eta_0(K(x)) + K(D(x))`. -/
theorem kernelMap_kernelProduct_kernelMap_sub_kernelProduct
    {D : T₁ × T₂ → T₁ × T₂ → R} {CD : ℝ}
    (hD : ∀ t t', D t t' ≠ 0 → G₁ t'.1 + G₂ t'.2 ≤ G₁ t.1 + G₂ t.2 + CD)
    (hDfin : ∀ t, D t ∈ NovikovModule R fun t' : T₁ × T₂ => G₁ t'.1 + G₂ t'.2)
    (hcomp : ∀ (t : T₁ × T₂) t₀,
      kernelComp (kernelComp (kernelTensor φ₁ φ₂) fun p : S₁ × S₂ => n p.1 p.2) ψ₀ t t₀ -
          q t.1 t.2 t₀ =
        kernelComp k η₀ t t₀ + kernelComp D k t t₀)
    (a : NovikovModule R G₁) (b : NovikovModule R G₂) :
    kernelMap hψ₀ hψ₀fin
          (kernelProduct hn hfin (kernelMap hφ₁ hφ₁fin a) (kernelMap hφ₂ hφ₂fin b)) -
        kernelProduct hq hqfin a b =
      kernelMap hη₀ hη₀fin (kernelMap hk hkfin (tensor a b)) +
        kernelMap hk hkfin (kernelMap hD hDfin (tensor a b)) := by
  -- Both sides of the comparison are kernel maps out of the tensor product, of the transported
  -- kernel and of `q`.
  have hn₂ (p : S₁ × S₂) (p₀ : S₀) (h : n p.1 p.2 p₀ ≠ 0) : F₀ p₀ ≤ F₁ p.1 + F₂ p.2 + C :=
    hn p.1 p.2 p₀ h
  have hq₂ (t : T₁ × T₂) (t₀ : T₀) (h : q t.1 t.2 t₀ ≠ 0) : G₀ t₀ ≤ G₁ t.1 + G₂ t.2 + Cq :=
    hq t.1 t.2 t₀ h
  have hT (t : T₁ × T₂) (p : S₁ × S₂) (h : kernelTensor φ₁ φ₂ t p ≠ 0) :
      F₁ p.1 + F₂ p.2 ≤ G₁ t.1 + G₂ t.2 + (C₁ + C₂) :=
    potential_le_of_kernelTensor_ne_zero hφ₁ hφ₂ h
  have hTfin := kernelTensor_mem hφ₁fin hφ₂fin
  have hτ (t : T₁ × T₂) (p₀ : S₀)
      (h : kernelComp (kernelTensor φ₁ φ₂) (fun p : S₁ × S₂ => n p.1 p.2) t p₀ ≠ 0) :
      F₀ p₀ ≤ G₁ t.1 + G₂ t.2 + (C₁ + C₂ + C) := by
    linarith [potential_le_of_kernelComp_ne_zero (hT t) (hn₂ · p₀) h]
  have hτfin (t : T₁ × T₂) := kernelComp_mem hn₂ (fun p => hfin p.1 p.2) (hTfin t)
  have hτψ (t : T₁ × T₂) (t₀ : T₀)
      (h : kernelComp (kernelComp (kernelTensor φ₁ φ₂) fun p : S₁ × S₂ => n p.1 p.2) ψ₀ t t₀ ≠
        0) :
      G₀ t₀ ≤ G₁ t.1 + G₂ t.2 + (C₁ + C₂ + C + Cψ) := by
    linarith [potential_le_of_kernelComp_ne_zero (hτ t) (hψ₀ · t₀) h]
  rw [kernelProduct_eq_kernelMap_tensor hn hfin hn₂ (fun p => hfin p.1 p.2),
    ← kernelMap_kernelTensor_tensor hφ₁ hφ₁fin hφ₂ hφ₂fin hT hTfin,
    kernelMap_kernelMap hT hTfin hn₂ (fun p => hfin p.1 p.2) hτ hτfin,
    kernelMap_kernelMap hτ hτfin hψ₀ hψ₀fin hτψ fun t => kernelComp_mem hψ₀ hψ₀fin (hτfin t),
    kernelProduct_eq_kernelMap_tensor hq hqfin hq₂ fun t => hqfin t.1 t.2]
  exact kernelMap_sub_kernelMap _ _ _ _ hk hkfin hD hDfin hη₀ hη₀fin hcomp _

include hψ₀ hψ₀fin in
/-- *Comparison along the chain maps, up to homotopy.* Under the kernel homotopy of
{name}`NovikovModule.kernelMap_kernelProduct_kernelMap_sub_kernelProduct`, suppose that {lean}`h₀`
is a kernel homotopy between $`\varphi_0 \psi_0` and the identity on the output generators of
{lean}`n`,

$`\sum_t \psi_0(p, t) \varphi_0(t, p') - [p = p'] = (h_0 \delta_0 + \delta_0 h_0)(p, p')`,

that {lean}`k` has degree $`\varepsilon - 1` for degree functions {lean}`e₁`, {lean}`e₂`,
{lean}`e₀`, and that {lean}`φ₀` commutes with the differentials {lean}`η₀` and {lean}`δ₀` on
homogeneous combinations. Then for homogeneous {lean}`a` and {lean}`b`, with $`x = a \otimes b` and
$`T = \varphi_1(a) \star \varphi_2(b)`,

$`T - \varphi_0(a \star_q b) = \delta_0(\varphi_0(K(x)) - h_0(T)) + (\varphi_0(K(D(x))) - h_0(\delta_0(T)))`.

When $`T` commutes with the differentials, $`\delta_0 T = T D`, the right-hand side is
$`\delta_0 (\varphi_0 K - h_0 T)(x) + (\varphi_0 K - h_0 T)(D(x))`. -/
theorem kernelProduct_kernelMap_sub_kernelMap_kernelProduct [DecidableEq S₀]
    {e₁ : T₁ → ℤ} {e₂ : T₂ → ℤ} {e₀ : T₀ → ℤ} {ε : ℤ}
    {D : T₁ × T₂ → T₁ × T₂ → R} {CD : ℝ}
    (hD : ∀ t t', D t t' ≠ 0 → G₁ t'.1 + G₂ t'.2 ≤ G₁ t.1 + G₂ t.2 + CD)
    (hDfin : ∀ t, D t ∈ NovikovModule R fun t' : T₁ × T₂ => G₁ t'.1 + G₂ t'.2)
    (hkd : ∀ (t : T₁ × T₂) t₀, k t t₀ ≠ 0 → e₀ t₀ = e₁ t.1 + e₂ t.2 + (ε - 1))
    (hφ₀D : ∀ {i : ℤ} {a : NovikovModule R G₀}, a ∈ gradeBy R G₀ e₀ i →
      kernelMap hδ₀ hδ₀fin (kernelMap hφ₀ hφ₀fin a) =
        kernelMap hφ₀ hφ₀fin (kernelMap hη₀ hη₀fin a))
    (hcomp : ∀ (t : T₁ × T₂) t₀,
      kernelComp (kernelComp (kernelTensor φ₁ φ₂) fun p : S₁ × S₂ => n p.1 p.2) ψ₀ t t₀ -
          q t.1 t.2 t₀ =
        kernelComp k η₀ t t₀ + kernelComp D k t t₀)
    (hinv : ∀ p p', kernelComp ψ₀ φ₀ p p' - (if p = p' then 1 else 0) =
      kernelComp h₀ δ₀ p p' + kernelComp δ₀ h₀ p p')
    {i j : ℤ} {a : NovikovModule R G₁} (ha : a ∈ gradeBy R G₁ e₁ i)
    {b : NovikovModule R G₂} (hb : b ∈ gradeBy R G₂ e₂ j) :
    kernelProduct hn hfin (kernelMap hφ₁ hφ₁fin a) (kernelMap hφ₂ hφ₂fin b) -
        kernelMap hφ₀ hφ₀fin (kernelProduct hq hqfin a b) =
      kernelMap hδ₀ hδ₀fin (kernelMap hφ₀ hφ₀fin (kernelMap hk hkfin (tensor a b)) -
          kernelMap hh₀ hh₀fin
            (kernelProduct hn hfin (kernelMap hφ₁ hφ₁fin a) (kernelMap hφ₂ hφ₂fin b))) +
        (kernelMap hφ₀ hφ₀fin (kernelMap hk hkfin (kernelMap hD hDfin (tensor a b))) -
          kernelMap hh₀ hh₀fin (kernelMap hδ₀ hδ₀fin
            (kernelProduct hn hfin (kernelMap hφ₁ hφ₁fin a) (kernelMap hφ₂ hφ₂fin b)))) := by
  -- The comparison through the inverse `ψ₀`.
  have hψ := kernelMap_kernelProduct_kernelMap_sub_kernelProduct hn hfin hq hqfin hφ₁ hφ₁fin hφ₂
    hφ₂fin hψ₀ hψ₀fin hk hkfin hη₀ hη₀fin hD hDfin hcomp a b
  -- The homotopy inverse: `φ₀ (ψ₀ y) - y = δ₀ (h₀ y) + h₀ (δ₀ y)`.
  have hψφ (p p' : S₀) (h : kernelComp ψ₀ φ₀ p p' ≠ 0) : F₀ p' ≤ F₀ p + (Cψ + C₀) := by
    linarith [potential_le_of_kernelComp_ne_zero (hψ₀ p) (hφ₀ · p') h]
  have hψφfin (p : S₀) := kernelComp_mem hφ₀ hφ₀fin (hψ₀fin p)
  have hid := kernelMap_sub_kernelMap hψφ hψφfin
    (fun p p' h => potential_le_of_diagonal_ne_zero (s := fun _ => (1 : R)) h)
    (diagonal_mem fun _ => 1) hh₀ hh₀fin hδ₀ hδ₀fin hδ₀ hδ₀fin hinv
    (kernelProduct hn hfin (kernelMap hφ₁ hφ₁fin a) (kernelMap hφ₂ hφ₂fin b))
  rw [← kernelMap_kernelMap hψ₀ hψ₀fin hφ₀ hφ₀fin hψφ hψφfin, kernelMap_eq_id,
    LinearMap.id_apply] at hid
  -- `φ₀` is a chain map on the homogeneous combination `K x`, of degree `i + j + (ε - 1)`.
  have hφη := hφ₀D (kernelMap_mem_gradeBy hk hkfin (d₁ := fun t : T₁ × T₂ => e₁ t.1 + e₂ t.2) hkd
    (tensor_mem_gradeBy ha hb))
  -- Substitute `a ⋆_q b = ψ₀ T - η₀ (K x) - K (D x)`, move `φ₀` past `η₀`, and substitute
  -- `φ₀ (ψ₀ T) = T + δ₀ (h₀ T) + h₀ (δ₀ T)`.
  rw [eq_sub_of_add_eq (sub_eq_iff_eq_add'.1 hψ).symm, map_sub, map_add, ← hφη,
    eq_add_of_sub_eq' hid, map_sub]
  abel

end Homotopy

section Cohomology

variable [DecidableEq S₀] [DecidableEq T₁] [DecidableEq T₂]
  {d₁ : S₁ → ℤ} {d₂ : S₂ → ℤ} {d₀ : S₀ → ℤ} {e₁ : T₁ → ℤ} {e₂ : T₂ → ℤ} {e₀ : T₀ → ℤ} {ε : ℤ}
  {δ₁ : S₁ → S₁ → R} {δ₂ : S₂ → S₂ → R} {η₁ : T₁ → T₁ → R} {η₂ : T₂ → T₂ → R}
  {E₁ E₂ E₁' E₂' : ℝ}
  (hδ₁ : ∀ p p', δ₁ p p' ≠ 0 → F₁ p' ≤ F₁ p + E₁) (hδ₁fin : ∀ p, δ₁ p ∈ NovikovModule R F₁)
  (hδ₂ : ∀ p p', δ₂ p p' ≠ 0 → F₂ p' ≤ F₂ p + E₂) (hδ₂fin : ∀ p, δ₂ p ∈ NovikovModule R F₂)
  (hη₁ : ∀ t t', η₁ t t' ≠ 0 → G₁ t' ≤ G₁ t + E₁') (hη₁fin : ∀ t, η₁ t ∈ NovikovModule R G₁)
  (hη₂ : ∀ t t', η₂ t t' ≠ 0 → G₂ t' ≤ G₂ t + E₂') (hη₂fin : ∀ t, η₂ t ∈ NovikovModule R G₂)
  {hndeg : ∀ {i j : ℤ} {a : NovikovModule R F₁} {b : NovikovModule R F₂},
    a ∈ gradeBy R F₁ d₁ i → b ∈ gradeBy R F₂ d₂ j →
      kernelProduct hn hfin a b ∈ gradeBy R F₀ d₀ (i + j + ε)}
  {hnL : ∀ {i : ℤ} {a : NovikovModule R F₁}, a ∈ gradeBy R F₁ d₁ i → ∀ b,
    kernelMap hδ₀ hδ₀fin (kernelProduct hn hfin a b) =
      kernelProduct hn hfin (kernelMap hδ₁ hδ₁fin a) b +
        negOnePowCast R i • kernelProduct hn hfin a (kernelMap hδ₂ hδ₂fin b)}
  {hqdeg : ∀ {i j : ℤ} {a : NovikovModule R G₁} {b : NovikovModule R G₂},
    a ∈ gradeBy R G₁ e₁ i → b ∈ gradeBy R G₂ e₂ j →
      kernelProduct hq hqfin a b ∈ gradeBy R G₀ e₀ (i + j + ε)}
  {hqL : ∀ {i : ℤ} {a : NovikovModule R G₁}, a ∈ gradeBy R G₁ e₁ i → ∀ b,
    kernelMap hη₀ hη₀fin (kernelProduct hq hqfin a b) =
      kernelProduct hq hqfin (kernelMap hη₁ hη₁fin a) b +
        negOnePowCast R i • kernelProduct hq hqfin a (kernelMap hη₂ hη₂fin b)}
  {hφ₁deg : ∀ {i : ℤ} {a : NovikovModule R G₁}, a ∈ gradeBy R G₁ e₁ i →
    kernelMap hφ₁ hφ₁fin a ∈ gradeBy R F₁ d₁ i}
  {hφ₁D : ∀ {i : ℤ} {a : NovikovModule R G₁}, a ∈ gradeBy R G₁ e₁ i →
    kernelMap hδ₁ hδ₁fin (kernelMap hφ₁ hφ₁fin a) = kernelMap hφ₁ hφ₁fin (kernelMap hη₁ hη₁fin a)}
  {hφ₂deg : ∀ {i : ℤ} {a : NovikovModule R G₂}, a ∈ gradeBy R G₂ e₂ i →
    kernelMap hφ₂ hφ₂fin a ∈ gradeBy R F₂ d₂ i}
  {hφ₂D : ∀ {i : ℤ} {a : NovikovModule R G₂}, a ∈ gradeBy R G₂ e₂ i →
    kernelMap hδ₂ hδ₂fin (kernelMap hφ₂ hφ₂fin a) = kernelMap hφ₂ hφ₂fin (kernelMap hη₂ hη₂fin a)}
  {hφ₀deg : ∀ {i : ℤ} {a : NovikovModule R G₀}, a ∈ gradeBy R G₀ e₀ i →
    kernelMap hφ₀ hφ₀fin a ∈ gradeBy R F₀ d₀ i}
  {hφ₀D : ∀ {i : ℤ} {a : NovikovModule R G₀}, a ∈ gradeBy R G₀ e₀ i →
    kernelMap hδ₀ hδ₀fin (kernelMap hφ₀ hφ₀fin a) =
      kernelMap hφ₀ hφ₀fin (kernelMap hη₀ hη₀fin a)}

variable (hndeg hnL hφ₁deg hφ₁D hφ₂deg hφ₂D hφ₀deg hφ₀D) in
include hψ₀ hψ₀fin hk hkfin hh₀ hh₀fin hη₀ hη₀fin hndeg hnL hφ₁deg hφ₁D hφ₂deg hφ₂D hφ₀deg hφ₀D in
/-- *Comparison along the chain maps, on cocycles.* Under the kernel homotopies of
{name}`NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct`, for the Koszul tensor
differential $`D = \eta_1 \otimes 1 + (-1)^{e_1} \otimes \eta_2`, suppose that the product $`\star`
obeys the Leibniz rule and shifts degree by {lean}`ε`, that {lean}`φ₁`, {lean}`φ₂`, {lean}`φ₀`
preserve degrees and commute with the differentials, and that {lean}`h₀` lowers degree by one. Then
for cocycles {lean}`a` and {lean}`b` of degrees {lean}`i` and {lean}`j`, the difference
$`\varphi_1(a) \star \varphi_2(b) - \varphi_0(a \star_q b)` is a coboundary of degree
$`i + j + \varepsilon`. -/
theorem kernelProduct_kernelMap_sub_kernelMap_kernelProduct_mem_coboundaries
    (hkd : ∀ (t : T₁ × T₂) t₀, k t t₀ ≠ 0 → e₀ t₀ = e₁ t.1 + e₂ t.2 + (ε - 1))
    (hh₀d : ∀ p p', h₀ p p' ≠ 0 → d₀ p' = d₀ p - 1)
    (hcomp : ∀ (t : T₁ × T₂) t₀,
      kernelComp (kernelComp (kernelTensor φ₁ φ₂) fun p : S₁ × S₂ => n p.1 p.2) ψ₀ t t₀ -
          q t.1 t.2 t₀ =
        kernelComp k η₀ t t₀ + kernelComp (tensorDifferential e₁ η₁ η₂) k t t₀)
    (hinv : ∀ p p', kernelComp ψ₀ φ₀ p p' - (if p = p' then 1 else 0) =
      kernelComp h₀ δ₀ p p' + kernelComp δ₀ h₀ p p')
    {i j : ℤ} {a : NovikovModule R G₁}
    (ha : a ∈ (kernelMap hη₁ hη₁fin).cocycles (gradeBy R G₁ e₁) i)
    {b : NovikovModule R G₂} (hb : b ∈ (kernelMap hη₂ hη₂fin).cocycles (gradeBy R G₂ e₂) j) :
    kernelProduct hn hfin (kernelMap hφ₁ hφ₁fin a) (kernelMap hφ₂ hφ₂fin b) -
        kernelMap hφ₀ hφ₀fin (kernelProduct hq hqfin a b) ∈
      (kernelMap hδ₀ hδ₀fin).coboundaries (gradeBy R F₀ d₀) (i + j + ε) := by
  rw [LinearMap.mem_cocycles_iff] at ha hb
  have hD (t t' : T₁ × T₂) (h : tensorDifferential e₁ η₁ η₂ t t' ≠ 0) :=
    potential_le_of_tensorDifferential_ne_zero hη₁ hη₂ h
  have hDfin := tensorDifferential_mem (d₁ := e₁) hη₁fin hη₂fin
  -- The tensor product of two cocycles is a cocycle.
  have hx : kernelMap hD hDfin (tensor a b) = 0 := by
    rw [kernelMap_tensorDifferential_tensor hη₁ hη₁fin hη₂ hη₂fin hD hDfin ha.2, ha.1, hb.1]
    simp
  -- The product of the images of two cocycles is a cocycle.
  have hT : kernelMap hδ₀ hδ₀fin
      (kernelProduct hn hfin (kernelMap hφ₁ hφ₁fin a) (kernelMap hφ₂ hφ₂fin b)) = 0 := by
    rw [hnL (hφ₁deg ha.2), hφ₁D ha.2, hφ₂D hb.2, ha.1, hb.1]
    simp
  rw [kernelProduct_kernelMap_sub_kernelMap_kernelProduct hn hfin hq hqfin hφ₁ hφ₁fin hφ₂ hφ₂fin
      hφ₀ hφ₀fin hψ₀ hψ₀fin hk hkfin hh₀ hh₀fin hδ₀ hδ₀fin hη₀ hη₀fin hD hDfin hkd hφ₀D hcomp hinv
      ha.2 hb.2, hx, hT]
  simp only [map_zero, sub_self, add_zero]
  refine LinearMap.mem_coboundaries_iff.2 ⟨_, Submodule.sub_mem _ ?_ ?_, rfl⟩
  · have hdeg : i + j + (ε - 1) = i + j + ε - 1 := by ring
    exact hdeg ▸ hφ₀deg (kernelMap_mem_gradeBy hk hkfin
      (d₁ := fun t : T₁ × T₂ => e₁ t.1 + e₂ t.2) hkd (tensor_mem_gradeBy ha.2 hb.2))
  · simpa only [sub_eq_add_neg] using kernelMap_mem_gradeBy hh₀ hh₀fin
      (fun p p' h => by rw [hh₀d p p' h, sub_eq_add_neg]) (hndeg (hφ₁deg ha.2) (hφ₂deg hb.2))

include hψ₀ hψ₀fin hk hkfin hh₀ hh₀fin in
/-- *Multiplicativity on cohomology.* Let $`\star` and $`\star_q` be products obeying the Leibniz
rule and shifting degree by {lean}`ε`, so that they induce products on degree-wise cohomology, and
let {lean}`φ₁`, {lean}`φ₂`, {lean}`φ₀` be degree-preserving kernel maps commuting with the
differentials, so that they induce maps on cohomology. Suppose that a kernel {lean}`k` of degree
$`\varepsilon - 1` is a kernel homotopy,

$`\sum_p (\varphi_1 \otimes \varphi_2)(t, p) \sum_s n(p_1, p_2, s) \psi_0(s, t_0) - q(t_1, t_2, t_0) = (k \eta_0 + D k)(t, t_0)`,

for the tensor differential $`D = \eta_1 \otimes 1 + (-1)^{e_1} \otimes \eta_2` and a kernel
{lean}`ψ₀` back from the output of $`\star`, and that a kernel {lean}`h₀` lowering degree by one is
a kernel homotopy $`\varphi_0 \psi_0 - 1 = \delta_0 h_0 + h_0 \delta_0`. Then the induced maps
intertwine the products on cohomology: $`\varphi_0(x \star_q y) = \varphi_1(x) \star \varphi_2(y)`
for all classes {lean}`x` of degree {lean}`i` and {lean}`y` of degree {lean}`j`. -/
theorem cohomologyMap_cohomologyProduct_kernelProduct_of_homotopy_inverse
    (hkd : ∀ (t : T₁ × T₂) t₀, k t t₀ ≠ 0 → e₀ t₀ = e₁ t.1 + e₂ t.2 + (ε - 1))
    (hh₀d : ∀ p p', h₀ p p' ≠ 0 → d₀ p' = d₀ p - 1)
    (hcomp : ∀ (t : T₁ × T₂) t₀,
      kernelComp (kernelComp (kernelTensor φ₁ φ₂) fun p : S₁ × S₂ => n p.1 p.2) ψ₀ t t₀ -
          q t.1 t.2 t₀ =
        kernelComp k η₀ t t₀ + kernelComp (tensorDifferential e₁ η₁ η₂) k t t₀)
    (hinv : ∀ p p', kernelComp ψ₀ φ₀ p p' - (if p = p' then 1 else 0) =
      kernelComp h₀ δ₀ p p' + kernelComp δ₀ h₀ p p')
    {i j l : ℤ} (hl : i + j + ε = l)
    (x : (kernelMap hη₁ hη₁fin).cohomology (gradeBy R G₁ e₁) i)
    (y : (kernelMap hη₂ hη₂fin).cohomology (gradeBy R G₂ e₂) j) :
    LinearMap.cohomologyMap (kernelMap hφ₀ hφ₀fin) hφ₀deg hφ₀D l
        (LinearMap.cohomologyProduct (kernelProduct hq hqfin) hqdeg hqL hl x y) =
      LinearMap.cohomologyProduct (kernelProduct hn hfin) hndeg hnL hl
        (LinearMap.cohomologyMap (kernelMap hφ₁ hφ₁fin) hφ₁deg hφ₁D i x)
        (LinearMap.cohomologyMap (kernelMap hφ₂ hφ₂fin) hφ₂deg hφ₂D j y) := by
  subst hl
  refine LinearMap.cohomologyMap_cohomologyProduct rfl (fun ha hb => ?_) x y
  rw [← neg_sub]
  exact Submodule.neg_mem _
    (kernelProduct_kernelMap_sub_kernelMap_kernelProduct_mem_coboundaries hn hfin hq hqfin hφ₁
      hφ₁fin hφ₂ hφ₂fin hφ₀ hφ₀fin hψ₀ hψ₀fin hk hkfin hh₀ hh₀fin hδ₀ hδ₀fin hη₀ hη₀fin hδ₁ hδ₁fin
      hδ₂ hδ₂fin hη₁ hη₁fin hη₂ hη₂fin hndeg hnL hφ₁deg hφ₁D hφ₂deg hφ₂D hφ₀deg hφ₀D hkd hh₀d
      hcomp hinv ha hb)

end Cohomology

section Matrix

variable {R H ι₁ ι₂ ι₀ κ₁ κ₂ κ₀ : Type*} [CommRing R] [AddCommGroup H] {N : H →+ ℝ}
  {P₁ : ι₁ → Type*} {P₂ : ι₂ → Type*} {P₀ : ι₀ → Type*}
  {T₁ : κ₁ → Type*} {T₂ : κ₂ → Type*} {T₀ : κ₀ → Type*}
  [∀ i, AddTorsor H (P₁ i)] [∀ j, AddTorsor H (P₂ j)] [∀ k, AddTorsor H (P₀ k)]
  [∀ s, AddTorsor H (T₁ s)] [∀ t, AddTorsor H (T₂ t)] [∀ l, AddTorsor H (T₀ l)]
  {F₁ : (Σ i, P₁ i) → ℝ} {F₂ : (Σ j, P₂ j) → ℝ} {F₀ : (Σ k, P₀ k) → ℝ}
  {G₁ : (Σ s, T₁ s) → ℝ} {G₂ : (Σ t, T₂ t) → ℝ} {G₀ : (Σ l, T₀ l) → ℝ}
  (hF₁ : ∀ i h (p : P₁ i), F₁ ⟨i, h +ᵥ p⟩ = F₁ ⟨i, p⟩ - N h)
  (hF₂ : ∀ j h (p : P₂ j), F₂ ⟨j, h +ᵥ p⟩ = F₂ ⟨j, p⟩ - N h)
  (hF₀ : ∀ k h (p : P₀ k), F₀ ⟨k, h +ᵥ p⟩ = F₀ ⟨k, p⟩ - N h)
  (hG₁ : ∀ s h (p : T₁ s), G₁ ⟨s, h +ᵥ p⟩ = G₁ ⟨s, p⟩ - N h)
  (hG₂ : ∀ t h (p : T₂ t), G₂ ⟨t, h +ᵥ p⟩ = G₂ ⟨t, p⟩ - N h)
  (hG₀ : ∀ l h (p : T₀ l), G₀ ⟨l, h +ᵥ p⟩ = G₀ ⟨l, p⟩ - N h)
  (r₁ : ∀ i, P₁ i) (r₂ : ∀ j, P₂ j) (r₀ : ∀ k, P₀ k)
  (s₁ : ∀ s, T₁ s) (s₂ : ∀ t, T₂ t) (s₀ : ∀ l, T₀ l)
  [Fintype ι₁] [Fintype ι₂] [Fintype ι₀] [Fintype κ₁] [Fintype κ₂]

/-- In reference coordinates, the image of $`\Phi_1(a) \star \Phi_2(b)` under the map of {lean}`Ψ₀`
is $`\sum_s \sum_t a_s b_t \sum_i \sum_j \Phi_{1,si} \Phi_{2,tj} \sum_k Q_{ijk} \Psi_{0,kl}`. -/
private theorem coordinates_novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix
    [Finite κ₀] (Q : ι₁ → ι₂ → ι₀ → NovikovSeries R H N)
    (Φ₁ : Matrix κ₁ ι₁ (NovikovSeries R H N)) (Φ₂ : Matrix κ₂ ι₂ (NovikovSeries R H N))
    (Ψ₀ : Matrix ι₀ κ₀ (NovikovSeries R H N))
    (a : NovikovModule R G₁) (b : NovikovModule R G₂) (l : κ₀) :
    coordinates hG₀ s₀ (novikovMapOfMatrix hF₀ hG₀ r₀ s₀ Ψ₀
        (novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q (novikovMapOfMatrix hG₁ hF₁ s₁ r₁ Φ₁ a)
          (novikovMapOfMatrix hG₂ hF₂ s₂ r₂ Φ₂ b))) l =
      ∑ s, ∑ t, coordinates hG₁ s₁ a s * coordinates hG₂ s₂ b t *
        ∑ i, ∑ j, Φ₁ s i * Φ₂ t j * ∑ k, Q i j k * Ψ₀ k l := by
  rw [coordinates_novikovMapOfMatrix_novikovProductOfMatrix]
  simp only [coordinates_novikovMapOfMatrix]
  set x := coordinates hG₁ s₁ a
  set y := coordinates hG₂ s₂ b
  -- Expand both sides into sums over `(i, j, s, t)` of the same products, and reorder the sums.
  suffices key : ∀ c : ι₁ → ι₂ → NovikovSeries R H N,
      ∑ i, ∑ j, (∑ s, x s * Φ₁ s i) * (∑ t, y t * Φ₂ t j) * c i j =
        ∑ s, ∑ t, x s * y t * ∑ i, ∑ j, Φ₁ s i * Φ₂ t j * c i j
    from key _
  intro c
  calc ∑ i, ∑ j, (∑ s, x s * Φ₁ s i) * (∑ t, y t * Φ₂ t j) * c i j
      = ∑ i, ∑ j, ∑ s, ∑ t, x s * y t * (Φ₁ s i * Φ₂ t j * c i j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ i, ∑ s, ∑ t, ∑ j, x s * y t * (Φ₁ s i * Φ₂ t j * c i j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s, ∑ t, ∑ i, ∑ j, x s * y t * (Φ₁ s i * Φ₂ t j * c i j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

variable [Fintype κ₀]
  (Q : ι₁ → ι₂ → ι₀ → NovikovSeries R H N) (M : κ₁ → κ₂ → κ₀ → NovikovSeries R H N)
  (Φ₁ : Matrix κ₁ ι₁ (NovikovSeries R H N)) (Φ₂ : Matrix κ₂ ι₂ (NovikovSeries R H N))
  (Ψ₀ : Matrix ι₀ κ₀ (NovikovSeries R H N)) (K : κ₁ → κ₂ → κ₀ → NovikovSeries R H N)
  (E₁ : Matrix κ₁ κ₁ (NovikovSeries R H N)) (E₂ : Matrix κ₂ κ₂ (NovikovSeries R H N))
  (E₀ : Matrix κ₀ κ₀ (NovikovSeries R H N))

/-- *Comparison through the inverse, for matrices of Novikov series.* Let {lean}`Q` be the matrix of
a product $`\star` on generators $`P_l` and {lean}`M` that of a product $`\star_M` on generators
$`T_l`, let {lean}`Φ₁`, {lean}`Φ₂` be the matrices of maps from the inputs of $`\star_M` to those of
$`\star`, {lean}`Ψ₀` that of a map from the output of $`\star` to that of $`\star_M`, {lean}`E₁`,
{lean}`E₂`, {lean}`E₀` those of maps on the inputs and the output of $`\star_M`, and {lean}`K` the
matrix of a product with the inputs and the output of $`\star_M`, all relative to reference
generators. Grade the first input of $`\star_M` by {lean}`e₁`, with even changes of degree within
each orbit. If the matrices obey the comparison identity

$`\sum_i \sum_j \Phi_{1,si} \Phi_{2,tj} \sum_k Q_{ijk} \Psi_{0,kl} - M_{stl} = \sum_m K_{stm} E_{0,ml} + \sum_m E_{1,sm} K_{mtl} + (-1)^{e_1(s_1(s))} \sum_m E_{2,tm} K_{sml}`,

which in Floer theory is the count of the ends of the one-dimensional moduli spaces of the PSS
comparison family between reference generators, then for a completed combination {lean}`a` of degree
{lean}`e` and any completed combination {lean}`b`, the product of {lean}`K` is a homotopy
$`\Psi_0(\Phi_1(a) \star \Phi_2(b)) - a \star_M b = E_0(K(a, b)) + K(E_1(a), b) + (-1)^e K(a, E_2(b))`.
This is the matrix form of
{name}`NovikovModule.kernelMap_kernelProduct_kernelMap_sub_kernelProduct`. -/
theorem
    novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovProductOfMatrix
    {e₁ : (Σ s, T₁ s) → ℤ} (he₁ : ∀ s (h : H) (p : T₁ s), Even (e₁ ⟨s, h +ᵥ p⟩ - e₁ ⟨s, p⟩))
    (hC : ∀ s t l, ∑ i, ∑ j, Φ₁ s i * Φ₂ t j * ∑ k, Q i j k * Ψ₀ k l - M s t l =
      ∑ m, K s t m * E₀ m l + ∑ m, E₁ s m * K m t l +
        negOnePowCast R (e₁ ⟨s, s₁ s⟩) • ∑ m, E₂ t m * K s m l)
    {e : ℤ} {a : NovikovModule R G₁} (ha : a ∈ gradeBy R G₁ e₁ e) (b : NovikovModule R G₂) :
    novikovMapOfMatrix hF₀ hG₀ r₀ s₀ Ψ₀
          (novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q (novikovMapOfMatrix hG₁ hF₁ s₁ r₁ Φ₁ a)
            (novikovMapOfMatrix hG₂ hF₂ s₂ r₂ Φ₂ b)) -
        novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ M a b =
      novikovMapOfMatrix hG₀ hG₀ s₀ s₀ E₀ (novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ K a b) +
        novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ K (novikovMapOfMatrix hG₁ hG₁ s₁ s₁ E₁ a) b +
        negOnePowCast R e • novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ K a
          (novikovMapOfMatrix hG₂ hG₂ s₂ s₂ E₂ b) := by
  refine (coordinates hG₀ s₀).injective (funext fun l => ?_)
  rw [map_sub, map_add, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, coordinates_novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix,
    coordinates_novikovProductOfMatrix, coordinates_novikovMapOfMatrix_novikovProductOfMatrix,
    coordinates_novikovProductOfMatrix_novikovMapOfMatrix_left,
    coordinates_novikovProductOfMatrix_novikovMapOfMatrix_right]
  set x := coordinates hG₁ s₁ a
  set y := coordinates hG₂ s₂ b
  have hs := negOnePowCast_smul_coordinates_of_mem_gradeBy hG₁ s₁ he₁ ha
  -- Termwise, this is the comparison identity, with the sign of the orbit of `s` replaced by the
  -- sign of the degree of `a` on its nonzero coordinates.
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have k₂ : x s * y t * (negOnePowCast R (e₁ ⟨s, s₁ s⟩) • ∑ m, E₂ t m * K s m l) =
      negOnePowCast R e • (x s * y t * ∑ m, E₂ t m * K s m l) := by
    rw [mul_smul_comm, mul_assoc, ← smul_mul_assoc, hs, smul_mul_assoc, ← mul_assoc]
  rw [← mul_sub, hC, mul_add, mul_add, k₂]

/-- *Comparison along the chain maps, for matrices of Novikov series.* Under the comparison identity
of {name}`novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovProductOfMatrix`,
let {lean}`Φ₀` be the matrix of a map from the output of $`\star_M` to that of $`\star`, {lean}`D₀`
that of a map on the output of $`\star`, and {lean}`Y₀` that of a homotopy. Suppose that {lean}`Φ₀`
intertwines {lean}`E₀` and {lean}`D₀`, $`E_0 \Phi_0 = \Phi_0 D_0`, and that {lean}`Y₀` is a homotopy
between $`\Phi_0 \Psi_0` and the identity, $`\Psi_0 \Phi_0 - 1 = Y_0 D_0 + D_0 Y_0`, where matrix
products are composites in the order of the maps ({name}`NovikovModule.novikovMapOfMatrix_mul`).
Then for {lean}`a` of degree {lean}`e`, with $`T = \Phi_1(a) \star \Phi_2(b)`,

$`T - \Phi_0(a \star_M b) = D_0(\Phi_0(K(a, b)) - Y_0(T)) + (\Phi_0(K(E_1(a), b) + (-1)^e K(a, E_2(b))) - Y_0(D_0(T)))`.

This is the matrix form of
{name}`NovikovModule.kernelProduct_kernelMap_sub_kernelMap_kernelProduct`. -/
theorem
    novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovMapOfMatrix_novikovProductOfMatrix
    [DecidableEq ι₀] (Φ₀ : Matrix κ₀ ι₀ (NovikovSeries R H N))
    (D₀ Y₀ : Matrix ι₀ ι₀ (NovikovSeries R H N))
    {e₁ : (Σ s, T₁ s) → ℤ} (he₁ : ∀ s (h : H) (p : T₁ s), Even (e₁ ⟨s, h +ᵥ p⟩ - e₁ ⟨s, p⟩))
    (hC : ∀ s t l, ∑ i, ∑ j, Φ₁ s i * Φ₂ t j * ∑ k, Q i j k * Ψ₀ k l - M s t l =
      ∑ m, K s t m * E₀ m l + ∑ m, E₁ s m * K m t l +
        negOnePowCast R (e₁ ⟨s, s₁ s⟩) • ∑ m, E₂ t m * K s m l)
    (hΦ₀ : E₀ * Φ₀ = Φ₀ * D₀) (hinv : Ψ₀ * Φ₀ - 1 = Y₀ * D₀ + D₀ * Y₀)
    {e : ℤ} {a : NovikovModule R G₁} (ha : a ∈ gradeBy R G₁ e₁ e) (b : NovikovModule R G₂) :
    novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q (novikovMapOfMatrix hG₁ hF₁ s₁ r₁ Φ₁ a)
          (novikovMapOfMatrix hG₂ hF₂ s₂ r₂ Φ₂ b) -
        novikovMapOfMatrix hG₀ hF₀ s₀ r₀ Φ₀ (novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ M a b) =
      novikovMapOfMatrix hF₀ hF₀ r₀ r₀ D₀
          (novikovMapOfMatrix hG₀ hF₀ s₀ r₀ Φ₀ (novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ K a b) -
            novikovMapOfMatrix hF₀ hF₀ r₀ r₀ Y₀
              (novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q
                (novikovMapOfMatrix hG₁ hF₁ s₁ r₁ Φ₁ a) (novikovMapOfMatrix hG₂ hF₂ s₂ r₂ Φ₂ b))) +
        (novikovMapOfMatrix hG₀ hF₀ s₀ r₀ Φ₀
            (novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ K (novikovMapOfMatrix hG₁ hG₁ s₁ s₁ E₁ a)
                b +
              negOnePowCast R e • novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ K a
                (novikovMapOfMatrix hG₂ hG₂ s₂ s₂ E₂ b)) -
          novikovMapOfMatrix hF₀ hF₀ r₀ r₀ Y₀ (novikovMapOfMatrix hF₀ hF₀ r₀ r₀ D₀
            (novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q
              (novikovMapOfMatrix hG₁ hF₁ s₁ r₁ Φ₁ a)
              (novikovMapOfMatrix hG₂ hF₂ s₂ r₂ Φ₂ b)))) := by
  set T := novikovProductOfMatrix hF₁ hF₂ hF₀ r₁ r₂ r₀ Q (novikovMapOfMatrix hG₁ hF₁ s₁ r₁ Φ₁ a)
    (novikovMapOfMatrix hG₂ hF₂ s₂ r₂ Φ₂ b)
  -- The comparison through the inverse `Ψ₀`, solved for `a ⋆_M b`.
  have hψ :=
    novikovMapOfMatrix_novikovProductOfMatrix_novikovMapOfMatrix_sub_novikovProductOfMatrix hF₁
      hF₂ hF₀ hG₁ hG₂ hG₀ r₁ r₂ r₀ s₁ s₂ s₀ Q M Φ₁ Φ₂ Ψ₀ K E₁ E₂ E₀ he₁ hC ha b
  rw [add_assoc] at hψ
  -- `Φ₀` is a chain map, and `Φ₀ (Ψ₀ y) = y + D₀ (Y₀ y) + Y₀ (D₀ y)`.
  have hchain := congrArg (fun A => novikovMapOfMatrix hG₀ hF₀ s₀ r₀ A
    (novikovProductOfMatrix hG₁ hG₂ hG₀ s₁ s₂ s₀ K a b)) hΦ₀
  have hid := congrArg (fun A => novikovMapOfMatrix hF₀ hF₀ r₀ r₀ A T)
    (sub_eq_iff_eq_add.1 hinv)
  simp only [novikovMapOfMatrix_mul hG₀ hF₀ hG₀ s₀ r₀ s₀,
    novikovMapOfMatrix_mul hG₀ hF₀ hF₀ s₀ r₀ r₀, novikovMapOfMatrix_mul hF₀ hF₀ hG₀ r₀ r₀ s₀,
    novikovMapOfMatrix_mul hF₀ hF₀ hF₀ r₀ r₀ r₀,
    novikovMapOfMatrix_add, novikovMapOfMatrix_one, LinearMap.comp_apply, LinearMap.add_apply,
    LinearMap.id_apply] at hchain hid
  rw [eq_sub_of_add_eq (sub_eq_iff_eq_add'.1 hψ).symm, map_sub, map_add, hchain, hid,
    map_sub (novikovMapOfMatrix hF₀ hF₀ r₀ r₀ D₀)]
  abel

end Matrix

end NovikovModule

end TauCeti
