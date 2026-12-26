/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LocalRing.AssociatedGraded
public import TauCeti.RingTheory.Regular.AssociatedGraded
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import scripts.DocRoles

set_option doc.verso true

/-!
# The associated graded ring of a regular local ring

Let $`(R, \mathfrak{m})` be a regular local ring with residue field $`\kappa`, i.e.
{name}`IsLocalRing.ResidueField` of $`R`, and let $`x_1, \ldots, x_d` be a regular system of
parameters, that is, $`d = \dim R` elements generating $`\mathfrak{m}`. The associated graded ring
$`gr_{\mathfrak{m}} R = \bigoplus \nu, \mathfrak{m}^v / \mathfrak{m}^{v+1}` is a $`\kappa`-algebra
through its degree-zero part, and sending $`X_i` to the degree-one class of $`x_i` is a
$`\kappa`-algebra isomorphism $`\kappa[X_1, \ldots, X_d] \simeq gr_{\mathfrak{m}} R`. No coefficient
field and no equicharacteristic hypothesis is needed: the parameters form a regular sequence, whose
associated graded ring is a polynomial ring over $`\kappa`.

Consequently $`gr_{\mathfrak{m}} R` is a domain, and initial forms multiply: if
$`x \in \mathfrak{m}^r \setminus \mathfrak{m}^{r+1}` and
$`y \in \mathfrak{m}^s \setminus \mathfrak{m}^{s+1}`, then $`x \cdot y \notin \mathfrak{m}^{r+s+1}`.
This is the input for the multiplicativity of the order function
$`\operatorname{ord}(x) = \sup \{r : x \in \mathfrak{m}^r\}` on a regular local ring.

## Main results

* {forward}`TauCeti.IsRegularLocalRing.associatedGradedEquiv`: for a regular system of parameters,
  the isomorphism $`\kappa[X_1, \ldots, X_d] \simeq gr_{\mathfrak{m}} R` of $`\kappa`-algebras.
* {forward}`TauCeti.IsRegularLocalRing.map_residue_eq_zero_iff_eval_mem_pow_succ`: a homogeneous
  form of degree $`\nu` reduces to zero modulo $`\mathfrak{m}` iff its value on the parameters lies
  in $`\mathfrak{m}^{\nu + 1}`.
* {forward}`TauCeti.IsRegularLocalRing.isDomain_associatedGraded`: $`gr_{\mathfrak{m}} R` is a
  domain.
* {forward}`TauCeti.IsRegularLocalRing.mul_notMem_maximalIdeal_pow_succ`: initial forms multiply.

## References

* H. Matsumura, _Commutative Ring Theory_, Theorem 14.4 and Theorem 16.2 (i).
* [The Stacks Project, Lemma 10.106.1](https://stacks.math.columbia.edu/tag/00NO).
-/

public section

open _root_.IsLocalRing Ideal RingTheory.Sequence

namespace TauCeti.IsRegularLocalRing

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

/-- *The associated graded ring of a regular local ring is a polynomial ring.* For a regular system
of parameters {lean}`rs`, that is, at most $`\operatorname{spanFinrank}(\mathfrak{m}) = \dim R`
elements generating $`\mathfrak{m}`, the $`\kappa`-algebra map
$`\kappa[X_1, \ldots, X_d] \to gr_{\mathfrak{m}} R` sending $`X_i` to the degree-one class of the
$`i`-th parameter is an isomorphism, where $`\kappa`, i.e. {name}`IsLocalRing.ResidueField` of $`R`
is the residue field. -/
@[stacks 00NO]
noncomputable def associatedGradedEquiv {rs : List R} (hspan : ofList rs = maximalIdeal R)
    (hlen : rs.length ≤ (maximalIdeal R).spanFinrank) :
    MvPolynomial (Fin rs.length) (ResidueField R) ≃ₐ[ResidueField R]
      (maximalIdeal R).AssociatedGraded :=
  (isRegular_of_ofList_eq_maximalIdeal hspan hlen).toIsWeaklyRegular.associatedGradedEquiv hspan

/-- The regular-local comparison is the comparison for its weakly regular parameter sequence. -/
theorem associatedGradedEquiv_def {rs : List R} (hspan : ofList rs = maximalIdeal R)
    (hlen : rs.length ≤ (maximalIdeal R).spanFinrank) :
    associatedGradedEquiv hspan hlen =
      (isRegular_of_ofList_eq_maximalIdeal hspan hlen).toIsWeaklyRegular.associatedGradedEquiv
        hspan :=
  (rfl)

/-- The parameter comparison evaluates at the degree-one parameter classes. -/
theorem associatedGradedEquiv_apply {rs : List R} (hspan : ofList rs = maximalIdeal R)
    (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    (P : MvPolynomial (Fin rs.length) (ResidueField R)) :
    associatedGradedEquiv hspan hlen P = MvPolynomial.aeval
      (fun i : Fin rs.length ↦ AssociatedGraded.mk (maximalIdeal R) 1
        ⟨rs[(i : ℕ)], by rw [pow_one, ← hspan]; exact subset_span (List.getElem_mem _)⟩) P := by
  -- Simplify in the quotient-algebra presentation before transporting to the residue field.
  have h := IsWeaklyRegular.associatedGradedEquiv_apply
    (isRegular_of_ofList_eq_maximalIdeal hspan hlen).toIsWeaklyRegular hspan
    (P : MvPolynomial (Fin rs.length) (R ⧸ maximalIdeal R))
  simp only [AssociatedGraded.mvPolynomialHom_def, Fin.getElem_fin] at h
  rw [associatedGradedEquiv_def]
  exact h

/-- The parameter comparison sends each variable to its degree-one parameter class. -/
@[simp]
theorem associatedGradedEquiv_X {rs : List R} (hspan : ofList rs = maximalIdeal R)
    (hlen : rs.length ≤ (maximalIdeal R).spanFinrank) (i : Fin rs.length) :
    associatedGradedEquiv hspan hlen (MvPolynomial.X i) =
      AssociatedGraded.mk (maximalIdeal R) 1
        ⟨rs[(i : ℕ)], by rw [pow_one, ← hspan]; exact subset_span (List.getElem_mem _)⟩ := by
  rw [associatedGradedEquiv_apply, MvPolynomial.aeval_X]

/-- The parameter comparison sends residue-field coefficients to their degree-zero classes. -/
@[simp]
theorem associatedGradedEquiv_C {rs : List R} (hspan : ofList rs = maximalIdeal R)
    (hlen : rs.length ≤ (maximalIdeal R).spanFinrank) (c : ResidueField R) :
    associatedGradedEquiv hspan hlen (MvPolynomial.C c) =
      algebraMap (ResidueField R) (maximalIdeal R).AssociatedGraded c :=
  (associatedGradedEquiv hspan hlen).commutes c

/-- The parameter comparison sends a reduced homogeneous form to the class of its value. -/
theorem associatedGradedEquiv_map_of_isHomogeneous {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    {ν : ℕ} {F : MvPolynomial (Fin rs.length) R} (hF : F.IsHomogeneous ν) :
    associatedGradedEquiv hspan hlen (F.map (residue R)) =
      AssociatedGraded.mk (maximalIdeal R) ν
        ⟨F.eval (fun i : Fin rs.length ↦ rs[(i : ℕ)]), hF.eval_mem_pow
          (fun i : Fin rs.length ↦ by rw [← hspan]; exact subset_span (List.getElem_mem _))⟩ := by
  rw [associatedGradedEquiv_def]
  exact IsWeaklyRegular.associatedGradedEquiv_map_of_isHomogeneous _ hspan hF

/-- The parameter comparison preserves homogeneous components. -/
theorem associatedGradedEquiv_homogeneousComponent {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    (ν : ℕ) (P : MvPolynomial (Fin rs.length) (ResidueField R)) :
    associatedGradedEquiv hspan hlen (MvPolynomial.homogeneousComponent ν P) =
      DirectSum.of (maximalIdeal R).GradedPiece ν (associatedGradedEquiv hspan hlen P ν) := by
  rw [associatedGradedEquiv_def]
  exact IsWeaklyRegular.associatedGradedEquiv_homogeneousComponent _ hspan ν P

/-- The parameter comparison preserves and reflects homogeneity of any specified degree. -/
theorem isHomogeneous_iff_associatedGradedEquiv_mem_range {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    (ν : ℕ) (P : MvPolynomial (Fin rs.length) (ResidueField R)) :
    P.IsHomogeneous ν ↔ associatedGradedEquiv hspan hlen P ∈
      Set.range (DirectSum.of (maximalIdeal R).GradedPiece ν) := by
  rw [associatedGradedEquiv_def]
  exact IsWeaklyRegular.isHomogeneous_iff_associatedGradedEquiv_mem_range _ hspan ν P

/-- The inverse parameter comparison preserves homogeneous components. -/
@[simp]
theorem homogeneousComponent_associatedGradedEquiv_symm {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    (ν : ℕ) (g : (maximalIdeal R).AssociatedGraded) :
    MvPolynomial.homogeneousComponent ν ((associatedGradedEquiv hspan hlen).symm g) =
      (associatedGradedEquiv hspan hlen).symm
        (DirectSum.of (maximalIdeal R).GradedPiece ν (g ν)) := by
  rw [associatedGradedEquiv_def]
  exact IsWeaklyRegular.homogeneousComponent_associatedGradedEquiv_symm _ hspan ν g

/-- The inverse parameter comparison sends the degree-{lean}`ν` summand to degree-{lean}`ν` forms.
-/
theorem isHomogeneous_associatedGradedEquiv_symm_of {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    (ν : ℕ) (q : (maximalIdeal R).GradedPiece ν) :
    ((associatedGradedEquiv hspan hlen).symm
      (DirectSum.of (maximalIdeal R).GradedPiece ν q)).IsHomogeneous ν := by
  rw [associatedGradedEquiv_def]
  exact IsWeaklyRegular.isHomogeneous_associatedGradedEquiv_symm_of _ hspan ν q

/-- The inverse parameter comparison sends a class from $`\mathfrak{m}^v` to a degree-{lean}`ν`
form. -/
theorem isHomogeneous_associatedGradedEquiv_symm_mk {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    (ν : ℕ) (x : ↥(maximalIdeal R ^ ν)) :
    ((associatedGradedEquiv hspan hlen).symm
      (AssociatedGraded.mk (maximalIdeal R) ν x)).IsHomogeneous ν := by
  rw [associatedGradedEquiv_def]
  exact IsWeaklyRegular.isHomogeneous_associatedGradedEquiv_symm_mk _ hspan ν x

/-- The inverse parameter comparison sends a parameter class to its variable. -/
@[simp]
theorem associatedGradedEquiv_symm_mk_one {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    (i : Fin rs.length) :
    (associatedGradedEquiv hspan hlen).symm (AssociatedGraded.mk (maximalIdeal R) 1
      ⟨rs[(i : ℕ)], by rw [pow_one, ← hspan]; exact subset_span (List.getElem_mem _)⟩) =
        MvPolynomial.X i := by
  rw [associatedGradedEquiv_def]
  exact IsWeaklyRegular.associatedGradedEquiv_symm_mk_one _ hspan i

/-- The inverse parameter comparison sends a homogeneous value class to its residue form. -/
@[simp]
theorem associatedGradedEquiv_symm_mk_eval {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    {ν : ℕ} {F : MvPolynomial (Fin rs.length) R} (hF : F.IsHomogeneous ν) :
    (associatedGradedEquiv hspan hlen).symm (AssociatedGraded.mk (maximalIdeal R) ν
      ⟨F.eval (fun i : Fin rs.length ↦ rs[(i : ℕ)]), hF.eval_mem_pow
        (fun i : Fin rs.length ↦ by rw [← hspan]; exact subset_span (List.getElem_mem _))⟩) =
        F.map (residue R) := by
  rw [associatedGradedEquiv_def]
  exact IsWeaklyRegular.associatedGradedEquiv_symm_mk_eval _ hspan hF

/-- A homogeneous polynomial of degree {lean}`ν` in a regular system of parameters reduces to zero
modulo $`\mathfrak{m}` if and only if its evaluation at the parameters lies in
$`\mathfrak{m}^{\nu + 1}`. -/
theorem map_residue_eq_zero_iff_eval_mem_pow_succ {rs : List R}
    (hspan : ofList rs = maximalIdeal R) (hlen : rs.length ≤ (maximalIdeal R).spanFinrank)
    {ν : ℕ} {F : MvPolynomial (Fin rs.length) R} (hF : F.IsHomogeneous ν) :
    F.map (residue R) = 0 ↔
      F.eval (fun i : Fin rs.length ↦ rs[(i : ℕ)]) ∈ maximalIdeal R ^ (ν + 1) := by
  rw [← associatedGradedEquiv_symm_mk_eval hspan hlen hF,
    map_eq_zero_iff _ (associatedGradedEquiv hspan hlen).symm.injective,
    AssociatedGraded.mk_eq_zero_iff]

/-- The associated graded ring of the maximal ideal of a regular local ring is a domain. -/
instance isDomain_associatedGraded : IsDomain (maximalIdeal R).AssociatedGraded := by
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (maximalIdeal R).fg_of_isNoetherianRing
  have hofList : ofList s.toList = maximalIdeal R := by simpa [ofList] using hspan
  exact (associatedGradedEquiv hofList (by simp [hcard])).symm.toMulEquiv.isDomain

/-- *Initial forms multiply.* In a regular local ring, if
$`x \in \mathfrak{m}^r \setminus \mathfrak{m}^{r+1}` and
$`y \in \mathfrak{m}^s \setminus \mathfrak{m}^{s+1}`, then $`x \cdot y \notin \mathfrak{m}^{r+s+1}`:
the initial form of $`x \cdot y` is the nonzero product of the initial forms of {lean}`x` and
{lean}`y`. -/
theorem mul_notMem_maximalIdeal_pow_succ {x y : R} {r s : ℕ} (hx : x ∈ maximalIdeal R ^ r)
    (hx' : x ∉ maximalIdeal R ^ (r + 1)) (hy : y ∈ maximalIdeal R ^ s)
    (hy' : y ∉ maximalIdeal R ^ (s + 1)) : x * y ∉ maximalIdeal R ^ (r + s + 1) :=
  AssociatedGraded.mul_notMem_pow_succ hx hx' hy hy'

end TauCeti.IsRegularLocalRing
