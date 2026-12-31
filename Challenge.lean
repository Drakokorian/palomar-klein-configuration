module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Topology.Irreducible
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Analysis.Subadditive
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Noetherian.Orzech
public import Mathlib.Algebra.MvPolynomial.Division

@[expose] public section

namespace Klein49.Incidence
/-- Two integer coefficients represent r+s*a, where a^2+a+2=0. -/
structure Q2 where
  r : ℤ
  s : ℤ
  deriving DecidableEq, Repr
/-- Zero in the quadratic order. -/
def zeroQ : Q2 := ⟨0,0⟩
/-- Addition in the quadratic order. -/
def addQ (u v : Q2) : Q2 := ⟨u.r+v.r,u.s+v.s⟩
/-- Subtraction in the quadratic order. -/
def subQ (u v : Q2) : Q2 := ⟨u.r-v.r,u.s-v.s⟩
/-- Multiplication using the quadratic relation. -/
def mulQ (u v : Q2) : Q2 := ⟨u.r*v.r-2*u.s*v.s, u.r*v.s+u.s*v.r-u.s*v.s⟩
/-- Evaluation at the chosen complex root. -/
def ev (a : ℂ) (u : Q2) : ℂ := u.r + u.s*a
/-- Three homogeneous coordinates. -/
structure V3 (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr
/-- Cross product over the quadratic order. -/
def crossQ (u v : V3 Q2) : V3 Q2 :=
  ⟨subQ (mulQ u.y v.z) (mulQ u.z v.y),
   subQ (mulQ u.z v.x) (mulQ u.x v.z),
   subQ (mulQ u.x v.y) (mulQ u.y v.x)⟩
/-- Complex evaluation coordinate by coordinate. -/
def evV (a : ℂ) (u : V3 Q2) : V3 ℂ := ⟨ev a u.x, ev a u.y, ev a u.z⟩
/-- Indices of the 21 arrangement lines. -/
abbrev LineLabel := Fin 21
/-- Indices of the 49 singular points. -/
abbrev BlockLabel := Fin 49
/-- Chosen normals of the 21 lines. -/
def normal (i : LineLabel) : V3 Q2 := match i.val with
  | 0 => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | 1 => ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | 2 => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  | 3 => ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩
  | 4 => ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩
  | 5 => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩
  | 6 => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩
  | 7 => ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩
  | 8 => ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩
  | 9 => ⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨-1, 0⟩⟩
  | 10 => ⟨⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, 0⟩⟩
  | 11 => ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, 0⟩⟩
  | 12 => ⟨⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩⟩
  | 13 => ⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩
  | 14 => ⟨⟨-1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩
  | 15 => ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 0⟩⟩
  | 16 => ⟨⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩⟩
  | 17 => ⟨⟨-1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩
  | 18 => ⟨⟨-1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩
  | 19 => ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩⟩
  | _ => ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩⟩
/-- Full list of arrangement lines incident to each point, in the order used to select anchors. -/
def block (i : BlockLabel) : List LineLabel := match i.val with
  | 0 => [0, 13, 15]  | 1 => [0, 14, 16]  | 2 => [0, 17, 19]  | 3 => [0, 18, 20]
  | 4 => [1, 9, 11]  | 5 => [1, 10, 12]  | 6 => [1, 17, 18]  | 7 => [1, 19, 20]
  | 8 => [2, 9, 10]  | 9 => [2, 11, 12]  | 10 => [2, 13, 14]  | 11 => [2, 15, 16]
  | 12 => [3, 5, 7]  | 13 => [3, 6, 8]  | 14 => [3, 9, 13]  | 15 => [3, 10, 14]
  | 16 => [4, 5, 8]  | 17 => [4, 6, 7]  | 18 => [4, 11, 16]  | 19 => [4, 12, 15]
  | 20 => [5, 9, 17]  | 21 => [5, 11, 18]  | 22 => [6, 10, 20]  | 23 => [6, 12, 19]
  | 24 => [7, 13, 17]  | 25 => [7, 15, 19]  | 26 => [8, 14, 20]  | 27 => [8, 16, 18]
  | 28 => [0, 1, 3, 4]  | 29 => [0, 2, 5, 6]  | 30 => [0, 7, 10, 11]  | 31 => [0, 8, 9, 12]
  | 32 => [1, 2, 7, 8]  | 33 => [1, 5, 14, 15]  | 34 => [1, 6, 13, 16]  | 35 => [2, 3, 18, 19]
  | 36 => [2, 4, 17, 20]  | 37 => [3, 11, 15, 20]  | 38 => [3, 12, 16, 17]  | 39 => [4, 9, 14, 19]
  | 40 => [4, 10, 13, 18]  | 41 => [5, 10, 16, 19]  | 42 => [5, 12, 13, 20]  | 43 => [6, 9, 15, 18]
  | 44 => [6, 11, 14, 17]  | 45 => [7, 9, 16, 20]  | 46 => [7, 12, 14, 18]  | 47 => [8, 10, 15, 17]
  | _ => [8, 11, 13, 19]
/-- Two incident lines defining each point. -/
def anchors (i : BlockLabel) : LineLabel × LineLabel := match i.val with
  | 0 => (0,13)
  | 1 => (0,14)
  | 2 => (0,17)
  | 3 => (0,18)
  | 4 => (1,9)
  | 5 => (1,10)
  | 6 => (1,17)
  | 7 => (1,19)
  | 8 => (2,9)
  | 9 => (2,11)
  | 10 => (2,13)
  | 11 => (2,15)
  | 12 => (3,5)
  | 13 => (3,6)
  | 14 => (3,9)
  | 15 => (3,10)
  | 16 => (4,5)
  | 17 => (4,6)
  | 18 => (4,11)
  | 19 => (4,12)
  | 20 => (5,9)
  | 21 => (5,11)
  | 22 => (6,10)
  | 23 => (6,12)
  | 24 => (7,13)
  | 25 => (7,15)
  | 26 => (8,14)
  | 27 => (8,16)
  | 28 => (0,1)
  | 29 => (0,2)
  | 30 => (0,7)
  | 31 => (0,8)
  | 32 => (1,2)
  | 33 => (1,5)
  | 34 => (1,6)
  | 35 => (2,3)
  | 36 => (2,4)
  | 37 => (3,11)
  | 38 => (3,12)
  | 39 => (4,9)
  | 40 => (4,10)
  | 41 => (5,10)
  | 42 => (5,12)
  | 43 => (6,9)
  | 44 => (6,11)
  | 45 => (7,9)
  | 46 => (7,12)
  | 47 => (8,10)
  | _ => (8,11)
/-- Homogeneous representative from the two line normals. -/
def rep (b : BlockLabel) : V3 Q2 := crossQ (normal (anchors b).1) (normal (anchors b).2)
/-- Complex point representative. -/
abbrev pointRep (a : ℂ) (b : BlockLabel) := evV a (rep b)
/-- Chosen nonreal root of the quadratic equation. -/
noncomputable def kleinRoot : ℂ := ⟨-1/2,Real.sqrt 7/2⟩

end Klein49.Incidence
noncomputable section
namespace Klein49.Consequences
open Filter Set Klein49.Incidence
/-- Three-dimensional complex coordinate space. -/
abbrev V := Fin 3 → ℂ
/-- Polynomial ring in three homogeneous coordinates. -/
abbrev R := MvPolynomial (Fin 3) ℂ
/-- Line with the given normal, fixing the three coordinate indices. -/
def lineEquation (u : V3 ℂ) : R := MvPolynomial.C u.x * MvPolynomial.X 0 + MvPolynomial.C u.y * MvPolynomial.X 1 + MvPolynomial.C u.z * MvPolynomial.X 2
/-- Kernel of restriction to the affine line spanned by p, i.e. the
homogeneous ideal of the corresponding projective point when p ≠ 0. -/
def pointIdeal (p : V) : Ideal R :=
  RingHom.ker (MvPolynomial.aeval (R := ℂ)
    (fun i => Polynomial.C (p i) * Polynomial.X)).toRingHom
/-- All point representatives may be included: repeated/scaled points do not
alter the intersection of ordinary powers of their point ideals. -/
def fat (P : Set V) (m : ℕ) : Ideal R := ⨅ p : P, (pointIdeal p.val)^m
/-- Degrees of nonzero homogeneous forms in the fat point ideal. -/
def degrees (P : Set V) (m : ℕ) : Set ℕ :=
  {d | ∃ f : R, f ≠ 0 ∧ f.IsHomogeneous d ∧ f ∈ fat P m}
/-- Initial degree of the fat point ideal. -/
def alpha (P : Set V) (m : ℕ) : ℕ := sInf (degrees P m)
/-- Convergence of the initial degree divided by multiplicity to w. -/
def WaldschmidtIs (P : Set V) (w : ℝ) : Prop :=
  Tendsto (fun m : ℕ => (alpha P m : ℝ) / m) atTop (nhds w)
/-- Supremum of ratios exhibiting eventual noncontainment in ordinary powers. -/
def asymptoticResurgence (P : Set V) : ℝ :=
  sSup {q | ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ q = (m : ℝ) / r ∧
    ∀ᶠ t : ℕ in atTop, ¬ fat P (m*t) ≤ (fat P 1)^(r*t)}
/-- Vector of the three homogeneous coordinates. -/
def coords (p : V3 ℂ) : V := ![p.x,p.y,p.z]
/-- Representatives of the 21 quadruple points. -/
def Q : Set V := {p | ∃ b : BlockLabel, 28 ≤ b.val ∧ p=coords (pointRep kleinRoot b)}
/-- Representatives of the 28 triple points. -/
def T : Set V := {p | ∃ b : BlockLabel, b.val < 28 ∧ p=coords (pointRep kleinRoot b)}
/-- Representatives of all 49 points. -/
def K : Set V := Q ∪ T

end Klein49.Consequences
namespace Klein49.Nef.JetTransfer
open MvPolynomial Klein49.Incidence
/-- Polynomial ring in three homogeneous coordinates. -/
abbrev R (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K

section
variable {A : Type*} [CommRing A]
/-- Integral homogeneous change of variables, so reduction commutes even
without dividing by pivot coordinates in the base ring. -/
def upVars (p : Fin 3 → A) (e : Fin 3 ≃ Fin 3) : Fin 3 → R A :=
  fun i => ![X 0 + C (p (e 0))*X 2,X 1+C (p (e 1))*X 2,C (p (e 2))*X 2] (e.symm i)
/-- Polynomial map induced by the chart substitution. -/
def up (p : Fin 3 → A) (e : Fin 3 ≃ Fin 3) : R A →ₐ[A] R A := aeval (upVars p e)
end
/-- Point coordinates over the quadratic order. -/
def rawQ (b : BlockLabel) : Fin 3 → Q2 := ![(rep b).x,(rep b).y,(rep b).z]
/-- Evaluation of the point in a field. -/
def raw {K : Type*} [Field K] (a : K) (b : BlockLabel) (j : Fin 3) : K :=
  ((rawQ b j).r : K) + ((rawQ b j).s : K)*a
/-- Quadratic norm of the coordinate. -/
def normQ (z : Q2) : ℤ := z.r^2-z.r*z.s+2*z.s^2
/-- Selected chart pivot using reduction modulo thirteen. -/
def pivot (b : BlockLabel) : Fin 3 := if normQ (rawQ b 0)%13≠0 then 0 else
    if normQ (rawQ b 1)%13≠0 then 1 else 2
/-- Permutation taking the pivot into the last position. -/
def charts (b : BlockLabel) : Fin 3≃Fin 3 := Equiv.swap 2 (pivot b)

variable {K : Type*} [Field K]
/-- Insert a parameter t into the first two variables only; the coefficient
at t^n is the *entire* piece of transverse weight n, without cancellation
between distinct monomials. -/
def tag : R K →+* Polynomial (R K) := eval₂Hom (Polynomial.C.comp C)
  ![Polynomial.C (X 0)*Polynomial.X,Polynomial.C (X 1)*Polynomial.X,Polynomial.C (X 2)]
/-- Vanishing order measured by the least transverse degree. -/
def ord (p : Fin 3 → K) (c : Fin 3≃Fin 3) (F : R K) := (tag (up p c F)).natTrailingDegree
/-- Multiplicity five at triple points and two at quadruple points. -/
def weight (b : BlockLabel) : ℕ := if b.val<28 then 5 else 2
/-- Coordinates for *every* exceptional curve and *every* irreducible plane
curve, not a finitely enumerated list of conjectured extremal rays.
This numerical interface is explicitly not a construction of Scheme.blowup. -/
inductive CurveCode
  | exceptional (i : BlockLabel)
  | proper (d : ℕ) (F : R ℂ) (hirr : Irreducible F) (hom : F.IsHomogeneous d)
/-- Numerical intersection of the proposed class with each curve code. -/
def degreeOn : CurveCode → ℤ
  | .exceptional i => weight i
  | .proper d F _ _ => (28*d:ℕ) - (∑ i,weight i*ord (raw kleinRoot i) (charts i) F : ℕ)
/-- All numerical curve tests, the Waldschmidt constant and asymptotic resurgence of the Klein configuration. -/
theorem klein49_manuscript_assertions :
    (∀ C:CurveCode,0≤degreeOn C) ∧ Klein49.Consequences.WaldschmidtIs Klein49.Consequences.K (13/2) ∧
    Klein49.Consequences.asymptoticResurgence Klein49.Consequences.K=16/13 :=
  sorry

end Klein49.Nef.JetTransfer
end
