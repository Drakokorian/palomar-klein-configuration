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
set_option maxErrors 400
set_option maxHeartbeats 2400000

section
set_option autoImplicit false
namespace Klein49.Incidence

/-- Two integer coefficients represent r+s*a, where a^2+a+2=0. -/
structure Q2 where
  r : ℤ
  s : ℤ
  deriving DecidableEq, Repr
def zeroQ : Q2 := ⟨0,0⟩
def addQ (u v : Q2) : Q2 := ⟨u.r+v.r,u.s+v.s⟩
def subQ (u v : Q2) : Q2 := ⟨u.r-v.r,u.s-v.s⟩
def mulQ (u v : Q2) : Q2 := ⟨u.r*v.r-2*u.s*v.s, u.r*v.s+u.s*v.r-u.s*v.s⟩
def ev (a : ℂ) (u : Q2) : ℂ := u.r + u.s*a
theorem ev_add (a : ℂ) (u v : Q2) : ev a (addQ u v) = ev a u + ev a v := by
  simp [ev,addQ]; ring
theorem ev_sub (a : ℂ) (u v : Q2) : ev a (subQ u v) = ev a u - ev a v := by
  simp [ev,subQ]; ring
theorem ev_mul (a : ℂ) (ha : a^2+a+2=0) (u v : Q2) :
    ev a (mulQ u v) = ev a u * ev a v := by
  simp [ev,mulQ]
  linear_combination -(u.s:ℂ)*v.s*ha

theorem root_im_ne_zero (a : ℂ) (ha : a^2+a+2=0) : a.im ≠ 0 := by
  intro hi
  have hh := congrArg Complex.re ha
  simp [pow_two, Complex.mul_re, hi] at hh
  nlinarith [sq_nonneg (2*a.re+1)]

theorem ev_eq_zero_iff (a : ℂ) (ha : a^2+a+2=0) (u : Q2) :
    ev a u = 0 ↔ u = zeroQ := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp [ev,Complex.mul_im] at him
    have hs : u.s = 0 := by
      exact him.resolve_right (root_im_ne_zero a ha)
    have hr : u.r = 0 := by
      simp [ev,hs] at h
      exact h
    cases u; simp_all [zeroQ]
  · rintro rfl; simp [ev,zeroQ]

structure V3 (R : Type) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

def crossQ (u v : V3 Q2) : V3 Q2 :=
  ⟨subQ (mulQ u.y v.z) (mulQ u.z v.y),
   subQ (mulQ u.z v.x) (mulQ u.x v.z),
   subQ (mulQ u.x v.y) (mulQ u.y v.x)⟩
def dotQ (u v : V3 Q2) : Q2 :=
  addQ (addQ (mulQ u.x v.x) (mulQ u.y v.y)) (mulQ u.z v.z)
def evV (a : ℂ) (u : V3 Q2) : V3 ℂ := ⟨ev a u.x, ev a u.y, ev a u.z⟩
def cross (u v : V3 ℂ) : V3 ℂ :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def dot (u v : V3 ℂ) : ℂ := u.x*v.x+u.y*v.y+u.z*v.z
def zeroV : V3 ℂ := ⟨0,0,0⟩
def zeroQV : V3 Q2 := ⟨zeroQ,zeroQ,zeroQ⟩
def scale (s : ℂ) (v : V3 ℂ) : V3 ℂ := ⟨s*v.x,s*v.y,s*v.z⟩
theorem dot_scale (u v : V3 ℂ) (s : ℂ) : dot u (scale s v) = s * dot u v := by
  simp [dot,scale]; ring
theorem dot_eval (a : ℂ) (ha : a^2+a+2=0) (u v : V3 Q2) :
    ev a (dotQ u v) = dot (evV a u) (evV a v) := by
  simp [dotQ, dot, evV, ev_add, ev_mul a ha]
theorem cross_eval (a : ℂ) (ha : a^2+a+2=0) (u v : V3 Q2) :
    evV a (crossQ u v) = cross (evV a u) (evV a v) := by
  simp [crossQ,cross,evV,ev_sub,ev_mul a ha]
theorem evalV_zero_iff (a : ℂ) (ha : a^2+a+2=0) (u : V3 Q2) :
    evV a u = zeroV ↔ u = zeroQV := by
  cases u
  simp [evV,zeroV,zeroQV,ev_eq_zero_iff a ha]

/-- Equality of projective points in homogeneous-coordinate representatives. -/
def ProjEq (p q : V3 ℂ) : Prop := ∃ s : ℂ, s ≠ 0 ∧ p = scale s q

end Klein49.Incidence

namespace Klein49.Incidence

theorem V3.eq_of_xyz {R : Type} {p q : V3 R} (hx : p.x=q.x) (hy : p.y=q.y) (hz : p.z=q.z) : p=q := by
  cases p; cases q; simp_all

theorem projEq_of_minors (p q : V3 ℂ) (hp : p ≠ zeroV) (hq : q ≠ zeroV)
    (hxy : q.x*p.y=q.y*p.x) (hxz : q.x*p.z=q.z*p.x) (hyz : q.y*p.z=q.z*p.y) : ProjEq p q := by
  have aux : ∀ s, p=scale s q → ProjEq p q := by
    intro s h
    refine ⟨s, ?_, h⟩
    rintro rfl
    apply hp; simpa [scale,zeroV] using h
  by_cases hx : q.x=0
  · by_cases hy : q.y=0
    · have hz : q.z ≠ 0 := by
        intro hz; exact hq (V3.eq_of_xyz hx hy hz)
      apply aux (p.z/q.z)
      apply V3.eq_of_xyz
      · change p.x=p.z/q.z*q.x
        field_simp [hz]; linear_combination -hxz
      · change p.y=p.z/q.z*q.y
        field_simp [hz]; linear_combination -hyz
      · simp [scale,hz]
    · apply aux (p.y/q.y)
      apply V3.eq_of_xyz
      · change p.x=p.y/q.y*q.x
        field_simp [hy]; linear_combination -hxy
      · simp [scale,hy]
      · change p.z=p.y/q.y*q.z
        field_simp [hy]; linear_combination hyz
  · apply aux (p.x/q.x)
    apply V3.eq_of_xyz
    · simp [scale,hx]
    · change p.y=p.x/q.x*q.y
      field_simp [hx]; linear_combination hxy
    · change p.z=p.x/q.x*q.z
      field_simp [hx]; linear_combination hxz

theorem intersect_unique (u v p : V3 ℂ) (hp : p≠zeroV) (hc : cross u v ≠ zeroV)
    (hu : dot u p=0) (hv : dot v p=0) : ProjEq p (cross u v) := by
  unfold dot at hu hv
  apply projEq_of_minors p (cross u v) hp hc <;> dsimp [cross]
  · linear_combination v.z*hu-u.z*hv
  · linear_combination u.y*hv-v.y*hu
  · linear_combination v.x*hu-u.x*hv

theorem projEq_same_center {p q c : V3 ℂ} (h1 : ProjEq p c) (h2 : ProjEq q c) : ProjEq p q := by
  obtain ⟨s,hs,rfl⟩ := h1
  obtain ⟨t,ht,rfl⟩ := h2
  refine ⟨s/t,div_ne_zero hs ht, ?_⟩
  apply V3.eq_of_xyz <;> simp [scale,←mul_assoc,ht]

theorem projEq_preserves_incidence (h : V3 ℂ) {p q : V3 ℂ} (hpq : ProjEq p q) :
    dot h p=0 ↔ dot h q=0 := by
  obtain ⟨s, hs, rfl⟩ := hpq
  simp [dot_scale, hs]

end Klein49.Incidence
end

section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace Klein49.Incidence
abbrev LineLabel := Fin 21
abbrev BlockLabel := Fin 49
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
def block (i : BlockLabel) : List LineLabel := match i.val with
  | 0 => [0, 13, 15]
  | 1 => [0, 14, 16]
  | 2 => [0, 17, 19]
  | 3 => [0, 18, 20]
  | 4 => [1, 9, 11]
  | 5 => [1, 10, 12]
  | 6 => [1, 17, 18]
  | 7 => [1, 19, 20]
  | 8 => [2, 9, 10]
  | 9 => [2, 11, 12]
  | 10 => [2, 13, 14]
  | 11 => [2, 15, 16]
  | 12 => [3, 5, 7]
  | 13 => [3, 6, 8]
  | 14 => [3, 9, 13]
  | 15 => [3, 10, 14]
  | 16 => [4, 5, 8]
  | 17 => [4, 6, 7]
  | 18 => [4, 11, 16]
  | 19 => [4, 12, 15]
  | 20 => [5, 9, 17]
  | 21 => [5, 11, 18]
  | 22 => [6, 10, 20]
  | 23 => [6, 12, 19]
  | 24 => [7, 13, 17]
  | 25 => [7, 15, 19]
  | 26 => [8, 14, 20]
  | 27 => [8, 16, 18]
  | 28 => [0, 1, 3, 4]
  | 29 => [0, 2, 5, 6]
  | 30 => [0, 7, 10, 11]
  | 31 => [0, 8, 9, 12]
  | 32 => [1, 2, 7, 8]
  | 33 => [1, 5, 14, 15]
  | 34 => [1, 6, 13, 16]
  | 35 => [2, 3, 18, 19]
  | 36 => [2, 4, 17, 20]
  | 37 => [3, 11, 15, 20]
  | 38 => [3, 12, 16, 17]
  | 39 => [4, 9, 14, 19]
  | 40 => [4, 10, 13, 18]
  | 41 => [5, 10, 16, 19]
  | 42 => [5, 12, 13, 20]
  | 43 => [6, 9, 15, 18]
  | 44 => [6, 11, 14, 17]
  | 45 => [7, 9, 16, 20]
  | 46 => [7, 12, 14, 18]
  | 47 => [8, 10, 15, 17]
  | _ => [8, 11, 13, 19]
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
def joinRow (i : LineLabel) : List BlockLabel := match i.val with
  | 0 => [0, 28, 29, 28, 28, 29, 29, 30, 31, 31, 30, 30, 31, 0, 1, 0, 1, 2, 3, 2, 3]
  | 1 => [28, 0, 32, 28, 28, 33, 34, 32, 32, 4, 5, 4, 5, 34, 33, 33, 34, 6, 6, 7, 7]
  | 2 => [29, 32, 0, 35, 36, 29, 29, 32, 32, 8, 8, 9, 9, 10, 10, 11, 11, 36, 35, 35, 36]
  | 3 => [28, 28, 35, 0, 28, 12, 13, 12, 13, 14, 15, 37, 38, 14, 15, 37, 38, 38, 35, 35, 37]
  | 4 => [28, 28, 36, 28, 0, 16, 17, 17, 16, 39, 40, 18, 19, 40, 39, 19, 18, 36, 40, 39, 36]
  | 5 => [29, 33, 29, 12, 16, 0, 29, 12, 16, 20, 41, 21, 42, 42, 33, 33, 41, 20, 21, 41, 42]
  | 6 => [29, 34, 29, 13, 17, 29, 0, 17, 13, 43, 22, 44, 23, 34, 44, 43, 34, 44, 43, 23, 22]
  | 7 => [30, 32, 32, 12, 17, 12, 17, 0, 32, 45, 30, 30, 46, 24, 46, 25, 45, 24, 46, 25, 45]
  | 8 => [31, 32, 32, 13, 16, 16, 13, 32, 0, 31, 47, 48, 31, 48, 26, 47, 27, 47, 27, 48, 26]
  | 9 => [31, 4, 8, 14, 39, 20, 43, 45, 31, 0, 8, 4, 31, 14, 39, 43, 45, 20, 43, 39, 45]
  | 10 => [30, 5, 8, 15, 40, 41, 22, 30, 47, 8, 0, 30, 5, 40, 15, 47, 41, 47, 40, 41, 22]
  | 11 => [30, 4, 9, 37, 18, 21, 44, 30, 48, 4, 30, 0, 9, 48, 44, 37, 18, 44, 21, 48, 37]
  | 12 => [31, 5, 9, 38, 19, 42, 23, 46, 31, 31, 5, 9, 0, 42, 46, 19, 38, 38, 46, 23, 42]
  | 13 => [0, 34, 10, 14, 40, 42, 34, 24, 48, 14, 40, 48, 42, 0, 10, 0, 34, 24, 40, 48, 42]
  | 14 => [1, 33, 10, 15, 39, 33, 44, 46, 26, 39, 15, 44, 46, 10, 0, 33, 1, 44, 46, 39, 26]
  | 15 => [0, 33, 11, 37, 19, 33, 43, 25, 47, 43, 47, 37, 19, 0, 33, 0, 11, 47, 43, 25, 37]
  | 16 => [1, 34, 11, 38, 18, 41, 34, 45, 27, 45, 41, 18, 38, 34, 1, 11, 0, 38, 27, 41, 45]
  | 17 => [2, 6, 36, 38, 36, 20, 44, 24, 47, 20, 47, 44, 38, 24, 44, 47, 38, 0, 6, 2, 36]
  | 18 => [3, 6, 35, 35, 40, 21, 43, 46, 27, 43, 40, 21, 46, 40, 46, 43, 27, 6, 0, 35, 3]
  | 19 => [2, 7, 35, 35, 39, 41, 23, 25, 48, 39, 41, 48, 23, 48, 39, 25, 41, 2, 35, 0, 7]
  | _ => [3, 7, 36, 37, 36, 42, 22, 45, 26, 45, 22, 37, 42, 42, 26, 37, 45, 36, 3, 7, 0]
def blockOf (i j : LineLabel) : BlockLabel := (joinRow i)[j.val]!
def rep (b : BlockLabel) : V3 Q2 := crossQ (normal (anchors b).1) (normal (anchors b).2)
end Klein49.Incidence
end

section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Klein49.Incidence

-- These finite propositions are reduced by Lean's kernel (without native evaluation).
theorem distinct_line_cross : ∀ i j : LineLabel, i ≠ j →
    crossQ (normal i) (normal j) ≠ zeroQV := by decide
theorem block_anchors_distinct : ∀ b : BlockLabel, (anchors b).1 ≠ (anchors b).2 := by decide
theorem anchors_mem : ∀ b : BlockLabel,
    (anchors b).1 ∈ block b ∧ (anchors b).2 ∈ block b := by decide
theorem pair_covered : ∀ i j : LineLabel, i ≠ j →
    i ∈ block (blockOf i j) ∧ j ∈ block (blockOf i j) := by decide
theorem different_blocks : ∀ b c : BlockLabel, b ≠ c →
    ∃ k : LineLabel, k ∈ block b ∧ k ∉ block c := by decide
theorem block_size : ∀ b : BlockLabel, (block b).Nodup ∧
    (block b).length = (if b.val < 28 then 3 else 4) := by decide
theorem points_on_each_line : ∀ i : LineLabel,
    ((List.finRange 49).filter fun b : BlockLabel => (decide (b.val < 28) && decide (i ∈ block b))).length = 4 ∧
    ((List.finRange 49).filter fun b : BlockLabel => (decide (28 ≤ b.val) && decide (i ∈ block b))).length = 4 := by decide
theorem determinant_membership : ∀ b : BlockLabel, ∀ k : LineLabel,
    dotQ (normal k) (rep b) = zeroQ ↔ k ∈ block b := by decide
end Klein49.Incidence
end

section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace Klein49.Incidence

abbrev lineNormal (a : ℂ) (i : LineLabel) := evV a (normal i)
abbrev pointRep (a : ℂ) (b : BlockLabel) := evV a (rep b)

theorem incidence_iff (a : ℂ) (ha : a^2+a+2=0) (b : BlockLabel) (i : LineLabel) :
    dot (lineNormal a i) (pointRep a b) = 0 ↔ i ∈ block b := by
  rw [←dot_eval a ha, ev_eq_zero_iff a ha, determinant_membership b i]

theorem point_nonzero (a : ℂ) (ha : a^2+a+2=0) (b : BlockLabel) :
    pointRep a b ≠ zeroV :=
  (evalV_zero_iff a ha _).not.mpr (distinct_line_cross _ _ (block_anchors_distinct b))

theorem cross_nonzero (a : ℂ) (ha : a^2+a+2=0) (i j : LineLabel) (hij : i≠j) :
    cross (lineNormal a i) (lineNormal a j) ≠ zeroV := by
  rw [←cross_eval a ha]
  exact (evalV_zero_iff a ha _).not.mpr (distinct_line_cross i j hij)

theorem unique_intersection_projective (a : ℂ) (ha : a^2+a+2=0)
    (i j : LineLabel) (hij : i≠j) (p : V3 ℂ) (hp : p≠zeroV)
    (hi : dot (lineNormal a i) p=0) (hj : dot (lineNormal a j) p=0) :
    ProjEq p (pointRep a (blockOf i j)) :=
  projEq_same_center (intersect_unique _ _ _ hp (cross_nonzero a ha i j hij) hi hj)
    (intersect_unique _ _ _ (point_nonzero a ha _) (cross_nonzero a ha i j hij)
      ((incidence_iff a ha _ i).mpr (pair_covered i j hij).1)
      ((incidence_iff a ha _ j).mpr (pair_covered i j hij).2))

theorem distinct_points (a : ℂ) (ha : a^2+a+2=0) (b c : BlockLabel) (hbc : b≠c) :
    ¬ProjEq (pointRep a b) (pointRep a c) := by
  obtain ⟨k,hk,hk'⟩ := different_blocks b c hbc
  intro hpq
  exact hk' ((incidence_iff a ha c k).mp ((projEq_preserves_incidence _ hpq).mp
    ((incidence_iff a ha b k).mpr hk)))

/-- Classification of all projective intersections, not just 49 inputs. -/
theorem singular_points_exact (a : ℂ) (ha : a^2+a+2=0) (p : V3 ℂ) (hp : p≠zeroV) :
    (∃ i j : LineLabel, i≠j ∧ dot (lineNormal a i) p=0 ∧ dot (lineNormal a j) p=0) ↔
      ∃! b : BlockLabel, ProjEq p (pointRep a b) := by
  constructor
  · rintro ⟨i,j,hij,hi,hj⟩
    have hc := unique_intersection_projective a ha i j hij p hp hi hj
    refine ⟨blockOf i j, hc, ?_⟩
    intro b hb
    by_contra hne
    obtain ⟨k,hk,hk'⟩ := different_blocks b (blockOf i j) hne
    have hkp := (projEq_preserves_incidence _ hb).mpr ((incidence_iff a ha b k).mpr hk)
    exact hk' ((incidence_iff a ha _ k).mp ((projEq_preserves_incidence _ hc).mp hkp))
  · rintro ⟨b,hb,_⟩
    obtain ⟨h1,h2⟩ := anchors_mem b
    exact ⟨(anchors b).1,(anchors b).2,block_anchors_distinct b,
      (projEq_preserves_incidence _ hb).mpr ((incidence_iff a ha b _).mpr h1),
      (projEq_preserves_incidence _ hb).mpr ((incidence_iff a ha b _).mpr h2)⟩

theorem pair_concurrence_exact (a : ℂ) (ha : a^2+a+2=0)
    (i j : LineLabel) (hij : i≠j) (k : LineLabel) :
    dot (lineNormal a k) (cross (lineNormal a i) (lineNormal a j))=0 ↔ k ∈ block (blockOf i j) := by
  have hr (u v : V3 ℂ) : dot u (cross u v)=0 ∧ dot v (cross u v)=0 := by
    constructor <;> simp [cross,dot] <;> ring
  have h := hr (lineNormal a i) (lineNormal a j)
  exact (projEq_preserves_incidence _ (unique_intersection_projective a ha i j hij _
    (cross_nonzero a ha i j hij) h.1 h.2)).trans (incidence_iff a ha _ k)

noncomputable def kleinRoot : ℂ := ⟨-1/2,Real.sqrt 7/2⟩

theorem kleinRoot_eq : kleinRoot^2+kleinRoot+2=0 := by
  apply Complex.ext <;> simp [kleinRoot,pow_two,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 7)]

theorem klein_exact_singular_points (p : V3 ℂ) (hp : p≠zeroV) :
    (∃ i j : LineLabel, i≠j ∧ dot (lineNormal kleinRoot i) p=0 ∧ dot (lineNormal kleinRoot j) p=0) ↔
      ∃! b : BlockLabel, ProjEq p (pointRep kleinRoot b) :=
  singular_points_exact kleinRoot kleinRoot_eq p hp

theorem number_of_unordered_pairs :
    ((List.finRange 21).flatMap (fun i => (List.finRange 21).filter (fun j => decide (i < j)))).length = 210 := by decide
end Klein49.Incidence
end

section
/-! No assumption that a nonzero complex solution may itself be
reduced. Rank specialization constructs a possibly different vector with
coefficients in the residue field, even for rectangular overdetermined
systems and derivative rows which vanish in the residue characteristic. -/
namespace Klein49.Nef.Specialization

open Matrix
section
variable {A K k I J : Type*} [CommRing A] [Field K] [Field k]
variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Lift a left inverse, not a basis of characteristic-zero solutions.
The determinant of the lifted composite reduces to one. -/
theorem injective_of_reduction (c : A →+* K) (r : A →+* k)
    (hinj : Function.Injective c) (hsurj : Function.Surjective r)
    (M : Matrix I J A) (hr : Function.Injective (M.map r).mulVec) :
    Function.Injective (M.map c).mulVec := by
  classical
  have hr' : Function.Injective (Matrix.toLin' (M.map r)) := hr
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hr')
  have left : LinearMap.toMatrix' l * M.map r = 1 := by
    have e := congrArg (fun (t : (J→k) →ₗ[k] (J→k)) => LinearMap.toMatrix' t) hl
    simpa [LinearMap.toMatrix'_comp] using e
  choose L hL using (fun (i : J) (j : I) => hsurj ((LinearMap.toMatrix' l) i j))
  let B : Matrix J I A := Matrix.of L
  have Bmap : B.map r = LinearMap.toMatrix' l := by ext i j; exact hL i j
  have eqone : ((B*M).map r) = 1 := by rw [Matrix.map_mul,Bmap,left]
  have detA : (B*M).det ≠ 0 := by
    intro hz
    have h : r ((B*M).det) = 1 := by
      rw [r.map_det]; exact (congrArg Matrix.det eqone).trans Matrix.det_one
    simp [hz] at h
  have detK : ((B*M).map c).det ≠ 0 := by
    change (c.mapMatrix _).det ≠ 0
    rw [←c.map_det]
    exact fun h => detA (hinj (h.trans (map_zero c).symm))
  have hi := Matrix.mulVec_injective_of_isUnit
     ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr detK))
  intro x y he
  apply hi
  rw [Matrix.map_mul, ←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,he]

/-- Explicit counterexample-preservation direction for rank/jet matrices. -/
theorem nonzero_kernel_specializes (c : A →+* K) (r : A →+* k)
    (hinj : Function.Injective c) (hsurj : Function.Surjective r)
    (M : Matrix I J A) (h : ∃ v : J→K, v ≠ 0 ∧ (M.map c).mulVec v = 0) :
    ∃ v : J→k, v ≠ 0 ∧ (M.map r).mulVec v = 0 := by
  by_contra! hno
  have hk : LinearMap.ker (M.map r).mulVecLin = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.mpr (fun v hv => by
      by_contra hn; exact hno v hn hv)
  have hc := injective_of_reduction c r hinj hsurj M (LinearMap.ker_eq_bot.mp hk)
  obtain ⟨v,hv,eq⟩ := h
  exact hv (hc (eq.trans (Matrix.mulVec_zero _).symm))
end

/-- Clearing the factor 2 puts every quadratic coefficient on the
integral model Z[sqrt(-7)] in both good and generic fibers. -/
abbrev Order := Zsqrtd (-7)
def integralRep (x : Klein49.Incidence.Q2) : Order := ⟨2*x.r-x.s, x.s⟩

def embed {F : Type} [Field F] (u : F) (hu : u^2+u+2=0) : Order →+* F :=
  Zsqrtd.lift ⟨2*u+1,by push_cast; linear_combination 4*hu⟩

theorem embed_rep {F : Type} [Field F] (u : F) (hu : u^2+u+2=0) (x : Klein49.Incidence.Q2) :
    embed u hu (integralRep x) = 2*((x.r:F)+(x.s:F)*u) := by
  simp [embed,integralRep,Zsqrtd.lift_apply_apply]; ring

theorem complex_embed_injective (u : ℂ) (hu : u^2+u+2=0) : Function.Injective (embed u hu) := by
  apply Zsqrtd.lift_injective
  intro n hn
  nlinarith [sq_nonneg n]

/-- Any quadratic extension of F13 presented with basis 1,u yields a
surjective residue map (2 is inverted by 7). -/
theorem residue_embed_surjective {k : Type} [Field k] [CharP k 13]
    (u : k) (hu : u^2+u+2=0) (span : ∀ t : k, ∃ a b : ℤ, t=(a:k)+(b:k)*u) :
    Function.Surjective (embed u hu) := by
  intro t
  obtain ⟨a,b,rfl⟩ := span t
  refine ⟨⟨a-7*b,7*b⟩,?_⟩
  have h : (13:k)=0 := CharP.cast_eq_zero k 13
  simp [embed,Zsqrtd.lift_apply_apply]
  linear_combination (b:k)*u*h

end Klein49.Nef.Specialization
end

section
/-! Genuine ideal-level last steps for Klein 49. The geometric lower bound and
the existence of the jet forms are explicit hypotheses of transfer lemmas;
the main conjecture is *not* asserted as proved. -/
noncomputable section
namespace Klein49.Consequences
open Filter Set
abbrev V := Fin 3 → ℂ
abbrev R := MvPolynomial (Fin 3) ℂ

/-- Kernel of restriction to the affine line spanned by p, i.e. the
homogeneous ideal of the corresponding projective point when p ≠ 0. -/
def pointIdeal (p : V) : Ideal R :=
  RingHom.ker (MvPolynomial.aeval (R := ℂ)
    (fun i => Polynomial.C (p i) * Polynomial.X)).toRingHom

/-- All point representatives may be included: repeated/scaled points do not
alter the intersection of ordinary powers of their point ideals. -/
def fat (P : Set V) (m : ℕ) : Ideal R := ⨅ p : P, (pointIdeal p.val)^m
theorem mem_fat {P : Set V} {m : ℕ} {f : R} :
    f ∈ fat P m ↔ ∀ p ∈ P, f ∈ (pointIdeal p)^m := by
  simp [fat, Submodule.mem_iInf]

theorem fat_anti (P : Set V) {m n : ℕ} (h : m ≤ n) : fat P n ≤ fat P m := by
  intro f hf; rw [mem_fat] at hf ⊢
  exact fun p hp => Ideal.pow_le_pow_right h (hf p hp)

theorem fat_mul {P : Set V} {m n : ℕ} {f g : R}
    (hf : f ∈ fat P m) (hg : g ∈ fat P n) : f*g ∈ fat P (m+n) := by
  rw [mem_fat] at hf hg ⊢
  intro p hp; rw [pow_add]; exact Ideal.mul_mem_mul (hf p hp) (hg p hp)

theorem fat_pow {P : Set V} {m : ℕ} {f : R} (hf : f ∈ fat P m) (k : ℕ) :
    f^k ∈ fat P (m*k) := by
  induction k with
  | zero => simp [mem_fat]
  | succ k ih => simpa [pow_succ, Nat.mul_succ] using fat_mul ih hf

theorem mem_fat_union {Q T : Set V} {m : ℕ} {f : R} :
    f ∈ fat (Q ∪ T) m ↔ f ∈ fat Q m ∧ f ∈ fat T m := by
  simp [mem_fat, or_imp, forall_and]

def degrees (P : Set V) (m : ℕ) : Set ℕ :=
  {d | ∃ f : R, f ≠ 0 ∧ f.IsHomogeneous d ∧ f ∈ fat P m}
def alpha (P : Set V) (m : ℕ) : ℕ := sInf (degrees P m)
def WaldschmidtIs (P : Set V) (w : ℝ) : Prop :=
  Tendsto (fun m : ℕ => (alpha P m : ℝ) / m) atTop (nhds w)
def asymptoticResurgence (P : Set V) : ℝ :=
  sSup {q | ∃ m r : ℕ, 0 < m ∧ 0 < r ∧ q = (m : ℝ) / r ∧
    ∀ᶠ t : ℕ in atTop, ¬ fat P (m*t) ≤ (fat P 1)^(r*t)}

/-- In each of the two incidence orbits combine the *actual* polynomial
vanishing orders, multiplying by the arrangement product to power 3k. -/
theorem amplify (Q T : Set V) (A : R) (hne : A ≠ 0) (hdeg : A.IsHomogeneous 21)
    (hQ : A ∈ fat Q 4) (hT : A ∈ fat T 3) (k : ℕ) (F : R) (hf : F ≠ 0)
    (hfd : F.IsHomogeneous (28*k+2)) (hfQ : F ∈ fat Q (2*k))
    (hfT : F ∈ fat T (5*k)) : 91*k+2 ∈ degrees (Q ∪ T) (14*k) := by
  refine ⟨A^(3*k)*F, mul_ne_zero (pow_ne_zero _ hne) hf, ?_, ?_⟩
  · convert (hdeg.pow (3*k)).mul hfd using 1 <;> ring
  · rw [mem_fat_union]; constructor
    · convert fat_mul (fat_pow hQ (3*k)) hfQ using 1 <;> ring
    · convert fat_mul (fat_pow hT (3*k)) hfT using 1 <;> ring

/-- This avoids relying on Fekete or ignoring the nonsubsequence indices. -/
theorem limit_of_bounds (P : Set V)
    (lower : ∀ m d, d ∈ degrees P m → 13*m ≤ 2*d)
    (upper : ∀ k : ℕ, 0 < k → 91*k+2 ∈ degrees P (14*k)) :
    WaldschmidtIs P (13/2) := by
  have bound (m : ℕ) :
      13*m ≤ 2*alpha P m ∧ 2*alpha P m ≤ 13*m+186 := by
    let k := m/14+1
    have hu := upper k (by dsimp [k]; omega)
    have hmk : m ≤ 14*k := by dsimp [k]; omega
    obtain ⟨f,hf,hd,hvan⟩ := hu
    have hmem : 91*k+2 ∈ degrees P m := ⟨f,hf,hd,fat_anti P hmk hvan⟩
    have hlo := lower m _ (Nat.sInf_mem ⟨_,hmem⟩)
    have hhi : alpha P m ≤ 91*k+2 := Nat.sInf_le hmem
    refine ⟨hlo, ?_⟩; dsimp [k] at hhi; omega
  rw [WaldschmidtIs, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (93/ε)
  refine ⟨N+1, fun m hm => ?_⟩
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0<m by omega)
  have hNm : (N:ℝ) ≤ m := by exact_mod_cast (show N ≤ m by omega)
  have hprod : 93 < (m:ℝ)*ε := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN hNm)
  obtain ⟨hl,hu⟩ := bound m
  have hl' : 13*(m:ℝ) ≤ 2*(alpha P m:ℝ) := by exact_mod_cast hl
  have hu' : 2*(alpha P m:ℝ) ≤ 13*(m:ℝ)+186 := by exact_mod_cast hu
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hh : (13:ℝ)/2 ≤ (alpha P m:ℝ)/m := (le_div_iff₀ hmpos).mpr (by linarith)
    linarith
  · have hh : (alpha P m:ℝ)/m < ε+13/2 := (div_lt_iff₀ hmpos).mpr (by nlinarith)
    linarith

end Klein49.Consequences
end
end

section
/-! Proof of the asymptotic resurgence transfer, not by assuming numerical
bounds for the resurgence. All inputs are degree or membership properties
of actual symbolic and ordinary powers. -/
noncomputable section
namespace Klein49.Consequences
open Filter Set

def supportedAbove (n : ℕ) (f : R) : Prop :=
  ∀ c : Fin 3 →₀ ℕ, c.degree < n → AddMonoidAlgebra.coeff f c = 0

private theorem productAbove {a b : ℕ} {f g : R} (ha : supportedAbove a f)
    (hb : supportedAbove b g) : supportedAbove (a+b) (f*g) := by
  intro c hc; rw [MvPolynomial.coeff_mul]; apply Finset.sum_eq_zero
  intro x hx
  have he := Finset.mem_antidiagonal.mp hx
  have hd : x.1.degree+x.2.degree=c.degree := by rw [← map_add, he]
  by_cases h : x.1.degree < a
  · rw [ha _ h, zero_mul]
  · rw [hb _ (by omega),mul_zero]

/-- Ordinary order of a polynomial at the vertex of the affine cone,
expressed by absence of monomials of degree below n. -/
def degreeAtLeast (n : ℕ) : Ideal R where
  carrier := {f | supportedAbove n f}
  zero_mem' := by intro c _; simp
  add_mem' := by
    intro f g hf hg c hc; rw [MvPolynomial.coeff_add, hf _ hc, hg _ hc,add_zero]
  smul_mem' := by
    intro r f hf; change supportedAbove n (r*f)
    simpa using productAbove (a := 0) (f := r) (by intro c h; omega) hf

theorem degreeAtLeast_mul (a b : ℕ) :
    degreeAtLeast a * degreeAtLeast b ≤ degreeAtLeast (a+b) :=
  Ideal.mul_le.mpr fun _ h _ h' => productAbove h h'

theorem power_order {I : Ideal R} {n : ℕ} (h : I ≤ degreeAtLeast n) (r : ℕ) :
    I^r ≤ degreeAtLeast (n*r) := by
  induction r with
  | zero =>
    intro f _ c hc; exfalso; omega
  | succ r ih =>
    rw [pow_succ, Nat.mul_succ]
    exact (mul_le_mul' ih h).trans (degreeAtLeast_mul _ _)

theorem order_le_degree {n d : ℕ} {f : R} (hf : f ≠ 0)
    (hd : f.IsHomogeneous d) (ho : f ∈ degreeAtLeast n) : n ≤ d := by
  obtain ⟨c,hc⟩ := MvPolynomial.exists_coeff_ne_zero hf
  have he : c.degree = d := by by_contra h; exact hc (hd.coeff_eq_zero h)
  by_contra! h
  exact hc (ho _ (he ▸ h))

/-- If the minimal generator degree is eight and the symbolic side has
the constructive upper witnesses, every ratio strictly below 16/13
fails containment for every sufficiently large scaling, not merely on a
subsequence. -/
theorem eventual_failure (P : Set V)
    (ord : fat P 1 ≤ degreeAtLeast 8)
    (upper : ∀ k : ℕ, 0 < k → 91*k+2 ∈ degrees P (14*k))
    {m r : ℕ} (gap : 13*m < 16*r) :
    ∀ᶠ t : ℕ in atTop, ¬ fat P (m*t) ≤ (fat P 1)^(r*t) := by
  filter_upwards [eventually_ge_atTop (187:ℕ)] with t ht
  let k := (m*t)/14+1
  obtain ⟨f,hf,hd,hvan⟩ := upper k (by dsimp [k]; omega)
  have hmt : m*t ≤ 14*k := by dsimp [k]; omega
  intro incl
  have hdeg := order_le_degree hf hd (power_order ord (r*t) (incl (fat_anti P hmt hvan)))
  have hcal : 2*(91*k+2) ≤ 13*(m*t)+186 := by dsimp [k]; omega
  have hgap := Nat.mul_le_mul_right t (show 13*m+1 ≤ 16*r by omega)
  rw [Nat.add_mul, one_mul] at hgap
  nlinarith only [hdeg,hcal,hgap,ht]

/-- The nontrivial upper-containment input is an eventual linear
saturation bound (constant c). This is an ideal inclusion at *all*
ordinary multiplicities r, separate from the asymptotic result. -/
def SaturationBound (P : Set V) (c : ℕ) : Prop :=
  ∀ r : ℕ, fat P r ⊓ degreeAtLeast (8*r+c) ≤ (fat P 1)^r

/-- Above the reciprocal slope, every sufficiently large multiple IS
contained. The bounded constant may be arbitrarily large. -/
theorem eventual_containment (P : Set V)
    (lower : ∀ m, fat P m ≤ degreeAtLeast ((13*m+1)/2))
    {c : ℕ} (sat : SaturationBound P c)
    {m r : ℕ} (gap : 16*r < 13*m) :
    ∀ᶠ t : ℕ in atTop, fat P (m*t) ≤ (fat P 1)^(r*t) := by
  filter_upwards [eventually_ge_atTop (2*c)] with t ht
  have hgap := Nat.mul_le_mul_right t (show 16*r+1 ≤ 13*m by omega)
  rw [Nat.add_mul,one_mul] at hgap
  have horder : 8*(r*t)+c ≤ (13*(m*t)+1)/2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0<2)]
    nlinarith only [hgap,ht]
  intro f hf; apply sat (r*t)
  refine ⟨fat_anti P (Nat.mul_le_mul_right t (by omega)) hf, ?_⟩
  intro x hx
  exact lower _ hf x (lt_of_lt_of_le hx horder)

def failureRatios (P : Set V) : Set ℝ :=
  {q | ∃ m r : ℕ, 0<m ∧ 0<r ∧ q=(m:ℝ)/r ∧
     ∀ᶠ t : ℕ in atTop, ¬ fat P (m*t) ≤ (fat P 1)^(r*t)}

theorem resurgence_eq (P : Set V)
    (ord : fat P 1 ≤ degreeAtLeast 8)
    (upper : ∀ k : ℕ, 0 < k → 91*k+2 ∈ degrees P (14*k))
    (lower : ∀ m, fat P m ≤ degreeAtLeast ((13*m+1)/2))
    {c : ℕ} (sat : SaturationBound P c) :
    asymptoticResurgence P = 16/13 := by
  change sSup (failureRatios P) = 16/13
  have hbound : ∀ x ∈ failureRatios P, x ≤ (16:ℝ)/13 := by
    rintro x ⟨m,r,hm,hr,rfl,hfail⟩
    have hg : 13*m ≤ 16*r := by
      by_contra! hn
      obtain ⟨t,htt⟩ := (hfail.and (eventual_containment P lower sat hn)).exists
      exact htt.1 htt.2
    exact (div_le_div_iff₀ (by exact_mod_cast hr : (0:ℝ)<r) (by norm_num)).mpr
      (by exact_mod_cast (show m*13 ≤ 16*r by omega))
  have hbdd : BddAbove (failureRatios P) := ⟨_,hbound⟩
  have hne : (failureRatios P).Nonempty :=
    ⟨(1:ℝ)/1,1,1,by decide,by decide,by norm_num,eventual_failure P ord upper (by decide)⟩
  refine le_antisymm (csSup_le hne hbound) ?_
  by_contra! h
  have hex : ∃ k : ℕ, 1 < (16 - 13*sSup (failureRatios P)) * (k:ℝ) := by
    have hpos : 0 < 16-13*sSup (failureRatios P) := by linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (1/(16-13*sSup (failureRatios P)))
    exact ⟨k,by simpa [mul_comm] using (div_lt_iff₀ hpos).mp hk⟩
  obtain ⟨k,hk⟩ := hex
  have hkpos : 0 < k := by
    by_contra! hz
    have heq : k=0 := by omega
    norm_num [heq] at hk
  let m := 16*k-1
  let r := 13*k
  have hmp : 0<m := by dsimp [m]; omega
  have hrp : 0<r := by dsimp [r]; omega
  have hmr : 13*m < 16*r := by dsimp [m,r]; omega
  have hx : (m:ℝ)/r ∈ failureRatios P :=
    ⟨m,r,hmp,hrp,rfl,eventual_failure P ord upper hmr⟩
  have le := (div_le_iff₀ (by exact_mod_cast hrp : 0 < (r:ℝ))).mp (le_csSup hbdd hx)
  have hmcast : (m:ℝ) = 16*(k:ℝ)-1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ 16*k)]; push_cast; ring
  have hrcast : (r:ℝ) = 13*(k:ℝ) := by dsimp [r]; push_cast; ring
  rw [hmcast,hrcast] at le; nlinarith only [le,hk]

end Klein49.Consequences
end
end

section
noncomputable section
namespace Klein49.Consequences
open Klein49.Incidence

def coords (p : V3 ℂ) : V := ![p.x,p.y,p.z]
def lineEquation (u : V3 ℂ) : R :=
  MvPolynomial.C u.x * MvPolynomial.X 0 +
  MvPolynomial.C u.y * MvPolynomial.X 1 +
  MvPolynomial.C u.z * MvPolynomial.X 2

theorem lineEquation_homogeneous (u : V3 ℂ) : (lineEquation u).IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_C_mul_X _ _).add
    (MvPolynomial.isHomogeneous_C_mul_X _ _)).add (MvPolynomial.isHomogeneous_C_mul_X _ _)

theorem lineEquation_pointIdeal {u p : V3 ℂ} (h : dot u p=0) :
    lineEquation u ∈ pointIdeal (coords p) := by
  change MvPolynomial.aeval (R := ℂ) (fun i => Polynomial.C (coords p i)*Polynomial.X)
    (lineEquation u) = 0
  simp only [lineEquation,map_add,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_C,
    Polynomial.algebraMap_eq, coords, Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons, Matrix.tail_cons]
  change Polynomial.C u.x * (Polynomial.C p.x * Polynomial.X) +
    Polynomial.C u.y * (Polynomial.C p.y * Polynomial.X) +
    Polynomial.C u.z * (Polynomial.C p.z * Polynomial.X) = 0
  rw [←mul_assoc, ←mul_assoc, ←mul_assoc, ←add_mul, ←add_mul,
       ←map_mul, ←map_mul, ←map_mul, ←map_add, ←map_add, show u.x*p.x+u.y*p.y+u.z*p.z=0 from h]
  simp

theorem lineEquation_nonzero {u : V3 ℂ} (hu : u ≠ zeroV) : lineEquation u ≠ 0 := by
  intro h; apply hu
  have hh (p : V) := congrArg (MvPolynomial.eval p) h
  apply V3.eq_of_xyz
  · simpa [lineEquation,zeroV] using hh ![1,0,0]
  · simpa [lineEquation,zeroV] using hh ![0,1,0]
  · simpa [lineEquation,zeroV] using hh ![0,0,1]

def A : R := ∏ i : LineLabel, lineEquation (lineNormal kleinRoot i)
def Q : Set V := {p | ∃ b : BlockLabel, 28 ≤ b.val ∧ p=coords (pointRep kleinRoot b)}
def T : Set V := {p | ∃ b : BlockLabel, b.val < 28 ∧ p=coords (pointRep kleinRoot b)}
def K : Set V := Q ∪ T

theorem A_homogeneous : A.IsHomogeneous 21 := by
  simpa [A] using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : LineLabel => lineEquation (lineNormal kleinRoot i)) (fun _ => 1)
    (fun i _ => lineEquation_homogeneous _)

theorem A_nonzero : A ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply lineEquation_nonzero
  obtain ⟨j,hij⟩ : ∃ j : LineLabel, i≠j := by
    by_cases h : i=0
    · exact ⟨1,by subst i; decide⟩
    · exact ⟨0,h⟩
  have nonzero := cross_nonzero kleinRoot kleinRoot_eq i j hij
  intro h; apply nonzero; rw [h]; simp [cross,zeroV]

theorem A_at (b : BlockLabel) :
    A ∈ (pointIdeal (coords (pointRep kleinRoot b)))^(if b.val<28 then 3 else 4) := by
  let s := (block b).toFinset
  let I := pointIdeal (coords (pointRep kleinRoot b))
  have hs : s.card = (if b.val<28 then 3 else 4) :=
    (List.toFinset_card_of_nodup (block_size b).1).trans (block_size b).2
  have prod : (∏ i ∈ s, lineEquation (lineNormal kleinRoot i)) ∈ I^s.card := by
    simpa using Ideal.prod_mem_prod (s:=s) (I:=fun _ => I)
      (x:=fun i => lineEquation (lineNormal kleinRoot i)) (by
        intro i hi; exact lineEquation_pointIdeal ((incidence_iff kleinRoot kleinRoot_eq b i).mpr
          (List.mem_toFinset.mp hi)))
  change A ∈ I^_; rw [←hs,A,←s.prod_compl_mul_prod]; exact (I^s.card).mul_mem_left _ prod

theorem A_Q : A ∈ fat Q 4 := by
  rw [mem_fat]; rintro _ ⟨b,hb,rfl⟩; simpa [show ¬ b.val<28 by omega] using A_at b
theorem A_T : A ∈ fat T 3 := by
  rw [mem_fat]; rintro _ ⟨b,hb,rfl⟩; simpa [hb] using A_at b

/-- Precisely the outstanding mixed-jet interpolation bound of the paper. -/
def JetWitnesses : Prop := ∀ k : ℕ, 0<k →
  ∃ F : R, F≠0 ∧ F.IsHomogeneous (28*k+2) ∧ F ∈ fat Q (2*k) ∧ F ∈ fat T (5*k)

theorem sparse_witnesses (h : JetWitnesses) (k : ℕ) (hk : 0<k) :
    91*k+2 ∈ degrees K (14*k) := by
  obtain ⟨F,hn,hd,hq,ht⟩ := h k hk
  exact amplify Q T A A_nonzero A_homogeneous A_Q A_T k F hn hd hq ht

def OriginalIdealAssertions : Prop :=
  WaldschmidtIs K (13/2) ∧ asymptoticResurgence K = 16/13

theorem ideal_assertions_of_inputs (hjet : JetWitnesses)
    (ord : fat K 1 ≤ degreeAtLeast 8)
    (lower : ∀ m, fat K m ≤ degreeAtLeast ((13*m+1)/2))
    {c : ℕ} (sat : SaturationBound K c) :
    OriginalIdealAssertions := by
  constructor
  · apply limit_of_bounds _ _ (sparse_witnesses hjet)
    intro m d h; obtain ⟨f,hf,hd,hmem⟩ := h
    have := order_le_degree hf hd (lower m hmem); omega
  · exact resurgence_eq K ord (sparse_witnesses hjet) lower sat

end Klein49.Consequences
end
end

section
noncomputable section
namespace Klein49.Consequences
open Klein49.Incidence
open MvPolynomial

abbrev E := Fin 3 →₀ ℕ
abbrev Forms (d : ℕ) := homogeneousSubmodule (Fin 3) ℂ d
abbrev Exp (d : ℕ) := {e : E // e.degree=d}
def expEquiv (d : ℕ) : Sym (Fin 3) d ≃ Exp d := Sym.equivNatSum _ _
noncomputable instance (d : ℕ) : Fintype (Exp d) := Fintype.ofEquiv _ (expEquiv d)
theorem cardExp (d : ℕ) : Fintype.card (Exp d) = (d+2).choose 2 := by
  rw [←Fintype.card_congr (expEquiv d),Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show 3+d-1=d+2 by omega, ←Nat.choose_symm (show d≤d+2 by omega)]
  simp

def formsEquiv (d : ℕ) : Forms d ≃ₗ[ℂ] Exp d →₀ ℂ :=
  (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported _ _ _)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp _)
instance (d : ℕ) : FiniteDimensional ℂ (Forms d) :=
  FiniteDimensional.of_injective _ (formsEquiv d).injective
theorem dimForms (d : ℕ) : Module.finrank ℂ (Forms d) = (d+2).choose 2 := by
  rw [(formsEquiv d).finrank_eq,Module.finrank_finsupp_self,cardExp]

def exps (i j k : ℕ) : E := Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k
@[simp] theorem degreeExps (i j k : ℕ) : (exps i j k).degree = i+j+k := by simp [exps]
theorem exps_unique (e : E) : exps (e 0) (e 1) (e 2) = e := by
  ext i; fin_cases i <;> simp [exps,Finsupp.single_apply]
theorem edegree (e : E) : e.degree = e 0+e 1+e 2 := by
  conv_lhs => rw [←exps_unique e]
  simp
@[simp] theorem exps_zero (i j k : ℕ) : exps i j k 0=i := by simp [exps,Finsupp.single_apply]
@[simp] theorem exps_one (i j k : ℕ) : exps i j k 1=j := by simp [exps,Finsupp.single_apply]

def upVars (s t : ℂ) : Fin 3 → R :=
  ![X 0 + C s * X 2, X 1+C t*X 2,X 2]
def downVars (e : Fin 3 ≃ Fin 3) (s t : ℂ) : Fin 3 → R :=
  ![X (e 0)-C s * X (e 2),X (e 1)-C t * X (e 2),X (e 2)]
def up (e : Fin 3 ≃ Fin 3) (s t : ℂ) : R →ₐ[ℂ] R :=
  aeval (fun i => upVars s t (e.symm i))
def down (e : Fin 3 ≃ Fin 3) (s t : ℂ) : R →ₐ[ℂ] R :=
  aeval (downVars e s t)

theorem down_up (e : Fin 3 ≃ Fin 3) (s t : ℂ) (F : R) :
    down e s t (up e s t F)=F := by
  suffices hh : (down e s t).comp (up e s t) = AlgHom.id ℂ R from congrArg (· F) hh
  ext i
  obtain ⟨j,rfl⟩ := e.surjective i
  fin_cases j <;> simp [up,down,upVars,downVars,MvPolynomial.algebraMap_eq]

theorem up_homogeneous (e : Fin 3 ≃ Fin 3) (s t : ℂ) {F : R} {d : ℕ}
    (h : F.IsHomogeneous d) : (up e s t F).IsHomogeneous d := by
  have hh (i : Fin 3) : (upVars s t i).IsHomogeneous 1 := by
    fin_cases i
    · exact (isHomogeneous_X ℂ _).add (isHomogeneous_C_mul_X _ _)
    · exact (isHomogeneous_X ℂ _).add (isHomogeneous_C_mul_X _ _)
    · exact isHomogeneous_X ℂ _
  simpa [up] using h.aeval (fun i => upVars s t (e.symm i)) (fun _ => hh _)

def chart (p : V) (hp : p≠0) : Fin 3 ≃ Fin 3 :=
  Equiv.swap 2 (Classical.choose (Function.ne_iff.mp hp))
theorem chart_nonzero (p : V) (hp : p≠0) : p (chart p hp 2)≠0 := by
  simp only [chart,Equiv.swap_apply_left]; exact Classical.choose_spec (Function.ne_iff.mp hp)
def slope (p : V) (hp : p≠0) (j : Fin 3) : ℂ := p (chart p hp j) / p (chart p hp 2)
def shifted (p : V) (hp : p≠0) : R →ₐ[ℂ] R := up (chart p hp) (slope p hp 0) (slope p hp 1)
def unshift (p : V) (hp : p≠0) : R →ₐ[ℂ] R := down (chart p hp) (slope p hp 0) (slope p hp 1)

theorem transverse_mem (p : V) (hp : p≠0) {j : Fin 3} (hj : j≠2) :
    unshift p hp (X j) ∈ pointIdeal p := by
  have hh (i : Fin 3) :
      X (chart p hp i)-C (slope p hp i)*X (chart p hp 2) ∈ pointIdeal p := by
    change aeval (R:=ℂ) (fun i => Polynomial.C (p i)*Polynomial.X)
      (X (chart p hp i)-C (slope p hp i)*X (chart p hp 2))=0
    simp only [map_sub,map_mul,aeval_X,aeval_C,Polynomial.algebraMap_eq]
    rw [←mul_assoc, ←map_mul]
    simp [slope,div_mul_cancel₀ _ (chart_nonzero p hp)]
  fin_cases j
  · simpa [unshift,down,downVars] using hh 0
  · simpa [unshift,down,downVars] using hh 1
  · contradiction

/-- One coefficient for each pair of transverse exponents with sum < l.
The missing third exponent is uniquely determined by the homogeneous degree. -/
def jetAt (p : V) (hp : p≠0) (d l : ℕ) : Forms d →ₗ[ℂ] (Exp (l-1) → ℂ) where
  toFun F h := AddMonoidAlgebra.coeff (shifted p hp F) (exps (h.val 0) (h.val 1) (d-h.val 0-h.val 1))
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma mono_factor (e : E) (c : ℂ) :
    monomial e c = C c * X (R:=ℂ) (0:Fin 3)^(e 0) * X 1^(e 1) * X 2^(e 2) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_three]
  ring

theorem jet_kernel (p : V) (hp : p≠0) {d l : ℕ} (hl : 0<l) (F : Forms d)
    (h : jetAt p hp d l F=0) : F.val ∈ (pointIdeal p)^l := by
  let G := shifted p hp F.val
  have hg : G.IsHomogeneous d := up_homogeneous _ _ _ F.property
  have hsize (e : E) (he : e ∈ G.support) : l ≤ e 0+e 1 := by
    by_contra! hsmall
    let j : Exp (l-1) := ⟨exps (e 0) (e 1) (l-1-e 0-e 1), by simp; omega⟩
    have hz := congrFun h j
    have hdeg : e.degree =d := by
      by_contra hn; exact (MvPolynomial.mem_support_iff.mp he) (hg.coeff_eq_zero hn)
    rw [edegree] at hdeg
    have h2 : d-e 0-e 1=e 2 := by omega
    change AddMonoidAlgebra.coeff G (exps (j.val 0) (j.val 1) (d-j.val 0-j.val 1))=0 at hz
    simp only [j,exps_zero,exps_one,h2,exps_unique] at hz
    exact (MvPolynomial.mem_support_iff.mp he) hz
  have hF : unshift p hp G=F.val := down_up _ _ _ _
  rw [←hF,G.as_sum,map_sum]
  apply Ideal.sum_mem; intro e he
  rw [mono_factor]; simp only [map_mul,map_pow]
  let I := pointIdeal p
  have hh : unshift p hp (X 0)^(e 0) * unshift p hp (X 1)^(e 1) ∈ I^l := by
    apply Ideal.pow_le_pow_right (hsize e he)
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (transverse_mem _ _ (by decide : (0:Fin 3)≠2)) _)
      (Ideal.pow_mem_pow (transverse_mem _ _ (by decide : (1:Fin 3)≠2)) _)
  rw [mul_assoc (unshift p hp (C _)) _ _]
  exact (I^l).mul_mem_right _ ((I^l).mul_mem_left _ hh)

end Klein49.Consequences
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial
abbrev E := Fin 3 →₀ ℕ
abbrev R (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K
variable {K : Type*} [Field K]

def axial (F : R K) := aeval (R:=K) (![0,0,Polynomial.X] : Fin 3 → Polynomial K) F

theorem factorMono (e : E) (x : K) : monomial e x =
    C x * X (R:=K) (0:Fin 3) ^ (e 0) * X 1 ^ (e 1) * X 2 ^ (e 2) := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_three]; ring

theorem axialCoeff (k : ℕ) (F : R K) : (axial F).coeff k = AddMonoidAlgebra.coeff F (Finsupp.single 2 k) := by
  induction F using MvPolynomial.induction_on' with
  | add f g hf hg => simpa [axial] using congrArg₂ (·+·) hf hg
  | monomial e x =>
    rw [axial, factorMono]; simp only [map_mul,map_pow,aeval_C,aeval_X,Polynomial.algebraMap_eq]
    rw [←factorMono,coeff_monomial]
    by_cases h0 : e 0 = 0 <;> by_cases h1 : e 1 = 0
    · have he : e = Finsupp.single 2 (e 2) := by ext i; fin_cases i <;> simp [h0,h1,Finsupp.single_apply]
      have iff : (Finsupp.single 2 k : E)=e ↔ k=e 2 := by
        constructor
        · intro hh; simpa using congrArg (fun (t:E) => t 2) hh
        · intro hh; rw [hh]; exact he.symm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,h0,h1,pow_zero,mul_one]
      by_cases hk : k=e 2
      · simp [hk,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,he.symm]
      · simp [hk,Ne.symm hk,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,iff,Ne.symm (mt iff.mp hk)]
    · have hn : Finsupp.single 2 k ≠ e := by intro hh; apply h1; rw [←hh]; simp [Finsupp.single_apply]
      simp [h0,h1,hn,Ne.symm hn,zero_pow]
    · have hn : Finsupp.single 2 k ≠ e := by intro hh; apply h0; rw [←hh]; simp [Finsupp.single_apply]
      simp [h0,h1,hn,Ne.symm hn,zero_pow]
    · have hn : Finsupp.single 2 k ≠ e := by intro hh; apply h0; rw [←hh]; simp [Finsupp.single_apply]
      simp [h0,h1,hn,Ne.symm hn,zero_pow]

def axKer : Ideal (R K) :=
  RingHom.ker (aeval (R:=K) (![0,0,Polynomial.X] : Fin 3 → Polynomial K)).toRingHom

def fil (n : ℕ) : Ideal (R K) :=
  Ideal.span ((fun (e : E) => monomial e (1:K)) '' {e | n ≤ e 0+e 1})

theorem mem_fil {F : R K} {n : ℕ} : F ∈ fil n ↔ ∀ e∈F.support,n ≤ e 0+e 1 := by
  rw [fil, mem_ideal_span_monomial_image]
  constructor
  · intro h e he; obtain ⟨a,hs,hle⟩ := h e he
    exact le_trans hs (Nat.add_le_add (hle 0) (hle 1))
  · intro h e he; exact ⟨e,h e he,le_rfl⟩

theorem fil_mul (i j : ℕ) : fil (K:=K) i * fil j ≤ fil (i+j) := by
  classical
  apply Ideal.mul_le.mpr
  intro F hF G hG; apply mem_fil.mpr; intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul F G he)
  simpa only [Finsupp.add_apply,Nat.add_add_add_comm] using Nat.add_le_add (mem_fil.mp hF a ha) (mem_fil.mp hG b hb)

theorem ker_le_fil : axKer (K:=K) ≤ fil 1 := by
  intro F h; apply mem_fil.mpr; intro e he
  by_contra! hsmall
  have h0 : e 0=0 := by omega
  have h1 : e 1=0 := by omega
  have heq : Finsupp.single 2 (e 2) =e := by ext i; fin_cases i <;> simp [h0,h1,Finsupp.single_apply]
  have H : axial F=0 := h
  have hh:=axialCoeff (e 2) F
  rw [H,heq] at hh
  exact (mem_support_iff.mp he) (by simpa using hh.symm)

theorem axKer_pow (n : ℕ) : (axKer (K:=K)) ^ n = fil n := by
  apply le_antisymm
  · induction n with
    | zero => intro F _; exact mem_fil.mpr (fun _ _ => Nat.zero_le _)
    | succ n ih => rw [pow_succ]; exact le_trans (mul_le_mul' ih ker_le_fil) (fil_mul n 1)
  · intro F h; rw [F.as_sum]; apply Ideal.sum_mem; intro e he
    have hx : X (R:=K) (0:Fin 3) ∈ axKer := by change (aeval (R:=K) (![0,0,Polynomial.X]:Fin 3 → Polynomial K)) (X 0)=0; simp
    have hy : X (R:=K) (1:Fin 3) ∈ axKer := by change (aeval (R:=K) (![0,0,Polynomial.X]:Fin 3 → Polynomial K)) (X 1)=0; simp
    have hxy : X (R:=K) (0:Fin 3) ^ (e 0) * X 1 ^ (e 1) ∈ axKer^n := by
      apply Ideal.pow_le_pow_right (mem_fil.mp h e he)
      rw [pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) (Ideal.pow_mem_pow hy _)
    rw [factorMono,mul_assoc (C _) _ _]
    exact (axKer^n).mul_mem_right _ ((axKer^n).mul_mem_left _ hxy)

end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial
variable {A : Type*} [CommRing A] {K : Type*} [Field K]

/-- Integral homogeneous change of variables, so reduction commutes even
without dividing by pivot coordinates in the base ring. -/
def upVars (p : Fin 3 → A) (e : Fin 3 ≃ Fin 3) : Fin 3 → R A :=
  fun i => ![X 0 + C (p (e 0))*X 2,X 1+C (p (e 1))*X 2,C (p (e 2))*X 2] (e.symm i)
def up (p : Fin 3 → A) (e : Fin 3 ≃ Fin 3) : R A →ₐ[A] R A := aeval (upVars p e)
def downVars (p : Fin 3 → K) (e : Fin 3 ≃ Fin 3) : Fin 3 → R K :=
  ![X (e 0)-C (p (e 0)/p (e 2))*X (e 2),X (e 1)-C (p (e 1)/p (e 2))*X (e 2),
    C (p (e 2))⁻¹ * X (e 2)]
def down (p : Fin 3 → K) (e : Fin 3 ≃ Fin 3) : R K →ₐ[K] R K := aeval (downVars p e)
def pointI (p : Fin 3 → K) : Ideal (R K) :=
  RingHom.ker (aeval (R:=K) (fun i => Polynomial.C (p i)*Polynomial.X)).toRingHom

theorem down_comp_up (p : Fin 3 → K) (e : Fin 3 ≃ Fin 3) (hn : p (e 2)≠0) :
    (down p e).comp (up p e)=AlgHom.id K (R K) := by
  apply MvPolynomial.algHom_ext; intro i; obtain ⟨j,rfl⟩:=e.surjective i
  fin_cases j <;> simp [up,down,upVars,downVars,algebraMap_eq]
  all_goals rw [←mul_assoc (C _) (C _),←map_mul]; simp [div_eq_mul_inv,hn]
theorem up_comp_down (p : Fin 3 → K) (e : Fin 3 ≃ Fin 3) (hn : p (e 2)≠0) :
    (up p e).comp (down p e)=AlgHom.id K (R K) := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [up,down,upVars,downVars,algebraMap_eq]
  all_goals rw [←mul_assoc (C _) (C _),←map_mul]; simp [div_eq_mul_inv,hn]

theorem up_bijective (p : Fin 3 → K) (e : Fin 3 ≃ Fin 3) (hn : p (e 2)≠0) :
    Function.Bijective (up p e) := by
  have h₁ : Function.LeftInverse (down p e) (up p e) := fun x => congrArg (· x) (down_comp_up p e hn)
  have h₂ : Function.RightInverse (down p e) (up p e) := fun x => congrArg (· x) (up_comp_down p e hn)
  exact ⟨h₁.injective,h₂.surjective⟩

theorem pointI_eq (p : Fin 3→K) (e : Fin 3 ≃ Fin 3) :
    pointI p=Ideal.comap (up p e).toRingHom axKer := by
  have hh : (aeval (R:=K) (![0,0,Polynomial.X] : Fin 3→Polynomial K)).comp (up p e) =
      aeval (R:=K) (fun i => Polynomial.C (p i)*Polynomial.X) := by
    ext i; obtain ⟨j,rfl⟩:=e.surjective i
    fin_cases j <;> simp [up,upVars,Polynomial.algebraMap_eq]
  ext F
  exact eq_iff_iff.mp (congrArg (· = 0) (congrArg (· F) hh).symm)

theorem mem_point_pow {F : R K} (p : Fin 3→K) (e : Fin 3 ≃ Fin 3) (hn : p (e 2) ≠ 0) (n:ℕ) :
    F ∈ pointI p ^ n ↔ ∀ a ∈ (up p e F).support, n ≤ a 0+a 1 := by
  have hb:=up_bijective p e hn
  have eq : Ideal.map (up p e).toRingHom (pointI p ^ n) = fil n := by
    have hs : Function.Surjective (up p e).toRingHom := hb.surjective
    rw [Ideal.map_pow,pointI_eq p e,Ideal.map_comap_of_surjective _ hs,axKer_pow]
  have hs : Function.Surjective (up p e).toRingHom := hb.surjective
  rw [←mem_fil, ←eq, Ideal.mem_map_iff_of_surjective _ hs]
  exact ⟨fun h => ⟨F,h,rfl⟩,fun ⟨f,hf,he⟩ => hb.injective he ▸ hf⟩

end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial
open Klein49.Consequences (Exp)
variable {A : Type*} [CommRing A] {K : Type*} [Field K]
variable {I : Type*} [Fintype I]

def Rows (d : ℕ) (m : I→ℕ) := {e : I × Exp d // (e.2.val 0 + e.2.val 1 < m e.1)}
noncomputable instance (d : ℕ) (m : I→ℕ) : Fintype (Rows d m) := by
  classical
  unfold Rows; infer_instance

def jetM (p : I→ Fin 3 → A) (c : I→ Fin 3 ≃ Fin 3) (m:I→ℕ) (d:ℕ) :
    Matrix (Rows d m) (Exp d) A := fun row col =>
  AddMonoidAlgebra.coeff (up (p row.val.1) (c row.val.1) (monomial col.val 1)) row.val.2.val

theorem map_up (f : A →+* K) (p : Fin 3 → A) (e : Fin 3 ≃ Fin 3) (F : R A) :
    map f (up p e F)=up (fun i => f (p i)) e (map f F) := by
  induction F using MvPolynomial.induction_on' with
  | add a b ha hb => simpa only [map_add,ha,hb]
  | monomial a x =>
    rw [map_monomial,monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp)]
    simp only [map_mul,map_prod,map_pow,up,aeval_C,aeval_X,algebraMap_eq,map_C]
    congr 1; apply Finset.prod_congr rfl; intro j _
    congr 1
    obtain ⟨j,rfl⟩:=e.surjective j; fin_cases j <;> simp [upVars]

theorem map_jetM (f : A →+* K) (p : I→Fin 3→A) (c : I→Fin 3 ≃ Fin 3) (m:I→ℕ) (d:ℕ) :
    (jetM p c m d).map f=jetM (fun i j => f (p i j)) c m d := by
  ext i j; change f (AddMonoidAlgebra.coeff _ _) = AddMonoidAlgebra.coeff _ _
  rw [←coeff_map,map_up,map_monomial,map_one]

/-- Fixed full monomial basis; distinct coefficients cannot cancel in forming
a homogeneous form, even when p divides multinomial coefficients. -/
def formOf {d : ℕ} (x : Exp d→K) : R K := ∑ e, monomial e.val (x e)

theorem coeff_formOf {d : ℕ} (x : Exp d → K) (e : Exp d) :
    AddMonoidAlgebra.coeff (formOf x) e.val = x e := by
  classical
  rw [formOf,coeff_sum]
  simp only [coeff_monomial,Subtype.coe_inj]
  simp

theorem homogeneous_formOf {d : ℕ} (x : Exp d → K) : (formOf x).IsHomogeneous d := by
  apply Submodule.sum_mem (homogeneousSubmodule (Fin 3) K d)
  intro j _; exact isHomogeneous_monomial _ j.property

theorem formOf_ne {d : ℕ} (x : Exp d → K) (hx : x≠0) : formOf x≠0 := by
  intro h; apply hx; funext e; simpa [h] using (coeff_formOf x e).symm

theorem expand_form {d : ℕ} {F : R K} (hF : F.IsHomogeneous d) :
    formOf (fun e : Exp d => AddMonoidAlgebra.coeff F e.val) = F := by
  ext e
  by_cases he : e.degree=d
  · exact coeff_formOf (fun j => AddMonoidAlgebra.coeff F j.val) ⟨e,he⟩
  · rw [(homogeneous_formOf _).coeff_eq_zero he,hF.coeff_eq_zero he]

theorem up_homogeneous (p : Fin 3→K) (e : Fin 3≃Fin 3) {d : ℕ} {F:R K} (h : F.IsHomogeneous d) :
    (up p e F).IsHomogeneous d := by
  suffices hh : ∀ i,(upVars p e i).IsHomogeneous 1 by simpa [up] using h.aeval (upVars p e) hh
  intro i; obtain ⟨i,rfl⟩:=e.surjective i
  fin_cases i <;> simp only [upVars,Equiv.symm_apply_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
  · exact (isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_C_mul_X _ _

theorem jetM_apply (p : I→Fin 3→K) (c : I→Fin 3 ≃ Fin 3) (m:I→ℕ) (d:ℕ) (x:Exp d→K)
    (row : Rows d m) : ((jetM p c m d).mulVec x) row =
     AddMonoidAlgebra.coeff (up (p row.val.1) (c row.val.1) (formOf x)) row.val.2.val := by
  classical
  rw [formOf,map_sum,coeff_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hh : monomial j.val (x j) = C (x j) * monomial j.val 1 := by rw [C_mul_monomial,mul_one]
  rw [hh,map_mul]
  simp only [up,aeval_C,algebraMap_eq,coeff_C_mul]; exact mul_comm _ _

theorem jetM_ker (p : I→Fin 3→K) (c : I→Fin 3≃Fin 3) (hn : ∀ i,p i (c i 2)≠0)
    (m:I→ℕ) (d:ℕ) (x:Exp d→K) : (jetM p c m d).mulVec x = 0 ↔
      ∀ i,formOf x ∈ pointI (p i)^m i := by
  constructor
  · intro h i; apply (mem_point_pow _ _ (hn i) _).mpr; intro a ha
    by_contra! hlow
    have hg:=up_homogeneous (p i) (c i) (homogeneous_formOf x)
    have hdeg : a.degree=d := by
      by_contra hne; exact mem_support_iff.mp ha (hg.coeff_eq_zero hne)
    let row : Rows d m := ⟨(i,⟨a,hdeg⟩),hlow⟩
    exact (mem_support_iff.mp ha) ((jetM_apply p c m d x row).symm.trans (congrFun h row))
  · intro h; funext row; rw [jetM_apply]; change AddMonoidAlgebra.coeff _ _=0
    by_contra hne
    exact (Nat.not_le_of_lt row.property) ((mem_point_pow _ _ (hn _) _).mp (h _) _ (mem_support_iff.mpr hne))

/-- Specialization of every degree-d complete linear system, with separate
multiplicities at every marked point: no coefficientwise reduction of an
arbitrary complex polynomial and no bound on degree or multiplicities. -/
theorem forms_specialize {k : Type*} [Field k]
    (f : A →+* K) (r : A →+* k) (hinj : Function.Injective f) (hs : Function.Surjective r)
    (p : I → Fin 3 → A) (c : I → Fin 3 ≃ Fin 3)
    (hK : ∀ i,f (p i (c i 2))≠0) (hk : ∀ i,r (p i (c i 2))≠0)
    (d:ℕ) (m:I→ℕ) {F:R K} (hn : F≠0) (hd : F.IsHomogeneous d)
    (hm : ∀ i,F ∈ pointI (fun j => f (p i j))^m i) :
    ∃ G : R k,G≠0 ∧ G.IsHomogeneous d ∧ ∀ i,G ∈ pointI (fun j => r (p i j))^m i := by
  classical
  let x : Exp d → K := fun e => AddMonoidAlgebra.coeff F e.val
  have he : formOf x=F := expand_form hd
  have hx : x≠0 := by
    intro hz; apply hn; rw [←he,hz]; simp [formOf]
  have hker : ((jetM p c m d).map f).mulVec x=0 := by
    rw [map_jetM]; apply (jetM_ker _ c hK m d x).mpr; simpa [he] using hm
  obtain ⟨y,hy,hyker⟩:=Klein49.Nef.Specialization.nonzero_kernel_specializes f r hinj hs
    (jetM p c m d) ⟨x,hx,hker⟩
  rw [map_jetM] at hyker
  exact ⟨formOf y,formOf_ne _ hy,homogeneous_formOf _,(jetM_ker _ c hk m d y).mp hyker⟩

end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial Klein49.Incidence Klein49.Nef.Specialization

theorem pointI_le_scale {K : Type*} [Field K] (p : Fin 3 → K) (s : K) :
    pointI p ≤ pointI (fun j => s*p j) := by
  let ψ : Polynomial K →ₐ[K] Polynomial K := Polynomial.aeval (Polynomial.C s * Polynomial.X)
  have he : ψ.comp (aeval (R:=K) (fun j => Polynomial.C (p j)*Polynomial.X)) =
      aeval (R:=K) (fun j => Polynomial.C (s*p j)*Polynomial.X) := by
    apply MvPolynomial.algHom_ext; intro j
    simp [ψ]; ring
  intro F hF; change aeval (R:=K) _ F = 0
  rw [←he,AlgHom.comp_apply]; change ψ (aeval (R:=K) _ F)=0
  change aeval (R:=K) _ F=0 at hF
  rw [hF,map_zero]

theorem pointI_scale {K : Type*} [Field K] (p : Fin 3→K) (s : K) (hs : s≠0) :
    pointI (fun j => s*p j) = pointI p := by
  have hh:=pointI_le_scale (fun j => s*p j) s⁻¹
  exact le_antisymm (by simpa [←mul_assoc,hs] using hh) (pointI_le_scale p s)

def rawQ (b : BlockLabel) : Fin 3 → Q2 := ![(rep b).x,(rep b).y,(rep b).z]
def raw {K : Type*} [Field K] (a : K) (b : BlockLabel) (j : Fin 3) : K :=
  ((rawQ b j).r : K) + ((rawQ b j).s : K)*a

def integralP (b : BlockLabel) (j : Fin 3) : Order := integralRep (rawQ b j)

theorem base_eval {K : Type} [Field K] (a : K) (ha : a^2+a+2=0) (b : BlockLabel) (j : Fin 3) :
    embed a ha (integralP b j)=2*raw a b j := embed_rep a ha _

/-- Norm of r+s u for the chosen quadratic equation.  Its nonvanishing
modulo 13 is sufficient uniformly for either choice of a residue root. -/
def normQ (z : Q2) : ℤ := z.r^2-z.r*z.s+2*z.s^2
def pivot (b : BlockLabel) : Fin 3 := if normQ (rawQ b 0)%13≠0 then 0 else
    if normQ (rawQ b 1)%13≠0 then 1 else 2
def charts (b : BlockLabel) : Fin 3≃Fin 3 := Equiv.swap 2 (pivot b)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem pivot_good : ∀ b : BlockLabel,normQ (rawQ b (pivot b)) % 13 ≠ 0 := by decide

theorem norm_identity {K : Type*} [Field K] (z : Q2) (a : K) (ha:a^2+a+2=0) :
    ((z.r:K)+z.s*a)*((z.r:K)-z.s-z.s*a) = (normQ z : ℤ) := by
  push_cast [normQ]; linear_combination -(z.s:K)^2*ha

theorem raw_nonzero {k : Type} [Field k] [CharP k 13] (a:k) (ha:a^2+a+2=0)
    (b : BlockLabel) : raw a b (charts b 2) ≠ 0 := by
  let z:=rawQ b (pivot b)
  have h:=pivot_good b
  have hn : (normQ z : k)≠0 := by
    intro hz
    have hh := (CharP.intCast_eq_zero_iff k 13 _).mp hz
    exact h (Int.emod_eq_zero_of_dvd hh)
  have hq:=norm_identity z a ha
  intro hz; apply hn; rw [←hq]
  change ((rawQ b (charts b 2)).r:k)+↑(rawQ b (charts b 2)).s*a=0 at hz
  simp only [charts,Equiv.swap_apply_left] at hz
  rw [show (z.r:k)+z.s*a=0 from hz,zero_mul]

theorem raw_complex_nonzero (b : BlockLabel) :
    raw kleinRoot b (charts b 2) ≠ 0 := by
  intro hz
  have he := (ev_eq_zero_iff kleinRoot kleinRoot_eq _).mp hz
  have h := pivot_good b
  unfold charts at he
  rw [Equiv.swap_apply_left] at he
  rw [he] at h; exact h (by decide)

theorem raw_coords b : raw kleinRoot b=Klein49.Consequences.coords (pointRep kleinRoot b) := by
  funext i; fin_cases i <;> rfl

theorem klein49_forms_specialize {k : Type} [Field k] [CharP k 13]
    (a:k) (ha:a^2+a+2=0) (span : ∀ t : k, ∃ u v : ℤ, t=(u:k)+(v:k)*a)
    (d:ℕ) (m:BlockLabel→ℕ) {F:R ℂ} (hn:F≠0) (hd:F.IsHomogeneous d)
    (hm:∀ i,F ∈ Klein49.Consequences.pointIdeal (Klein49.Consequences.coords (pointRep kleinRoot i))^m i) :
    ∃ G : R k,G≠0 ∧ G.IsHomogeneous d ∧ ∀ i,G ∈ pointI (raw a i)^m i := by
  have h2 : (2:k)≠0 := by exact (CharP.cast_eq_zero_iff k 13 2).not.mpr (by decide)
  have hK (i:BlockLabel) : embed kleinRoot kleinRoot_eq (integralP i (charts i 2))≠0 := by
    rw [base_eval]; exact mul_ne_zero (by norm_num) (raw_complex_nonzero _)
  have hk (i:BlockLabel) : embed a ha (integralP i (charts i 2))≠0 := by
    rw [base_eval]; exact mul_ne_zero h2 (raw_nonzero a ha _)
  have hmem (i:BlockLabel) : F ∈ pointI (fun j => embed kleinRoot kleinRoot_eq (integralP i j))^m i := by
    simp only [base_eval]; rw [pointI_scale _ _ (by norm_num),raw_coords]; exact hm i
  obtain ⟨G,ng,dg,mg⟩:=forms_specialize _ _ (complex_embed_injective _ _) (residue_embed_surjective a ha span)
     integralP charts hK hk d m hn hd hmem
  refine ⟨G,ng,dg,fun i => ?_⟩
  have hh:=mg i; simpa only [base_eval,pointI_scale _ _ h2] using hh

end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial
variable {K : Type*} [Field K]

/-- Insert a parameter t into the first two variables only; the coefficient
at t^n is the *entire* piece of transverse weight n, without cancellation
between distinct monomials. -/
def tag : R K →+* Polynomial (R K) := eval₂Hom (Polynomial.C.comp C)
  ![Polynomial.C (X 0)*Polynomial.X,Polynomial.C (X 1)*Polynomial.X,Polynomial.C (X 2)]

theorem tag_mono (e:E) (c:K) :
    tag (monomial e c)=Polynomial.monomial (e 0+e 1) (monomial e c) := by
  rw [←Polynomial.C_mul_X_pow_eq_monomial,factorMono]
  simp only [tag,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons, Matrix.tail_cons,mul_pow,pow_add]
  ring

theorem tag_coeff (F:R K) (j:ℕ) (e:E) : AddMonoidAlgebra.coeff ((tag F).coeff j) e =
    if e 0 + e 1=j then AddMonoidAlgebra.coeff F e else 0 := by
  induction F using MvPolynomial.induction_on' with
  | add F G h g => simp only [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,h,g]; split_ifs <;> simp
  | monomial a c =>
    rw [tag_mono,Polynomial.coeff_monomial,Finsupp.single_apply]
    by_cases same : a=e
    · subst a; split_ifs <;> simp_all
    · simp [coeff_monomial,same,Ne.symm same]; split_ifs <;> simp [coeff_monomial,Ne.symm same]

theorem tag_ne {F:R K} (hn:F≠0) : tag F≠0 := by
  intro h; apply hn; ext e
  have hh:=tag_coeff F (e 0+e 1) e; simpa [h] using hh.symm

def ord (p : Fin 3 → K) (c : Fin 3≃Fin 3) (F : R K) := (tag (up p c F)).natTrailingDegree

theorem ord_add (p:Fin 3→K) (c:Fin 3≃Fin 3) (hp:p (c 2)≠0) {F G : R K} (hf:F≠0) (hg:G≠0) :
    ord p c (F*G)=ord p c F+ord p c G := by
  have hh := (up_bijective p c hp).injective
  simp only [ord,map_mul,Polynomial.natTrailingDegree_mul (tag_ne (fun h => hf (hh (h.trans (map_zero _).symm))))
    (tag_ne (fun h => hg (hh (h.trans (map_zero _).symm))))]

theorem mem_point_pow_ord (p:Fin 3→K) (c:Fin 3≃Fin 3) (hp:p (c 2)≠0) {F:R K} (hf:F≠0) (n:ℕ) :
    F ∈ pointI p ^ n ↔ n ≤ ord p c F := by
  rw [mem_point_pow p c hp]
  let H:=up p c F
  have hH : H≠0 := fun h => hf ((up_bijective p c hp).injective (h.trans (map_zero _).symm))
  have hP : tag H≠0 := tag_ne hH
  change (∀ a∈H.support,n ≤ a 0+a 1) ↔ n ≤ (tag H).natTrailingDegree
  constructor
  · intro h
    by_contra! hsmall
    have hc : (tag H).coeff (tag H).natTrailingDegree ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hP
    apply hc; ext e
    rw [tag_coeff,MvPolynomial.coeff_zero]
    split_ifs with he
    · by_contra hh
      have hh' : e∈H.support := MvPolynomial.mem_support_iff.mpr hh
      have := h e hh'; omega
    · rfl
  · intro h e he
    have hh : (tag H).coeff (e 0+e 1) ≠0 := by
      intro hz; have heq:=tag_coeff H (e 0+e 1) e
      exact mem_support_iff.mp he (by simpa [hz] using heq.symm)
    exact le_trans h (Polynomial.natTrailingDegree_le_of_ne_zero hh)

end Klein49.Nef.JetTransfer
end
end

section
set_option autoImplicit false
namespace Klein49.Incidence

abbrev Plane := Projectivization ℂ (Fin 3 → ℂ)
def coords (p : V3 ℂ) : Fin 3 → ℂ := ![p.x,p.y,p.z]
def triple (v : Fin 3 → ℂ) : V3 ℂ := ⟨v 0,v 1,v 2⟩
theorem triple_coords (p : V3 ℂ) : triple (coords p) = p := by cases p; rfl
theorem coords_triple (v : Fin 3 → ℂ) : coords (triple v) = v := by
  funext k; fin_cases k <;> rfl
theorem coords_zeroV : coords zeroV = 0 := by funext k; fin_cases k <;> rfl
theorem coords_ne {p : V3 ℂ} (h : p≠zeroV) : coords p ≠ 0 := by
  intro hc; exact h ((triple_coords p).symm.trans (congrArg triple hc))
theorem triple_ne {v : Fin 3 → ℂ} (h : v≠0) : triple v ≠ zeroV := by
  intro hc; exact h ((coords_triple v).symm.trans ((congrArg coords hc).trans coords_zeroV))
theorem coord_scale (s : ℂ) (p : V3 ℂ) : coords (scale s p)=s • coords p := by
  funext k; fin_cases k <;> rfl

noncomputable def asPoint (p : V3 ℂ) (hp : p≠zeroV) : Plane := Projectivization.mk ℂ (coords p) (coords_ne hp)

theorem asPoint_eq_iff (p q : V3 ℂ) (hp : p≠zeroV) (hq : q≠zeroV) :
    asPoint p hp = asPoint q hq ↔ ProjEq p q := by
  rw [asPoint,asPoint,Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s, ?_, ?_⟩
    · rintro rfl; exact coords_ne hp (by simpa using hs.symm)
    · apply_fun triple at hs
      rw [←coord_scale,triple_coords,triple_coords] at hs
      exact hs.symm
  · rintro ⟨s,_,rfl⟩; exact ⟨s,(coord_scale s q).symm⟩

noncomputable def arrangementPoint (a : ℂ) (ha : a^2+a+2=0) (b : BlockLabel) : Plane :=
  asPoint (pointRep a b) (point_nonzero a ha b)

theorem asPoint_triple_rep (P : Plane) :
    asPoint (triple P.rep) (triple_ne P.rep_nonzero) = P := by
  unfold asPoint
  simp [coords_triple]

noncomputable def OnLine (a : ℂ) (i : LineLabel) (P : Plane) : Prop :=
  dot (lineNormal a i) (triple P.rep)=0

theorem onLine_asPoint (a : ℂ) (i : LineLabel) (p : V3 ℂ) (hp : p≠zeroV) :
    OnLine a i (asPoint p hp) ↔ dot (lineNormal a i) p=0 := by
  apply projEq_preserves_incidence
  apply (asPoint_eq_iff _ _ _ _).mp
  exact asPoint_triple_rep _

theorem points_on_line_exact (a : ℂ) (ha : a^2+a+2=0) (i : LineLabel) (b : BlockLabel) :
    OnLine a i (arrangementPoint a ha b) ↔ i∈block b :=
  (onLine_asPoint a i _ _).trans (incidence_iff a ha b i)

theorem arrangementPoint_injective (a : ℂ) (ha : a^2+a+2=0) :
    Function.Injective (arrangementPoint a ha) := by
  intro b c h
  by_contra hb
  exact distinct_points a ha b c hb ((asPoint_eq_iff _ _ _ _).mp h)

def Singular (a : ℂ) (P : Plane) : Prop := ∃ i j : LineLabel, i≠j ∧ OnLine a i P ∧ OnLine a j P

/-- All and only the 49 Klein singular points, now in Mathlib's P²(C). -/
theorem projective_singular_exact (a : ℂ) (ha : a^2+a+2=0) (P : Plane) :
    Singular a P ↔ ∃! b : BlockLabel, P=arrangementPoint a ha b := by
  have he (b : BlockLabel) : P=arrangementPoint a ha b ↔ ProjEq (triple P.rep) (pointRep a b) := by
    exact (iff_of_eq (congrArg (· = arrangementPoint a ha b) (asPoint_triple_rep P).symm)).trans
      (asPoint_eq_iff _ _ _ _)
  rw [show Singular a P ↔ _ from singular_points_exact a ha _ (triple_ne P.rep_nonzero)]
  exact existsUnique_congr fun b => (he b).symm

noncomputable def singularEquiv (a : ℂ) (ha : a^2+a+2=0) :
    BlockLabel ≃ {P : Plane // Singular a P} := by
  let f (b : BlockLabel) : {P : Plane // Singular a P} :=
    ⟨arrangementPoint a ha b, (projective_singular_exact a ha _).mpr
      ⟨b, rfl, fun c hc => arrangementPoint_injective a ha hc.symm⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro b c h; exact arrangementPoint_injective a ha (congrArg Subtype.val h)
  · intro P; obtain ⟨b,hb,_⟩ := (projective_singular_exact a ha P.1).mp P.2
    exact ⟨b, Subtype.ext hb.symm⟩

theorem exactly_forty_nine : Nat.card {P : Plane // Singular kleinRoot P} = 49 := by
  rw [←Nat.card_congr (singularEquiv kleinRoot kleinRoot_eq),Nat.card_eq_fintype_card]
  rfl
end Klein49.Incidence
end

section
noncomputable section
namespace Klein49.Consequences
open Klein49.Incidence

def P (b : BlockLabel) : V := Klein49.Consequences.coords (pointRep kleinRoot b)
theorem Pnz (b : BlockLabel) : P b ≠ 0 :=
  Klein49.Incidence.coords_ne (point_nonzero kleinRoot kleinRoot_eq b)
def Qb (b : Fin 21) : BlockLabel := ⟨b.val+28, by omega⟩
def Tb (b : Fin 28) : BlockLabel := ⟨b.val, by omega⟩

abbrev jetIndices (k : ℕ) := ((Fin 21 × Exp (2*k-1)) ⊕ (Fin 28 × Exp (5*k-1)))
def jets (k : ℕ) : Forms (28*k+2) →ₗ[ℂ] (jetIndices k → ℂ) :=
  LinearMap.pi (fun i => match i with
  | Sum.inl (b,j) => (LinearMap.proj j).comp (jetAt (P (Qb b)) (Pnz _) _ _)
  | Sum.inr (b,j) => (LinearMap.proj j).comp (jetAt (P (Tb b)) (Pnz _) _ _))

theorem dimension_surplus (k : ℕ) (hk : 0<k) :
    Module.finrank ℂ (Forms (28*k+2)) =
    Module.finrank ℂ (jetIndices k → ℂ) + (7*k+6) := by
  rw [dimForms,Module.finrank_fintype_fun_eq_card]
  simp only [jetIndices,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,cardExp]
  rw [show 2*k-1+2=2*k+1 by omega, show 5*k-1+2=5*k+1 by omega]
  apply Nat.cast_inj (R:=ℚ) |>.mp
  push_cast [Nat.cast_choose_two]; ring

/-- No independence of any jet constraints is asserted or needed. -/
theorem actualJetWitnesses : JetWitnesses := by
  intro k hk
  have hn : LinearMap.ker (jets k) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    have := dimension_surplus k hk; omega)
  obtain ⟨F,hF,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  change jets k F = 0 at hF
  refine ⟨F.val,fun h => hne (Subtype.ext h),F.property,?_,?_⟩
  · rw [mem_fat]; rintro _ ⟨b,hb,rfl⟩
    let j : Fin 21 := ⟨b.val-28,by omega⟩
    have hj : Qb j = b := by ext; simp [Qb,j]; omega
    rw [←hj]
    apply jet_kernel (P (Qb j)) (Pnz _) (by omega) F
    funext e; exact congrFun hF (Sum.inl (j,e))
  · rw [mem_fat]; rintro _ ⟨b,hb,rfl⟩
    let j : Fin 28 := ⟨b.val,hb⟩
    have hj : Tb j = b := rfl
    change F.val ∈ (pointIdeal (P (Tb j)))^(5*k)
    apply jet_kernel _ (Pnz _) (by omega) F
    funext e; exact congrFun hF (Sum.inr (j,e))

theorem actualUpper (k : ℕ) (hk : 0<k) :
    91*k+2 ∈ degrees K (14*k) := sparse_witnesses actualJetWitnesses _ hk

/-- Quantified unconditional degree bound for *every* symbolic power of
the actual 49-point ideal (no assumptions from geometry). -/
theorem all_orders_upper (m : ℕ) :
    ∃ d ∈ degrees K m, 2*d ≤ 13*m+186 := by
  let k := m/14+1
  obtain ⟨F,hn,hd,hm⟩ := actualUpper k (by dsimp [k]; omega)
  refine ⟨91*k+2,⟨F,hn,hd,fat_anti K (by dsimp [k]; omega) hm⟩,?_⟩
  dsimp [k]; omega

theorem original_ideals_of_lower_and_regularity
    (ord : fat K 1 ≤ degreeAtLeast 8)
    (lower : ∀ m, fat K m ≤ degreeAtLeast ((13*m+1)/2))
    {c : ℕ} (sat : SaturationBound K c) :
    OriginalIdealAssertions := ideal_assertions_of_inputs actualJetWitnesses ord lower sat

end Klein49.Consequences
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial Klein49.Incidence
variable {K : Type*} [Field K]

/-- Dividing a homogeneous polynomial by a nonzero homogeneous divisor
really lowers the homogeneous degree by the degree of the divisor. -/
theorem homogeneous_cofactor {F G : R K} {s d:ℕ} (hf : F.IsHomogeneous s) (hG:G≠0)
    (hg : G.IsHomogeneous d) (dvd:F ∣ G) :
    ∃ r Q, s+r=d ∧ Q≠0 ∧ Q.IsHomogeneous r ∧ G=F*Q := by
  obtain ⟨H,hH⟩:=dvd
  let S:=Finset.range (H.totalDegree+1)
  have he : G=∑ i∈S, homogeneousComponent d (F*homogeneousComponent i H) := by
    conv_rhs => rw [←map_sum,←Finset.mul_sum,sum_homogeneousComponent,←hH]
    rw [homogeneousComponent_of_mem hg,if_pos rfl]
  have hs : ∃ i∈S,d=s+i := by
    by_contra! hnone
    apply hG; rw [he]; apply Finset.sum_eq_zero; intro i hi
    rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous _ _)),if_neg (hnone _ hi)]
  obtain ⟨r,hr,hdr⟩:=hs
  have hGQ : G=F*homogeneousComponent r H := by
    rw [he,Finset.sum_eq_single r]
    · rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous _ _)),if_pos hdr]
    · intro j _ hj
      rw [homogeneousComponent_of_mem (hf.mul (homogeneousComponent_isHomogeneous _ _)),if_neg (by omega)]
    · intro h; exact (h hr).elim
  exact ⟨r,homogeneousComponent r H,hdr.symm,fun h => hG (by simpa [h] using hGQ),
    homogeneousComponent_isHomogeneous _ _,hGQ⟩

def weight (b : BlockLabel) : ℕ := if b.val<28 then 5 else 2
theorem weight_square : ∑ i:BlockLabel,weight i*weight i=28*28 := by decide
theorem weight_total : ∑ i:BlockLabel,weight i=182 := by decide

/-- Only the relatively-prime case of the ordinary plane Bézout inequality
is needed. Multiples of the section, with any multiplicity, are covered
by descending homogeneous degree and exact additivity of transverse order. -/
theorem nef_of_coprime_bound {p : BlockLabel → Fin 3 → K} (c:BlockLabel→Fin 3≃Fin 3)
    (hp:∀ i,p i (c i 2)≠0) (F:R K) (hn:F≠0) (hd:F.IsHomogeneous 28)
    (hirr:Irreducible F)
    (orders:∀ i,F ∈ pointI (p i)^weight i ∧ F ∉ pointI (p i)^(weight i+1))
    (bez: ∀ (G:R K) (d:ℕ) (m:BlockLabel→ℕ),G≠0 → G.IsHomogeneous d →
      IsRelPrime F G → (∀ i,G ∈ pointI (p i)^m i) → ∑ i,weight i*m i ≤ 28*d) :
    ∀ (d:ℕ) (G:R K) (m:BlockLabel→ℕ),G≠0 → G.IsHomogeneous d →
      (∀ i,G ∈ pointI (p i)^m i) → ∑ i,weight i*m i ≤ 28*d := by
  have oF (i:BlockLabel) : ord (p i) (c i) F=weight i := by
    have h₁:=(mem_point_pow_ord _ _ (hp i) hn _).mp (orders i).1
    have h₂:=(mem_point_pow_ord _ _ (hp i) hn _).not.mp (orders i).2
    omega
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro G m nG hdG hm
    rcases hirr.dvd_or_isRelPrime (n:=G) with hdiv | hrel
    · obtain ⟨r,Q,hr,hQ,hdQ,hfac⟩:=homogeneous_cofactor hd nG hdG hdiv
      let q:=fun i => ord (p i) (c i) Q
      have upperQ:=ih r (by omega) Q q hQ hdQ (fun i => (mem_point_pow_ord _ _ (hp i) hQ _).mpr le_rfl)
      have bound (i:BlockLabel) : m i ≤ weight i + q i := by
        have h:=(mem_point_pow_ord _ _ (hp i) nG _).mp (hm i)
        rwa [hfac,ord_add _ _ (hp i) hn hQ,oF i] at h
      calc
        ∑ i,weight i*m i ≤ ∑ i,weight i*(weight i + q i) :=
          Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (bound i))
        _ = 28*28 + ∑ i,weight i*q i := by simp only [Nat.mul_add, Finset.sum_add_distrib,weight_square]
        _ ≤ 28*d := by omega
    · exact bez G d m nG hdG hrel hm

/-- Fixed literal 49-point lower bound in characteristic zero for independently
specified input orders; open inputs are the finite field section, its orders
and the ordinary coprime geometric Bézout theorem. -/
theorem klein49_nef_of_section {k : Type} [Field k] [CharP k 13]
    (a:k) (ha:a^2+a+2=0) (span : ∀ t : k, ∃ u v : ℤ,t=(u:k)+(v:k)*a)
    (F:R k) (hn:F≠0) (hd:F.IsHomogeneous 28) (hirr:Irreducible F)
    (orders:∀ i,F ∈ pointI (raw a i)^weight i ∧ F ∉ pointI (raw a i)^(weight i+1))
    (bez:∀ (G:R k) (d:ℕ) (m:BlockLabel→ℕ),G≠0 → G.IsHomogeneous d → IsRelPrime F G →
       (∀ i,G ∈ pointI (raw a i)^m i) → ∑ i,weight i*m i ≤ 28*d)
    (d:ℕ) (m:BlockLabel→ℕ) {G:R ℂ} (nG:G≠0) (hG:G.IsHomogeneous d)
    (hI:∀ i,G ∈ Klein49.Consequences.pointIdeal (Klein49.Consequences.P i)^m i) :
    ∑ i,weight i*m i ≤ 28*d := by
  obtain ⟨H,nH,dH,mH⟩:=klein49_forms_specialize a ha span d m nG hG hI
  exact nef_of_coprime_bound charts (raw_nonzero a ha) F hn hd hirr orders bez d H m nH dH mH

theorem lower_of_mixed
    (H:∀ (d:ℕ) (m:BlockLabel→ℕ) {G:R ℂ},G≠0 → G.IsHomogeneous d →
      (∀ i,G ∈ Klein49.Consequences.pointIdeal (Klein49.Consequences.P i)^m i) →
        ∑ i,weight i*m i ≤ 28*d) :
    ∀ m d,d ∈ Klein49.Consequences.degrees Klein49.Consequences.K m → 13*m ≤ 2*d := by
  intro m d h
  obtain ⟨G,ng,dg,mg⟩:=h
  have bound:=H d (fun _=>m) ng dg (fun i => Klein49.Consequences.mem_fat.mp mg _ (by
    by_cases h : i.val<28
    · exact Or.inr ⟨i,h,rfl⟩
    · exact Or.inl ⟨i,by omega,rfl⟩))
  rw [←Finset.sum_mul,weight_total] at bound; omega

end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Field169
open Polynomial
instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev k₀:=ZMod 13
def q : Polynomial k₀ := X^2+X+2
theorem q_deg : q.natDegree=2 := by unfold q; compute_degree!
theorem q_irr : Irreducible q := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [q_deg]; decide
  · have H : ∀ z:k₀,z^2+z+2≠0 := by decide
    intro x; simpa [Polynomial.IsRoot,q] using H x
instance irreducibleQ : Fact (Irreducible q) := ⟨q_irr⟩
abbrev K:=AdjoinRoot q
abbrev u : K:=AdjoinRoot.root q
theorem root_identity : u^2+u+2=0 := by
  have h:=AdjoinRoot.mk_self (f:=q)
  change AdjoinRoot.mk q (X^2+X+2)=0 at h
  simpa only [map_add,map_pow,AdjoinRoot.mk_X,map_ofNat] using h

instance char13 : CharP K 13 := by exact charP_of_injective_algebraMap (algebraMap k₀ K).injective 13

theorem dimension : Module.finrank k₀ K=2 := by
  let pb:=AdjoinRoot.powerBasis q_irr.ne_zero
  have h:=Module.finrank_eq_card_basis pb.basis
  simpa [pb,AdjoinRoot.powerBasis_dim,q_deg] using h

private def span (x : K) : Prop := ∃a b:ℤ,x=(a:K)+(b:K)*u
private theorem span_add {x y:K} (hx:span x) (hy:span y) : span (x+y) := by
  obtain ⟨a,b,rfl⟩:=hx; obtain ⟨c,d,rfl⟩:=hy
  use a+c,b+d; push_cast; ring
private theorem span_mul {x y:K} (hx:span x) (hy:span y) : span (x*y) := by
  obtain ⟨a,b,rfl⟩:=hx; obtain ⟨c,d,rfl⟩:=hy
  use a*c-2*b*d,a*d+b*c-b*d; push_cast
  linear_combination (b:K)*d*root_identity
private theorem root_span : span u := ⟨0,1,by simp⟩
private theorem one_span : span 1 := ⟨1,0,by simp⟩
private theorem pow_span (n:ℕ) : span (u^n) := by
  induction n with
  | zero => simpa using one_span
  | succ n ih => rw [pow_succ]; exact span_mul ih root_span
theorem spans (t:K) : ∃a b:ℤ,t=(a:K)+(b:K)*u := by
  change span t
  induction t using AdjoinRoot.induction_on with
  | ih f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact span_add hf hg
    | monomial n c =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,AdjoinRoot.mk_X]
      apply span_mul _ (pow_span n); obtain ⟨b,rfl⟩:=ZMod.intCast_surjective c
      exact ⟨b,0,by simp⟩
end Klein49.Field169
end
end

section
set_option autoImplicit false
namespace Klein49.Fiber13
open Klein49.Incidence
set_option maxHeartbeats 0
set_option maxRecDepth 10000
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev k₀ := ZMod 13
structure Pa where
  a : k₀
  b : k₀
  deriving DecidableEq, Repr
def zeroP : Pa := ⟨0,0⟩
def oneP : Pa := ⟨1,0⟩
def add (x y : Pa) : Pa := ⟨x.a+y.a,x.b+y.b⟩
def mul (x y : Pa) : Pa := ⟨x.a*y.a-2*x.b*y.b,x.a*y.b+x.b*y.a-x.b*y.b⟩
def sc (n : ℕ) (x : Pa) : Pa := ⟨n*x.a,n*x.b⟩
def pow (x : Pa) : ℕ → Pa | 0 => oneP | n+1 => mul (pow x n) x
def reduceQ (x : Q2) : Pa := ⟨x.r,x.s⟩
def pcenter (b : BlockLabel) : V3 Pa :=
  ⟨reduceQ (rep b).x,reduceQ (rep b).y,reduceQ (rep b).z⟩
-- Coordinates are exactly the designated two-line cross products; no normalization
-- to unit coordinates is used when testing homogeneous vanishing.
theorem distinct_reduced :
    ∀ b c : BlockLabel, b≠c →
     (mul (pcenter b).x (pcenter c).y ≠ mul (pcenter b).y (pcenter c).x ∨
      mul (pcenter b).x (pcenter c).z ≠ mul (pcenter b).z (pcenter c).x ∨
      mul (pcenter b).y (pcenter c).z ≠ mul (pcenter b).z (pcenter c).y) := by
  set_option maxRecDepth 10000 in set_option maxHeartbeats 0 in decide
theorem nonzero_centers : ∀ b : BlockLabel,
    (pcenter b).x ≠ zeroP ∨ (pcenter b).y ≠ zeroP ∨ (pcenter b).z ≠ zeroP := by decide

variable {F : Type*} [Field F] [CharP F 13] (u : F)
abbrev castF : k₀ →+* F := ZMod.castHom (dvd_refl 13) F
def ev (x : Pa) : F := castF x.a + castF x.b * u
theorem ev_add (x y : Pa) : ev u (add x y) = ev u x+ev u y := by simp [ev,add]; ring
theorem ev_mul (hu : u^2+u+2=0) (x y : Pa) :
    ev u (mul x y) = ev u x * ev u y := by
  simp only [ev,mul,map_sub,map_mul,map_add,map_ofNat]
  linear_combination -(castF x.b)*(castF y.b)*hu
theorem ev_sc (n : ℕ) (x : Pa) : ev u (sc n x) = n*ev u x := by simp [ev,sc]; ring
theorem ev_pow (hu : u^2+u+2=0) (x : Pa) (n : ℕ) : ev u (pow x n) = (ev u x)^n := by
  induction n with
  | zero => simp [pow,oneP,ev]
  | succ n ih => rw [pow,ev_mul _ hu,ih,pow_succ]
theorem no_fp_root : ∀ x : k₀, x^2+x+2 ≠ 0 := by decide
theorem ev_zero_iff (hu : u^2+u+2=0) (x : Pa) : ev u x = 0 ↔ x=zeroP := by
  constructor
  · intro h
    by_cases hz : x.b=0
    · have ha : x.a=0 := by apply (castF (F:=F)).injective; simpa [ev,hz] using h
      cases x; simp_all [zeroP]
    · have hz' : (castF x.b : F) ≠ 0 := (map_ne_zero _).mpr hz
      have hh : u = castF (-x.a / x.b) := by
        simp only [map_div₀,map_neg]
        apply (eq_div_iff hz').mpr
        unfold ev at h; linear_combination h
      exfalso; apply no_fp_root (-x.a / x.b)
      apply (castF (F:=F)).injective
      rw [map_add,map_add,map_pow, ←hh,map_ofNat,map_zero]; exact hu
  · rintro rfl; simp [ev,zeroP]
theorem ev_inj (hu : u^2+u+2=0) : Function.Injective (ev u) := by
  intro x y he
  let d : Pa := ⟨x.a-y.a,x.b-y.b⟩
  have hd : ev u d=0 := by
    change castF (x.a-y.a)+castF (x.b-y.b)*u=0
    rw [map_sub,map_sub]; unfold ev at he; linear_combination he
  have h0 := (ev_zero_iff u hu d).mp hd
  have ha := congrArg Pa.a h0
  have hb := congrArg Pa.b h0
  cases x; cases y; simp_all [d,zeroP,sub_eq_zero]

theorem actual_distinct (hu : u^2+u+2=0) (b c : BlockLabel) (h : b≠c) :
    ¬ ∃ s : F, ev u (pcenter b).x = s*ev u (pcenter c).x ∧
                   ev u (pcenter b).y = s*ev u (pcenter c).y ∧
                   ev u (pcenter b).z = s*ev u (pcenter c).z := by
  rintro ⟨s,hx,hy,hz⟩
  rcases distinct_reduced b c h with h|h|h <;> apply h <;> apply ev_inj u hu <;>
    rw [ev_mul _ hu,ev_mul _ hu] <;> simp only [hx,hy,hz] <;> ring

end Klein49.Fiber13
end

section
namespace Klein49.Fiber13
open Klein49.Incidence
structure Term where
  i : ℕ
  j : ℕ
  k : ℕ
  c : Pa
  deriving DecidableEq, Repr
def terms : List Term := [
  ⟨0,2,26,⟨1,0⟩⟩,
  ⟨0,4,24,⟨6,7⟩⟩,
  ⟨0,6,22,⟨5,6⟩⟩,
  ⟨0,8,20,⟨7,7⟩⟩,
  ⟨0,10,18,⟨4,10⟩⟩,
  ⟨0,12,16,⟨9,11⟩⟩,
  ⟨0,14,14,⟨1,9⟩⟩,
  ⟨0,16,12,⟨9,11⟩⟩,
  ⟨0,18,10,⟨4,10⟩⟩,
  ⟨0,20,8,⟨7,7⟩⟩,
  ⟨0,22,6,⟨5,6⟩⟩,
  ⟨0,24,4,⟨6,7⟩⟩,
  ⟨0,26,2,⟨1,0⟩⟩,
  ⟨2,0,26,⟨1,0⟩⟩,
  ⟨2,2,24,⟨5,12⟩⟩,
  ⟨2,4,22,⟨12,11⟩⟩,
  ⟨2,6,20,⟨12,7⟩⟩,
  ⟨2,8,18,⟨12,3⟩⟩,
  ⟨2,10,16,⟨12,12⟩⟩,
  ⟨2,12,14,⟨5,11⟩⟩,
  ⟨2,14,12,⟨5,11⟩⟩,
  ⟨2,16,10,⟨12,12⟩⟩,
  ⟨2,18,8,⟨12,3⟩⟩,
  ⟨2,20,6,⟨12,7⟩⟩,
  ⟨2,22,4,⟨12,11⟩⟩,
  ⟨2,24,2,⟨5,12⟩⟩,
  ⟨2,26,0,⟨1,0⟩⟩,
  ⟨4,0,24,⟨6,7⟩⟩,
  ⟨4,2,22,⟨12,11⟩⟩,
  ⟨4,4,20,⟨11,9⟩⟩,
  ⟨4,6,18,⟨0,2⟩⟩,
  ⟨4,8,16,⟨12,6⟩⟩,
  ⟨4,10,14,⟨6,8⟩⟩,
  ⟨4,12,12,⟨1,6⟩⟩,
  ⟨4,14,10,⟨6,8⟩⟩,
  ⟨4,16,8,⟨12,6⟩⟩,
  ⟨4,18,6,⟨0,2⟩⟩,
  ⟨4,20,4,⟨11,9⟩⟩,
  ⟨4,22,2,⟨12,11⟩⟩,
  ⟨4,24,0,⟨6,7⟩⟩,
  ⟨6,0,22,⟨5,6⟩⟩,
  ⟨6,2,20,⟨12,7⟩⟩,
  ⟨6,4,18,⟨0,2⟩⟩,
  ⟨6,6,16,⟨8,5⟩⟩,
  ⟨6,10,12,⟨3,11⟩⟩,
  ⟨6,12,10,⟨3,11⟩⟩,
  ⟨6,16,6,⟨8,5⟩⟩,
  ⟨6,18,4,⟨0,2⟩⟩,
  ⟨6,20,2,⟨12,7⟩⟩,
  ⟨6,22,0,⟨5,6⟩⟩,
  ⟨8,0,20,⟨7,7⟩⟩,
  ⟨8,2,18,⟨12,3⟩⟩,
  ⟨8,4,16,⟨12,6⟩⟩,
  ⟨8,8,12,⟨8,8⟩⟩,
  ⟨8,10,10,⟨1,0⟩⟩,
  ⟨8,12,8,⟨8,8⟩⟩,
  ⟨8,16,4,⟨12,6⟩⟩,
  ⟨8,18,2,⟨12,3⟩⟩,
  ⟨8,20,0,⟨7,7⟩⟩,
  ⟨10,0,18,⟨4,10⟩⟩,
  ⟨10,2,16,⟨12,12⟩⟩,
  ⟨10,4,14,⟨6,8⟩⟩,
  ⟨10,6,12,⟨3,11⟩⟩,
  ⟨10,8,10,⟨1,0⟩⟩,
  ⟨10,10,8,⟨1,0⟩⟩,
  ⟨10,12,6,⟨3,11⟩⟩,
  ⟨10,14,4,⟨6,8⟩⟩,
  ⟨10,16,2,⟨12,12⟩⟩,
  ⟨10,18,0,⟨4,10⟩⟩,
  ⟨12,0,16,⟨9,11⟩⟩,
  ⟨12,2,14,⟨5,11⟩⟩,
  ⟨12,4,12,⟨1,6⟩⟩,
  ⟨12,6,10,⟨3,11⟩⟩,
  ⟨12,8,8,⟨8,8⟩⟩,
  ⟨12,10,6,⟨3,11⟩⟩,
  ⟨12,12,4,⟨1,6⟩⟩,
  ⟨12,14,2,⟨5,11⟩⟩,
  ⟨12,16,0,⟨9,11⟩⟩,
  ⟨14,0,14,⟨1,9⟩⟩,
  ⟨14,2,12,⟨5,11⟩⟩,
  ⟨14,4,10,⟨6,8⟩⟩,
  ⟨14,10,4,⟨6,8⟩⟩,
  ⟨14,12,2,⟨5,11⟩⟩,
  ⟨14,14,0,⟨1,9⟩⟩,
  ⟨16,0,12,⟨9,11⟩⟩,
  ⟨16,2,10,⟨12,12⟩⟩,
  ⟨16,4,8,⟨12,6⟩⟩,
  ⟨16,6,6,⟨8,5⟩⟩,
  ⟨16,8,4,⟨12,6⟩⟩,
  ⟨16,10,2,⟨12,12⟩⟩,
  ⟨16,12,0,⟨9,11⟩⟩,
  ⟨18,0,10,⟨4,10⟩⟩,
  ⟨18,2,8,⟨12,3⟩⟩,
  ⟨18,4,6,⟨0,2⟩⟩,
  ⟨18,6,4,⟨0,2⟩⟩,
  ⟨18,8,2,⟨12,3⟩⟩,
  ⟨18,10,0,⟨4,10⟩⟩,
  ⟨20,0,8,⟨7,7⟩⟩,
  ⟨20,2,6,⟨12,7⟩⟩,
  ⟨20,4,4,⟨11,9⟩⟩,
  ⟨20,6,2,⟨12,7⟩⟩,
  ⟨20,8,0,⟨7,7⟩⟩,
  ⟨22,0,6,⟨5,6⟩⟩,
  ⟨22,2,4,⟨12,11⟩⟩,
  ⟨22,4,2,⟨12,11⟩⟩,
  ⟨22,6,0,⟨5,6⟩⟩,
  ⟨24,0,4,⟨6,7⟩⟩,
  ⟨24,2,2,⟨5,12⟩⟩,
  ⟨24,4,0,⟨6,7⟩⟩,
  ⟨26,0,2,⟨1,0⟩⟩,
  ⟨26,2,0,⟨1,0⟩⟩]
theorem homogeneous28 : ∀ t∈terms,t.i+t.j+t.k=28 := by decide
end Klein49.Fiber13
end

section
set_option autoImplicit false
namespace Klein49.Fiber13
open Klein49.Incidence
def fastChoose (n r : ℕ) := n.descFactorial r / r.factorial
def part (x : Pa) (n r : ℕ) := if n < r then zeroP else sc (fastChoose n r) (pow x (n-r))
def tc (t : Term) (p : V3 Pa) (q : V3 ℕ) :=
  if t.i < q.x ∨ t.j < q.y ∨ t.k < q.z then zeroP else
    mul t.c (mul (part p.x t.i q.x) (mul (part p.y t.j q.y) (part p.z t.k q.z)))
def aggregate (p : V3 Pa) (q : V3 ℕ) (ts : List Term) : Pa :=
  ts.foldr (fun t acc => add (tc t p q) acc) zeroP
def jet (p : V3 Pa) (q : V3 ℕ) : Pa := aggregate p q terms
def chart (p : V3 Pa) (i j : ℕ) : V3 ℕ :=
  if p.x ≠ zeroP then ⟨0,i,j⟩ else if p.y ≠ zeroP then ⟨i,0,j⟩ else ⟨i,j,0⟩
def orderAt (b : BlockLabel) : ℕ := if b.val < 28 then 5 else 2
def jetCheck (b : BlockLabel) : Bool :=
  let p := pcenter b
  let m := orderAt b
  ((List.range m).all fun n => (List.range (n+1)).all fun i => jet p (chart p i (n-i)) == zeroP) &&
  ((List.range (m+1)).any fun i => jet p (chart p i (m-i)) != zeroP)
end Klein49.Fiber13
end

section
set_option autoImplicit false
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence Polynomial
variable {F : Type*} [Field F] [CharP F 13] (u : F)
def axis (x : F) (n : ℕ) : F[X] := (X + C x)^n
theorem ev_part (hu : u^2+u+2=0) (p : Pa) (n r : ℕ) :
    ev u (part p n r) = (axis (ev u p) n).coeff r := by
  rw [axis, coeff_X_add_C_pow]
  by_cases h : n < r
  · simp [part,h,Nat.choose_eq_zero_of_lt h,ev,zeroP]
  · simp only [part,if_neg h,ev_sc,ev_pow _ hu,fastChoose,←Nat.choose_eq_descFactorial_div_factorial]
    ring
def separated {A : Type*} [CommRing A] (p : A[X]) (q : A[X]) : A[X][X] :=
  p.map C * C q
theorem coeff_separated {A : Type*} [CommRing A] (p q : A[X]) (i j : ℕ) :
    ((separated p q).coeff i).coeff j = p.coeff i * q.coeff j := by
  simp only [separated,coeff_mul_C,coeff_map,coeff_C_mul]
-- The actual translated term c*(X+px)^i*(Y+py)^j*(Z+pz)^k in an iterated
-- three-variable polynomial ring over F; no derivative oracle is assumed.
def polynomialTerm (t : Term) (p : V3 Pa) : F[X][X][X] :=
  separated ((axis (ev u p.x) t.i).map C)
    (separated (axis (ev u p.y) t.j) ((axis (ev u p.z) t.k) * C (ev u t.c)))
def getCoeff (f : F[X][X][X]) (q : V3 ℕ) := ((f.coeff q.x).coeff q.y).coeff q.z
theorem ev_tc (hu : u^2+u+2=0) (t : Term) (p : V3 Pa) (q : V3 ℕ) :
    ev u (tc t p q) = getCoeff (polynomialTerm u t p) q := by
  simp only [getCoeff,polynomialTerm,coeff_separated,coeff_map,coeff_C_mul,coeff_mul_C,
    separated,coeff_map,coeff_C_mul,coeff_mul_C]
  by_cases h : t.i < q.x ∨ t.j < q.y ∨ t.k < q.z
  · rw [tc,if_pos h]
    simp only [axis,coeff_X_add_C_pow]
    rcases h with h|h|h <;> simp [Nat.choose_eq_zero_of_lt h,ev,zeroP]
  · simp only [tc,if_neg h,ev_mul _ hu,ev_part _ hu]
    ring
def translated (p : V3 Pa) (ts : List Term) : F[X][X][X] :=
  ts.foldr (fun t acc => polynomialTerm u t p + acc) 0
theorem ev_aggregate (hu : u^2+u+2=0) (p : V3 Pa) (q : V3 ℕ) (ts : List Term) :
    ev u (aggregate p q ts) = getCoeff (translated u p ts) q := by
  induction ts with
  | nil => simp [aggregate,translated,getCoeff,ev,zeroP]
  | cons t ts ih =>
    change ev u (add (tc t p q) (aggregate p q ts)) =
      getCoeff (polynomialTerm u t p + translated u p ts) q
    rw [ev_add,ev_tc _ hu,ih]
    simp [getCoeff]
theorem literal_hasse (hu : u^2+u+2=0) (p : V3 Pa) (q : V3 ℕ) :
    getCoeff (translated u p terms) q = ev u (jet p q) :=
  (ev_aggregate u hu p q terms).symm
end Klein49.Fiber13
end
end

section
set_option autoImplicit false
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence
open Klein49.Nef.JetTransfer (R E up upVars pointI)
open MvPolynomial
variable {F : Type*} [Field F]
abbrev Poly2 (K : Type*) [Semiring K] := Polynomial (Polynomial K)
def planeAffine : R F →ₐ[F] Poly2 F :=
  aeval (R:=F) (![Polynomial.X,Polynomial.C Polynomial.X,1] : Fin 3 → Poly2 F)
def bc (f : Poly2 F) (i j : ℕ) := (f.coeff i).coeff j
theorem bc_monomial (a : E) (x : F) (i j : ℕ) :
    bc (planeAffine (monomial a x)) i j = if a 0 = i ∧ a 1 = j then x else 0 := by
  rw [Klein49.Nef.JetTransfer.factorMono]
  simp only [planeAffine,bc,map_mul,map_pow,aeval_C,aeval_X,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,one_pow,mul_one]
  rw [←Polynomial.C_pow]
  change ((Polynomial.C (Polynomial.C x) * Polynomial.X ^ (a 0) *
    Polynomial.C (Polynomial.X^(a 1))).coeff i).coeff j = _
  rw [Polynomial.coeff_mul_C,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  by_cases hx : i=a 0
  · subst i; simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,eq_comm]
  · simp [hx,Ne.symm hx]
theorem bc_sum {ι : Type*} (s : Finset ι) (G : ι → Poly2 F) (i j : ℕ) :
    bc (∑ e ∈ s, G e) i j = ∑ e ∈ s, bc (G e) i j := by
  simp [bc,Polynomial.finsetSum_coeff]
theorem affine_of_homogeneous {H : R F} {d : ℕ} (hH : H.IsHomogeneous d)
    {a : E} (ha : a ∈ H.support) :
    bc (planeAffine H) (a 0) (a 1) = AddMonoidAlgebra.coeff H a := by
  calc
    _ = ∑ e ∈ H.support, bc (planeAffine (monomial e (H.coeff e))) (a 0) (a 1) := by
      conv_lhs => rw [H.as_sum,map_sum,bc_sum]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem a ha]
      · simp [bc_monomial]
      · intro b hb hne
        rw [bc_monomial,if_neg]; rintro ⟨hb0,hb1⟩
        have hda : a.degree=d := by by_contra hn; exact (mem_support_iff.mp ha) (hH.coeff_eq_zero hn)
        have hdb : b.degree=d := by by_contra hn; exact (mem_support_iff.mp hb) (hH.coeff_eq_zero hn)
        rw [Klein49.Consequences.edegree] at hda hdb
        have hb2 : b 2=a 2 := by omega
        apply hne; ext i; fin_cases i <;> assumption
theorem support_of_affine {H : R F} {i j : ℕ} (h : bc (planeAffine H) i j ≠ 0) :
    ∃ a ∈ H.support, a 0=i ∧ a 1=j := by
  by_contra! hh
  apply h
  conv_lhs => rw [H.as_sum,map_sum,bc_sum]
  apply Finset.sum_eq_zero
  intro e he
  rw [bc_monomial,if_neg]; rintro ⟨h0,h1⟩; exact hh e he h0 h1
end Klein49.Fiber13
end
end

section
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence
open Klein49.Nef.JetTransfer (R E up upVars pointI)
open MvPolynomial
variable {F : Type*} [Field F] [CharP F 13] (u : F)
def coords (p : V3 Pa) : Fin 3 → F := ![ev u p.x,ev u p.y,ev u p.z]
def exOf (t : Term) := Klein49.Consequences.exps t.i t.j t.k
def termMv (t : Term) : R F := monomial (exOf t) (ev u t.c)
def planeForm (ts : List Term) : R F := (ts.map (termMv u)).sum
theorem planeHom {ts : List Term} (h : ∀ t∈ts,t.i+t.j+t.k=28) :
    (planeForm u ts).IsHomogeneous 28 := by
  induction ts with
  | nil => exact (homogeneousSubmodule (Fin 3) F 28).zero_mem
  | cons t ts ih =>
    simp only [planeForm,List.map_cons,List.sum_cons]
    apply MvPolynomial.IsHomogeneous.add
    · exact isHomogeneous_monomial _ (by simpa [exOf] using h t (by simp))
    · exact ih (fun z hz => h z (by simp [hz]))
abbrev cyc : Fin 3 ≃ Fin 3 := (Equiv.swap 0 1).trans (Equiv.swap 0 2)
abbrev fy : Fin 3 ≃ Fin 3 := Equiv.swap 1 2
def pivot (p : V3 Pa) : Fin 3 ≃ Fin 3 :=
  if p.x ≠ zeroP then cyc else if p.y ≠ zeroP then fy else Equiv.refl _
theorem pivot_good (hu : u^2+u+2=0) (b : BlockLabel) :
    coords u (pcenter b) (pivot (pcenter b) 2) ≠ 0 := by
  have hh := nonzero_centers b
  unfold pivot; split
  · simpa [show cyc 2=0 by decide,coords,ev_zero_iff u hu] using ‹(pcenter b).x ≠ zeroP›
  · split
    · simpa [fy,coords,ev_zero_iff u hu] using ‹(pcenter b).y ≠ zeroP›
    · have h : (pcenter b).z≠zeroP := by tauto
      simpa [coords,ev_zero_iff u hu] using h
def layer (p : V3 Pa) (t : Term) (i j : ℕ) :=
  bc (planeAffine (up (coords u p) (pivot p) (termMv u t))) i j
def separation (x y v : F) (a b : ℕ) : Poly2 F :=
  separated (axis x a) ((axis y b)*Polynomial.C v)
theorem bc_separation (x y v : F) (a b i j : ℕ) :
    bc (separation x y v a b) i j = (axis x a).coeff i * (axis y b).coeff j * v := by
  simp only [bc,separation,coeff_separated,Polynomial.coeff_mul_C]; ring
theorem separation_explicit (x y v : F) (a b : ℕ) :
    separation x y v a b = (Polynomial.X+Polynomial.C (Polynomial.C x))^a *
      (Polynomial.C Polynomial.X+Polynomial.C (Polynomial.C y))^b *
      Polynomial.C (Polynomial.C v) := by
  simp [separation,separated,axis,map_add,map_pow,map_mul,mul_assoc]


theorem affine_sep_x (p : V3 Pa) (t : Term) :
    planeAffine (up (coords u p) cyc (termMv u t)) =
      separation (ev u p.y) (ev u p.z) (ev u t.c * (ev u p.x)^t.i) t.j t.k := by
  rw [termMv,Klein49.Nef.JetTransfer.factorMono,separation_explicit]
  simp only [map_mul,map_pow,up,aeval_C,aeval_X,MvPolynomial.algebraMap_eq,upVars,
    show cyc.symm 0=2 by decide,show cyc.symm 1=0 by decide,show cyc.symm 2=1 by decide,
    show cyc 0=1 by decide,show cyc 1=2 by decide,show cyc 2=0 by decide,
    coords,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    exOf,Klein49.Consequences.exps_zero,Klein49.Consequences.exps_one]
  simp [planeAffine,Polynomial.algebraMap_eq,Klein49.Consequences.exps,Finsupp.single_apply]
  ring

theorem affine_sep_y (p : V3 Pa) (t : Term) :
    planeAffine (up (coords u p) fy (termMv u t)) =
      separation (ev u p.x) (ev u p.z) (ev u t.c * (ev u p.y)^t.j) t.i t.k := by
  rw [termMv,Klein49.Nef.JetTransfer.factorMono,separation_explicit]
  simp only [map_mul,map_pow,up,aeval_C,aeval_X,MvPolynomial.algebraMap_eq,upVars,
    show fy.symm 0=0 by decide,show fy.symm 1=2 by decide,show fy.symm 2=1 by decide,
    show fy 0=0 by decide,show fy 1=2 by decide,show fy 2=1 by decide,
    coords,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    exOf,Klein49.Consequences.exps_zero,Klein49.Consequences.exps_one]
  simp [planeAffine,Polynomial.algebraMap_eq,Klein49.Consequences.exps,Finsupp.single_apply]
  ring
theorem affine_sep_z (p : V3 Pa) (t : Term) :
    planeAffine (up (coords u p) (Equiv.refl _) (termMv u t)) =
      separation (ev u p.x) (ev u p.y) (ev u t.c * (ev u p.z)^t.k) t.i t.j := by
  rw [termMv,Klein49.Nef.JetTransfer.factorMono,separation_explicit]
  simp only [map_mul,map_pow,up,aeval_C,aeval_X,MvPolynomial.algebraMap_eq,upVars,
    Equiv.refl_symm,Equiv.refl_apply,
    coords,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
    exOf,Klein49.Consequences.exps_zero,Klein49.Consequences.exps_one]
  simp [planeAffine,Polynomial.algebraMap_eq,Klein49.Consequences.exps,Finsupp.single_apply]
  ring

theorem layer_tc (hu : u^2+u+2=0) (t : Term) (p : V3 Pa) (i j : ℕ) :
    layer u p t i j = ev u (tc t p (chart p i j)) := by
  rw [ev_tc u hu]
  simp only [getCoeff,polynomialTerm,coeff_separated,Polynomial.coeff_map,
    Polynomial.coeff_C_mul,Polynomial.coeff_mul_C,separated,Polynomial.coeff_map,
    Polynomial.coeff_C_mul,Polynomial.coeff_mul_C,layer]
  unfold pivot chart
  by_cases hx : p.x ≠ zeroP
  · simp only [if_pos hx,affine_sep_x,bc_separation,axis,Polynomial.coeff_X_add_C_pow,
      Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]; ring
  · by_cases hy : p.y ≠ zeroP
    · simp only [if_neg hx,if_pos hy,affine_sep_y,bc_separation,axis,Polynomial.coeff_X_add_C_pow,
        Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]; ring
    · simp only [if_neg hx,if_neg hy,affine_sep_z,bc_separation,axis,Polynomial.coeff_X_add_C_pow,
        Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one]; ring
theorem layer_aggregate (hu : u^2+u+2=0) (p : V3 Pa) (i j : ℕ) (ts : List Term) :
    bc (planeAffine (up (coords u p) (pivot p) (planeForm u ts))) i j =
      ev u (aggregate p (chart p i j) ts) := by
  induction ts with
  | nil => simp [planeForm,aggregate,ev,zeroP,bc]
  | cons t ts ih =>
    change bc (planeAffine (up (coords u p) (pivot p) (termMv u t + planeForm u ts))) i j =
      ev u (add (tc t p (chart p i j)) (aggregate p (chart p i j) ts))
    rw [map_add,map_add,ev_add]
    simpa [bc,layer] using congrArg₂ (·+·) (layer_tc u hu t p i j) ih
#print axioms layer_aggregate
end Klein49.Fiber13
end
end

section
namespace Klein49.Fiber13
open Klein49.Incidence
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def smoothP : V3 Pa := ⟨oneP,⟨0,3⟩,⟨0,6⟩⟩
theorem smooth_jets : jet smoothP ⟨0,0,0⟩ = zeroP ∧
  jet smoothP ⟨1,0,0⟩ = ⟨4,3⟩ ∧ jet smoothP ⟨0,1,0⟩ = zeroP ∧
  jet smoothP ⟨0,0,1⟩ = ⟨2,9⟩ := by decide
theorem literal_smooth {F : Type*} [Field F] [CharP F 13] (u : F) (hu : u^2+u+2=0) :
    getCoeff (translated u smoothP terms) ⟨0,0,0⟩ = 0 ∧
    getCoeff (translated u smoothP terms) ⟨0,0,1⟩ ≠ 0 := by
  constructor
  · rw [literal_hasse u hu, smooth_jets.1]; simp [ev,zeroP]
  · rw [literal_hasse u hu, smooth_jets.2.2.2, Ne, ev_zero_iff u hu]; decide
#print axioms literal_smooth
end Klein49.Fiber13
end

section
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence
open Klein49.Nef.JetTransfer (R E up upVars pointI)
open MvPolynomial
variable {F : Type*} [Field F] [CharP F 13] (u : F)
theorem jetCheck_spec {b : BlockLabel} (h : jetCheck b = true) :
    (∀ n<orderAt b,∀ i≤n,jet (pcenter b) (chart (pcenter b) i (n-i)) = zeroP) ∧
    ∃ i≤orderAt b,jet (pcenter b) (chart (pcenter b) i (orderAt b-i)) ≠ zeroP := by
  simpa only [jetCheck,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_range,Nat.lt_succ_iff,beq_iff_eq,bne_iff_ne] using h
theorem ideal_order_of_check (hu : u^2+u+2=0) (b : BlockLabel) (hb : jetCheck b = true) :
    planeForm u terms ∈ pointI (coords u (pcenter b)) ^ orderAt b ∧
    planeForm u terms ∉ pointI (coords u (pcenter b)) ^ (orderAt b+1) := by
  let p := pcenter b
  let m := orderAt b
  let H := up (coords u p) (pivot p) (planeForm u terms)
  have hH : H.IsHomogeneous 28 := Klein49.Nef.JetTransfer.up_homogeneous _ _ (planeHom u homogeneous28)
  obtain ⟨hl,hw⟩ := jetCheck_spec hb
  constructor
  · apply (Klein49.Nef.JetTransfer.mem_point_pow (coords u p) (pivot p) (pivot_good u hu b) m).mpr
    intro a ha
    by_contra! hsmall
    have hz := hl (a 0 + a 1) hsmall (a 0) (by omega)
    rw [Nat.add_sub_cancel_left] at hz
    have affine := layer_aggregate u hu p (a 0) (a 1) terms
    change bc (planeAffine H) _ _ = ev u (jet p _) at affine
    rw [hz] at affine
    have co := affine_of_homogeneous hH (ha:=ha)
    apply (MvPolynomial.mem_support_iff.mp ha)
    exact co.symm.trans (affine.trans (by simp [ev,zeroP]))
  · intro hm
    obtain ⟨i,hi,hw⟩ := hw
    have aff : bc (planeAffine H) i (m-i) ≠ 0 := by
      rw [show bc (planeAffine H) i (m-i) = ev u (jet p (chart p i (m-i))) from
          layer_aggregate u hu p i (m-i) terms,Ne,ev_zero_iff u hu]; exact hw
    obtain ⟨a,ha,hi',hj'⟩ := support_of_affine aff
    have := (Klein49.Nef.JetTransfer.mem_point_pow _ (pivot p) (pivot_good u hu b) _).mp hm a ha
    change m+1 ≤ a 0+a 1 at this
    change i ≤ m at hi
    omega
end Klein49.Fiber13
end
end

section
namespace Klein49.Fiber13
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem jet_at_0 : jetCheck 0 = true := by decide
theorem jet_at_1 : jetCheck 1 = true := by decide
theorem jet_at_2 : jetCheck 2 = true := by decide
theorem jet_at_3 : jetCheck 3 = true := by decide
theorem jet_at_4 : jetCheck 4 = true := by decide
theorem jet_at_5 : jetCheck 5 = true := by decide
theorem jet_at_6 : jetCheck 6 = true := by decide
end Klein49.Fiber13
end

section
namespace Klein49.Fiber13
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem jet_at_7 : jetCheck 7 = true := by decide
theorem jet_at_8 : jetCheck 8 = true := by decide
theorem jet_at_9 : jetCheck 9 = true := by decide
theorem jet_at_10 : jetCheck 10 = true := by decide
theorem jet_at_11 : jetCheck 11 = true := by decide
theorem jet_at_12 : jetCheck 12 = true := by decide
theorem jet_at_13 : jetCheck 13 = true := by decide
end Klein49.Fiber13
end

section
namespace Klein49.Fiber13
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem jet_at_14 : jetCheck 14 = true := by decide
theorem jet_at_15 : jetCheck 15 = true := by decide
theorem jet_at_16 : jetCheck 16 = true := by decide
theorem jet_at_17 : jetCheck 17 = true := by decide
theorem jet_at_18 : jetCheck 18 = true := by decide
theorem jet_at_19 : jetCheck 19 = true := by decide
theorem jet_at_20 : jetCheck 20 = true := by decide
end Klein49.Fiber13
end

section
namespace Klein49.Fiber13
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem jet_at_21 : jetCheck 21 = true := by decide
theorem jet_at_22 : jetCheck 22 = true := by decide
theorem jet_at_23 : jetCheck 23 = true := by decide
theorem jet_at_24 : jetCheck 24 = true := by decide
theorem jet_at_25 : jetCheck 25 = true := by decide
theorem jet_at_26 : jetCheck 26 = true := by decide
theorem jet_at_27 : jetCheck 27 = true := by decide
end Klein49.Fiber13
end

section
namespace Klein49.Fiber13
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem jet_at_28 : jetCheck 28 = true := by decide
theorem jet_at_29 : jetCheck 29 = true := by decide
theorem jet_at_30 : jetCheck 30 = true := by decide
theorem jet_at_31 : jetCheck 31 = true := by decide
theorem jet_at_32 : jetCheck 32 = true := by decide
theorem jet_at_33 : jetCheck 33 = true := by decide
theorem jet_at_34 : jetCheck 34 = true := by decide
end Klein49.Fiber13
end

section
namespace Klein49.Fiber13
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem jet_at_35 : jetCheck 35 = true := by decide
theorem jet_at_36 : jetCheck 36 = true := by decide
theorem jet_at_37 : jetCheck 37 = true := by decide
theorem jet_at_38 : jetCheck 38 = true := by decide
theorem jet_at_39 : jetCheck 39 = true := by decide
theorem jet_at_40 : jetCheck 40 = true := by decide
theorem jet_at_41 : jetCheck 41 = true := by decide
end Klein49.Fiber13
end

section
namespace Klein49.Fiber13
set_option maxHeartbeats 0
set_option maxRecDepth 10000
theorem jet_at_42 : jetCheck 42 = true := by decide
theorem jet_at_43 : jetCheck 43 = true := by decide
theorem jet_at_44 : jetCheck 44 = true := by decide
theorem jet_at_45 : jetCheck 45 = true := by decide
theorem jet_at_46 : jetCheck 46 = true := by decide
theorem jet_at_47 : jetCheck 47 = true := by decide
theorem jet_at_48 : jetCheck 48 = true := by decide
end Klein49.Fiber13
end

section
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence
open Klein49.Nef.JetTransfer (pointI)
theorem all_checks (b : BlockLabel) : jetCheck b = true := by
  fin_cases b
  · exact jet_at_0
  · exact jet_at_1
  · exact jet_at_2
  · exact jet_at_3
  · exact jet_at_4
  · exact jet_at_5
  · exact jet_at_6
  · exact jet_at_7
  · exact jet_at_8
  · exact jet_at_9
  · exact jet_at_10
  · exact jet_at_11
  · exact jet_at_12
  · exact jet_at_13
  · exact jet_at_14
  · exact jet_at_15
  · exact jet_at_16
  · exact jet_at_17
  · exact jet_at_18
  · exact jet_at_19
  · exact jet_at_20
  · exact jet_at_21
  · exact jet_at_22
  · exact jet_at_23
  · exact jet_at_24
  · exact jet_at_25
  · exact jet_at_26
  · exact jet_at_27
  · exact jet_at_28
  · exact jet_at_29
  · exact jet_at_30
  · exact jet_at_31
  · exact jet_at_32
  · exact jet_at_33
  · exact jet_at_34
  · exact jet_at_35
  · exact jet_at_36
  · exact jet_at_37
  · exact jet_at_38
  · exact jet_at_39
  · exact jet_at_40
  · exact jet_at_41
  · exact jet_at_42
  · exact jet_at_43
  · exact jet_at_44
  · exact jet_at_45
  · exact jet_at_46
  · exact jet_at_47
  · exact jet_at_48

theorem exact_orders {F:Type*} [Field F] [CharP F 13] (u:F) (hu:u^2+u+2=0)
   (b:BlockLabel) :
    planeForm u terms ∈ pointI (coords u (pcenter b)) ^ orderAt b ∧
    planeForm u terms ∉ pointI (coords u (pcenter b)) ^ (orderAt b+1) :=
  ideal_order_of_check u hu b (all_checks b)
#print axioms exact_orders
end Klein49.Fiber13
end
end

section
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence
open Klein49.Nef.JetTransfer (pointI up mem_point_pow)
open MvPolynomial
variable {F:Type*} [Field F] [CharP F 13] (u : F) (hu : u^2+u+2=0)
theorem smooth_coords : coords u smoothP = ![1,3*u,6*u] := by
  ext i; fin_cases i
  · change castF (1:k₀) + castF (0:k₀)*u=1
    simp only [map_zero,map_one,zero_mul,add_zero]
  · change castF (0:k₀) + castF (3:k₀)*u=3*u
    simp only [map_zero,map_ofNat,zero_add]
  · change castF (0:k₀) + castF (6:k₀)*u=6*u
    simp only [map_zero,map_ofNat,zero_add]
include hu in
theorem section_smooth : planeForm u terms ∈ pointI (coords u smoothP) ∧
                         planeForm u terms ∉ pointI (coords u smoothP)^2 := by
  classical
  have hp : coords u smoothP (pivot smoothP 2) ≠ 0 := by
    rw [show pivot smoothP 2=0 by decide,smooth_coords]; simp
  let H := up (coords u smoothP) (pivot smoothP) (planeForm u terms)
  have hH : H.IsHomogeneous 28 := Klein49.Nef.JetTransfer.up_homogeneous _ _ (planeHom u homogeneous28)
  have h0 : bc (planeAffine H) 0 0 = 0 := by
    change bc (planeAffine (up _ _ _)) _ _ = _
    rw [layer_aggregate u hu]; change ev u (jet smoothP ⟨0,0,0⟩)=0
    rw [smooth_jets.1]; simp [ev,zeroP]
  have h1 : bc (planeAffine H) 0 1 ≠ 0 := by
    change bc (planeAffine (up _ _ _)) _ _ ≠ _
    rw [layer_aggregate u hu]; change ev u (jet smoothP ⟨0,0,1⟩) ≠ 0
    rw [smooth_jets.2.2.2,Ne,ev_zero_iff u hu]; decide
  constructor
  · rw [←pow_one (pointI (coords u smoothP)),mem_point_pow _ (pivot smoothP) hp 1]
    intro a ha; by_contra! h
    have hzero : a 0=0 ∧ a 1=0 := by omega
    have hh := affine_of_homogeneous hH (ha:=ha)
    rw [hzero.1,hzero.2,h0] at hh
    exact (mem_support_iff.mp ha) hh.symm
  · intro hm
    obtain ⟨a,ha,ha0,ha1⟩ := support_of_affine h1
    have := (mem_point_pow _ (pivot smoothP) hp 2).mp hm a ha
    omega
include hu in
theorem section_degree : (planeForm u terms).totalDegree=28 := by
  apply (planeHom u homogeneous28).totalDegree
  intro h; exact (section_smooth u hu).2 (h ▸ Ideal.zero_mem _)
#print axioms section_smooth
#print axioms section_degree
end Klein49.Fiber13
end
end

section
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def reduceV (v : V3 Q2) : V3 Pa := ⟨reduceQ v.x,reduceQ v.y,reduceQ v.z⟩
def dotP (v w : V3 Pa) : Pa := add (mul v.x w.x) (add (mul v.y w.y) (mul v.z w.z))
theorem reduced_incidence : ∀ b : BlockLabel,∀ i : LineLabel,
    dotP (reduceV (normal i)) (pcenter b) = zeroP ↔ i∈block b := by decide
theorem actual_incidence {F : Type*} [Field F] [CharP F 13] (u : F) (hu : u^2+u+2=0)
   (b : BlockLabel) (i : LineLabel) :
    (∑ j, coords u (reduceV (normal i)) j * coords u (pcenter b) j) = 0 ↔
      i∈block b := by
   rw [←reduced_incidence,←ev_zero_iff u hu]
   simp [Fin.sum_univ_three,coords,dotP,ev_mul u hu,ev_add,add_assoc]
theorem weight_from_block (b : BlockLabel) :
    orderAt b = if (block b).length=3 then 5 else 2 := by
  rw [(block_size b).2]
  by_cases h : b.val < 28 <;> simp [orderAt,h]
#print axioms actual_incidence
end Klein49.Fiber13
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial Klein49.Incidence
abbrev k:=Klein49.Field169.K
abbrev u:=Klein49.Field169.u
abbrev section28 : R k := Klein49.Fiber13.planeForm u Klein49.Fiber13.terms

theorem raw_section_eq {L:Type} [Field L] [CharP L 13] (v:L) (i:BlockLabel) :
    raw v i=Klein49.Fiber13.coords v (Klein49.Fiber13.pcenter i) := by
  funext j; fin_cases j <;> simp [raw,rawQ,Klein49.Fiber13.coords,Klein49.Fiber13.pcenter,
    Klein49.Fiber13.ev,Klein49.Fiber13.reduceQ,Klein49.Fiber13.castF]

theorem section_orders (i:BlockLabel) : section28 ∈ pointI (raw u i)^weight i ∧
    section28 ∉ pointI (raw u i)^(weight i+1) := by
  rw [raw_section_eq]; exact Klein49.Fiber13.exact_orders u Klein49.Field169.root_identity i

theorem section_ne : section28≠0 := by
  intro h; exact (section_orders 0).2 (by rw [h]; exact Ideal.zero_mem _)

theorem section_hom : section28.IsHomogeneous 28 := Klein49.Fiber13.planeHom _ Klein49.Fiber13.homogeneous28

/-- All 49 individual projective multiplicities, with no restriction on equations,
number of components, degree, orders, or their symmetry. -/
def AllFormsNef : Prop := ∀ (d:ℕ) (m:BlockLabel→ℕ) {G:R ℂ},G≠0 → G.IsHomogeneous d →
    (∀ i,G ∈ Klein49.Consequences.pointIdeal (Klein49.Consequences.P i)^m i) → ∑ i,weight i*m i ≤ 28*d

def SpecialBezout : Prop := ∀ (G:R k) (d:ℕ) (m:BlockLabel→ℕ),G≠0 → G.IsHomogeneous d →
    IsRelPrime section28 G → (∀ i,G ∈ pointI (raw u i)^m i) → ∑ i,weight i*m i ≤ 28*d

theorem literal_lower (hirr:Irreducible section28) (hb:SpecialBezout) : AllFormsNef := by
  intro d m G h1 h2 h3
  exact klein49_nef_of_section u Klein49.Field169.root_identity Klein49.Field169.spans section28
    section_ne section_hom hirr section_orders hb d m h1 h2 h3

/-- Coordinates for *every* exceptional curve and *every* irreducible plane
curve, not a finitely enumerated list of conjectured extremal rays.
This numerical interface is explicitly not a construction of Scheme.blowup. -/
inductive CurveCode
  | exceptional (i : BlockLabel)
  | proper (d : ℕ) (F : R ℂ) (hirr : Irreducible F) (hom : F.IsHomogeneous d)

def degreeOn : CurveCode → ℤ
  | .exceptional i => weight i
  | .proper d F _ _ => (28*d:ℕ) - (∑ i,weight i*ord (raw kleinRoot i) (charts i) F : ℕ)

theorem nef_on_every_code (h:AllFormsNef) (C : CurveCode) : 0 ≤ degreeOn C := by
  cases C with
  | exceptional i => dsimp [degreeOn]; positivity
  | proper d F irr hom =>
    let m:=fun i => ord (raw kleinRoot i) (charts i) F
    have H:=h d m irr.ne_zero hom (fun i => by
      change F ∈ pointI _^_
      unfold Klein49.Consequences.P; rw [←raw_coords]
      exact (mem_point_pow_ord _ _ (raw_complex_nonzero i) irr.ne_zero (m i)).mpr le_rfl)
    exact sub_nonneg.mpr (by exact_mod_cast H)

theorem waldschmidt_of_literal (hirr:Irreducible section28) (hb:SpecialBezout) :
    Klein49.Consequences.WaldschmidtIs Klein49.Consequences.K (13/2) :=
  by
    apply Klein49.Consequences.limit_of_bounds _ _ (Klein49.Consequences.sparse_witnesses
      Klein49.Consequences.actualJetWitnesses)
    exact lower_of_mixed (literal_lower hirr hb)

end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial
variable {K : Type*} [Field K]
/-- The two affine blowup charts of A² at zero: (s,st) and (st,s).
The outer variable is the exceptional parameter s, the inner variable
the direction t. -/
def blow (swap:Bool) : R K →+* Polynomial (Polynomial K) :=
  eval₂Hom (Polynomial.C.comp Polynomial.C)
    (if swap then ![Polynomial.X*Polynomial.C Polynomial.X,Polynomial.X,1]
     else ![Polynomial.X,Polynomial.X*Polynomial.C Polynomial.X,1])
def bcoord (swap:Bool) (e:E) := if swap then e 0 else e 1
theorem blow_mono (swap:Bool) (a:E) (x:K) :
    blow swap (monomial a x)=Polynomial.monomial (a 0+a 1) (Polynomial.monomial (bcoord swap a) x) := by
  rw [←Polynomial.C_mul_X_pow_eq_monomial,←Polynomial.C_mul_X_pow_eq_monomial,factorMono]
  cases swap <;> simp only [blow,bcoord,if_false,if_true,Bool.false_eq_true,map_mul,map_pow,
    eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,one_pow,mul_one,mul_pow,pow_add] <;> ring

def blowCoeff (B:Polynomial (Polynomial K)) (m j:ℕ) := (B.coeff m).coeff j

theorem blowCoeff_mono (sw:Bool) (a:E) (x:K) (m j:ℕ) :
    blowCoeff (blow sw (monomial a x)) m j =
       if a 0+a 1=m ∧ bcoord sw a=j then x else 0 := by
  rw [blow_mono]; simp only [blowCoeff,Polynomial.coeff_monomial,Finsupp.single_apply]
  split_ifs <;> simp_all [Polynomial.coeff_monomial,Finsupp.single_apply]

theorem blowCoeff_sum (sw:Bool) (F:R K) (m j:ℕ) :
    blowCoeff (blow sw F) m j = ∑ a∈F.support,
    (if a 0+a 1=m ∧ bcoord sw a=j then AddMonoidAlgebra.coeff F a else 0) := by
  conv_lhs => rw [F.as_sum,map_sum]
  simp only [blowCoeff,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl; intro a _; exact blowCoeff_mono sw a _ m j

theorem blowCoeff_own (sw:Bool) {F:R K} {d:ℕ} (h:F.IsHomogeneous d) {a:E} (ha:a∈F.support) :
    blowCoeff (blow sw F) (a 0+a 1) (bcoord sw a)=AddMonoidAlgebra.coeff F a := by
  rw [blowCoeff_sum,Finset.sum_eq_single_of_mem a ha]
  · simp
  · intro b hb hne; apply if_neg; rintro ⟨hs,hc⟩
    have dd (t:E) (ht:t∈F.support) : t 0+t 1+t 2=d := by
      rw [←Klein49.Consequences.edegree]
      by_contra hn; exact mem_support_iff.mp ht (h.coeff_eq_zero hn)
    have hda:=dd a ha
    have hdb:=dd b hb
    have eq0 : b 0=a 0 := by cases sw <;> simp [bcoord] at hc <;> omega
    have eq1 : b 1=a 1 := by omega
    have eq2 : b 2=a 2 := by omega
    apply hne; ext i; fin_cases i <;> assumption

/-- This characterises exactly the order of the exceptional factor in *each*
actual chart of the blowup. In particular no genericity, characteristic,
transverse-line or tangent-cone separability assumption is needed. -/
theorem mem_point_pow_iff_blow_dvd (sw:Bool) (p:Fin 3→K) (c:Fin 3≃Fin 3) (hp:p (c 2)≠0)
    {F:R K} {d:ℕ} (hF:F.IsHomogeneous d) (n:ℕ) :
    F ∈ pointI p ^ n ↔ Polynomial.X^n ∣ blow sw (up p c F) := by
  rw [mem_point_pow _ _ hp,Polynomial.X_pow_dvd_iff]
  let H:=up p c F
  have hd:H.IsHomogeneous d := up_homogeneous _ _ hF
  constructor
  · intro h m hm; ext j
    change blowCoeff (blow sw H) m j=0
    rw [blowCoeff_sum]; apply Finset.sum_eq_zero
    intro a ha; apply if_neg; intro ⟨h0,_⟩; have := h a ha; omega
  · intro h a ha; by_contra! hsmall
    have hz:=h _ hsmall
    have HE := blowCoeff_own sw hd ha
    unfold blowCoeff at HE
    rw [hz,Polynomial.coeff_zero] at HE
    exact mem_support_iff.mp ha HE.symm

/-- Removing the exact exceptional power from the total transform gives
a residual equation with nonzero restriction to the exceptional divisor
(i.e. its entire exceptional line is not a component). -/
theorem strict_chart (sw:Bool) (p:Fin 3→K) (c:Fin 3≃Fin 3) (hp:p (c 2)≠0)
    {F:R K} (hn:F≠0) {d:ℕ} (hd:F.IsHomogeneous d) :
    ∃ B:Polynomial (Polynomial K), blow sw (up p c F) = Polynomial.X^(ord p c F)*B ∧ B.coeff 0 ≠ 0 := by
  let m:=ord p c F
  have hi := (mem_point_pow_iff_blow_dvd sw p c hp hd m).mp ((mem_point_pow_ord p c hp hn m).mpr le_rfl)
  obtain ⟨B,hB⟩:=hi
  refine ⟨B,hB,?_⟩; intro hz
  have hdiv : Polynomial.X ∣ B := Polynomial.X_dvd_iff.mpr hz
  obtain ⟨b,hb⟩:=hdiv
  have h := (mem_point_pow_iff_blow_dvd sw p c hp hd (m+1)).mpr
    (show Polynomial.X^(m+1) ∣ blow sw (up p c F) from ⟨b,by rw [hB,hb,pow_succ,mul_assoc]⟩)
  have := (mem_point_pow_ord p c hp hn (m+1)).mp h
  change m+1 ≤ m at this; omega

end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial
variable {K : Type*} [Field K]
attribute [local instance] MvPolynomial.gradedAlgebra

def degTag : R K →+* Polynomial (R K) := eval₂Hom (Polynomial.C.comp C)
  (fun i=>Polynomial.C (X i)*Polynomial.X)

theorem degTag_mono (e:E) (c:K) :
    degTag (monomial e c)=Polynomial.monomial e.degree (monomial e c) := by
  rw [←Polynomial.C_mul_X_pow_eq_monomial,factorMono,Klein49.Consequences.edegree]
  simp only [degTag,map_mul,map_pow,eval₂Hom_C,eval₂Hom_X',RingHom.comp_apply,mul_pow,pow_add]
  ring

theorem degTag_coeff (F:R K) (j:ℕ) (e:E) : AddMonoidAlgebra.coeff ((degTag F).coeff j) e =
    if e.degree=j then AddMonoidAlgebra.coeff F e else 0 := by
  induction F using MvPolynomial.induction_on' with
  | add F G h g => simp only [map_add,Polynomial.coeff_add,MvPolynomial.coeff_add,h,g]; split_ifs <;> simp
  | monomial a c =>
    rw [degTag_mono,Polynomial.coeff_monomial,Finsupp.single_apply]
    by_cases same : a=e
    · subst a; split_ifs <;> simp_all
    · simp [coeff_monomial,same,Ne.symm same]; split_ifs <;> simp [coeff_monomial,Ne.symm same]

theorem degTag_ne {F:R K} (hn:F≠0) : degTag F≠0 := by
  intro h; apply hn; ext e
  have hh:=degTag_coeff F e.degree e; simpa [h] using hh.symm

theorem degTag_hom {F:R K} {d:ℕ} (h:F.IsHomogeneous d) :
    degTag F=Polynomial.monomial d F := by
  ext j e
  rw [degTag_coeff,Polynomial.coeff_monomial,Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · have hh:e.degree≠d := by omega
    exact h.coeff_eq_zero hh
  · exact (h.coeff_eq_zero (by omega)).symm
  · simp

theorem homogeneous_of_dvd_homogeneous {F G:R K} {d:ℕ} (hg:G≠0)
    (hd:G.IsHomogeneous d) (hdiv:F∣G) : ∃ t,F.IsHomogeneous t := by
  obtain ⟨B,hB⟩:=hdiv
  have hn:F≠0 := fun h=>hg (by simp [hB,h])
  have hb:B≠0 := fun h=>hg (by simp [hB,h])
  have htag:=degTag_hom hd
  rw [hB,map_mul] at htag
  have hi:=congrArg Polynomial.natDegree htag
  have lo:=congrArg Polynomial.natTrailingDegree htag
  rw [Polynomial.natDegree_mul (degTag_ne hn) (degTag_ne hb),Polynomial.natDegree_monomial_eq _ (mul_ne_zero hn hb)] at hi
  rw [Polynomial.natTrailingDegree_mul (degTag_ne hn) (degTag_ne hb),
      Polynomial.natTrailingDegree_monomial (mul_ne_zero hn hb)] at lo
  have lh:=Polynomial.natTrailingDegree_le_natDegree (degTag F)
  have lh':=Polynomial.natTrailingDegree_le_natDegree (degTag B)
  refine ⟨(degTag F).natDegree,?_⟩
  intro e he
  have hc : (degTag F).coeff e.degree≠0 := by
    intro hz; have heq:=degTag_coeff F e.degree e; exact he (by simpa [hz] using heq.symm)
  have h1:=Polynomial.natTrailingDegree_le_of_ne_zero hc
  have h2:=Polynomial.le_natDegree_of_ne_zero hc
  have eqw : (Finsupp.weight 1) e=e.degree := by exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one e).symm
  rw [eqw]; omega

/-- Every homogeneous height-one prime in the plane coordinate ring is the
principal ideal of a nonzero homogeneous irreducible equation. -/
theorem curve_has_equation (I:Ideal (R K)) [hp:I.IsPrime]
    (hH:I.IsHomogeneous (homogeneousSubmodule (Fin 3) K)) (h:I.height=1) :
    ∃ (d:ℕ) (q:R K), Irreducible q ∧ q.IsHomogeneous d ∧ I=Ideal.span {q} := by
  classical
  letI : (⊥ : Ideal (R K)).IsPrime := inferInstance
  have hn:I≠⊥ := by
    intro hb; subst I
    have H0:(⊥:Ideal (R K)).height=0 := by
      exact Ideal.height_eq_zero_iff_eq_bot.mpr rfl

    rw [H0] at h; contradiction
  obtain ⟨q,hq,pq⟩:=hp.exists_mem_prime_of_ne_bot hn
  let J:Ideal (R K) := Ideal.span {q}
  letI : J.IsPrime := (Ideal.span_singleton_prime pq.ne_zero).mpr pq
  have hle:J ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hq
  have Jn:J ≠ ⊥ := by simpa [J] using pq.ne_zero
  have heq : J=I := by
    by_contra hne
    have H0 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr Jn)
    have H1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hle hne)
    rw [h] at H1
    have H : (2:ℕ∞)≤1 := calc
      (2:ℕ∞) = (0+1)+1 := by norm_num
      _ ≤ ((⊥:Ideal (R K)).height+1)+1 := by gcongr; exact bot_le
      _ ≤ J.height+1 := by gcongr
      _ ≤ 1 := H1
    norm_num at H
  obtain ⟨e,he⟩:= MvPolynomial.support_nonempty.mpr pq.ne_zero
  let G:=homogeneousComponent e.degree q
  have hg:G≠0 := by
    intro hz; have hc:=congrArg (fun q : R K => AddMonoidAlgebra.coeff q e) hz
    simp [G,coeff_homogeneousComponent] at hc
    exact (mem_support_iff.mp he) hc
  have hG:G∈I := by
    have hh := (hH.mem_iff _).1 hq e.degree
    rw [←DirectSum.Decomposition.decompose'_eq] at hh
    simpa only [MvPolynomial.decomposition.decompose'_apply] using hh
  rw [←heq] at hG
  obtain ⟨t,ht⟩:=homogeneous_of_dvd_homogeneous hg (homogeneousComponent_isHomogeneous _ _) (Ideal.mem_span_singleton.mp hG)
  exact ⟨t,q,pq.irreducible,ht,heq.symm⟩
end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def chartDen (p : V3 Pa) : Pa := add p.x (add (sc 2 p.y) (sc 4 p.z))
theorem chartDen_ne : ∀ b : BlockLabel, chartDen (pcenter b) ≠ zeroP := by decide
theorem common_chart {F:Type*} [Field F] [CharP F 13] (u:F) (hu:u^2+u+2=0) (b:BlockLabel) :
  coords u (pcenter b) 0 + 2*coords u (pcenter b) 1 + 4*coords u (pcenter b) 2 ≠ 0 := by
    have hh := (ev_zero_iff u hu (chartDen (pcenter b))).not.mpr (chartDen_ne b)
    simpa [chartDen,ev_add,ev_sc,coords,add_assoc] using hh
#print axioms common_chart
end Klein49.Fiber13
end
end

section
set_option autoImplicit false
noncomputable section
namespace Klein49.Bezout
open MvPolynomial
abbrev E2 := Fin 2 →₀ ℕ
abbrev BI (n : ℕ) := {e : E2 // e.degree<n}
abbrev Stair (n : ℕ) := (i : Fin n) × Fin (n-i.val)
def exp2 (x y : ℕ) : E2 := Finsupp.single 0 x+Finsupp.single 1 y
theorem degree_exp2 (x y : ℕ) : (exp2 x y).degree=x+y := by simp [exp2]
theorem degree2 (e : E2) : e.degree=e 0+e 1 := by
  calc
    _ = ∑ i : Fin 2, e i := Finset.sum_subset (Finset.subset_univ e.support)
      (fun i _ h => by simpa only [Finsupp.mem_support_iff,not_not] using h)
    _ = _ := Fin.sum_univ_two _
def indexEquiv (n : ℕ) : BI n ≃ Stair n where
  toFun e := ⟨⟨e.1 0, by have := e.2; rw [degree2] at this; omega⟩,
    ⟨e.1 1, by have := e.2; rw [degree2] at this; simp; omega⟩⟩
  invFun v := ⟨exp2 v.1.val v.2.val, by rw [degree_exp2]; have := v.2.isLt; omega⟩
  left_inv e := by apply Subtype.ext; ext i; fin_cases i <;> simp [exp2,Finsupp.single_apply]
  right_inv v := by
    obtain ⟨i,j⟩ := v; apply Sigma.ext
    · apply Fin.ext; simp [exp2,Finsupp.single_apply]
    · apply (Fin.heq_ext_iff (by simp [exp2,Finsupp.single_apply])).mpr
      simp [exp2,Finsupp.single_apply]
instance (n : ℕ) : Fintype (BI n) := Fintype.ofEquiv _ (indexEquiv n).symm
theorem stairCard (n : ℕ) : (∑ i : Fin n, (n-i.val))=(n+1).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub,ih]
    rw [show (n+1+1).choose 2=(n+1).choose 1+(n+1).choose 2 by rw [Nat.choose_succ_succ]]
    simp
theorem cardBI (n : ℕ) : Fintype.card (BI n)=(n+1).choose 2 := by
  rw [Fintype.card_congr (indexEquiv n),Fintype.card_sigma]; simp [stairCard]
variable (k : Type*) [Field k]
abbrev Aff := MvPolynomial (Fin 2) k
abbrev Jet (n : ℕ) := BI n → k
def projJet (n : ℕ) : Aff k →ₗ[k] Jet k n :=
  LinearMap.pi fun e => MvPolynomial.lcoeff k e.val
def liftJet (n : ℕ) : Jet k n →ₗ[k] Aff k where
  toFun v := ∑ e : BI n, monomial e.val (v e)
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' s v := by simp [Finset.smul_sum,smul_monomial]
theorem proj_lift (n : ℕ) (v : Jet k n) : projJet k n (liftJet k n v)=v := by
  classical
  funext e
  change AddMonoidAlgebra.coeff (∑ t : BI n, monomial t.val (v t)) e.val=v e
  rw [coeff_sum,Finset.sum_eq_single e]
  · simp
  · intro j _ hj
    rw [coeff_monomial,if_neg (fun h => hj (Subtype.ext h.symm))]
  · simp
/- First N Taylor coefficients at the origin vanish. This statement remains sound in arbitrary characteristic. -/
def orderGE (n : ℕ) (F : Aff k) := ∀ e : E2, e.degree<n → AddMonoidAlgebra.coeff F e=0
variable {k}
theorem jetTruncMul (N m : ℕ) {F : Aff k} (hF : orderGE k m F) (Q : Aff k) :
    projJet k N (F*Q)=projJet k N (F*liftJet k (N-m) (projJet k (N-m) Q)) := by
  classical
  funext e
  change AddMonoidAlgebra.coeff (F*Q) e.val=AddMonoidAlgebra.coeff (F*liftJet k (N-m) (projJet k (N-m) Q)) e.val
  rw [MvPolynomial.coeff_mul,MvPolynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  have hs : p.1.degree+p.2.degree=e.val.degree := by rw [←map_add,he]
  by_cases hm : p.1.degree<m
  · simp [hF _ hm]
  · have hh : p.2.degree<N-m := by have := e.2; omega
    exact congrArg (AddMonoidAlgebra.coeff F p.1 * ·) (congrFun (proj_lift k (N-m) (projJet k (N-m) Q)) ⟨p.2,hh⟩).symm
end Klein49.Bezout
end
end

section
noncomputable section
namespace Klein49.Bezout
open MvPolynomial
variable {k : Type*} [Field k]
def mulPoly (F : Aff k) : Aff k →ₗ[k] Aff k where
  toFun := (F*·)
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

def localProducts (F G : Aff k) (p q : ℕ) :
    (Jet k q × Jet k p) →ₗ[k] Jet k (p+q+1) :=
  ((projJet k _).comp ((mulPoly F).comp (liftJet k q))).coprod
    ((projJet k _).comp ((mulPoly G).comp (liftJet k p)))

/-- Every local jet of an element FA+GB is actually in the displayed finite image,
not just a dimension estimate. In this statement m=p+1 and n=q+1 are lower orders. -/
theorem ideal_jet_in_range (F G A B : Aff k) (p q : ℕ)
    (hf : orderGE k (p+1) F) (hg : orderGE k (q+1) G) :
    projJet k (p+q+1) (F*A+G*B) ∈ LinearMap.range (localProducts F G p q) := by
  refine ⟨(projJet k q A,projJet k p B),?_⟩
  have h1 := jetTruncMul (p+q+1) (p+1) hf A
  have h2 := jetTruncMul (p+q+1) (q+1) hg B
  rw [show p+q+1-(p+1)=q by omega] at h1
  rw [show p+q+1-(q+1)=p by omega] at h2
  exact (map_add (projJet k _) _ _).symm ▸ (congrArg₂ (·+·) h1.symm h2.symm)

theorem local_quotient_dim (F G : Aff k) (p q : ℕ) :
    (p+1)*(q+1) ≤ Module.finrank k (Jet k (p+q+1) ⧸ LinearMap.range (localProducts F G p q)) := by
  let L := localProducts F G p q
  have hr := L.finrank_range_add_finrank_ker
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  rw [Module.finrank_prod] at hr
  simp only [Jet,Module.finrank_fintype_fun_eq_card,cardBI] at hr hq
  have dims : ((p+q+1)+1).choose 2=(p+1).choose 2+(q+1).choose 2+(p+1)*(q+1) := by
    apply Nat.cast_inj (R:=ℚ) |>.mp
    push_cast [Nat.cast_choose_two]
    ring
  change _ ≤ Module.finrank k (Jet k _ ⧸ LinearMap.range L)
  simp only [Jet]
  omega
end Klein49.Bezout
end
end

section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 20000
noncomputable section
namespace Klein49.Bezout
open MvPolynomial
variable (k : Type*) [Field k]
abbrev R := MvPolynomial (Fin 3) k
abbrev Forms (d : ℕ) := homogeneousSubmodule (Fin 3) k d
abbrev Exp (d : ℕ) := {e : Fin 3 →₀ ℕ // e.degree=d}
def expEquiv (d : ℕ) : Sym (Fin 3) d ≃ Exp d := Sym.equivNatSum _ _
noncomputable instance (d : ℕ) : Fintype (Exp d) := Fintype.ofEquiv _ (expEquiv d)
theorem cardExp (d : ℕ) : Fintype.card (Exp d)=(d+2).choose 2 := by
  rw [←Fintype.card_congr (expEquiv d),Sym.card_sym_eq_choose,Fintype.card_fin]
  rw [show 3+d-1=d+2 by omega,←Nat.choose_symm (show d≤d+2 by omega)]
  simp

def formsEquiv (d : ℕ) : Forms k d ≃ₗ[k] Exp d →₀ k :=
  (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported _ _ _)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp _)
instance (d : ℕ) : FiniteDimensional k (Forms k d) :=
  FiniteDimensional.of_injective _ (formsEquiv k d).injective
theorem dimForms (d : ℕ) : Module.finrank k (Forms k d)=(d+2).choose 2 := by
  rw [(formsEquiv k d).finrank_eq,Module.finrank_finsupp_self,cardExp]

variable {k}
/-- Multiplication by a homogeneous form shifts the homogeneous pieces exactly. -/
theorem component_mul_left {F : R k} {d : ℕ} (hF : F.IsHomogeneous d)
    (P : R k) (t : ℕ) :
    homogeneousComponent (d+t) (F*P) = F*(homogeneousComponent t P) := by
  classical
  conv_lhs => rw [←P.sum_homogeneousComponent,Finset.mul_sum,map_sum]
  have term (j : ℕ) : homogeneousComponent (d+t) (F*homogeneousComponent j P) =
    if t=j then F*homogeneousComponent j P else 0 := by
    rw [homogeneousComponent_of_mem (hF.mul (homogeneousComponent_isHomogeneous _ _))]
    simp
  simp_rw [term]
  by_cases ht : t < P.totalDegree+1
  · simp [ht]
  · have hh : homogeneousComponent t P=0 := homogeneousComponent_eq_zero _ _ (by omega)
    simp [ht,hh]

/-- F,G and a padding integer t represent the degree D=d+e+t part of their ideal. -/
def relationMap {d e : ℕ} (F : Forms k d) (G : Forms k e) (t : ℕ) :
    (Forms k (e+t) × Forms k (d+t)) →ₗ[k] Forms k (d+(e+t)) where
  toFun p := ⟨F.val*p.1.val+G.val*p.2.val, F.property.mul p.1.property |>.add (by
    convert G.property.mul p.2.property using 1 <;> omega)⟩
  map_add' x y := by apply Subtype.ext; simp [mul_add]; ring
  map_smul' c x := by apply Subtype.ext; simp [mul_smul_comm,smul_add]

/-- Every syzygy of a pair of relatively prime forms is Koszul. The common quotient is
explicitly taken in the required homogeneous degree (no unproved factor-homogeneity step). -/
theorem syzygies {d e : ℕ} (F : Forms k d) (G : Forms k e) (t : ℕ)
    (hG : G.val≠0) (hg : IsRelPrime G.val F.val)
    (p : Forms k (e+t) × Forms k (d+t)) (hp : relationMap F G t p = 0) :
    ∃ C : Forms k t, p.1.val=G.val*C.val ∧ p.2.val=-(F.val*C.val) := by
  have hh : F.val*p.1.val+G.val*p.2.val=0 := congrArg Subtype.val hp
  have dA : G.val ∣ p.1.val := hg.dvd_of_dvd_mul_left (by
    refine ⟨-p.2.val, ?_⟩; rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hh)
  obtain ⟨c,hc⟩ := dA
  let C : Forms k t := ⟨homogeneousComponent t c,homogeneousComponent_isHomogeneous _ _⟩
  have hA : p.1.val=G.val*C.val := by
    have := congrArg (homogeneousComponent (e+t)) hc
    rw [homogeneousComponent_of_mem p.1.property,if_pos rfl,component_mul_left G.property] at this
    exact this
  refine ⟨C,hA,?_⟩
  apply mul_left_cancel₀ hG
  rw [hA] at hh
  linear_combination hh
def koszul {d e : ℕ} (F : Forms k d) (G : Forms k e) (t : ℕ) :
    Forms k t →ₗ[k] LinearMap.ker (relationMap F G t) where
  toFun c := ⟨(⟨G.val*c.val,G.property.mul c.property⟩,
      ⟨-(F.val*c.val),(F.property.mul c.property).neg⟩), by
    apply Subtype.ext; change F.val*(G.val*c.val)+G.val*(-(F.val*c.val))=0; ring⟩
  map_add' c u := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change G.val*(c.val+u.val)=G.val*c.val+G.val*u.val
      exact mul_add _ _ _
    · apply Subtype.ext
      change -(F.val*(c.val+u.val))= -(F.val*c.val) + -(F.val*u.val)
      rw [mul_add,neg_add]
  map_smul' s c := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change G.val*(s • c.val)=s • (G.val*c.val)
      exact mul_smul_comm _ _ _
    · apply Subtype.ext
      change -(F.val*(s • c.val))=s • -(F.val*c.val)
      rw [mul_smul_comm,smul_neg]

theorem koszul_bijective {d e : ℕ} (F : Forms k d) (G : Forms k e) (t : ℕ)
    (hG : G.val≠0) (hg : IsRelPrime G.val F.val) :
    Function.Bijective (koszul F G t) := by
  constructor
  · intro c u he
    apply Subtype.ext
    apply mul_left_cancel₀ hG
    exact congrArg (fun x : LinearMap.ker (relationMap F G t) => x.val.1.val) he
  · intro p
    obtain ⟨c,hc1,hc2⟩ := syzygies F G t hG hg p.val p.property
    exact ⟨c,Subtype.ext (Prod.ext (Subtype.ext hc1.symm) (Subtype.ext hc2.symm))⟩

/-- The projective global dimension needed in the upper bound. This is the actual
cokernel of polynomial multiplication at every degree D ≥ d+e, not a rank postulate. -/
theorem global_quotient_dim {d e : ℕ} (F : Forms k d) (G : Forms k e) (t : ℕ)
    (hG : G.val≠0) (hg : IsRelPrime G.val F.val) :
    Module.finrank k (Forms k (d+(e+t)) ⧸ LinearMap.range (relationMap F G t))=d*e := by
  letI : Module.Free k (Forms k (e+t)) := Module.Free.of_divisionRing k _
  letI : Module.Free k (Forms k (d+t)) := Module.Free.of_divisionRing k _
  let L := relationMap F G t
  have hker : Module.finrank k (LinearMap.ker L) = Module.finrank k (Forms k t) :=
    (LinearEquiv.ofBijective _ (koszul_bijective F G t hG hg)).finrank_eq.symm
  have hr := L.finrank_range_add_finrank_ker
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range L)
  have hp : Module.finrank k (Forms k (e+t) × Forms k (d+t)) =
      (e+t+2).choose 2+(d+t+2).choose 2 :=
    Module.finrank_prod.trans (congrArg₂ (·+·) (dimForms k _) (dimForms k _))
  rw [hker,dimForms,hp] at hr
  rw [dimForms] at hq
  have dims : (d+(e+t)+2).choose 2+t.succ.succ.choose 2 =
      d*e+((e+t+2).choose 2+(d+t+2).choose 2) := by
    apply Nat.cast_inj (R:=ℚ) |>.mp
    push_cast [Nat.cast_choose_two,Nat.succ_eq_add_one]
    ring
  change Module.finrank k (Forms k (d+(e+t)) ⧸ LinearMap.range L)=d*e
  have hh : Module.finrank k (Forms k (d+(e+t)) ⧸ LinearMap.range L) +
      ((e+t+2).choose 2+(d+t+2).choose 2) = d*e+((e+t+2).choose 2+(d+t+2).choose 2) := by
    conv_lhs => rw [←hr,←Nat.add_assoc,hq]
    exact dims
  exact Nat.add_right_cancel hh
end Klein49.Bezout
end
end

section
set_option autoImplicit false
noncomputable section
namespace Klein49.Bezout
open MvPolynomial
variable {k : Type*} [Field k]
/-- Affine chart (x,y,z)↦(x,y,1). -/
def dehom : R k →ₐ[k] Aff k := aeval ![X 0,X 1,1]
def dehomAt (d : ℕ) : Forms k d →ₗ[k] Aff k :=
  (dehom (k:=k)).toLinearMap.comp (homogeneousSubmodule (Fin 3) k d).subtype
def homogenizedIndex (D : ℕ) (e : E2) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (e 0)+Finsupp.single 1 (e 1)+Finsupp.single 2 (D-e.degree)
def homog (P : Aff k) (D : ℕ) : R k :=
  ∑ e ∈ P.support, monomial (homogenizedIndex D e) (P.coeff e)
theorem dehom_monomial (D : ℕ) (e : E2) (c : k) :
    dehom (monomial (homogenizedIndex D e) c) = monomial e c := by
  rw [monomial_eq,monomial_eq,Finsupp.prod_fintype _ _ (by simp),Finsupp.prod_fintype _ _ (by simp)]
  simp [dehom,Fin.prod_univ_three,Fin.prod_univ_two,homogenizedIndex,Finsupp.single_apply]
theorem dehom_homog (P : Aff k) (D : ℕ) : dehom (homog P D)=P := by
  simp only [homog,map_sum,dehom_monomial]
  exact P.as_sum.symm
theorem degree_homog (P : Aff k) (D : ℕ) (hn : P.totalDegree ≤ D) : (homog P D).IsHomogeneous D := by
  apply Submodule.sum_mem (homogeneousSubmodule (Fin 3) k D)
  intro e he
  apply isHomogeneous_monomial
  have hd : e.degree ≤ P.totalDegree := by
    exact Finset.le_sup (f:=Finsupp.degree) he
  simp only [homogenizedIndex,map_add,Finsupp.degree_single,degree2] at *
  omega
/-- Surjective finite affine observations are already surjective on all large
  homogeneous pieces. This homogenizes a finite basis of lifts, not an
  unbounded arbitrary lift and not only polynomial evaluations at points. -/
theorem high_degree_surjective {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (j : Aff k →ₗ[k] V) (hj : Function.Surjective j) :
    ∃ n : ℕ, ∀ D ≥ n, Function.Surjective (j.comp (dehomAt (k:=k) D)) := by
  classical
  let b := Module.finBasis k V
  choose p hp using fun i => hj (b i)
  let n := Finset.univ.sup (fun i => (p i).totalDegree)
  refine ⟨n,fun D hn v => ?_⟩
  let l (i : Fin (Module.finrank k V)) : Forms k D :=
    ⟨homog (p i) D,degree_homog _ _ ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩
  refine ⟨∑ i, (b.repr v i) • l i, ?_⟩
  rw [map_sum]
  simp only [map_smul]
  convert b.sum_repr v using 1
  apply Finset.sum_congr rfl; intro i _
  congr 1
  change j (dehom (homog (p i) D))=b i
  rw [dehom_homog,hp]
#print axioms high_degree_surjective
end Klein49.Bezout
end
end

section
noncomputable section
namespace Klein49.Bezout
open MvPolynomial
variable {k : Type*} [Field k]
def translate (p : Fin 2 → k) : Aff k →ₐ[k] Aff k :=
  aeval fun i => X i + C (p i)
theorem translate_undo (p : Fin 2 → k) (f : Aff k) : translate p (translate (-p) f)=f := by
  have hh : (translate p).comp (translate (-p))=AlgHom.id k (Aff k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate]
  exact DFunLike.congr_fun hh f

def affinePoint (p : Fin 2 → k) : Ideal (Aff k) := RingHom.ker (eval p)
theorem affinePoint_maximal (p : Fin 2 → k) : (affinePoint p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (eval p) (fun x => ⟨C x,eval_C x⟩)
theorem affinePoint_injective : Function.Injective (affinePoint (k:=k)) := by
  intro p q hh
  funext i
  have hm : X i-C (p i) ∈ affinePoint p := by change eval p (X i-C (p i))=0; simp
  rw [hh] at hm
  change eval q (X i-C (p i))=0 at hm
  simpa [sub_eq_zero,eq_comm] using hm

theorem orderGE_mul {m n : ℕ} {a b : Aff k} (ha : orderGE k m a) (hb : orderGE k n b) :
    orderGE k (m+n) (a*b) := by
  classical
  intro e he
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro q hq
  have h := Finset.mem_antidiagonal.mp hq
  have hd : q.1.degree+q.2.degree=e.degree := by rw [←map_add,h]
  by_cases h1 : q.1.degree<m
  · rw [ha _ h1,zero_mul]
  · rw [hb _ (by omega),mul_zero]

def lowIdeal (n : ℕ) : Ideal (Aff k) where
  carrier := {f | orderGE k n f}
  add_mem' ha hb e he := by rw [MvPolynomial.coeff_add,ha e he,hb e he,zero_add]
  zero_mem' := by intro e _; simp
  smul_mem' r f hf := by
    change orderGE k n (r*f)
    simpa using orderGE_mul (m:=0) (n:=n) (a:=r) (by intro e h; omega) hf

theorem eval_shift_const (p : Fin 2 → k) (f : Aff k) : AddMonoidAlgebra.coeff (translate p f) 0=eval p f := by
  have hh : (aeval (0 : Fin 2 → k)).comp (translate p)=aeval p := by
    apply MvPolynomial.algHom_ext; intro i; simp [translate]
  simpa [MvPolynomial.aeval_zero,constantCoeff_eq] using DFunLike.congr_fun hh f

theorem affinePoint_power_low (p : Fin 2 → k) (n : ℕ) :
    affinePoint p ^ n ≤ (lowIdeal n).comap (translate p).toRingHom := by
  induction n with
  | zero => intro f _ e h; omega
  | succ n ih =>
    rw [pow_succ,Ideal.mul_le]
    intro a ha b hb
    change orderGE k (n+1) (translate p (a*b))
    rw [map_mul]
    apply orderGE_mul (ih ha)
    intro e he
    have ee : e=0 := (Finsupp.degree_eq_zero_iff e).mp (by omega)
    rw [ee,eval_shift_const]
    exact hb

def jetAt (p : Fin 2 → k) (n : ℕ) := (projJet k n).comp (translate p).toLinearMap

theorem jetAt_eq_of_sub (p : Fin 2 → k) (n : ℕ) {f g : Aff k}
    (h : f-g ∈ affinePoint p ^ n) : jetAt p n f=jetAt p n g := by
  have hh := affinePoint_power_low p n h
  change orderGE k n (translate p (f-g)) at hh
  funext e
  have hv := hh e.val e.property
  rw [map_sub,MvPolynomial.coeff_sub,sub_eq_zero] at hv
  exact hv

/-- All point jets can be realized simultaneously by a single ordinary affine polynomial,
in arbitrary characteristic. This is the actual Chinese remainder step. -/
theorem affine_jet_surjective {ι : Type*} [Finite ι] (p : ι → Fin 2 → k)
    (hp : Function.Injective p) (n : ι → ℕ) :
    Function.Surjective (LinearMap.pi fun i => jetAt (p i) (n i)) := by
  classical
  intro v
  let f (i : ι) := translate (-(p i)) (liftJet k (n i) (v i))
  have cp : Pairwise fun i j => IsCoprime (affinePoint (p i)^n i) (affinePoint (p j)^n j) := by
    intro i j hij
    letI := affinePoint_maximal (p i)
    letI := affinePoint_maximal (p j)
    exact (Ideal.isCoprime_of_isMaximal (fun h => hij (hp (affinePoint_injective h)))).pow
  obtain ⟨g,hg⟩ := Ideal.exists_forall_sub_mem_ideal cp f
  refine ⟨g,?_⟩
  funext i
  change jetAt (p i) (n i) g=v i
  rw [jetAt_eq_of_sub _ _ (hg i)]
  change projJet k _ (translate (p i) (translate (-(p i)) _))=_
  rw [translate_undo,proj_lift]
end Klein49.Bezout
end
end

section
set_option autoImplicit false
noncomputable section
namespace Klein49.Bezout
open MvPolynomial
variable {k : Type*} [Field k]
/-- Coordinates (Y,Z,X+aY+bZ), with inverse (Z-aX-bY,X,Y). -/
def fromH (a b : k) : R k →ₐ[k] R k :=
  aeval ![X 1,X 2,X 0+C a*X 1+C b*X 2]
def toH (a b : k) : R k →ₐ[k] R k :=
  aeval ![X 2-C a*X 0-C b*X 1,X 0,X 1]
theorem toH_fromH (a b:k) (F : R k) : toH a b (fromH a b F)=F := by
  suffices hh : (toH a b).comp (fromH a b)=AlgHom.id k _ from congrArg (· F) hh
  apply algHom_ext; intro i; fin_cases i <;> simp [toH,fromH,algebraMap_eq] <;> ring
theorem fromH_preserves (a b:k) {d:ℕ} {F:R k} (h:F.IsHomogeneous d) :
    (fromH a b F).IsHomogeneous d := by
  suffices hh : ∀ i:Fin 3,((![X 1,X 2,X 0+C a*X 1+C b*X 2] : Fin 3 → R k) i).IsHomogeneous 1 by
    simpa [fromH] using h.aeval _ hh
  intro i; fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_X _ _
  · exact ((isHomogeneous_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)
def affineH (a b : k) : R k →ₐ[k] Aff k := dehom.comp (toH a b)
def affineHAt (a b : k) (d : ℕ) : Forms k d →ₗ[k] Aff k :=
  (affineH a b).toLinearMap.comp (homogeneousSubmodule (Fin 3) k d).subtype
theorem high_degree_surjective_chart {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (a b:k) (j : Aff k →ₗ[k] V) (hj : Function.Surjective j) :
    ∃ n : ℕ, ∀ D ≥ n, Function.Surjective (j.comp (affineHAt a b D)) := by
  obtain ⟨n,hs⟩ := high_degree_surjective j hj
  refine ⟨n,fun D hn v=>?_⟩
  obtain ⟨f,hf⟩:=hs D hn v
  refine ⟨⟨fromH a b f.val,fromH_preserves a b f.property⟩,?_⟩
  change j (dehom (toH a b (fromH a b f.val)))=v
  rw [toH_fromH]; exact hf


def denom (a b:k) (p:Fin 3 → k) := p 0+a*p 1+b*p 2
def affineCoords (a b:k) (p:Fin 3→k) : Fin 2 → k := ![p 1/denom a b p,p 2/denom a b p]
def rayI (p:Fin 3→k) : Ideal (R k) :=
  RingHom.ker (aeval (R:=k) (fun i=>Polynomial.C (p i)*Polynomial.X)).toRingHom
theorem evaluate_chart (a b:k) (p:Fin 3→k) (hp:denom a b p ≠ 0) (f : R k) :
    eval (affineCoords a b p) (affineH a b f) =
     Polynomial.eval ((denom a b p)⁻¹) (aeval (R:=k) (fun i=>Polynomial.C (p i)*Polynomial.X) f) := by
   induction f using MvPolynomial.induction_on with
   | C x => simp [affineH,toH,dehom,Polynomial.algebraMap_eq]
   | add f g hf hg => simp only [map_add,Polynomial.eval_add,hf,hg]
   | mul_X f i hf =>
     simp only [map_mul,Polynomial.eval_mul,hf,aeval_X,Polynomial.eval_C,Polynomial.eval_X]
     congr 1
     fin_cases i <;> simp [affineH,toH,dehom,affineCoords,MvPolynomial.algebraMap_eq]
     all_goals field_simp [hp] <;> simp [denom] <;> ring
theorem affineH_point (a b:k) (p:Fin 3→k) (hp:denom a b p ≠ 0) :
    rayI p ≤ Ideal.comap (affineH a b).toRingHom (affinePoint (affineCoords a b p)) := by
  intro f hf; change eval (affineCoords a b p) (affineH a b f)=0
  rw [evaluate_chart a b p hp]; change aeval (R:=k) (fun i=>Polynomial.C (p i)*Polynomial.X) f=0 at hf
  simp [hf]
theorem affineH_pow {a b:k} {p:Fin 3→k} (hp:denom a b p ≠ 0) {n:ℕ} {f:R k} (h:f ∈ rayI p ^n) :
    affineH a b f ∈ affinePoint (affineCoords a b p)^n := by
  apply (Ideal.map_le_iff_le_comap.mp ?_) h
  rw [Ideal.map_pow]
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr (affineH_point a b p hp)) n
#print axioms high_degree_surjective_chart
#print axioms affineH_pow
end Klein49.Bezout
end
end

section
noncomputable section
namespace Klein49.Fiber13
open Klein49.Incidence
open Klein49.Bezout
variable {F:Type*} [Field F] [CharP F 13] (u:F) (hu:u^2+u+2=0)
def affinePt (b:BlockLabel) := affineCoords 2 4 (coords u (pcenter b))
include hu in
theorem affinePt_inj : Function.Injective (affinePt u) := by
  intro b c h
  by_contra hn
  let P := coords u (pcenter b)
  let Q := coords u (pcenter c)
  let dP := denom 2 4 P
  let dQ := denom 2 4 Q
  have hp : dP ≠ 0 := common_chart u hu b
  have hq : dQ ≠ 0 := common_chart u hu c
  have h1 : P 1 / dP = Q 1 / dQ := congrFun h 0
  have h2 : P 2 / dP = Q 2 / dQ := congrFun h 1
  have h1' := (div_eq_div_iff hp hq).mp h1
  have h2' := (div_eq_div_iff hp hq).mp h2
  have h0' : P 0*dQ=Q 0*dP := by
    have hh : dP*dQ=dQ*dP := mul_comm _ _
    calc P 0*dQ = (dP-2*P 1-4*P 2)*dQ := by dsimp only [dP,denom]; ring
         _ = (dQ-2*Q 1-4*Q 2)*dP := by linear_combination hh - 2*h1' - 4*h2'
         _ = Q 0*dP := by dsimp only [dQ,denom]; ring
  apply actual_distinct u hu b c hn
  refine ⟨dP/dQ,?_,?_,?_⟩
  · change P 0=dP/dQ*Q 0
    field_simp [hq]; linear_combination h0'
  · change P 1=dP/dQ*Q 1
    field_simp [hq]; linear_combination h1'
  · change P 2=dP/dQ*Q 2
    field_simp [hq]; linear_combination h2'
include hu in
theorem affine_local_contact (b : BlockLabel) :
    orderGE F (orderAt b) (translate (affinePt u b) (affineH 2 4 (planeForm u terms))) := by
   apply affinePoint_power_low
   exact affineH_pow (common_chart u hu b) (exact_orders u hu b).1
include hu in
theorem actual_interpolation {n : BlockLabel → ℕ} :
    ∃ B, ∀ D≥B, Function.Surjective
      ((LinearMap.pi fun i => jetAt (affinePt u i) (n i)).comp (affineHAt (2:F) 4 D)) :=
    high_degree_surjective_chart _ _ _ (affine_jet_surjective _ (affinePt_inj u hu) _)
#print axioms affinePt_inj
#print axioms affine_local_contact
#print axioms actual_interpolation
end Klein49.Fiber13
end
end

section
set_option autoImplicit false
noncomputable section
namespace Klein49.Bezout
open MvPolynomial
variable {k : Type*} [Field k]
/-- Bézout's point-multiplicity inequality in a common affine chart. The
field is arbitrary, need not be algebraically closed, and all points are rational.
Orders ≥1 are supplied by their Taylor coefficients; true point-ideal powers suffice. -/
theorem chart_bezout_pos (u v : k) {ι : Type*} [Fintype ι] {d e : ℕ}
    (F : Forms k d) (G : Forms k e) (hG : G.val≠0) (hg : IsRelPrime G.val F.val)
    (P : ι → Fin 2 → k) (hinj : Function.Injective P) (a b : ι → ℕ)
    (hF : ∀ i, orderGE k (a i+1) (translate (P i) (affineH u v F.val)))
    (hG' : ∀ i, orderGE k (b i+1) (translate (P i) (affineH u v G.val))) :
    ∑ i, (a i+1)*(b i+1) ≤ d*e := by
  classical
  let N := fun i => a i+b i+1
  let M := fun i => LinearMap.range (localProducts
    (translate (P i) (affineH u v F.val)) (translate (P i) (affineH u v G.val)) (a i) (b i))
  let V := fun i => Jet k (N i) ⧸ M i
  let j : Aff k →ₗ[k] ∀ i,V i := LinearMap.pi fun i => (M i).mkQ.comp (jetAt (P i) (N i))
  have hs : Function.Surjective j := by
    intro w0
    choose w hw using fun i => (M i).mkQ_surjective (w0 i)
    obtain ⟨f,hf⟩ := affine_jet_surjective P hinj N w
    refine ⟨f,funext fun i => ?_⟩
    exact (congrArg (M i).mkQ (congrFun hf i)).trans (hw i)
  obtain ⟨t,ht⟩ := high_degree_surjective_chart u v j hs
  let D := d+(e+t)
  let L := relationMap F G t
  let q := j.comp (affineHAt u v D)
  have hk : LinearMap.range L ≤ LinearMap.ker q := by
    rintro E ⟨⟨A,B⟩,rfl⟩
    apply funext; intro i
    change (M i).mkQ (projJet k (N i) (translate (P i)
      (affineH u v (F.val*A.val+G.val*B.val))))=0
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,map_add,map_mul,map_mul,
      map_add,map_mul,map_mul]
    exact ideal_jet_in_range _ _ _ _ _ _ (hF i) (hG' i)
  let Q := (LinearMap.range L).liftQ q hk
  have hQ : Function.Surjective Q := by
    intro w0
    obtain ⟨z,hz⟩ := ht D (by dsimp [D]; omega) w0
    exact ⟨(LinearMap.range L).mkQ z,hz⟩
  have hdim : Module.finrank k (∀ i,V i) ≤ Module.finrank k (Forms k D ⧸ LinearMap.range L) := by
    have h := Q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hQ,finrank_top] at h
    exact h ▸ Nat.le_add_right _ _
  letI (i : ι) : Module.Free k (V i) := Module.Free.of_divisionRing k _
  rw [Module.finrank_pi_fintype] at hdim
  change _ ≤ Module.finrank k (Forms k (d+(e+t)) ⧸ LinearMap.range (relationMap F G t)) at hdim
  rw [global_quotient_dim F G t hG hg] at hdim
  exact (Finset.sum_le_sum (fun i _ => local_quotient_dim
    (translate (P i) (affineH u v F.val)) (translate (P i) (affineH u v G.val)) (a i) (b i))).trans hdim


/-- Projective rational-point-ideal powers, including arbitrary zero exponents, in a
  fixed chart. This is the upper intersection estimate in the Klein nefness application. -/
theorem ray_bezout (u v : k) {ι : Type*} [Fintype ι] {d e : ℕ}
    (F : Forms k d) (G : Forms k e) (hG : G.val≠0) (hg : IsRelPrime G.val F.val)
    (P : ι → Fin 3 → k) (chart : ∀ i,denom u v (P i)≠0)
    (hinj : Function.Injective (fun i=>affineCoords u v (P i))) (a b : ι → ℕ)
    (hF : ∀i,F.val ∈ rayI (P i)^a i) (hG' : ∀i,G.val ∈ rayI (P i)^b i) :
    ∑ i,a i*b i ≤ d*e := by
  classical
  let T (i : ι) : Prop := 0<a i ∧ 0<b i
  have ha (i : Subtype T) : a i.val-1+1=a i.val := by have := i.property.1; omega
  have hb (i : Subtype T) : b i.val-1+1=b i.val := by have := i.property.2; omega
  have ht := chart_bezout_pos u v F G hG hg (fun i : Subtype T => affineCoords u v (P i.val))
    (hinj.comp Subtype.val_injective) (fun i=>a i.val-1) (fun i=>b i.val-1)
    (fun i=>by rw [ha]; exact affinePoint_power_low _ _ (affineH_pow (chart i.val) (hF i.val)))
    (fun i=>by rw [hb]; exact affinePoint_power_low _ _ (affineH_pow (chart i.val) (hG' i.val)))
  simp only [ha,hb] at ht
  have hz : (∑ i : {x // ¬T x},a i.val*b i.val)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.property
    simp only [T,not_and_or,not_lt,Nat.le_zero] at hi
    rcases hi with h|h <;> simp [h]
  have sp := Fintype.sum_subtype_add_sum_subtype T (fun i=>a i*b i)
  rw [hz,add_zero] at sp
  exact sp ▸ ht

#print axioms chart_bezout_pos
#print axioms ray_bezout
end Klein49.Bezout
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open Klein49.Incidence
theorem literal_bezout : SpecialBezout := by
 intro G d m hG hd hrel hm
 let P:=fun i:BlockLabel => Klein49.Fiber13.coords u (Klein49.Fiber13.pcenter i)
 exact Klein49.Bezout.ray_bezout 2 4 (d:=28) (e:=d) ⟨section28,section_hom⟩ ⟨G,hd⟩ hG hrel.symm
    P (Klein49.Fiber13.common_chart u Klein49.Field169.root_identity)
    (Klein49.Fiber13.affinePt_inj u Klein49.Field169.root_identity) weight m
    (fun i=>by dsimp only [P]; rw [←raw_section_eq]; exact (section_orders i).1)
    (fun i=>by dsimp only [P]; rw [←raw_section_eq]; exact hm i)
theorem allForms_of_irreducible (h:Irreducible section28) : AllFormsNef := literal_lower h literal_bezout
theorem waldschmidt_of_irreducible (h:Irreducible section28) :
    Klein49.Consequences.WaldschmidtIs Klein49.Consequences.K (13/2) :=
  waldschmidt_of_literal h literal_bezout
#print axioms literal_bezout
#print axioms waldschmidt_of_irreducible
end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial Klein49.Incidence
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coordinates in the pullback of a line and the 49 exceptional classes.
These are signed exceptional coefficients: the class of a strict transform
is (d,-mult), not (d,+mult). -/
abbrev Lattice := ℤ × (BlockLabel → ℤ)
def pair (A B:Lattice) : ℤ := A.1*B.1 - ∑ i,A.2 i*B.2 i
def H : Lattice := (1,fun _=>0)
def Ecurve (b:BlockLabel) : Lattice := (0,fun j=>if b=j then 1 else 0)
def Dclass : Lattice := (28,fun j=> -(weight j:ℤ))
def strictClass (d:ℕ) (F:R ℂ) : Lattice := (d,fun j=> -(ord (raw kleinRoot j) (charts j) F:ℤ))
theorem intersection_basis (i j:BlockLabel) :
    pair H H=1 ∧ pair H (Ecurve i)=0 ∧ pair (Ecurve i) (Ecurve j)=if i=j then -1 else 0 := by
  classical
  simp [pair,H,Ecurve,mul_ite,ite_mul,Finset.sum_ite_eq,eq_comm]
  split_ifs <;> norm_num
theorem D_exceptional (b:BlockLabel) : pair Dclass (Ecurve b)=weight b := by
  simp [pair,Dclass,Ecurve,mul_ite]
theorem D_proper (d:ℕ) (F:R ℂ) :
    pair Dclass (strictClass d F)= (28*d:ℕ) - (∑ i,weight i*ord (raw kleinRoot i) (charts i) F:ℕ) := by
  simp only [pair,Dclass,strictClass,neg_mul_neg,Nat.cast_mul,Nat.cast_sum, Nat.cast_ofNat]
theorem D_square : pair Dclass Dclass = 0 := by
  simp only [pair,Dclass,neg_mul_neg,←Nat.cast_mul,←Nat.cast_sum,weight_square]; norm_num
theorem D_all_exceptional_and_plane_primes (h:AllFormsNef) :
    (∀ i,0 ≤ pair Dclass (Ecurve i)) ∧ ∀ I : Ideal (R ℂ), ∀ [hI:I.IsPrime],
     I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) → I.height=1 →
     ∃ (d:ℕ) (q:R ℂ), Irreducible q ∧ q.IsHomogeneous d ∧ I=Ideal.span {q} ∧
       0 ≤ pair Dclass (strictClass d q) := by
  refine ⟨fun i=>by rw [D_exceptional]; positivity,?_⟩
  intro I _ hHom ht
  obtain ⟨d,q,irr,hom,hp⟩:=curve_has_equation I hHom ht
  exact ⟨d,q,irr,hom,hp,by rw [D_proper]; exact nef_on_every_code h (.proper d q irr hom)⟩

/-- The topological part of the classification on a blowup: every closed
irreducible set either lies in one of the finitely many closed exceptional
fibres, or is precisely the closure of its restriction off those fibres. -/
theorem exceptional_or_strictClosure {X : Type*} [TopologicalSpace X]
    {C:Set X} (hC:IsIrreducible C) (hc:IsClosed C) (E:Finset (Set X))
    (hE:∀ Z∈E,IsClosed Z) :
    (∃ Z∈E,C⊆Z) ∨ (C∩(⋃₀ (E:Set (Set X)))ᶜ).Nonempty ∧
      closure (C∩(⋃₀ (E:Set (Set X)))ᶜ)=C := by
  by_cases hh:C ⊆ ⋃₀ (E:Set (Set X))
  · exact Or.inl (isIrreducible_iff_sUnion_isClosed.mp hC E hE hh)
  · have hmeet:=Set.inter_compl_nonempty_iff.mpr hh
    have hcl:IsClosed (⋃₀ (E:Set (Set X))) := by
      rw [Set.sUnion_eq_biUnion]; exact E.finite_toSet.isClosed_biUnion hE
    exact Or.inr ⟨hmeet,le_antisymm (closure_minimal Set.inter_subset_left hc)
      (subset_closure_inter_of_isPreirreducible_of_isOpen hC.2 hcl.isOpen_compl hmeet)⟩

#print axioms D_all_exceptional_and_plane_primes
#print axioms exceptional_or_strictClosure
end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial Klein49.Incidence

def swt (F:R ℂ) := ∑ i,weight i*ord (raw kleinRoot i) (charts i) F
theorem swt_mul {F G:R ℂ} (hf:F≠0) (hg:G≠0) : swt (F*G)=swt F+swt G := by
  simp only [swt,ord_add _ _ (raw_complex_nonzero _) hf hg,Nat.mul_add,Finset.sum_add_distrib]
theorem swt_unit {F:R ℂ} (h:IsUnit F) : swt F=0 := by
  unfold swt
  apply Finset.sum_eq_zero; intro i _
  suffices hh: ord (raw kleinRoot i) (charts i) F=0 by simp [hh]
  by_contra! hz
  have hp := (mem_point_pow_ord _ _ (raw_complex_nonzero i) h.ne_zero 1).2 (by omega)
  rw [pow_one] at hp
  have hunit := h.map ((aeval (R:=ℂ) (fun j=>Polynomial.C (raw kleinRoot i j)*Polynomial.X)).toRingHom)
  exact hunit.ne_zero hp

/-- The all-forms criterion is equivalent in BOTH directions to
nonnegativity on every irreducible plane curve and every exceptional. -/
theorem allForms_iff_all_curves : AllFormsNef ↔ ∀ C:CurveCode,0≤degreeOn C := by
  constructor
  · exact nef_on_every_code
  · intro hn d m G hG hdeg hm
    have H (F:R ℂ) : ∀ j,F≠0 → F.IsHomogeneous j → swt F≤28*j := by
      induction F using WfDvdMonoid.induction_on_irreducible with
      | zero => intro j h; exact (h rfl).elim
      | unit f hu => intro j _ _; rw [swt_unit hu]; exact Nat.zero_le _
      | mul a p na hp ih =>
        intro j hn0 hd
        obtain ⟨t,ht⟩:=homogeneous_of_dvd_homogeneous hn0 hd (dvd_mul_right p a)
        obtain ⟨s,Q,hj,_,hs,hpq⟩:=homogeneous_cofactor ht hn0 hd (dvd_mul_right p a)
        have eq : a=Q := mul_left_cancel₀ hp.ne_zero hpq
        have ha := ih s na (eq.symm ▸ hs)
        have hh := hn (.proper t p hp ht)
        change 0 ≤ ((28*t:ℕ):ℤ) - (swt p:ℤ) at hh
        have hpp : swt p≤28*t := by exact_mod_cast sub_nonneg.mp hh
        rw [swt_mul hp.ne_zero na,←hj,Nat.mul_add]
        exact Nat.add_le_add hpp ha
    apply le_trans _ (H G d hG hdeg)
    apply Finset.sum_le_sum; intro i _
    apply Nat.mul_le_mul_left
    apply (mem_point_pow_ord _ _ (raw_complex_nonzero i) hG _).1
    change G ∈ pointI (raw kleinRoot i)^m i; rw [raw_coords]; exact hm i

#print axioms allForms_iff_all_curves
end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial Klein49.Incidence
attribute [local instance] MvPolynomial.gradedAlgebra
/-- Well-defined strict-transform class: any two homogeneous equations defining
the same plane prime give identical degree and every individual order. -/
theorem strictClass_independent {d e:ℕ} {F G:R ℂ} (hn:F≠0)
    (hd:F.IsHomogeneous d) (he:G.IsHomogeneous e) (h:Ideal.span {F}=Ideal.span {G}) :
    strictClass d F=strictClass e G := by
  obtain ⟨v,hv⟩:=Ideal.span_singleton_eq_span_singleton.mp h
  subst G
  have ht1:=degTag_hom hd
  have ht2:=degTag_hom he
  have A:=congrArg Polynomial.natDegree ht1
  have B:=congrArg Polynomial.natDegree ht2
  rw [Polynomial.natDegree_monomial_eq _ hn] at A
  rw [map_mul,Polynomial.natDegree_mul (degTag_ne hn) (degTag_ne v.ne_zero),
    Polynomial.natDegree_eq_zero_of_isUnit (v.isUnit.map degTag),Nat.add_zero,
    Polynomial.natDegree_monomial_eq _ (mul_ne_zero hn v.ne_zero)] at B
  have eq:d=e:= A.symm.trans B
  rw [eq]
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  have hi:ord (raw kleinRoot i) (charts i) (v:R ℂ)=0 := by
    by_contra! hz
    have hh := (mem_point_pow_ord _ _ (raw_complex_nonzero i) v.ne_zero 1).2 (by omega)
    rw [pow_one] at hh
    exact (v.isUnit.map ((aeval (R:=ℂ) (fun j=>Polynomial.C (raw kleinRoot i j)*Polynomial.X)).toRingHom)).ne_zero hh
  simp [strictClass,ord_add _ _ (raw_complex_nonzero i) hn v.ne_zero,hi]

/-- Points of the parameter space for prime divisors: every exceptional curve or any
actual height-one homogeneous plane prime, independent of equation choice. -/
inductive PrimeCurve
 | exceptional (i:BlockLabel)
 | strict (I:Ideal (R ℂ)) (hp:I.IsPrime)
     (hh:I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ)) (ht:I.height=1)

def primeClass : PrimeCurve → Lattice
 | .exceptional i => Ecurve i
 | .strict I hp hh ht =>
   letI := hp
   let ex:=curve_has_equation I hh ht
   strictClass ex.choose ex.choose_spec.choose

theorem primeClass_nonneg (h:AllFormsNef) (C:PrimeCurve) : 0 ≤ pair Dclass (primeClass C) := by
 cases C with
 | exceptional i => change 0 ≤ pair Dclass (Ecurve i); rw [D_exceptional]; positivity
 | strict I hp hh ht =>
   letI := hp
   let ex:=curve_has_equation I hh ht
   change 0≤pair Dclass (strictClass ex.choose ex.choose_spec.choose)
   rw [D_proper]
   exact nef_on_every_code h (.proper _ _ ex.choose_spec.choose_spec.1 ex.choose_spec.choose_spec.2.1)

#print axioms strictClass_independent
#print axioms primeClass_nonneg
end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial
variable {K : Type*} [Field K]
/-- In the two exceptional charts the order-n coefficient polynomials are
coefficient reversals of length n+1: t^n times evaluating at reciprocal
direction is exactly the transition on the overlapping projective line. -/
theorem exceptional_coeff_glue (F:R K) (n j:ℕ) (hj:j≤n) :
    blowCoeff (blow false F) n j=blowCoeff (blow true F) n (n-j) := by
  rw [blowCoeff_sum,blowCoeff_sum]; apply Finset.sum_congr rfl
  intro a _
  simp only [bcoord,Bool.false_eq_true,if_false,if_true]
  by_cases hh:a 0+a 1=n
  · simp only [hh,true_and]; have hab:a 1=j ↔ a 0=n-j := by omega
    simp only [hab]
  · simp [hh]
theorem exceptional_coeff_zero_high (sw:Bool) (F:R K) (n j:ℕ) (hj:n<j) :
    blowCoeff (blow sw F) n j=0 := by
  rw [blowCoeff_sum]; apply Finset.sum_eq_zero
  intro a _; apply if_neg
  rintro ⟨h,hc⟩; cases sw <;> simp only [bcoord,Bool.false_eq_true,if_false,if_true] at hc <;> omega
/-- Removing the exact exceptional factor in both charts leaves nonzero
residual equations, whose restrictions glue with the correct degree m. -/
theorem strict_chart_overlap (p:Fin 3→K) (c:Fin 3≃Fin 3) (hp:p (c 2)≠0)
    {F:R K} (hn:F≠0) {d:ℕ} (hd:F.IsHomogeneous d) :
    let m:=ord p c F
    ∃ B0 B1:Polynomial (Polynomial K),
      blow false (up p c F)=Polynomial.X^m*B0 ∧ blow true (up p c F)=Polynomial.X^m*B1 ∧
      B0.coeff 0 ≠ 0 ∧ B1.coeff 0 ≠ 0 ∧ ∀ j≤m,(B0.coeff 0).coeff j=(B1.coeff 0).coeff (m-j) := by
  dsimp only
  let m:=ord p c F
  obtain ⟨B0,h0,n0⟩:=strict_chart false p c hp hn hd
  obtain ⟨B1,h1,n1⟩:=strict_chart true p c hp hn hd
  refine ⟨B0,B1,h0,h1,n0,n1,?_⟩
  intro j hj
  have hh:=exceptional_coeff_glue (up p c F) m j hj
  unfold blowCoeff at hh
  rw [h0,h1] at hh
  simpa only [m,Polynomial.coeff_X_pow_mul',le_refl,if_true,Nat.sub_self] using hh
#print axioms strict_chart_overlap
end Klein49.Nef.JetTransfer
end
end

section
noncomputable section
namespace Klein49.F13
open Polynomial
open scoped Polynomial
/-- If a divisor of an irreducible polynomial after base extension reaches
the smallest degree allowed by the tower law, that divisor is irreducible.
No separability, Galois or factorization assumption on the extension. -/
theorem irreducible_tower_divisor {k K : Type*} [Field k] [Field K]
    [Algebra k K] [FiniteDimensional k K] {f : k[X]} {g : K[X]}
    (hf : Irreducible f) (hm : f.Monic) (hg : 0 < g.natDegree)
    (hd : g ∣ f.map (algebraMap k K))
    (hdeg : f.natDegree = Module.finrank k K * g.natDegree) :
    Irreducible g := by
  obtain ⟨p, hp, hpg⟩ := exists_irreducible_of_natDegree_pos hg
  haveI : Fact (Irreducible p) := ⟨hp⟩
  letI := (AdjoinRoot.powerBasis hp.ne_zero).finite
  letI : FiniteDimensional k (AdjoinRoot p) := FiniteDimensional.trans k K (AdjoinRoot p)
  have hroot : aeval (AdjoinRoot.root p) f = 0 := by
    rw [← aeval_map_algebraMap K]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (hpg.trans hd) (AdjoinRoot.eval₂_root p)
  have heq : f = minpoly k (AdjoinRoot.root p) :=
    minpoly.eq_of_irreducible_of_monic hf hroot hm
  have le : f.natDegree ≤ Module.finrank k (AdjoinRoot p) := by
    rw [heq]; exact minpoly.natDegree_le _
  rw [← Module.finrank_mul_finrank k K (AdjoinRoot p),
    (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg] at le
  exact (associated_of_dvd_of_natDegree_le hpg (ne_zero_of_natDegree_gt hg)
    (Nat.le_of_mul_le_mul_left le (Module.finrank_pos : 0 < Module.finrank k K))).irreducible hp
#print axioms irreducible_tower_divisor
end Klein49.F13
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace Klein49.F13
open scoped Polynomial
open Polynomial
open Klein49.Fiber13 (Term terms k₀)
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
abbrev V := List k₀
def vadd : V → V → V
  | [],p => p
  | p,[] => p
  | a::p,b::q => (a+b)::vadd p q
def vsc (a : k₀) (p : V) : V := p.map (a*·)
def vhalf (p : V) : V := 0::p
def vmul : V → V → V
  | [],_ => []
  | a::p,q => vadd (vsc a q) (vhalf (vmul p q))
def vpow (p : V) : Nat → V | 0 => [1] | n+1 => vmul p (vpow p n)
def vline (t : Term) := vmul (vpow [0,1] t.j) (vpow [4,2] t.k)
def restrictPart (z : Term → k₀) (ts : List Term) : V :=
  ts.foldr (fun t acc => vadd (vsc (z t) (vline t)) acc) []
def normVec (a b : V) := vadd (vmul a a) (vadd (vsc (-1) (vmul a b)) (vsc 2 (vmul b b)))
/-- The extra constant zeros introduced by our structural multiplication are harmless.
We normalize only for comparing literal coefficient tables. -/
def trim (a : V) := (a.reverse.dropWhile (· == 0)).reverse
noncomputable def valV : V → k₀[X]
  | [] => 0
  | a::t => C a + X*valV t
theorem val_add (a b : V) : valV (vadd a b) = valV a + valV b := by
  induction a generalizing b with
  | nil => simp [vadd,valV]
  | cons a t ih => cases b <;> simp [vadd,valV,ih] <;> ring
theorem val_sc (a : k₀) (b : V) : valV (vsc a b) = C a * valV b := by
  induction b with
  | nil => simp [vsc,valV]
  | cons b t ih => change C (a*b)+X*valV (vsc a t)=C a*(C b+X*valV t)
                   rw [ih,map_mul];ring
theorem val_mul (a b : V) : valV (vmul a b) = valV a * valV b := by
  induction a with
  | nil => simp [vmul,valV]
  | cons a t ih => rw [vmul,val_add,val_sc];simp [vhalf,valV,ih];ring
theorem val_pow (a : V) (n : ℕ) : valV (vpow a n) = valV a ^ n := by
  induction n with
  | zero => simp [vpow,valV]
  | succ n ih => rw [vpow,val_mul,ih,pow_succ];ring
theorem val_line (t : Term) : valV (vline t) = X^t.j * (2*X+4)^t.k := by
  simp [vline,val_mul,val_pow,valV, map_ofNat]; ring
theorem val_restrict (z : Term → k₀) (ts : List Term) :
    valV (restrictPart z ts) =
      ts.foldr (fun t a => C (z t)*X^t.j*(2*X+4)^t.k + a) 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change valV (vadd (vsc (z t) (vline t)) (restrictPart z ts)) = _
    rw [val_add,val_sc,val_line,ih];simp;ring
theorem val_norm (a b : V) :
    valV (normVec a b) = valV a ^ 2 - valV a * valV b + 2 * valV b ^ 2 := by
  simp [normVec,val_add,val_mul,val_sc, map_ofNat]; ring
def coeffA : V := [5, 2, 7, 10, 4, 1, 9, 9, 8, 12, 6, 6, 9, 1, 7, 9, 1, 1, 2, 3, 9, 6, 12, 4, 6, 4, 11, 8, 6]
def coeffB : V := [6, 12, 4, 5, 2, 6, 3, 2, 1, 9, 2, 12, 0, 4, 7, 9, 10, 4, 12, 1, 11, 6, 6, 10, 7, 1, 9, 12, 1]
def coeffraw : V := [2, 2, 8, 3, 10, 11, 12, 11, 6, 10, 3, 7, 8, 6, 7, 2, 2, 6, 3, 2, 11, 12, 10, 2, 0, 11, 9, 1, 1, 3, 10, 4, 7, 4, 9, 5, 0, 3, 10, 8, 8, 4, 8, 11, 6, 10, 7, 6, 0, 10, 10, 2, 6, 4, 8, 12, 6]
def coeffmonic : V := [9, 9, 10, 7, 6, 4, 2, 4, 1, 6, 7, 12, 10, 1, 12, 9, 9, 1, 7, 9, 4, 2, 6, 9, 0, 4, 8, 11, 11, 7, 6, 5, 12, 5, 8, 3, 0, 7, 6, 10, 10, 5, 10, 4, 1, 6, 12, 1, 0, 6, 6, 9, 1, 5, 10, 2, 1]
theorem table_A : restrictPart (fun t => t.c.a) terms = coeffA := by decide
theorem table_B : restrictPart (fun t => t.c.b) terms = coeffB := by decide
theorem table_N : normVec coeffA coeffB = coeffraw := by decide
theorem table_M : vsc 11 coeffraw = coeffmonic := by decide
#print axioms table_A
#print axioms table_B
#print axioms table_N
#print axioms table_M
end Klein49.F13
end

section
noncomputable section
namespace Klein49.F13
open scoped Polynomial
open Polynomial
open Klein49.Fiber13 (Pa Term terms k₀ castF ev planeForm termMv exOf)
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
variable {K : Type*} [Field K] [CharP K 13]
def lineHom : MvPolynomial (Fin 3) K →ₐ[K] K[X] :=
  MvPolynomial.aeval (![1,X,2*X+4] : Fin 3 → K[X])
theorem line_term (u : K) (t : Term) :
    lineHom (termMv u t) = C (ev u t.c) * X^t.j * (2*X+4)^t.k := by
  rw [termMv,Klein49.Nef.JetTransfer.factorMono]
  simp [lineHom,exOf,Klein49.Consequences.exps,Polynomial.algebraMap_eq,
    MvPolynomial.aeval_X,MvPolynomial.aeval_C]
theorem line_sum (u : K) (ts : List Term) :
    lineHom (planeForm u ts) =
      (valV (restrictPart (fun t => t.c.a) ts)).map castF +
      C u * (valV (restrictPart (fun t => t.c.b) ts)).map castF := by
  induction ts with
  | nil => simp [planeForm,restrictPart,valV]
  | cons t ts ih =>
    change lineHom (termMv u t + planeForm u ts) = _
    rw [map_add,line_term,ih,val_restrict,val_restrict,val_restrict,val_restrict]
    simp only [List.foldr_cons,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,Polynomial.map_ofNat,map_add,map_mul,map_pow,map_ofNat,ev]
    ring
theorem literal_line (u : K) :
    lineHom (planeForm u terms) =
    (valV coeffA).map castF + C u * (valV coeffB).map castF := by
  rw [line_sum,table_A,table_B]
theorem literal_norm_dvd (u : K) (hu : u^2+u+2=0) :
    lineHom (planeForm u terms) ∣ (valV coeffmonic).map castF := by
  let A := (valV coeffA).map (castF (F:=K)); let B := (valV coeffB).map (castF (F:=K))
  have hue : (C u : K[X])^2 + C u + 2 = 0 := by
    simpa only [map_add,map_pow,map_ofNat,map_zero] using congrArg (C : K →+* K[X]) hu
  refine ⟨11*(A + (-1-C u)*B), ?_⟩
  rw [literal_line,←table_M,val_sc,←table_N,val_norm]
  simp only [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_ofNat,map_ofNat]
  change 11*(A^2-A*B+2*B^2) = (A+C u*B)*(11*(A+(-1-C u)*B))
  linear_combination 11*B^2*hue
#print axioms literal_line
#print axioms literal_norm_dvd
end Klein49.F13
end
end

section
noncomputable section
namespace Klein49.F13
open scoped Polynomial
open Polynomial
open Klein49.Fiber13 (Pa Term terms k₀ castF ev planeForm)
open Klein49.Field169 (K u)
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
def atV : V → ℕ → k₀
  | [],_ => 0
  | a::_,0 => a
  | _::t,n+1 => atV t n
theorem val_coeff (v : V) (n : ℕ) : (valV v).coeff n = atV v n := by
  induction v generalizing n with
  | nil => simp [atV,valV]
  | cons a t ih => cases n <;> simp [atV,valV,coeff_X_mul,ih]
theorem atV_oob (v : V) {n : ℕ} (h : v.length ≤ n) : atV v n = 0 := by
  induction v generalizing n with
  | nil => rfl
  | cons x v ih =>
    cases n with
    | zero => simp at h
    | succ n => exact ih (by simpa using h)
theorem val_bound (v : V) (d : ℕ) (h : v.length≤d+1) : (valV v).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn
  rw [val_coeff,atV_oob _ (by omega)]
theorem norm_degree : (valV coeffmonic).natDegree=56 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (val_bound _ _ (by decide))
  rw [val_coeff]; decide
theorem norm_monic : (valV coeffmonic).Monic := by
  change (valV coeffmonic).coeff (valV coeffmonic).natDegree = 1
  rw [norm_degree,val_coeff]; decide
theorem r_degree : (lineHom (planeForm u terms)).natDegree=28 := by
  rw [literal_line]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr; intro n hn
    simp only [Polynomial.coeff_add,coeff_map,coeff_C_mul,val_coeff]
    rw [atV_oob _ (by change 29 ≤ n; omega),atV_oob _ (by change 29 ≤ n; omega)]
    simp
  · simp only [Polynomial.coeff_add,coeff_map,coeff_C_mul,val_coeff]
    have ha : atV coeffA 28=6 := by decide
    have hb : atV coeffB 28=1 := by decide
    rw [ha,hb,map_one,map_ofNat,mul_one]
    intro hh
    have hu : u = castF (-6 : k₀) := by
      rw [map_neg,map_ofNat]; linear_combination hh
    have he := Klein49.Field169.root_identity
    rw [hu, ← map_pow, ← map_add, ← map_ofNat (castF (F:=K)) 2, ← map_add,
      ← map_zero (castF (F:=K))] at he
    exact Klein49.Fiber13.no_fp_root _ ((castF (F:=K)).injective he)
theorem literal_quad_line_irreducible (hn : Irreducible (valV coeffmonic)) :
    Irreducible (lineHom (planeForm u terms)) := by
  letI : FiniteDimensional k₀ K := (AdjoinRoot.powerBasis Klein49.Field169.q_irr.ne_zero).finite
  apply irreducible_tower_divisor hn norm_monic
  · rw [r_degree]; decide
  · convert literal_norm_dvd u Klein49.Field169.root_identity using 2
    exact Subsingleton.elim _ _
  · rw [Klein49.Field169.dimension,r_degree,norm_degree]
#print axioms literal_quad_line_irreducible
end Klein49.F13
end
end

section
namespace Klein49.F13
open scoped Polynomial
open Polynomial
open Klein49.Fiber13 (k₀)
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
noncomputable abbrev f13 := valV coeffmonic
abbrev Q13 := AdjoinRoot f13
noncomputable def z : Q13 := AdjoinRoot.root f13
noncomputable def cls (v : V) : Q13 := AdjoinRoot.mk f13 (valV v)
def padN (p : V) (n : ℕ) := p ++ List.replicate n 0
def eqV (a b : V) : Bool := padN a (b.length-a.length) == padN b (a.length-b.length)
theorem val_padN (p : V) (n : ℕ) : valV (padN p n) = valV p := by
  induction p with
  | nil => induction n with
           | zero => rfl
           | succ n ih =>
             change valV (0 :: List.replicate n 0) = 0
             change valV (List.replicate n 0) = 0 at ih
             simp [valV,ih]
  | cons a t ih => change C a + X*valV (padN t n) = C a+X*valV t; rw [ih]
theorem equal_val {a b : V} (h : eqV a b = true) : valV a = valV b := by
  have he := eq_of_beq (show padN a _ == padN b _ from h)
  simpa only [val_padN] using congrArg valV he
theorem mulCert (a b q r : V) (h : eqV (vmul a b) (vadd r (vmul q coeffmonic))) :
    cls a * cls b = cls r := by
  have he:=congrArg (AdjoinRoot.mk f13) (equal_val h)
  simpa only [val_mul,val_add,map_add,map_mul,show valV coeffmonic=f13 from rfl,
    AdjoinRoot.mk_self,mul_zero,add_zero,cls] using he
theorem oneCls : cls [1]=1 := by simp [cls,valV]
theorem xCls : cls [0,1]=z := by simp [cls,valV,z,AdjoinRoot.mk_X]
theorem subX (a b : V) (h : eqV (vadd b [0,1]) a) : cls a-z = cls b := by
  have he:=congrArg (AdjoinRoot.mk f13) (equal_val h)
  simp only [val_add,map_add] at he
  change cls b+cls [0,1] = cls a at he
  rw [xCls] at he; exact sub_eq_of_eq_add he.symm
theorem irred_of_units (h : ∀j:ℕ, 1≤j → j≤28 → IsUnit (z^(13^j)-z)) :
    Irreducible f13 := by
  have hdeg := norm_degree
  have ih : f13≠1 := fun hh => by
    change f13.natDegree=56 at hdeg
    rw [hh,natDegree_one] at hdeg; contradiction
  apply (norm_monic.irreducible_iff_lt_natDegree_lt ih).mpr
  intro g gm gd hg
  rw [Finset.mem_Ioc, norm_degree] at gd
  obtain ⟨p,hp,hpg⟩:=exists_irreducible_of_natDegree_pos gd.1
  have pf := hpg.trans hg
  have hbound : p.natDegree ≤ 28 := (natDegree_le_of_dvd hpg gm.ne_zero).trans gd.2
  haveI : Fact (Irreducible p) := ⟨hp⟩
  letI := (AdjoinRoot.powerBasis hp.ne_zero).finite
  letI : Fintype (AdjoinRoot p) :=
    Fintype.ofEquiv (Fin p.natDegree → k₀) (AdjoinRoot.powerBasis hp.ne_zero).basis.equivFun.symm.toEquiv
  have hcard : Fintype.card (AdjoinRoot p)=13^p.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=k₀),ZMod.card,(AdjoinRoot.powerBasis hp.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim]
  have hi := (h _ hp.natDegree_pos hbound).map (AdjoinRoot.algHomOfDvd k₀ _ _ pf)
  change IsUnit ((AdjoinRoot.algHomOfDvd k₀ _ _ pf) (AdjoinRoot.root f13 ^ (13^p.natDegree) - AdjoinRoot.root f13)) at hi
  rw [map_sub,map_pow,AdjoinRoot.algHomOfDvd_root,←hcard,FiniteField.pow_card,sub_self] at hi
  exact not_isUnit_zero hi
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s1 : V := [0,0,1]
theorem ms1 : cls [0,1] * cls [0,1] = cls s1 :=
  mulCert [0,1] [0,1] [] s1 (by decide)
def t1 : V := [0,0,0,0,1]
theorem mt1 : cls s1 * cls s1 = cls t1 :=
  mulCert s1 s1 [] t1 (by decide)
def v1 : V := [0,0,0,0,0,0,0,0,1]
theorem mv1 : cls t1 * cls t1 = cls v1 :=
  mulCert t1 t1 [] v1 (by decide)
def w1 : V := [0,0,0,0,0,0,0,0,0,0,0,0,1]
theorem mw1 : cls v1 * cls t1 = cls w1 :=
  mulCert v1 t1 [] w1 (by decide)
def r1 : V := [0,0,0,0,0,0,0,0,0,0,0,0,0,1]
theorem mr1 : cls w1 * cls [0,1] = cls r1 :=
  mulCert w1 [0,1] [] r1 (by decide)
theorem prev1 : z ^ (13^1) = cls r1 := by
  calc z ^ (13^1) = (z ^ (13^0))^13 := by rw [←pow_mul]; rfl
       _ = (cls [0,1])^13 := by rw [(by simpa using xCls.symm : z^(13^0)=cls [0,1])]
       _ = (cls [0,1])^8 * (cls [0,1])^4 * cls [0,1] := by ring
       _ = cls r1 := by
         have a2 : (cls [0,1])^2=cls s1 := by simpa [pow_two] using ms1
         have a4 : (cls [0,1])^4=cls t1 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt1]
         have a8 : (cls [0,1])^8=cls v1 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv1]
         rw [a8,a4,mw1,mr1]
def b1 : V := [0,12,0,0,0,0,0,0,0,0,0,0,0,1]
def inv1 : V := [11,2,2,8,1,3,12,7,1,2,6,0,10,7,9,12,12,8,4,5,4,9,12,6,9,2,3,5,0,4,3,12,5,8,12,9,12,2,0,9,12,7,3,0,8,7,12,3,6,7,11,5,10,6,12,2]
theorem unit1 : IsUnit (z^(13^1)-z) := by
  rw [prev1,subX r1 b1 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv1)
  exact (mulCert b1 inv1 [10,9,10,11,11,9,9,2,4,6,9,8,2] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s2 : V := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
theorem ms2 : cls r1 * cls r1 = cls s2 :=
  mulCert r1 r1 [] s2 (by decide)
def t2 : V := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
theorem mt2 : cls s2 * cls s2 = cls t2 :=
  mulCert s2 s2 [] t2 (by decide)
def v2 : V := [6,9,4,11,1,12,9,4,12,3,6,12,6,3,12,4,10,5,1,12,1,8,8,4,3,5,3,1,4,9,10,0,3,9,9,4,2,1,0,3,1,11,8,7,3,12,7,6,9,5,10,5,12,11,12,8]
theorem mv2 : cls t2 * cls t2 = cls v2 :=
  mulCert t2 t2 [8,4,4,0,0,11,2,8,11,11,2,10,10,8,0,7,10,1,2,4,12,10,0,8,11,8,10,2,0,5,8,9,12,8,12,7,7,5,0,5,3,9,1,9,2,1,7,11,1] v2 (by decide)
def w2 : V := [12,3,1,11,6,9,7,5,10,0,5,11,12,7,3,1,4,9,7,0,7,5,4,7,9,12,11,2,0,5,7,2,4,5,12,10,11,1,3,3,11,3,7,6,0,1,11,3,5,10,5,1,3,10,12,8]
theorem mw2 : cls v2 * cls t2 = cls w2 :=
  mulCert v2 t2 [3,1,10,7,3,3,10,2,10,9,11,2,11,6,12,0,2,6,1,10,6,6,5,3,12,5,8,3,2,0,1,9,1,0,12,4,0,5,9,3,10,4,3,8,8,1,9,8,4,4,9,8] w2 (by decide)
def r2 : V := [3,10,4,1,8,7,11,12,10,1,4,1,2,1,5,5,8,8,12,11,8,7,0,1,10,12,1,6,8,11,11,6,2,11,8,9,1,0,12,11,5,2,2,9,4,12,12,0,0,12,9,7,6,10,4,12]
theorem mr2 : cls w2 * cls r1 = cls r2 :=
  mulCert w2 r1 [4,5,6,4,5,6,3,0,2,10,3,9,8] r2 (by decide)
theorem prev2 : z ^ (13^2) = cls r2 := by
  calc z ^ (13^2) = (z ^ (13^1))^13 := by rw [←pow_mul]; rfl
       _ = (cls r1)^13 := by rw [prev1]
       _ = (cls r1)^8 * (cls r1)^4 * cls r1 := by ring
       _ = cls r2 := by
         have a2 : (cls r1)^2=cls s2 := by simpa [pow_two] using ms2
         have a4 : (cls r1)^4=cls t2 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt2]
         have a8 : (cls r1)^8=cls v2 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv2]
         rw [a8,a4,mw2,mr2]
def b2 : V := [3,9,4,1,8,7,11,12,10,1,4,1,2,1,5,5,8,8,12,11,8,7,0,1,10,12,1,6,8,11,11,6,2,11,8,9,1,0,12,11,5,2,2,9,4,12,12,0,0,12,9,7,6,10,4,12]
def inv2 : V := [2,5,12,7,4,6,6,7,3,12,11,5,7,8,2,4,6,7,2,11,4,5,3,8,5,11,2,6,10,9,3,1,6,12,10,2,0,10,3,9,6,5,3,9,12,0,7,9,2,11,7,2,5,11,4,7]
theorem unit2 : IsUnit (z^(13^2)-z) := by
  rw [prev2,subX r2 b2 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv2)
  exact (mulCert b2 inv2 [2,6,6,4,8,6,1,10,11,2,0,3,8,7,7,0,2,10,6,8,10,9,7,5,10,1,0,3,11,9,5,11,0,0,12,8,5,6,0,4,5,1,7,2,9,10,11,12,6,11,0,2,4,12,6] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s3 : V := [6,8,9,9,7,6,7,6,3,5,6,12,8,1,2,5,2,11,4,8,11,10,11,11,10,5,9,0,5,11,2,8,8,5,6,5,0,9,10,10,0,1,11,0,9,6,7,1,3,4,5,3,11,6,3,5]
theorem ms3 : cls r2 * cls r2 = cls s3 :=
  mulCert r2 r2 [9,4,6,7,6,12,9,2,3,10,7,6,5,4,1,12,0,5,8,4,0,8,10,1,7,9,0,10,9,6,1,0,1,2,6,9,12,1,2,6,6,10,3,5,7,0,0,5,3,4,3,8,6,3,1] s3 (by decide)
def t3 : V := [10,4,8,11,10,1,8,11,3,7,3,3,8,2,6,6,11,7,3,5,4,12,8,4,1,7,9,1,1,3,2,6,7,7,11,8,10,7,8,8,9,6,4,1,2,9,4,10,10,7,5,4,1,3,12,11]
theorem mt3 : cls s3 * cls s3 = cls t3 :=
  mulCert s3 s3 [0,3,8,1,8,8,12,6,7,12,4,10,12,6,10,0,3,8,3,12,3,11,6,5,0,8,0,3,8,0,1,9,2,12,12,5,2,5,2,4,0,12,1,5,2,10,2,8,4,12,0,9,2,6,12] t3 (by decide)
def v3 : V := [10,2,4,7,1,6,12,3,1,5,12,8,3,8,6,2,11,10,0,1,9,6,10,7,7,8,7,5,5,7,6,6,3,11,9,1,8,11,12,7,0,7,1,11,12,6,11,4,3,7,4,10,1,8,3,3]
theorem mv3 : cls t3 * cls t3 = cls v3 :=
  mulCert t3 t3 [10,3,5,6,4,9,12,8,4,4,11,9,1,10,11,10,1,0,10,12,3,1,5,6,9,1,12,1,5,4,9,4,11,0,3,9,0,2,4,2,2,8,8,2,3,8,12,2,2,11,11,5,9,9,4] v3 (by decide)
def w3 : V := [12,2,7,5,11,7,4,9,9,7,4,7,8,8,1,4,12,9,0,2,2,2,11,0,6,0,4,10,3,11,7,0,4,8,10,2,12,12,0,11,2,5,0,3,1,1,7,3,2,2,6,9,3,12,7,6]
theorem mw3 : cls v3 * cls t3 = cls w3 :=
  mulCert v3 t3 [4,1,8,5,10,11,3,6,7,5,0,6,11,8,1,6,2,4,12,5,3,0,1,5,5,6,9,12,12,11,10,9,11,7,1,0,4,12,7,4,9,4,9,6,6,12,5,3,10,7,1,5,5,3,7] w3 (by decide)
def r3 : V := [2,4,0,1,9,3,1,1,2,3,6,12,4,10,5,12,7,4,8,9,11,7,12,12,12,3,11,11,12,10,4,2,1,1,7,8,3,8,10,0,1,1,5,1,4,2,7,8,8,9,2,10,7,12,3,12]
theorem mr3 : cls w3 * cls r2 = cls r3 :=
  mulCert w3 r2 [11,4,11,2,12,11,11,7,10,1,0,11,0,1,11,5,10,8,7,11,4,0,7,0,6,2,3,0,3,9,10,6,10,3,1,11,7,12,12,8,10,6,6,9,0,9,1,5,10,11,0,8,0,3,7] r3 (by decide)
theorem prev3 : z ^ (13^3) = cls r3 := by
  calc z ^ (13^3) = (z ^ (13^2))^13 := by rw [←pow_mul]; rfl
       _ = (cls r2)^13 := by rw [prev2]
       _ = (cls r2)^8 * (cls r2)^4 * cls r2 := by ring
       _ = cls r3 := by
         have a2 : (cls r2)^2=cls s3 := by simpa [pow_two] using ms3
         have a4 : (cls r2)^4=cls t3 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt3]
         have a8 : (cls r2)^8=cls v3 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv3]
         rw [a8,a4,mw3,mr3]
def b3 : V := [2,3,0,1,9,3,1,1,2,3,6,12,4,10,5,12,7,4,8,9,11,7,12,12,12,3,11,11,12,10,4,2,1,1,7,8,3,8,10,0,1,1,5,1,4,2,7,8,8,9,2,10,7,12,3,12]
def inv3 : V := [1,0,8,7,10,0,6,6,2,12,9,3,4,1,6,10,5,10,3,1,7,0,4,12,6,3,5,0,9,8,9,7,10,8,3,10,10,7,0,5,0,12,12,11,0,3,5,5,1,10,4,0,11,9,9]
theorem unit3 : IsUnit (z^(13^3)-z) := by
  rw [prev3,subX r3 b3 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv3)
  exact (mulCert b3 inv3 [3,6,4,0,6,6,6,4,10,8,6,7,4,4,5,2,3,10,7,12,5,1,2,7,0,4,9,5,12,5,3,9,7,0,4,9,2,12,2,3,2,0,2,6,3,3,5,1,1,0,8,12,10,4] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s4 : V := [0,8,1,1,1,8,7,12,8,7,2,9,2,2,1,9,11,0,3,2,2,11,3,3,8,2,6,3,8,1,8,6,9,1,10,0,2,9,11,0,3,8,12,3,11,12,2,4,11,12,5,8,8,9,9,12]
theorem ms4 : cls r3 * cls r3 = cls s4 :=
  mulCert r3 r3 [12,12,11,10,10,3,10,9,4,0,7,1,5,12,0,0,0,9,0,10,1,0,12,7,0,3,7,4,8,0,11,8,1,3,11,6,2,4,1,1,12,8,6,11,10,3,5,0,10,7,6,8,4,5,1] s4 (by decide)
def t4 : V := [10,11,4,7,9,7,3,9,2,1,5,12,4,6,8,5,4,3,7,0,2,3,8,3,1,6,8,12,10,4,4,1,6,10,9,7,11,7,12,1,1,8,9,3,11,2,0,8,7,2,4,9,6,3,12,9]
theorem mt4 : cls s4 * cls s4 = cls t4 :=
  mulCert s4 s4 [9,10,4,2,11,6,7,5,7,7,9,5,0,7,5,6,6,4,5,12,12,7,1,10,6,0,2,9,8,1,2,4,6,12,5,12,9,2,0,12,2,6,2,6,2,3,9,9,5,8,4,12,2,6,1] t4 (by decide)
def v4 : V := [11,6,0,10,11,3,0,6,4,4,4,0,3,5,3,3,6,5,4,9,6,10,4,8,4,6,3,12,4,10,7,1,0,12,6,2,9,11,4,10,4,9,0,12,12,0,4,9,2,4,0,6,7,9,0,8]
theorem mv4 : cls t4 * cls t4 = cls v4 :=
  mulCert t4 t4 [7,11,5,3,0,7,8,4,12,3,5,7,5,11,5,9,0,6,11,8,2,4,3,2,3,10,10,4,6,0,8,11,12,12,11,3,6,8,6,6,10,0,0,7,9,5,10,7,12,12,3,12,8,2,3] v4 (by decide)
def w4 : V := [3,0,9,9,5,11,4,7,3,9,11,10,6,3,12,11,1,12,11,6,1,12,1,11,4,11,5,8,10,0,12,8,9,1,8,11,5,2,12,9,3,10,0,5,0,5,1,8,0,10,12,12,0,7,7,9]
theorem mw4 : cls v4 * cls t4 = cls w4 :=
  mulCert v4 t4 [9,1,6,0,3,2,11,12,9,2,6,6,2,0,6,7,5,5,10,12,0,8,11,9,7,6,9,6,10,3,9,6,0,10,1,4,7,6,10,12,1,6,2,10,4,2,0,4,12,12,7,12,1,4,7] w4 (by decide)
def r4 : V := [6,0,1,7,3,6,10,7,0,8,12,7,4,7,2,3,9,8,11,6,3,5,8,11,4,10,8,12,7,1,7,2,4,7,7,3,2,6,4,5,11,0,5,4,2,11,5,4,4,9,12,11,11,0,2,12]
theorem mr4 : cls w4 * cls r3 = cls r4 :=
  mulCert w4 r3 [0,10,2,4,1,1,4,11,7,11,0,9,9,5,6,1,7,11,7,3,9,11,2,2,4,11,12,11,4,4,6,8,3,3,12,1,7,11,10,0,11,11,9,3,11,0,1,4,6,8,3,3,6,12,4] r4 (by decide)
theorem prev4 : z ^ (13^4) = cls r4 := by
  calc z ^ (13^4) = (z ^ (13^3))^13 := by rw [←pow_mul]; rfl
       _ = (cls r3)^13 := by rw [prev3]
       _ = (cls r3)^8 * (cls r3)^4 * cls r3 := by ring
       _ = cls r4 := by
         have a2 : (cls r3)^2=cls s4 := by simpa [pow_two] using ms4
         have a4 : (cls r3)^4=cls t4 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt4]
         have a8 : (cls r3)^8=cls v4 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv4]
         rw [a8,a4,mw4,mr4]
def b4 : V := [6,12,1,7,3,6,10,7,0,8,12,7,4,7,2,3,9,8,11,6,3,5,8,11,4,10,8,12,7,1,7,2,4,7,7,3,2,6,4,5,11,0,5,4,2,11,5,4,4,9,12,11,11,0,2,12]
def inv4 : V := [8,11,5,4,0,4,10,9,0,10,2,0,4,2,0,10,3,8,5,1,12,11,0,7,9,10,1,0,6,2,2,5,3,12,10,7,4,10,8,10,9,12,7,5,2,2,4,0,11,5,9,7,2,8,5,1]
theorem unit4 : IsUnit (z^(13^4)-z) := by
  rw [prev4,subX r4 b4 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv4)
  exact (mulCert b4 inv4 [11,7,4,8,2,4,8,11,10,3,11,5,10,11,4,10,11,7,11,6,12,3,2,0,2,10,5,1,3,3,4,5,11,11,5,4,5,8,1,12,1,9,4,10,2,12,8,6,2,1,9,12,1,12,12] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s5 : V := [1,4,2,4,1,10,9,6,1,1,3,10,12,7,7,12,0,10,7,4,5,3,11,12,6,0,9,0,1,12,8,9,10,10,1,0,12,4,4,1,9,8,2,8,6,7,4,2,1,9,8,10,10,11,1,6]
theorem ms5 : cls r4 * cls r4 = cls s5 :=
  mulCert r4 r4 [1,0,0,11,1,2,8,6,12,12,11,5,7,8,10,5,4,10,3,5,9,10,7,0,2,10,3,1,8,2,2,5,5,5,0,0,9,12,1,1,10,9,4,4,3,5,6,10,8,9,1,8,6,7,1] s5 (by decide)
def t5 : V := [12,12,7,3,9,7,10,0,2,10,11,5,6,2,8,10,5,11,1,4,10,1,9,8,0,8,9,10,2,6,10,2,2,3,8,12,2,6,3,3,10,7,11,11,9,3,2,7,5,12,11,10,5,10,8,3]
theorem mt5 : cls s5 * cls s5 = cls t5 :=
  mulCert s5 s5 [6,8,7,2,2,11,5,0,2,12,2,10,7,0,6,3,0,2,5,2,8,4,9,5,4,6,12,12,10,10,2,12,12,5,5,1,6,5,8,12,1,12,1,11,7,2,0,9,6,2,4,9,10,5,10] t5 (by decide)
def v5 : V := [5,3,10,0,12,3,5,9,9,1,10,3,1,0,12,6,0,8,12,4,2,9,1,0,3,2,8,4,5,3,11,7,5,2,1,6,4,6,0,4,10,11,4,9,9,8,1,7,8,5,0,7,6,6,3]
theorem mv5 : cls t5 * cls t5 = cls v5 :=
  mulCert t5 t5 [1,9,9,4,0,6,0,8,0,10,3,6,9,0,12,7,4,9,0,2,7,5,12,7,10,0,12,1,9,3,1,5,4,7,5,6,9,3,3,1,12,12,1,8,9,12,9,12,1,8,1,1,0,4,9] v5 (by decide)
def w5 : V := [6,6,4,7,4,6,10,3,10,9,5,8,5,1,10,8,12,12,12,11,7,8,2,10,3,10,9,4,10,9,8,3,7,3,5,1,4,2,2,10,8,11,4,4,4,3,4,7,1,8,4,8,0,11,3]
theorem mw5 : cls v5 * cls t5 = cls w5 :=
  mulCert v5 t5 [6,4,0,6,9,10,9,4,9,7,11,5,12,4,9,6,11,6,2,8,10,2,4,10,3,1,8,11,1,8,3,6,7,11,3,12,8,2,7,12,6,4,2,2,8,10,0,6,7,9,8,10,11,9] w5 (by decide)
def r5 : V := [3,12,11,4,9,10,6,3,1,1,2,0,6,7,7,12,9,2,1,8,11,7,10,12,11,10,4,8,11,9,0,4,6,11,1,8,0,12,2,4,11,4,4,5,12,9,12,6,2,5,2,2,3,2,3,4]
theorem mr5 : cls w5 * cls r4 = cls r5 :=
  mulCert w5 r4 [8,12,0,3,7,1,10,10,2,0,0,10,7,9,5,4,7,10,8,0,12,8,9,5,8,11,11,7,6,5,12,2,3,1,3,0,12,11,11,10,5,11,0,8,10,7,12,0,11,12,8,11,1,10] r5 (by decide)
theorem prev5 : z ^ (13^5) = cls r5 := by
  calc z ^ (13^5) = (z ^ (13^4))^13 := by rw [←pow_mul]; rfl
       _ = (cls r4)^13 := by rw [prev4]
       _ = (cls r4)^8 * (cls r4)^4 * cls r4 := by ring
       _ = cls r5 := by
         have a2 : (cls r4)^2=cls s5 := by simpa [pow_two] using ms5
         have a4 : (cls r4)^4=cls t5 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt5]
         have a8 : (cls r4)^8=cls v5 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv5]
         rw [a8,a4,mw5,mr5]
def b5 : V := [3,11,11,4,9,10,6,3,1,1,2,0,6,7,7,12,9,2,1,8,11,7,10,12,11,10,4,8,11,9,0,4,6,11,1,8,0,12,2,4,11,4,4,5,12,9,12,6,2,5,2,2,3,2,3,4]
def inv5 : V := [10,6,3,6,3,2,5,0,11,10,10,3,7,11,6,5,10,0,5,8,10,2,0,7,1,10,7,11,3,4,4,4,1,4,4,12,6,1,2,0,8,1,3,5,6,3,9,5,7,3,12,11,8,6,1,7]
theorem unit5 : IsUnit (z^(13^5)-z) := by
  rw [prev5,subX r5 b5 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv5)
  exact (mulCert b5 inv5 [9,11,1,3,6,0,3,10,5,6,5,0,5,1,8,1,7,5,1,4,3,11,1,2,8,10,3,1,11,0,9,2,6,5,1,12,8,12,5,4,12,1,5,4,0,12,10,10,6,11,7,12,5,8,2] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s6 : V := [8,7,7,4,3,2,7,8,12,1,12,11,11,9,1,3,8,11,8,6,8,0,5,2,1,3,2,10,10,9,4,1,1,3,2,12,3,9,6,3,5,10,5,12,9,11,9,9,6,2,4,12,11,9,11,11]
theorem ms6 : cls r5 * cls r5 = cls s6 :=
  mulCert r5 r5 [3,10,2,6,6,5,2,0,6,4,2,3,5,9,3,7,1,8,0,11,9,5,0,12,1,8,5,7,2,10,5,4,10,12,10,4,11,3,3,3,9,7,6,5,3,0,6,9,1,4,2,1,11,5,3] s6 (by decide)
def t6 : V := [3,7,7,7,9,9,0,7,9,11,3,6,7,5,9,6,1,1,8,9,1,8,1,7,1,3,12,1,10,6,0,8,7,4,3,8,6,2,12,11,5,0,8,3,8,7,0,12,7,1,11,9,11,6]
theorem mt6 : cls s6 * cls s6 = cls t6 :=
  mulCert s6 s6 [1,2,1,6,11,12,0,0,10,5,3,7,9,6,2,1,4,0,10,4,9,1,3,7,10,9,5,4,12,10,11,12,8,6,7,7,10,9,1,12,12,12,5,10,1,5,0,6,4,6,6,5,6,0,4] t6 (by decide)
def v6 : V := [1,12,0,12,11,3,3,1,3,10,11,4,8,10,0,2,11,10,0,9,2,12,11,7,6,12,7,5,12,1,2,0,11,0,1,7,6,7,10,9,4,9,7,8,3,6,2,9,4,4,12,11,5,9,12,4]
theorem mv6 : cls t6 * cls t6 = cls v6 :=
  mulCert t6 t6 [11,1,7,12,12,0,0,7,3,1,11,6,0,2,10,4,5,9,1,7,11,0,7,1,6,10,8,5,1,9,6,9,5,7,9,6,5,7,5,9,8,0,8,4,0,5,0,0,9,8,10] v6 (by decide)
def w6 : V := [12,7,0,1,6,10,5,10,6,7,4,3,11,1,11,11,10,3,6,5,10,8,1,10,12,12,2,11,6,5,6,8,10,2,3,7,4,3,7,4,7,11,8,4,12,7,2,7,10,7,8,10,1,12,6,11]
theorem mw6 : cls v6 * cls t6 = cls w6 :=
  mulCert v6 t6 [12,5,12,3,6,2,3,3,11,0,6,4,3,1,1,0,7,8,10,12,7,12,4,3,4,12,0,8,2,2,7,6,4,5,5,0,1,12,9,0,12,2,2,3,6,3,8,11,12,10,2,3,11] w6 (by decide)
def r6 : V := [1,4,12,11,11,12,5,0,0,7,8,0,1,7,5,2,9,3,11,10,3,8,5,12,7,11,8,9,3,1,3,8,4,6,10,1,2,0,1,3,7,9,2,6,12,3,1,4,4,2,11,12,1,12,7]
theorem mr6 : cls w6 * cls r5 = cls r6 :=
  mulCert w6 r5 [1,1,9,5,8,7,0,1,10,11,0,9,11,0,9,3,1,9,3,0,5,2,4,7,8,5,12,0,11,3,12,9,2,3,0,12,11,2,10,10,5,8,5,4,1,7,8,12,9,8,9,1,9,8,5] r6 (by decide)
theorem prev6 : z ^ (13^6) = cls r6 := by
  calc z ^ (13^6) = (z ^ (13^5))^13 := by rw [←pow_mul]; rfl
       _ = (cls r5)^13 := by rw [prev5]
       _ = (cls r5)^8 * (cls r5)^4 * cls r5 := by ring
       _ = cls r6 := by
         have a2 : (cls r5)^2=cls s6 := by simpa [pow_two] using ms6
         have a4 : (cls r5)^4=cls t6 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt6]
         have a8 : (cls r5)^8=cls v6 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv6]
         rw [a8,a4,mw6,mr6]
def b6 : V := [1,3,12,11,11,12,5,0,0,7,8,0,1,7,5,2,9,3,11,10,3,8,5,12,7,11,8,9,3,1,3,8,4,6,10,1,2,0,1,3,7,9,2,6,12,3,1,4,4,2,11,12,1,12,7]
def inv6 : V := [1,2,10,1,9,0,10,4,5,5,12,0,8,2,1,4,1,3,0,2,6,11,0,12,7,8,5,5,7,8,8,0,2,3,1,3,8,8,7,11,2,1,0,10,10,5,8,5,8,0,0,7,6,3,5,10]
theorem unit6 : IsUnit (z^(13^6)-z) := by
  rw [prev6,subX r6 b6 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv6)
  exact (mulCert b6 inv6 [0,2,4,4,4,6,4,6,6,0,3,6,4,0,4,0,4,6,1,9,10,0,6,3,9,0,8,9,2,2,5,1,9,4,4,9,1,8,11,0,7,1,1,2,6,3,6,2,11,1,6,11,2,5] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s7 : V := [10,12,6,10,4,11,1,12,2,1,12,7,7,4,10,0,1,4,0,1,3,9,0,1,2,2,3,5,12,2,4,6,11,9,7,9,10,10,8,4,4,11,10,8,9,9,5,7,6,5,3,7,7,6,3,1]
theorem ms7 : cls r6 * cls r6 = cls s7 :=
  mulCert r6 r6 [12,2,0,12,12,10,11,11,5,3,9,8,3,5,3,2,5,3,5,3,2,11,1,10,2,10,11,5,11,3,2,7,9,6,3,3,2,10,12,1,6,7,5,4,0,10,11,6,1,9,9,5,10] s7 (by decide)
def t7 : V := [7,6,8,2,10,7,9,1,2,1,3,11,0,6,4,6,9,0,8,7,3,7,4,12,0,1,6,0,11,11,5,2,9,2,4,10,7,7,2,7,7,3,10,5,12,6,5,9,5,3,5,0,0,4,9,9]
theorem mt7 : cls s7 * cls s7 = cls t7 :=
  mulCert s7 s7 [6,7,9,5,1,8,12,8,3,0,7,10,6,0,9,9,3,1,11,10,4,8,10,12,5,10,10,10,12,3,5,7,4,6,2,0,2,2,6,12,12,12,3,0,2,7,0,4,12,2,4,12,3,4,1] t7 (by decide)
def v7 : V := [10,12,2,10,8,0,4,9,3,12,7,1,12,9,1,0,2,10,4,4,9,0,10,0,2,0,4,7,6,2,0,9,8,11,1,10,3,7,9,4,1,0,6,0,1,2,3,3,8,0,8,12,2,11,2,12]
theorem mv7 : cls t7 * cls t7 = cls v7 :=
  mulCert t7 t7 [0,8,1,10,10,2,3,9,7,10,5,1,12,9,12,5,0,6,9,1,1,1,11,11,9,12,0,0,1,5,1,1,10,0,3,8,4,6,4,3,0,2,0,0,9,1,4,3,4,0,6,6,6,0,3] v7 (by decide)
def w7 : V := [4,2,6,0,9,7,2,4,7,9,12,0,8,1,11,7,4,3,3,8,7,6,7,0,6,4,11,0,10,11,4,2,1,9,3,11,2,10,1,12,11,6,1,5,9,1,12,4,1,9,9,0,6,12,3,1]
theorem mw7 : cls v7 * cls t7 = cls w7 :=
  mulCert v7 t7 [3,7,6,3,6,2,2,3,2,8,6,6,12,2,9,12,9,1,8,3,2,5,2,0,7,3,5,0,12,1,7,4,4,2,8,6,5,12,8,11,5,2,6,11,10,2,5,4,9,1,0,5,6,1,4] w7 (by decide)
def r7 : V := [0,1,5,5,4,4,5,9,12,1,9,7,8,12,5,11,8,11,0,7,4,0,5,4,5,11,0,2,8,1,6,10,2,8,12,6,8,8,9,4,9,9,3,8,11,2,10,2,12,3,2,5,3,2,6,7]
theorem mr7 : cls w7 * cls r6 = cls r7 :=
  mulCert w7 r6 [12,0,6,3,4,5,10,4,4,10,9,1,4,12,0,8,4,7,6,2,6,12,1,6,4,10,4,6,12,2,10,9,7,6,6,0,6,2,1,2,9,3,6,3,8,10,2,6,5,12,2,0,6,7] r7 (by decide)
theorem prev7 : z ^ (13^7) = cls r7 := by
  calc z ^ (13^7) = (z ^ (13^6))^13 := by rw [←pow_mul]; rfl
       _ = (cls r6)^13 := by rw [prev6]
       _ = (cls r6)^8 * (cls r6)^4 * cls r6 := by ring
       _ = cls r7 := by
         have a2 : (cls r6)^2=cls s7 := by simpa [pow_two] using ms7
         have a4 : (cls r6)^4=cls t7 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt7]
         have a8 : (cls r6)^8=cls v7 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv7]
         rw [a8,a4,mw7,mr7]
def b7 : V := [0,0,5,5,4,4,5,9,12,1,9,7,8,12,5,11,8,11,0,7,4,0,5,4,5,11,0,2,8,1,6,10,2,8,12,6,8,8,9,4,9,9,3,8,11,2,10,2,12,3,2,5,3,2,6,7]
def inv7 : V := [2,2,6,1,1,8,6,10,10,4,10,6,2,1,6,10,7,6,5,7,3,5,8,1,11,6,7,10,11,9,1,10,6,10,4,10,1,6,6,1,2,4,0,2,2,0,3,12,3,0,5,5,6,12,12,1]
theorem unit7 : IsUnit (z^(13^7)-z) := by
  rw [prev7,subX r7 b7 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv7)
  exact (mulCert b7 inv7 [10,3,0,7,11,5,7,2,6,2,1,7,11,7,5,6,5,10,2,1,12,6,2,12,0,1,0,10,6,1,3,2,4,8,5,4,3,5,8,3,10,6,5,2,10,4,3,8,6,4,11,7,1,11,7] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s8 : V := [11,0,9,9,7,0,5,5,2,7,8,6,1,7,10,4,4,2,0,12,3,9,2,7,3,10,0,2,2,11,10,3,4,11,7,11,11,8,8,12,3,8,6,10,0,9,0,2,12,10,3,4,0,12,4,9]
theorem ms8 : cls r7 * cls r7 = cls s8 :=
  mulCert r7 r7 [6,7,10,8,2,5,9,1,8,7,4,10,8,9,1,5,8,2,2,0,7,8,8,1,1,10,10,4,4,1,4,6,8,6,2,8,7,9,1,10,0,6,1,9,5,0,8,2,0,1,10,3,5,12,10] s8 (by decide)
def t8 : V := [11,4,11,9,3,3,12,0,2,9,12,0,11,5,4,7,8,9,4,6,4,0,10,4,2,2,0,2,1,9,11,0,5,5,0,7,8,10,6,5,10,10,2,8,9,6,8,11,10,6,2,0,1,4,5,11]
theorem mt8 : cls s8 * cls s8 = cls t8 :=
  mulCert s8 s8 [5,9,12,11,7,4,12,12,11,12,5,8,4,12,3,8,0,0,5,7,2,8,11,6,6,3,7,3,0,10,2,3,1,10,4,2,0,2,0,3,8,5,3,0,10,4,6,1,4,1,10,9,5,1,3] t8 (by decide)
def v8 : V := [3,5,3,11,8,4,12,2,1,12,2,4,8,9,12,11,6,7,9,5,7,12,0,10,4,5,1,4,5,2,11,2,11,12,10,2,8,6,9,6,12,0,0,5,3,1,7,4,1,12,10,9,2,1,9,1]
theorem mv8 : cls t8 * cls t8 = cls v8 :=
  mulCert t8 t8 [3,12,0,12,6,0,12,11,9,2,4,1,6,2,9,9,10,10,10,1,1,6,4,6,8,5,6,8,2,1,8,6,11,11,6,12,10,6,12,10,6,9,10,1,7,7,11,3,5,10,5,12,12,11,4] v8 (by decide)
def w8 : V := [2,1,6,2,11,5,0,7,8,10,7,7,8,1,12,4,0,10,2,1,12,2,6,10,10,3,10,8,12,3,3,4,9,9,2,1,12,10,4,10,5,5,9,7,8,8,11,0,0,0,7,12,12,10,1]
theorem mw8 : cls v8 * cls t8 = cls w8 :=
  mulCert v8 t8 [2,1,10,11,9,8,4,10,8,7,3,6,11,6,4,10,10,2,0,12,7,9,10,4,6,2,3,12,3,11,6,12,4,11,5,7,7,6,4,11,12,10,1,9,8,1,7,7,12,9,7,7,7,4,11] w8 (by decide)
def r8 : V := [2,6,12,8,3,12,7,6,10,10,11,0,8,5,9,0,10,8,7,1,2,7,5,2,0,8,4,2,9,12,11,7,3,4,2,6,10,3,11,7,4,3,6,1,12,7,11,12,6,10,11,8,7,4,7,5]
theorem mr8 : cls w8 * cls r7 = cls r8 :=
  mulCert w8 r7 [7,7,1,6,12,3,8,12,9,11,5,6,4,12,11,1,12,0,12,5,0,1,1,8,1,7,1,2,12,12,3,11,8,4,7,6,12,2,12,2,0,9,3,3,2,7,12,11,4,11,10,4,10,7] r8 (by decide)
theorem prev8 : z ^ (13^8) = cls r8 := by
  calc z ^ (13^8) = (z ^ (13^7))^13 := by rw [←pow_mul]; rfl
       _ = (cls r7)^13 := by rw [prev7]
       _ = (cls r7)^8 * (cls r7)^4 * cls r7 := by ring
       _ = cls r8 := by
         have a2 : (cls r7)^2=cls s8 := by simpa [pow_two] using ms8
         have a4 : (cls r7)^4=cls t8 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt8]
         have a8 : (cls r7)^8=cls v8 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv8]
         rw [a8,a4,mw8,mr8]
def b8 : V := [2,5,12,8,3,12,7,6,10,10,11,0,8,5,9,0,10,8,7,1,2,7,5,2,0,8,4,2,9,12,11,7,3,4,2,6,10,3,11,7,4,3,6,1,12,7,11,12,6,10,11,8,7,4,7,5]
def inv8 : V := [9,4,1,9,7,12,6,8,1,5,11,12,7,8,9,10,3,1,12,5,10,9,10,12,10,0,4,9,2,5,5,11,7,6,2,0,12,9,3,4,8,10,12,5,7,1,0,3,7,4,12,8,1,9,7,12]
theorem unit8 : IsUnit (z^(13^8)-z) := by
  rw [prev8,subX r8 b8 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv8)
  exact (mulCert b8 inv8 [12,4,0,5,7,5,1,12,1,9,10,1,6,7,5,1,8,1,7,6,6,11,5,10,12,1,5,2,9,4,12,6,9,9,11,3,6,9,9,4,4,1,6,8,0,9,11,8,1,2,9,9,12,12,8] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s9 : V := [3,11,4,0,6,11,7,5,0,9,3,10,12,10,12,9,6,1,6,12,7,12,9,2,4,12,0,10,2,8,10,3,0,6,0,6,6,9,5,7,5,0,11,7,10,10,8,5,12,2,12,7,0,6,8,7]
theorem ms9 : cls r8 * cls r8 = cls s9 :=
  mulCert r8 r8 [3,10,10,12,6,3,7,12,2,6,11,7,8,2,11,4,6,3,1,3,10,3,10,7,2,10,7,11,11,6,12,2,2,5,0,8,11,8,6,0,7,2,8,12,7,12,3,8,9,4,9,8,7,7,12] s9 (by decide)
def t9 : V := [12,12,6,5,6,8,9,6,1,7,4,10,1,1,10,7,0,9,5,1,1,4,0,6,7,2,8,9,8,4,9,4,7,2,6,9,7,1,10,9,1,9,6,8,6,0,8,9,0,8,7,9,1,7,12]
theorem mt9 : cls s9 * cls s9 = cls t9 :=
  mulCert s9 s9 [4,2,9,5,9,8,12,8,2,7,1,3,2,3,8,7,12,3,4,1,5,2,9,7,7,9,4,4,0,2,1,6,4,9,1,1,6,7,9,6,0,7,0,12,5,3,5,7,12,2,5,9,7,1,10] t9 (by decide)
def v9 : V := [11,10,9,4,10,3,1,12,5,8,5,6,7,1,6,4,3,3,3,11,4,11,10,9,3,9,7,3,10,11,9,7,10,9,5,3,1,10,12,12,9,1,5,1,2,7,10,6,9,5,4,3,11,11,0,6]
theorem mv9 : cls t9 * cls t9 = cls v9 :=
  mulCert t9 t9 [9,6,2,6,9,4,1,3,10,5,9,4,3,10,4,12,1,9,0,12,11,2,10,7,4,1,3,2,2,0,12,5,6,4,10,11,6,9,12,0,1,1,8,9,2,10,9,4,9,0,4,10,1] v9 (by decide)
def w9 : V := [5,7,11,3,10,5,4,6,10,2,4,2,4,6,3,11,1,9,3,1,6,3,4,9,7,11,0,12,3,9,12,6,8,9,5,1,2,0,4,12,4,8,1,10,9,1,1,8,11,9,12,3,0,6,4,9]
theorem mw9 : cls v9 * cls t9 = cls w9 :=
  mulCert v9 t9 [4,3,11,8,4,7,11,9,11,12,7,12,5,10,6,1,10,2,8,8,6,0,9,12,7,7,1,10,12,12,4,0,6,5,6,4,6,6,12,6,5,3,9,0,2,4,3,1,6,12,2,12,2,7] w9 (by decide)
def r9 : V := [3,7,4,0,9,6,11,0,11,2,0,10,0,3,6,8,0,0,8,2,3,8,2,0,10,7,7,7,5,0,5,4,11,9,2,11,1,12,4,8,7,10,2,6,7,5,8,3,12,3,2,8,9,5,2,2]
theorem mr9 : cls w9 * cls r8 = cls r9 :=
  mulCert w9 r8 [8,12,4,4,7,11,10,10,2,10,8,11,12,9,1,11,0,10,9,9,11,0,1,0,4,12,10,5,3,0,8,12,12,1,7,0,6,3,0,4,12,7,2,6,6,1,2,9,4,6,0,0,9,6,6] r9 (by decide)
theorem prev9 : z ^ (13^9) = cls r9 := by
  calc z ^ (13^9) = (z ^ (13^8))^13 := by rw [←pow_mul]; rfl
       _ = (cls r8)^13 := by rw [prev8]
       _ = (cls r8)^8 * (cls r8)^4 * cls r8 := by ring
       _ = cls r9 := by
         have a2 : (cls r8)^2=cls s9 := by simpa [pow_two] using ms9
         have a4 : (cls r8)^4=cls t9 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt9]
         have a8 : (cls r8)^8=cls v9 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv9]
         rw [a8,a4,mw9,mr9]
def b9 : V := [3,6,4,0,9,6,11,0,11,2,0,10,0,3,6,8,0,0,8,2,3,8,2,0,10,7,7,7,5,0,5,4,11,9,2,11,1,12,4,8,7,10,2,6,7,5,8,3,12,3,2,8,9,5,2,2]
def inv9 : V := [10,6,7,0,8,12,3,10,9,3,2,5,9,11,1,5,6,5,2,8,2,7,7,6,12,5,9,2,10,9,10,8,10,9,8,0,1,1,8,9,12,7,12,1,6,4,6,10,3,6,10,4,1,11,11,6]
theorem unit9 : IsUnit (z^(13^9)-z) := by
  rw [prev9,subX r9 b9 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv9)
  exact (mulCert b9 inv9 [9,4,4,2,6,4,7,0,3,0,8,0,4,9,9,6,2,1,1,4,9,8,6,10,2,9,0,8,6,6,0,7,2,7,4,8,5,1,12,10,3,0,10,9,12,12,6,2,1,1,2,1,12,10,12] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s10 : V := [10,7,8,2,10,3,5,4,12,6,7,6,3,8,8,3,0,12,8,6,4,11,11,5,0,5,10,4,2,1,10,5,1,11,10,2,7,7,3,3,10,3,10,6,2,1,12,0,11,9,8,3,3,8,2,4]
theorem ms10 : cls r9 * cls r9 = cls s10 :=
  mulCert r9 r9 [10,4,8,6,8,7,0,11,0,6,9,8,4,10,2,8,11,4,10,2,2,8,9,0,2,6,11,5,10,10,6,4,7,3,1,8,1,2,4,4,6,11,10,12,5,3,0,2,11,9,9,3,10,0,4] s10 (by decide)
def t10 : V := [8,7,0,8,7,11,3,12,7,11,0,12,12,4,5,2,1,6,8,12,12,5,3,9,5,10,0,5,9,12,9,5,5,11,1,7,9,1,0,8,12,8,7,5,3,3,10,7,8,6,2,12,3,8,3,9]
theorem mt10 : cls s10 * cls s10 = cls t10 :=
  mulCert s10 s10 [3,6,11,9,11,7,4,10,11,1,2,9,7,1,1,7,11,10,0,12,2,12,5,12,0,8,6,4,7,6,9,10,6,1,1,2,12,12,1,8,10,7,2,10,7,5,9,6,3,1,5,9,5,10,3] t10 (by decide)
def v10 : V := [2,3,3,1,5,11,12,11,10,3,2,7,12,7,8,8,6,7,0,4,11,5,8,4,3,9,6,8,4,6,3,4,4,6,10,10,9,0,2,8,8,0,4,3,1,5,9,9,9,10,2,8,10,11,3,11]
theorem mv10 : cls t10 * cls t10 = cls v10 :=
  mulCert t10 t10 [4,11,7,12,2,8,4,6,6,5,11,8,4,6,8,4,2,5,8,4,0,1,7,7,6,8,8,10,8,1,8,11,9,1,11,0,9,2,6,8,1,10,3,0,12,2,3,3,2,3,3,8,1,9,3] v10 (by decide)
def w10 : V := [7,5,12,9,9,7,12,9,3,5,9,5,5,4,8,11,12,11,3,3,6,1,6,11,7,1,8,3,1,1,4,12,5,5,10,8,2,5,3,3,1,5,12,9,1,2,0,4,10,2,5,1,7,10,10,7]
theorem mw10 : cls v10 * cls t10 = cls w10 :=
  mulCert v10 t10 [1,7,10,10,0,5,7,5,12,7,4,2,9,5,8,3,10,8,1,4,9,3,11,7,11,0,12,4,9,3,0,12,2,10,0,0,5,4,6,12,2,12,3,11,12,11,11,10,12,3,2,8,2,5,8] w10 (by decide)
def r10 : V := [9,11,5,12,12,8,1,12,11,9,9,8,9,2,6,3,4,3,3,1,12,3,4,1,7,4,6,5,12,11,9,3,7,2,2,10,8,7,10,5,1,8,1,1,2,11,0,4,4,3,7,0,3,1,3,10]
theorem mr10 : cls w10 * cls r9 = cls r10 :=
  mulCert w10 r9 [10,6,2,4,2,10,7,1,12,2,4,9,5,3,6,1,7,3,4,3,12,6,12,0,3,8,11,1,8,2,3,10,4,7,2,1,7,5,2,3,6,7,9,4,11,0,1,5,9,0,11,2,1,6,1] r10 (by decide)
theorem prev10 : z ^ (13^10) = cls r10 := by
  calc z ^ (13^10) = (z ^ (13^9))^13 := by rw [←pow_mul]; rfl
       _ = (cls r9)^13 := by rw [prev9]
       _ = (cls r9)^8 * (cls r9)^4 * cls r9 := by ring
       _ = cls r10 := by
         have a2 : (cls r9)^2=cls s10 := by simpa [pow_two] using ms10
         have a4 : (cls r9)^4=cls t10 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt10]
         have a8 : (cls r9)^8=cls v10 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv10]
         rw [a8,a4,mw10,mr10]
def b10 : V := [9,10,5,12,12,8,1,12,11,9,9,8,9,2,6,3,4,3,3,1,12,3,4,1,7,4,6,5,12,11,9,3,7,2,2,10,8,7,10,5,1,8,1,1,2,11,0,4,4,3,7,0,3,1,3,10]
def inv10 : V := [11,11,8,9,6,3,8,8,4,1,0,7,1,9,10,3,3,3,8,7,4,6,2,1,5,9,11,0,5,7,0,5,4,0,6,12,4,5,2,3,6,12,11,7,7,10,9,6,6,3,10,1,0,8,5,12]
theorem unit10 : IsUnit (z^(13^10)-z) := by
  rw [prev10,subX r10 b10 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv10)
  exact (mulCert b10 inv10 [8,8,8,4,8,2,2,2,1,11,11,10,11,8,0,12,5,4,10,9,4,2,9,3,11,3,5,8,1,8,8,7,6,7,1,1,2,9,12,1,2,1,4,9,4,7,7,1,9,9,3,1,8,2,3] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s11 : V := [12,6,8,8,5,3,11,5,9,12,7,0,8,9,8,1,10,5,9,10,12,3,8,0,5,4,0,2,3,2,2,9,9,5,0,1,10,1,1,12,7,9,4,0,4,11,8,3,3,11,7,8,3,6,9,11]
theorem ms11 : cls r10 * cls r10 = cls s11 :=
  mulCert r10 r10 [12,5,10,9,12,4,8,5,2,8,1,7,10,0,11,11,3,11,1,12,5,8,10,6,12,5,11,8,9,5,11,2,3,8,1,11,12,9,3,1,9,9,11,11,0,5,12,9,1,7,12,8,11,3,9] s11 (by decide)
def t11 : V := [7,12,6,3,9,2,5,8,10,1,6,1,9,11,1,4,11,11,10,2,5,2,9,9,11,4,11,12,8,3,3,1,11,7,6,5,0,2,8,1,6,6,5,9,1,10,11,9,5,9,11,2,7,9,9,12]
theorem mt11 : cls s11 * cls s11 = cls t11 :=
  mulCert s11 s11 [8,11,12,7,6,12,10,6,8,6,1,11,6,11,10,7,3,9,7,7,6,9,10,7,11,4,1,6,3,12,9,8,10,12,3,5,4,11,7,4,9,12,9,6,4,4,10,3,10,1,3,7,1,8,4] t11 (by decide)
def v11 : V := [12,12,3,0,3,6,3,9,4,11,11,7,10,1,9,5,1,0,11,6,9,1,8,11,2,1,9,9,8,3,10,10,9,8,12,12,2,2,3,9,5,1,12,8,0,11,2,4,8,4,3,1,4,4,10,2]
theorem mv11 : cls t11 * cls t11 = cls v11 :=
  mulCert t11 t11 [7,6,4,6,3,12,9,0,2,11,5,9,10,12,5,11,5,12,4,7,4,0,8,4,9,12,12,10,11,1,10,1,12,11,8,4,11,11,10,4,5,4,2,5,8,9,10,0,11,0,7,1,2,6,1] v11 (by decide)
def w11 : V := [10,2,2,1,12,11,1,0,6,7,6,2,4,7,5,11,6,3,10,8,6,4,1,11,3,4,11,3,7,1,8,3,10,5,4,2,10,5,10,3,12,7,3,3,3,11,5,8,10,9,3,12,11,5,2,5]
theorem mw11 : cls v11 * cls t11 = cls w11 :=
  mulCert v11 t11 [1,1,11,3,11,2,0,7,11,7,12,0,2,1,5,5,10,1,12,9,0,12,9,7,9,1,0,6,10,11,12,8,5,4,8,11,7,7,9,7,2,10,0,11,4,9,12,12,10,5,7,8,9,12,11] w11 (by decide)
def r11 : V := [10,7,11,9,3,9,4,5,8,4,0,11,10,4,6,12,11,10,1,0,6,5,10,3,8,3,12,7,9,7,6,0,0,0,8,11,6,11,5,2,0,7,6,6,9,3,11,1,7,6,4,11,10,9,7,4]
theorem mr11 : cls w11 * cls r10 = cls r11 :=
  mulCert w11 r10 [6,6,12,8,0,3,2,5,0,6,7,2,8,3,9,12,3,4,7,8,1,11,5,3,12,11,11,0,7,5,8,3,10,2,2,1,4,8,9,7,6,10,4,5,9,8,1,3,6,9,0,3,3,0,11] r11 (by decide)
theorem prev11 : z ^ (13^11) = cls r11 := by
  calc z ^ (13^11) = (z ^ (13^10))^13 := by rw [←pow_mul]; rfl
       _ = (cls r10)^13 := by rw [prev10]
       _ = (cls r10)^8 * (cls r10)^4 * cls r10 := by ring
       _ = cls r11 := by
         have a2 : (cls r10)^2=cls s11 := by simpa [pow_two] using ms11
         have a4 : (cls r10)^4=cls t11 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt11]
         have a8 : (cls r10)^8=cls v11 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv11]
         rw [a8,a4,mw11,mr11]
def b11 : V := [10,6,11,9,3,9,4,5,8,4,0,11,10,4,6,12,11,10,1,0,6,5,10,3,8,3,12,7,9,7,6,0,0,0,8,11,6,11,5,2,0,7,6,6,9,3,11,1,7,6,4,11,10,9,7,4]
def inv11 : V := [5,8,11,8,1,0,7,7,9,1,4,6,2,1,1,1,10,6,7,2,4,12,4,6,7,12,1,3,0,9,12,11,12,3,3,6,8,9,1,7,6,7,4,5,0,5,11,12,3,11,9,3,10,3,9,3]
theorem unit11 : IsUnit (z^(13^11)-z) := by
  rw [prev11,subX r11 b11 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv11)
  exact (mulCert b11 inv11 [4,1,11,10,1,6,3,8,5,2,4,0,12,8,0,5,11,1,0,5,5,6,5,5,8,11,12,1,0,2,8,11,12,7,0,6,9,9,2,6,1,7,7,0,11,7,9,11,8,0,7,2,7,7,12] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s12 : V := [1,7,3,2,6,5,6,12,1,2,0,9,5,11,8,3,1,0,1,6,3,10,10,10,2,4,2,8,12,6,0,7,2,3,10,3,10,1,5,11,3,0,11,5,10,1,5,7,3,5,2,6,10,7,3,1]
theorem ms12 : cls r11 * cls r11 = cls s12 :=
  mulCert r11 r11 [11,11,2,4,7,5,1,11,5,1,10,10,11,3,3,7,6,8,0,10,5,5,11,10,10,8,0,0,7,7,12,6,6,0,4,0,0,12,1,0,6,10,2,5,12,2,0,1,6,7,0,8,4,11,3] s12 (by decide)
def t12 : V := [0,9,10,3,12,7,12,1,4,9,8,0,12,9,10,7,6,3,9,12,3,8,2,4,6,6,6,4,8,12,0,8,2,5,0,0,11,0,3,12,11,5,2,0,12,12,8,5,6,6,5,7,0,3,12]
theorem mt12 : cls s12 * cls s12 = cls t12 :=
  mulCert s12 s12 [3,12,7,11,0,10,9,5,1,8,7,7,7,3,4,12,9,11,6,4,4,6,1,5,7,12,6,12,4,8,12,1,1,7,0,2,4,11,5,12,7,6,12,7,2,3,11,4,11,0,10,7,5,4,1] t12 (by decide)
def v12 : V := [12,8,11,1,10,2,7,5,2,3,6,1,6,3,10,9,7,2,1,9,5,9,4,2,1,11,11,3,0,7,0,7,11,0,12,8,2,2,1,6,0,8,0,12,0,3,12,0,5,1,10,5,6,3,5]
theorem mv12 : cls t12 * cls t12 = cls v12 :=
  mulCert t12 t12 [3,12,4,6,0,7,9,6,4,2,9,2,11,3,0,5,8,7,7,7,3,1,10,10,11,9,1,6,11,11,12,1,10,5,4,1,2,10,4,5,12,0,6,5,5,8,4,5,2,5,2,5,1] v12 (by decide)
def w12 : V := [1,7,8,7,8,7,6,7,4,4,0,11,11,3,5,10,6,1,11,12,6,1,7,2,5,1,11,1,2,9,4,5,11,7,12,8,11,0,1,10,12,10,1,8,1,8,5,9,3,4,12,10,9,4,11,12]
theorem mw12 : cls v12 * cls t12 = cls w12 :=
  mulCert v12 t12 [10,7,11,11,0,7,7,5,11,11,10,6,6,11,1,12,10,9,5,7,2,9,12,7,2,10,6,3,6,0,8,1,8,10,8,4,6,0,12,0,3,7,11,11,11,10,3,7,4,4,9,9,8] w12 (by decide)
def r12 : V := [5,6,1,8,10,10,7,10,8,9,8,6,11,6,10,3,6,8,0,6,1,4,5,1,2,10,9,7,3,12,4,12,4,6,1,11,0,4,8,11,5,10,8,8,10,10,9,2,3,6,9,11,9,5,4,6]
theorem mr12 : cls w12 * cls r11 = cls r12 :=
  mulCert w12 r11 [2,3,3,9,10,9,3,5,3,2,1,1,7,2,0,3,7,10,6,11,7,6,6,3,2,7,3,4,12,4,9,0,9,5,6,4,10,8,10,7,4,2,10,0,1,0,5,7,3,7,3,6,8,6,9] r12 (by decide)
theorem prev12 : z ^ (13^12) = cls r12 := by
  calc z ^ (13^12) = (z ^ (13^11))^13 := by rw [←pow_mul]; rfl
       _ = (cls r11)^13 := by rw [prev11]
       _ = (cls r11)^8 * (cls r11)^4 * cls r11 := by ring
       _ = cls r12 := by
         have a2 : (cls r11)^2=cls s12 := by simpa [pow_two] using ms12
         have a4 : (cls r11)^4=cls t12 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt12]
         have a8 : (cls r11)^8=cls v12 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv12]
         rw [a8,a4,mw12,mr12]
def b12 : V := [5,5,1,8,10,10,7,10,8,9,8,6,11,6,10,3,6,8,0,6,1,4,5,1,2,10,9,7,3,12,4,12,4,6,1,11,0,4,8,11,5,10,8,8,10,10,9,2,3,6,9,11,9,5,4,6]
def inv12 : V := [10,0,11,5,2,8,8,8,0,9,10,11,3,7,11,6,4,5,6,11,6,10,4,4,1,8,2,1,4,5,0,11,10,10,10,7,2,3,12,7,1,1,11,2,1,9,1,3,6,1,12,12,12,2,8,3]
theorem unit12 : IsUnit (z^(13^12)-z) := by
  rw [prev12,subX r12 b12 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv12)
  exact (mulCert b12 inv12 [4,3,7,0,2,10,0,2,3,1,7,2,3,5,9,8,8,8,2,4,10,10,9,6,3,1,12,10,1,9,5,7,10,1,12,6,5,1,5,8,2,11,5,10,12,11,11,9,5,4,8,12,0,11,5] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s13 : V := [4,1,7,4,0,3,2,9,10,4,1,10,0,11,5,9,9,3,2,9,11,0,8,4,1,5,6,0,5,8,2,6,0,4,6,12,0,5,7,10,0,8,2,4,8,11,8,9,8,3,10,7,7,8,3,4]
theorem ms13 : cls r12 * cls r12 = cls s13 :=
  mulCert r12 r12 [11,10,11,8,1,6,7,12,9,4,6,2,5,7,10,8,5,5,0,1,7,9,2,8,0,1,3,11,0,2,12,11,12,10,11,9,6,8,12,8,4,3,6,6,11,10,4,9,2,8,0,4,11,2,10] s13 (by decide)
def t13 : V := [3,2,0,5,5,3,7,5,7,3,9,12,6,0,5,10,3,3,4,0,10,3,10,3,4,3,2,12,9,0,1,4,10,8,11,2,7,9,6,4,0,6,4,12,8,11,12,6,8,7,10,0,6,6,9,1]
theorem mt13 : cls s13 * cls s13 = cls t13 :=
  mulCert s13 s13 [0,5,10,2,9,5,4,5,10,10,4,2,12,6,7,3,7,10,5,4,4,5,7,12,10,12,4,1,11,9,9,9,7,9,4,4,6,4,3,8,5,1,4,11,11,4,12,5,2,6,1,12,7,5,3] t13 (by decide)
def v13 : V := [10,4,10,0,6,1,6,12,9,1,9,8,10,9,8,0,4,2,0,1,6,3,3,7,4,9,12,0,9,8,12,5,4,10,6,12,11,9,4,11,1,5,10,0,3,4,8,7,6,5,8,9,0,9,3,12]
theorem mv13 : cls t13 * cls t13 = cls v13 :=
  mulCert t13 t13 [10,1,6,0,11,5,3,5,4,1,10,2,4,2,1,3,2,2,3,0,6,8,6,0,1,5,4,6,10,12,0,8,2,0,5,0,10,4,2,10,3,3,0,11,7,5,5,4,2,2,3,9,12,3,1] v13 (by decide)
def w13 : V := [4,7,10,2,0,9,12,7,5,10,12,2,9,4,6,0,6,5,10,8,9,5,11,0,7,0,11,4,2,2,12,5,1,6,3,12,9,3,0,3,4,0,2,0,1,7,1,12,0,10,10,9,8,3,10,9]
theorem mw13 : cls v13 * cls t13 = cls w13 :=
  mulCert v13 t13 [0,10,9,12,6,12,6,12,9,4,2,7,5,11,11,1,6,11,5,1,6,12,4,7,1,1,2,4,1,4,1,0,5,12,4,7,0,0,11,8,3,8,5,1,2,0,6,10,7,7,6,3,9,9,12] w13 (by decide)
def r13 : V := [12,3,10,9,11,0,0,6,2,2,11,3,5,7,5,7,6,6,9,8,5,10,6,12,10,11,12,6,4,2,7,5,7,3,11,4,2,0,2,5,2,5,7,11,4,0,9,11,12,4,11,1,6,11,7,11]
theorem mr13 : cls w13 * cls r12 = cls r13 :=
  mulCert w13 r12 [11,1,5,8,9,12,2,12,2,4,9,10,4,8,11,11,1,1,9,0,7,10,0,2,3,12,1,7,6,11,9,12,2,11,4,6,2,2,1,7,8,8,6,10,5,2,3,6,2,7,1,9,3,1,2] r13 (by decide)
theorem prev13 : z ^ (13^13) = cls r13 := by
  calc z ^ (13^13) = (z ^ (13^12))^13 := by rw [←pow_mul]; rfl
       _ = (cls r12)^13 := by rw [prev12]
       _ = (cls r12)^8 * (cls r12)^4 * cls r12 := by ring
       _ = cls r13 := by
         have a2 : (cls r12)^2=cls s13 := by simpa [pow_two] using ms13
         have a4 : (cls r12)^4=cls t13 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt13]
         have a8 : (cls r12)^8=cls v13 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv13]
         rw [a8,a4,mw13,mr13]
def b13 : V := [12,2,10,9,11,0,0,6,2,2,11,3,5,7,5,7,6,6,9,8,5,10,6,12,10,11,12,6,4,2,7,5,7,3,11,4,2,0,2,5,2,5,7,11,4,0,9,11,12,4,11,1,6,11,7,11]
def inv13 : V := [12,2,10,4,12,8,10,0,0,11,12,6,2,4,2,3,11,8,9,9,3,11,8,10,6,1,8,9,11,9,10,0,1,9,0,4,12,8,8,1,0,11,11,0,1,2,3,5,2,12,8,0,12,6,1,7]
theorem unit13 : IsUnit (z^(13^13)-z) := by
  rw [prev13,subX r13 b13 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv13)
  exact (mulCert b13 inv13 [0,1,3,9,7,3,10,1,2,6,4,4,12,7,8,0,4,1,12,12,5,12,4,12,11,5,3,6,6,3,6,7,4,0,0,7,5,11,1,11,3,12,9,10,3,4,8,11,11,12,11,8,10,10,12] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s14 : V := [2,0,5,11,6,3,7,9,6,1,11,4,7,5,2,11,11,11,3,9,2,4,9,7,6,8,2,1,4,4,9,8,1,1,4,12,9,7,9,11,12,9,7,8,10,5,3,7,7,12,0,2,5,12]
theorem ms14 : cls r13 * cls r13 = cls s14 :=
  mulCert r13 r13 [10,11,5,3,9,12,8,12,2,3,6,5,12,7,2,2,5,6,12,8,1,7,10,9,4,0,9,12,8,11,8,6,9,11,10,4,11,3,0,3,12,9,10,7,4,3,6,6,4,10,8,6,11,3,4] s14 (by decide)
def t14 : V := [12,12,11,9,1,5,11,8,3,10,3,6,8,6,12,0,12,0,12,6,2,5,5,1,1,5,9,5,3,6,7,8,10,2,10,3,9,12,11,7,3,10,0,12,6,10,11,8,4,5,12,12,12,11,1,3]
theorem mt14 : cls s14 * cls s14 = cls t14 :=
  mulCert s14 s14 [2,1,5,2,0,1,8,3,9,10,6,1,4,2,12,10,9,6,3,5,4,8,5,11,8,7,0,10,0,12,0,5,12,11,9,2,12,7,8,3,7,10,6,2,11,10,1,0,9,1,1] t14 (by decide)
def v14 : V := [7,8,9,4,1,2,0,10,10,12,12,6,11,6,5,5,7,6,8,11,10,8,7,6,4,12,4,0,6,12,12,8,11,8,10,8,7,6,5,7,10,10,10,1,3,11,5,12,9,3,4,2,12,9,0,3]
theorem mv14 : cls t14 * cls t14 = cls v14 :=
  mulCert t14 t14 [8,0,8,4,3,9,7,0,5,8,7,2,3,3,2,11,7,12,2,0,11,12,5,11,10,12,1,12,10,7,2,5,1,10,12,4,12,9,1,11,5,0,3,4,7,8,2,1,5,3,2,11,1,1,9] v14 (by decide)
def w14 : V := [4,7,8,8,6,2,7,4,0,1,9,4,6,1,11,1,0,2,1,7,7,8,7,6,6,1,12,9,12,2,9,4,3,12,1,11,0,5,0,3,4,9,12,10,7,2,2,8,10,7,3,2,6,8,4,2]
theorem mw14 : cls v14 * cls t14 = cls w14 :=
  mulCert v14 t14 [6,6,9,10,0,2,10,8,8,7,5,5,10,12,8,8,6,12,4,5,0,10,0,11,5,2,10,5,5,5,5,3,1,0,3,9,2,10,8,9,3,0,3,10,9,9,7,10,3,9,3,4,0,11,9] w14 (by decide)
def r14 : V := [5,8,10,8,3,2,9,10,2,4,1,3,3,1,11,0,4,12,6,12,3,7,4,3,11,11,12,8,7,10,5,5,11,9,1,4,7,4,1,7,8,12,8,9,0,6,11,2,11,11,9,3,2,4,3,1]
theorem mr14 : cls w14 * cls r13 = cls r14 :=
  mulCert w14 r13 [12,5,11,7,0,2,8,1,9,0,0,12,9,11,5,1,7,7,2,11,2,1,7,5,6,2,3,11,12,4,5,4,8,3,0,2,8,12,11,11,11,4,5,11,3,3,9,10,6,8,6,5,7,1,9] r14 (by decide)
theorem prev14 : z ^ (13^14) = cls r14 := by
  calc z ^ (13^14) = (z ^ (13^13))^13 := by rw [←pow_mul]; rfl
       _ = (cls r13)^13 := by rw [prev13]
       _ = (cls r13)^8 * (cls r13)^4 * cls r13 := by ring
       _ = cls r14 := by
         have a2 : (cls r13)^2=cls s14 := by simpa [pow_two] using ms14
         have a4 : (cls r13)^4=cls t14 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt14]
         have a8 : (cls r13)^8=cls v14 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv14]
         rw [a8,a4,mw14,mr14]
def b14 : V := [5,7,10,8,3,2,9,10,2,4,1,3,3,1,11,0,4,12,6,12,3,7,4,3,11,11,12,8,7,10,5,5,11,9,1,4,7,4,1,7,8,12,8,9,0,6,11,2,11,11,9,3,2,4,3,1]
def inv14 : V := [10,1,8,5,8,3,7,2,12,10,12,8,3,0,0,4,8,5,6,8,1,3,8,3,12,8,9,6,1,2,6,4,4,2,0,6,7,6,10,8,9,8,0,10,5,12,1,1,8,5,3,9,10,9,2,1]
theorem unit14 : IsUnit (z^(13^14)-z) := by
  rw [prev14,subX r14 b14 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv14)
  exact (mulCert b14 inv14 [4,0,9,4,12,8,4,12,9,1,10,11,8,11,3,4,11,12,2,1,9,8,1,9,2,6,8,3,9,0,0,6,3,8,7,1,9,5,4,12,8,0,10,1,11,8,2,0,1,7,11,6,3,3,1] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s15 : V := [3,4,1,7,4,0,12,12,2,3,4,9,5,2,11,7,10,12,12,10,12,9,3,6,7,9,12,9,7,7,7,7,7,7,10,6,11,1,6,4,6,12,0,5,6,12,0,5,4,8,3,1,7,9,0,12]
theorem ms15 : cls r14 * cls r14 = cls s15 :=
  mulCert r14 r14 [1,6,11,6,9,1,3,8,1,4,12,1,7,4,12,4,6,7,2,1,5,7,6,2,6,3,4,7,5,9,4,10,7,12,11,9,8,4,4,11,3,0,2,1,11,7,6,1,4,10,1,11,12,4,1] s15 (by decide)
def t15 : V := [9,9,9,10,2,3,1,10,0,7,0,5,11,9,8,10,10,2,7,6,12,11,4,8,12,2,10,6,0,6,2,10,5,3,9,4,8,5,2,10,1,12,2,4,11,6,12,3,2,11,2,9,3,1,2,7]
theorem mt15 : cls s15 * cls s15 = cls t15 :=
  mulCert s15 s15 [0,6,7,11,7,5,0,1,5,7,4,1,8,0,8,4,12,6,12,10,8,4,9,3,10,9,1,5,12,6,10,5,10,10,10,5,1,0,0,10,5,10,10,10,2,8,5,7,3,11,9,10,2,11,1] t15 (by decide)
def v15 : V := [9,7,10,9,9,9,3,12,12,6,4,2,6,0,7,3,3,3,5,9,3,1,5,7,2,2,12,0,2,11,10,4,9,2,5,4,7,8,3,1,3,2,3,7,1,11,7,12,0,9,12,6,9,9,11,12]
theorem mv15 : cls t15 * cls t15 = cls v15 :=
  mulCert t15 t15 [8,2,2,2,5,11,5,11,2,11,9,7,11,12,0,5,3,3,10,3,2,0,0,12,4,10,2,4,11,12,9,10,5,12,11,1,4,12,11,4,11,0,12,6,12,6,2,12,1,5,0,8,6,8,10] v15 (by decide)
def w15 : V := [5,7,5,3,6,5,4,10,4,6,9,5,8,3,12,8,3,5,7,7,10,11,11,9,0,10,0,0,8,3,6,3,4,4,5,0,9,12,12,1,1,10,7,6,0,6,10,9,4,0,6,11,8,3,10,9]
theorem mw15 : cls v15 * cls t15 = cls w15 :=
  mulCert v15 t15 [7,1,8,11,6,11,4,11,3,9,7,2,1,10,7,9,2,12,5,5,8,10,1,1,9,3,6,2,6,6,12,9,10,2,5,12,0,11,12,12,11,12,10,4,7,3,1,1,4,5,5,10,2,11,6] w15 (by decide)
def r15 : V := [1,3,7,7,9,11,3,3,3,1,4,3,12,9,11,1,11,2,4,2,10,6,3,12,7,8,3,12,5,11,2,12,10,10,11,4,6,3,8,10,7,6,1,7,10,11,12,12,8,1,4,12,4,1,12,12]
theorem mr15 : cls w15 * cls r14 = cls r15 :=
  mulCert w15 r14 [7,1,5,6,0,11,0,1,0,7,12,2,3,12,7,4,5,1,4,12,7,5,12,0,6,2,12,8,4,6,12,9,1,7,7,5,8,4,12,7,0,7,2,0,2,3,10,3,8,8,1,10,6,6,9] r15 (by decide)
theorem prev15 : z ^ (13^15) = cls r15 := by
  calc z ^ (13^15) = (z ^ (13^14))^13 := by rw [←pow_mul]; rfl
       _ = (cls r14)^13 := by rw [prev14]
       _ = (cls r14)^8 * (cls r14)^4 * cls r14 := by ring
       _ = cls r15 := by
         have a2 : (cls r14)^2=cls s15 := by simpa [pow_two] using ms15
         have a4 : (cls r14)^4=cls t15 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt15]
         have a8 : (cls r14)^8=cls v15 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv15]
         rw [a8,a4,mw15,mr15]
def b15 : V := [1,2,7,7,9,11,3,3,3,1,4,3,12,9,11,1,11,2,4,2,10,6,3,12,7,8,3,12,5,11,2,12,10,10,11,4,6,3,8,10,7,6,1,7,10,11,12,12,8,1,4,12,4,1,12,12]
def inv15 : V := [1,9,8,4,6,5,4,11,4,8,11,8,9,4,7,5,1,6,7,11,0,3,12,8,7,2,9,5,3,9,6,9,9,9,1,12,8,4,5,11,6,9,2,10,1,11,5,1,1,11,10,3,3,2,4,4]
theorem unit15 : IsUnit (z^(13^15)-z) := by
  rw [prev15,subX r15 b15 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv15)
  exact (mulCert b15 inv15 [0,7,1,7,8,6,6,8,0,9,5,4,10,7,6,6,3,1,2,10,4,11,11,11,10,6,5,1,5,11,12,6,2,1,2,7,4,4,2,7,12,6,6,5,12,4,2,8,9,6,0,11,12,0,9] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s16 : V := [7,9,0,9,12,2,2,4,5,9,7,5,1,10,3,1,6,4,6,11,9,11,11,5,2,9,3,8,10,0,3,10,10,2,5,6,5,6,0,4,11,4,0,6,10,0,6,7,11,11,8,8,9,0,1,6]
theorem ms16 : cls r15 * cls r15 = cls s16 :=
  mulCert r15 r15 [8,9,2,0,2,6,9,1,12,9,8,11,3,6,10,5,7,5,1,3,3,7,8,0,4,7,0,8,6,0,6,10,12,11,7,5,1,10,10,3,7,5,4,7,5,2,7,4,11,6,12,7,2,0,1] s16 (by decide)
def t16 : V := [12,12,7,7,6,8,8,12,2,11,2,0,2,12,1,4,6,1,5,4,1,0,11,8,4,6,8,8,6,0,9,7,11,5,11,12,3,9,0,1,5,5,12,7,0,6,3,1,7,5,3,0,11,2,10,9]
theorem mt16 : cls s16 * cls s16 = cls t16 :=
  mulCert s16 s16 [7,10,2,12,5,11,8,9,2,8,2,7,5,8,8,3,12,7,4,5,0,10,8,11,7,1,0,8,8,11,12,8,4,6,6,3,7,11,1,1,7,8,6,11,5,3,3,12,4,1,2,5,8,5,10] t16 (by decide)
def v16 : V := [8,2,5,8,8,0,8,5,11,9,4,6,12,4,1,5,12,1,5,3,11,10,6,7,8,6,10,10,2,5,11,9,7,7,5,5,11,1,12,6,3,0,8,7,11,4,9,5,3,7,8,11,6,8,6,7]
theorem mv16 : cls t16 * cls t16 = cls v16 :=
  mulCert t16 t16 [5,8,9,6,5,9,5,9,1,11,3,10,6,9,6,6,12,5,3,4,4,5,3,2,8,0,12,3,8,9,2,11,5,5,5,1,6,5,9,0,10,10,3,10,0,1,8,4,6,6,2,7,5,5,3] v16 (by decide)
def w16 : V := [2,8,3,2,5,12,2,6,2,2,11,1,3,7,8,9,6,11,5,4,8,3,12,5,12,10,7,10,7,12,1,0,2,7,4,0,12,8,12,5,9,7,9,3,10,4,5,10,10,3,1,10,0,12,2,2]
theorem mw16 : cls v16 * cls t16 = cls w16 :=
  mulCert v16 t16 [9,2,9,11,3,9,1,3,8,11,8,11,12,4,11,0,12,10,2,1,2,8,12,1,3,11,5,1,5,9,2,12,12,4,11,9,7,5,1,9,1,5,0,1,10,11,4,6,4,3,1,4,1,11,11] w16 (by decide)
def r16 : V := [4,3,6,12,9,6,1,7,2,0,9,6,12,8,12,10,12,6,2,4,8,8,4,7,6,7,10,12,2,8,3,9,1,5,4,12,8,8,11,11,6,0,9,9,12,11,2,2,5,12,10,2,6,6,2,11]
theorem mr16 : cls w16 * cls r15 = cls r16 :=
  mulCert w16 r15 [7,0,12,9,4,9,6,8,3,5,12,3,12,7,8,8,12,1,5,11,1,12,0,5,7,4,4,5,5,10,9,11,7,1,10,6,11,10,8,3,4,8,11,8,7,1,12,1,1,1,11,5,8,0,11] r16 (by decide)
theorem prev16 : z ^ (13^16) = cls r16 := by
  calc z ^ (13^16) = (z ^ (13^15))^13 := by rw [←pow_mul]; rfl
       _ = (cls r15)^13 := by rw [prev15]
       _ = (cls r15)^8 * (cls r15)^4 * cls r15 := by ring
       _ = cls r16 := by
         have a2 : (cls r15)^2=cls s16 := by simpa [pow_two] using ms16
         have a4 : (cls r15)^4=cls t16 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt16]
         have a8 : (cls r15)^8=cls v16 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv16]
         rw [a8,a4,mw16,mr16]
def b16 : V := [4,2,6,12,9,6,1,7,2,0,9,6,12,8,12,10,12,6,2,4,8,8,4,7,6,7,10,12,2,8,3,9,1,5,4,12,8,8,11,11,6,0,9,9,12,11,2,2,5,12,10,2,6,6,2,11]
def inv16 : V := [6,10,10,3,11,7,9,0,10,1,6,6,5,4,1,12,0,6,0,4,1,8,0,5,1,8,2,5,6,9,2,1,8,12,5,9,8,12,12,0,9,12,5,8,9,7,7,7,12,2,4,5,10,2,11,10]
theorem unit16 : IsUnit (z^(13^16)-z) := by
  rw [prev16,subX r16 b16 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv16)
  exact (mulCert b16 inv16 [4,9,3,5,2,10,4,3,9,3,12,1,8,6,8,3,12,12,11,11,2,3,10,5,5,8,8,3,4,1,4,4,2,1,4,1,4,12,7,6,5,0,1,1,8,3,9,0,10,7,2,11,7,12,6] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s17 : V := [0,4,11,9,10,12,10,4,7,4,4,5,1,6,0,6,6,0,8,10,11,6,12,8,7,5,0,0,7,3,12,0,8,5,0,8,0,5,6,2,2,0,9,7,1,4,8,8,4,12,1,8,11,2,6,4]
theorem ms17 : cls r16 * cls r16 = cls s17 :=
  mulCert r16 r16 [9,12,12,3,6,4,2,9,12,0,4,4,1,4,6,6,1,0,0,12,4,11,9,9,0,4,10,12,11,4,10,3,0,8,3,5,10,5,3,8,2,4,10,7,7,4,0,1,7,1,3,1,11,10,4] s17 (by decide)
def t17 : V := [5,7,4,8,1,3,11,10,7,1,4,4,1,12,4,8,1,0,2,2,5,9,10,8,12,9,2,1,12,7,0,5,11,11,8,9,1,5,1,12,5,2,12,6,6,9,10,3,3,4,6,11,10,6,7,9]
theorem mt17 : cls s17 * cls s17 = cls t17 :=
  mulCert s17 s17 [11,7,11,9,9,5,8,12,2,10,1,8,2,8,2,9,8,12,3,12,2,11,11,9,2,2,11,7,5,10,10,3,5,1,10,7,8,7,7,11,11,0,1,0,8,1,4,4,1,5,4,9,3,3,3] t17 (by decide)
def v17 : V := [0,3,1,8,11,1,1,3,7,10,1,12,12,10,10,1,6,0,12,2,8,4,6,8,6,10,1,8,3,8,12,9,8,1,2,12,1,12,11,2,9,2,1,9,10,10,2,1,1,5,10,9,9,7,12,2]
theorem mv17 : cls t17 * cls t17 = cls v17 :=
  mulCert t17 t17 [10,9,7,1,9,9,10,11,10,2,10,4,3,2,2,10,4,7,2,9,8,12,12,0,5,2,9,4,12,6,1,2,11,6,5,11,5,2,8,0,8,8,4,3,6,2,5,10,5,7,11,3,4,3,3] v17 (by decide)
def w17 : V := [11,12,6,9,5,7,3,9,9,2,5,10,10,11,5,7,1,2,5,7,7,12,10,12,8,10,8,0,5,1,3,8,5,0,10,11,8,2,3,8,1,5,12,10,0,5,4,12,1,3,0,12,2,2,1,2]
theorem mw17 : cls v17 * cls t17 = cls w17 :=
  mulCert v17 t17 [6,3,7,5,3,6,8,10,1,5,11,6,4,6,4,0,3,1,1,9,2,10,0,1,5,12,1,3,10,9,10,9,9,10,8,0,1,6,11,1,2,7,1,6,9,4,12,12,3,12,11,9,2,8,5] w17 (by decide)
def r17 : V := [3,10,4,0,3,11,12,10,5,5,6,4,10,6,2,6,9,3,9,1,0,6,4,11,3,4,3,10,4,11,11,2,3,10,7,12,3,10,3,3,7,0,9,9,11,8,12,6,9,6,6,1,10,9,6,9]
theorem mr17 : cls w17 * cls r16 = cls r17 :=
  mulCert w17 r16 [6,12,5,10,7,10,6,10,2,12,1,8,5,7,10,12,11,1,8,12,7,10,2,2,9,5,4,4,6,10,11,11,6,8,7,10,11,10,7,11,12,11,9,7,3,2,9,6,3,1,4,8,4,10,9] r17 (by decide)
theorem prev17 : z ^ (13^17) = cls r17 := by
  calc z ^ (13^17) = (z ^ (13^16))^13 := by rw [←pow_mul]; rfl
       _ = (cls r16)^13 := by rw [prev16]
       _ = (cls r16)^8 * (cls r16)^4 * cls r16 := by ring
       _ = cls r17 := by
         have a2 : (cls r16)^2=cls s17 := by simpa [pow_two] using ms17
         have a4 : (cls r16)^4=cls t17 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt17]
         have a8 : (cls r16)^8=cls v17 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv17]
         rw [a8,a4,mw17,mr17]
def b17 : V := [3,9,4,0,3,11,12,10,5,5,6,4,10,6,2,6,9,3,9,1,0,6,4,11,3,4,3,10,4,11,11,2,3,10,7,12,3,10,3,3,7,0,9,9,11,8,12,6,9,6,6,1,10,9,6,9]
def inv17 : V := [3,4,8,4,9,6,0,3,1,4,3,2,9,11,8,4,6,4,6,12,10,11,10,12,6,12,5,4,11,8,10,9,4,6,8,4,12,4,7,5,10,9,12,6,11,10,11,4,6,5,5,1,2,4,9,2]
theorem unit17 : IsUnit (z^(13^17)-z) := by
  rw [prev17,subX r17 b17 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv17)
  exact (mulCert b17 inv17 [11,2,1,8,8,4,10,9,8,6,11,6,4,7,9,10,6,4,6,5,2,6,8,5,8,4,2,8,10,12,8,10,1,7,7,8,1,12,10,0,8,4,4,4,5,8,11,4,0,2,7,11,9,5,5] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s18 : V := [3,12,2,5,1,11,1,0,4,3,7,3,6,0,11,3,9,2,9,9,12,5,10,1,4,0,2,2,4,10,3,1,10,1,10,6,11,11,5,9,0,7,5,0,0,0,2,7,9,1,8,10,4,11,1,9]
theorem ms18 : cls r17 * cls r17 = cls s18 :=
  mulCert r17 r17 [5,9,12,7,12,0,6,2,4,0,6,8,0,2,0,7,1,3,5,5,0,11,12,11,6,5,6,12,0,7,8,10,3,6,4,6,6,11,3,4,6,7,4,6,12,3,11,2,4,5,12,1,3,11,3] s18 (by decide)
def t18 : V := [10,12,3,0,8,6,5,2,9,11,10,9,5,2,8,4,0,10,1,6,11,11,4,7,8,0,4,3,5,10,6,5,4,12,7,5,11,8,3,7,8,8,3,0,10,7,9,11,0,12,5,0,5,4,10,7]
theorem mt18 : cls s18 * cls s18 = cls t18 :=
  mulCert s18 s18 [10,1,2,5,9,12,10,1,3,4,7,8,2,0,1,12,1,12,8,8,5,11,0,9,11,9,11,9,10,10,6,9,1,11,9,2,3,12,0,6,7,10,6,1,11,2,8,12,12,8,4,7,2,12,3] t18 (by decide)
def v18 : V := [3,7,11,6,10,2,1,3,6,12,0,10,11,10,0,4,8,7,8,4,5,4,2,0,6,11,0,6,3,7,5,8,7,11,12,10,11,6,11,9,1,1,11,5,2,2,0,5,4,3,7,8,1,12,8,6]
theorem mv18 : cls t18 * cls t18 = cls v18 :=
  mulCert t18 t18 [5,5,8,0,3,11,5,8,5,5,2,10,7,0,12,6,6,4,10,4,2,9,5,6,10,11,6,10,11,11,3,6,11,1,7,4,12,5,8,8,3,11,12,10,4,12,2,5,4,11,2,9,11,3,10] v18 (by decide)
def w18 : V := [0,0,8,7,7,5,10,4,9,8,3,3,7,9,10,12,9,7,5,7,4,10,2,5,3,8,5,9,6,5,2,6,5,6,11,11,1,4,0,0,8,3,1,10,1,9,8,5,8,11,9,7,9,6,6,12]
theorem mw18 : cls v18 * cls t18 = cls w18 :=
  mulCert v18 t18 [12,7,10,3,0,7,9,5,8,0,7,4,0,11,10,4,2,3,1,12,4,6,1,0,11,12,6,1,5,0,9,9,11,8,8,5,6,11,7,1,2,3,5,4,0,2,12,12,1,8,5,4,3,6,3] w18 (by decide)
def r18 : V := [4,11,12,7,0,5,10,8,0,6,9,4,2,2,11,6,5,6,7,5,4,6,7,0,12,7,6,4,12,3,2,4,3,3,0,9,10,2,10,6,11,2,5,12,9,12,11,8,12,3,8,10,1,11,7,12]
theorem mr18 : cls w18 * cls r17 = cls r18 :=
  mulCert w18 r17 [1,5,1,6,2,6,12,4,2,7,2,7,5,7,9,5,10,7,0,9,6,4,7,8,11,5,3,8,6,9,6,6,0,6,5,8,1,5,6,6,3,10,12,1,3,11,0,4,12,0,11,1,0,1,4] r18 (by decide)
theorem prev18 : z ^ (13^18) = cls r18 := by
  calc z ^ (13^18) = (z ^ (13^17))^13 := by rw [←pow_mul]; rfl
       _ = (cls r17)^13 := by rw [prev17]
       _ = (cls r17)^8 * (cls r17)^4 * cls r17 := by ring
       _ = cls r18 := by
         have a2 : (cls r17)^2=cls s18 := by simpa [pow_two] using ms18
         have a4 : (cls r17)^4=cls t18 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt18]
         have a8 : (cls r17)^8=cls v18 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv18]
         rw [a8,a4,mw18,mr18]
def b18 : V := [4,10,12,7,0,5,10,8,0,6,9,4,2,2,11,6,5,6,7,5,4,6,7,0,12,7,6,4,12,3,2,4,3,3,0,9,10,2,10,6,11,2,5,12,9,12,11,8,12,3,8,10,1,11,7,12]
def inv18 : V := [4,0,0,2,7,10,1,4,6,0,5,4,12,4,6,3,0,1,2,4,6,8,12,9,4,8,1,4,10,9,10,2,12,8,1,11,11,11,11,1,2,1,1,2,8,2,11,4,2,4,7,5,1,10,8,6]
theorem unit18 : IsUnit (z^(13^18)-z) := by
  rw [prev18,subX r18 b18 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv18)
  exact (mulCert b18 inv18 [6,10,6,1,9,6,9,3,7,7,11,8,0,8,5,8,0,5,6,8,1,4,8,0,9,1,1,6,9,9,2,12,8,9,11,12,8,7,1,12,8,8,8,5,11,9,8,4,4,5,10,2,2,7,7] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s19 : V := [1,10,11,12,7,3,7,6,9,6,5,12,12,12,1,1,11,0,8,9,3,0,12,8,1,8,0,11,0,0,5,6,5,1,9,8,2,1,11,3,10,6,0,12,7,5,5,5,3,12,10,12,4,9,11,1]
theorem ms19 : cls r18 * cls r18 = cls s19 :=
  mulCert r18 r18 [6,7,2,1,11,9,11,6,10,1,4,2,11,10,6,0,2,9,3,9,7,7,8,12,3,6,1,8,8,4,6,7,6,10,8,4,1,6,10,8,0,5,12,5,7,8,8,4,11,0,1,1,10,10,1] s19 (by decide)
def t19 : V := [2,11,0,8,4,8,5,3,7,0,12,1,7,5,2,1,5,0,3,11,6,6,12,8,5,6,10,7,3,5,12,6,9,9,11,0,11,11,2,9,3,9,8,6,0,4,0,10,9,6,0,1,0,7,10,12]
theorem mt19 : cls s19 * cls s19 = cls t19 :=
  mulCert s19 s19 [10,4,10,4,12,9,9,9,10,10,6,2,3,2,2,10,9,9,4,8,5,6,8,11,7,10,0,1,12,1,2,10,6,4,10,0,11,4,8,5,7,5,12,1,12,5,11,8,4,5,11,5,11,7,1] t19 (by decide)
def v19 : V := [10,5,4,3,12,7,2,1,12,9,12,3,7,2,2,8,7,0,2,11,9,3,8,12,8,7,0,6,10,12,12,0,12,3,2,10,11,9,3,1,11,0,7,5,12,9,9,6,10,0,10,11,6,12,7,12]
theorem mv19 : cls t19 * cls t19 = cls v19 :=
  mulCert t19 t19 [8,5,2,1,9,7,7,7,5,4,9,1,4,2,5,7,6,12,10,11,6,1,2,3,3,4,0,2,5,12,0,2,7,1,7,1,2,3,3,6,0,4,1,9,7,2,12,2,8,12,0,11,3,4,1] v19 (by decide)
def w19 : V := [4,2,10,0,5,0,9,1,9,1,3,2,0,6,5,2,9,8,2,12,11,0,9,8,2,10,6,4,2,1,0,7,10,7,11,10,6,6,8,1,12,7,4,3,0,6,3,0,3,4,9,9,10,5,10,1]
theorem mw19 : cls v19 * cls t19 = cls w19 :=
  mulCert v19 t19 [9,7,12,5,8,8,3,2,0,8,9,10,12,11,6,7,10,3,12,0,11,3,7,5,1,9,10,2,6,12,2,4,0,1,10,4,8,3,0,10,4,5,9,3,7,2,0,8,12,12,5,8,1,7,1] w19 (by decide)
def r19 : V := [9,5,2,6,12,8,0,9,5,7,7,11,9,11,12,12,5,7,12,6,5,3,4,2,12,4,9,11,5,10,8,9,12,10,9,10,7,12,2,4,10,10,10,11,4,10,12,1,10,11,0,9,11,1,3,11]
theorem mr19 : cls w19 * cls r18 = cls r19 :=
  mulCert w19 r18 [8,3,3,12,0,7,2,11,7,4,7,3,0,5,0,9,2,12,5,3,10,6,0,10,12,5,1,5,10,0,9,5,12,2,0,7,9,5,1,6,1,12,1,0,6,0,4,2,10,4,1,1,10,12,12] r19 (by decide)
theorem prev19 : z ^ (13^19) = cls r19 := by
  calc z ^ (13^19) = (z ^ (13^18))^13 := by rw [←pow_mul]; rfl
       _ = (cls r18)^13 := by rw [prev18]
       _ = (cls r18)^8 * (cls r18)^4 * cls r18 := by ring
       _ = cls r19 := by
         have a2 : (cls r18)^2=cls s19 := by simpa [pow_two] using ms19
         have a4 : (cls r18)^4=cls t19 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt19]
         have a8 : (cls r18)^8=cls v19 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv19]
         rw [a8,a4,mw19,mr19]
def b19 : V := [9,4,2,6,12,8,0,9,5,7,7,11,9,11,12,12,5,7,12,6,5,3,4,2,12,4,9,11,5,10,8,9,12,10,9,10,7,12,2,4,10,10,10,11,4,10,12,1,10,11,0,9,11,1,3,11]
def inv19 : V := [3,12,7,6,5,11,11,6,0,8,6,1,2,9,11,7,10,11,2,0,4,1,10,10,2,9,11,1,4,9,11,0,6,5,9,0,11,10,11,8,3,12,10,1,8,4,6,4,6,0,9,2,11,6,0,8]
theorem unit19 : IsUnit (z^(13^19)-z) := by
  rw [prev19,subX r19 b19 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv19)
  exact (mulCert b19 inv19 [0,9,4,7,10,11,1,3,5,2,2,12,11,1,7,3,12,7,12,0,12,12,10,2,7,10,11,11,6,9,7,7,2,1,8,8,6,7,6,12,9,3,8,9,0,4,6,6,4,1,7,10,5,4,10] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s20 : V := [8,10,4,2,4,6,6,7,8,11,10,3,9,9,11,11,10,12,4,1,0,10,5,6,5,4,3,9,10,1,0,12,6,12,9,10,7,7,9,9,9,8,12,8,10,5,1,9,9,2,10,6,6,8,12,2]
theorem ms20 : cls r19 * cls r19 = cls s20 :=
  mulCert r19 r19 [11,8,2,9,3,8,2,10,6,0,1,2,3,8,5,2,4,6,11,7,0,5,3,3,7,4,0,12,7,5,4,2,6,2,9,9,0,11,4,5,6,3,4,2,8,11,3,5,2,12,8,2,5,6,4] s20 (by decide)
def t20 : V := [1,6,6,12,7,6,3,0,7,3,3,10,11,2,11,1,3,8,12,11,12,5,10,12,3,4,4,10,6,9,7,2,3,9,2,3,2,5,8,2,11,8,3,1,4,6,2,5,0,6,6,9,4,7,2,1]
theorem mt20 : cls s20 * cls s20 = cls t20 :=
  mulCert s20 s20 [7,0,4,6,9,6,10,9,8,1,3,8,12,4,0,6,6,6,9,1,1,0,2,2,11,1,10,11,7,5,2,2,5,3,2,8,1,10,0,9,2,8,0,12,2,7,4,0,4,11,9,9,4,1,4] t20 (by decide)
def v20 : V := [5,1,5,12,0,11,8,2,6,0,4,2,12,1,9,0,4,1,4,7,6,2,5,11,9,1,9,10,0,9,4,10,7,4,10,5,10,10,3,0,10,2,10,4,4,3,1,11,2,8,11,10,12,3,4,9]
theorem mv20 : cls t20 * cls t20 = cls v20 :=
  mulCert t20 t20 [1,6,2,10,4,0,8,10,0,11,8,5,2,5,10,7,2,9,11,3,3,4,3,11,0,9,7,9,2,9,2,6,11,8,0,5,0,1,3,11,11,12,11,4,8,2,5,11,10,4,0,3,4,2,1] v20 (by decide)
def w20 : V := [0,10,12,6,4,2,6,10,4,7,9,4,0,12,12,8,5,9,9,0,1,6,1,10,7,10,9,6,5,3,4,6,11,12,0,12,4,10,10,7,11,4,12,4,11,3,9,11,1,3,8,10,12,7,2,11]
theorem mw20 : cls v20 * cls t20 = cls w20 :=
  mulCert v20 t20 [2,9,5,2,6,8,0,12,11,3,3,6,2,12,10,5,3,7,6,2,10,6,4,6,3,12,7,4,2,2,1,0,0,10,8,6,11,2,12,3,0,8,10,4,3,4,5,4,7,10,0,6,2,4,9] w20 (by decide)
def r20 : V := [10,10,9,1,6,6,0,10,6,6,3,11,12,6,10,8,12,0,12,3,5,0,12,3,9,5,1,0,2,4,5,9,3,2,12,3,5,5,9,9,9,1,2,3,11,9,7,11,3,2,5,12,12,9,1,10]
theorem mr20 : cls w20 * cls r19 = cls r20 :=
  mulCert w20 r19 [9,10,11,3,0,8,7,5,4,7,12,11,6,1,12,8,8,9,12,1,7,4,10,8,3,6,3,8,4,0,1,8,9,8,7,9,9,4,10,9,2,8,1,2,10,6,8,12,6,3,1,9,12,8,4] r20 (by decide)
theorem prev20 : z ^ (13^20) = cls r20 := by
  calc z ^ (13^20) = (z ^ (13^19))^13 := by rw [←pow_mul]; rfl
       _ = (cls r19)^13 := by rw [prev19]
       _ = (cls r19)^8 * (cls r19)^4 * cls r19 := by ring
       _ = cls r20 := by
         have a2 : (cls r19)^2=cls s20 := by simpa [pow_two] using ms20
         have a4 : (cls r19)^4=cls t20 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt20]
         have a8 : (cls r19)^8=cls v20 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv20]
         rw [a8,a4,mw20,mr20]
def b20 : V := [10,9,9,1,6,6,0,10,6,6,3,11,12,6,10,8,12,0,12,3,5,0,12,3,9,5,1,0,2,4,5,9,3,2,12,3,5,5,9,9,9,1,2,3,11,9,7,11,3,2,5,12,12,9,1,10]
def inv20 : V := [4,7,0,10,7,9,1,9,2,0,6,10,6,12,11,11,1,8,6,10,2,0,6,0,11,7,6,10,6,12,7,9,0,1,11,3,11,5,5,4,1,1,4,8,12,12,1,0,0,3,11,9,0,0,4,12]
theorem unit20 : IsUnit (z^(13^20)-z) := by
  rw [prev20,subX r20 b20 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv20)
  exact (mulCert b20 inv20 [0,6,5,4,7,2,4,1,12,9,9,0,1,10,11,12,1,2,11,9,2,11,12,7,0,7,0,5,12,3,3,6,8,8,6,0,7,12,2,3,1,0,9,6,11,0,9,3,0,9,10,11,3,7,3] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s21 : V := [3,10,1,8,2,5,5,6,7,4,10,8,6,2,2,7,4,5,1,3,7,4,11,9,7,0,12,3,9,4,8,1,5,3,8,6,4,11,12,4,3,3,11,2,7,3,8,1,1,11,0,3,0,1,0,11]
theorem ms21 : cls r20 * cls r20 = cls s21 :=
  mulCert r20 r20 [5,6,5,0,5,0,5,0,11,2,10,4,10,6,7,1,8,11,11,11,12,9,12,10,10,2,8,8,1,12,0,2,10,3,5,8,0,3,11,6,10,12,10,6,7,7,12,4,3,3,3,6,9,2,9] s21 (by decide)
def t21 : V := [8,6,10,7,3,2,4,5,8,11,5,4,5,12,8,0,2,11,3,6,5,2,8,7,11,5,7,2,2,8,11,11,2,4,10,10,3,6,2,7,10,12,10,3,0,3,0,11,7,3,5,3,1,5,3]
theorem mt21 : cls s21 * cls s21 = cls t21 :=
  mulCert s21 s21 [3,3,0,4,12,4,2,6,12,11,0,2,4,7,9,3,11,3,0,11,4,10,2,4,2,9,8,1,8,0,4,4,7,7,7,10,5,12,5,7,2,10,6,4,7,8,2,9,11,2,8,12,11,5,4] t21 (by decide)
def v21 : V := [0,4,12,8,4,7,12,9,9,2,7,1,8,0,12,12,12,12,7,7,7,10,7,11,2,4,12,2,6,9,3,11,6,9,5,8,6,11,6,1,6,10,7,8,8,1,8,0,2,6,2,11,9,4,9,1]
theorem mv21 : cls t21 * cls t21 = cls v21 :=
  mulCert t21 t21 [10,6,12,10,8,10,7,12,5,7,4,9,3,12,0,4,11,1,9,4,6,9,3,0,4,5,1,9,12,6,5,12,11,2,4,4,5,9,2,4,2,0,5,2,1,1,11,8,10,3,8,12,9] v21 (by decide)
def w21 : V := [7,11,3,10,10,3,2,4,10,6,7,0,4,6,7,6,11,0,5,3,3,8,3,6,3,2,8,6,1,0,0,1,5,1,10,0,5,3,5,2,0,4,2,10,11,7,1,7,8,3,2,1,10,9,8,7]
theorem mw21 : cls v21 * cls t21 = cls w21 :=
  mulCert v21 t21 [5,6,0,5,4,8,12,7,12,5,12,9,12,2,12,7,8,12,5,2,12,8,10,8,12,6,4,9,0,5,0,12,3,11,11,8,2,12,4,6,7,11,3,7,10,0,8,6,9,11,1,2,0,3] w21 (by decide)
def r21 : V := [0,6,9,1,11,4,2,3,8,4,6,11,4,2,6,7,10,5,8,6,7,2,11,3,8,1,7,0,10,12,8,8,1,7,8,10,2,8,6,5,5,9,10,10,11,1,8,9,10,7,11,10,5,7,10]
theorem mr21 : cls w21 * cls r20 = cls r21 :=
  mulCert w21 r20 [2,0,2,11,11,2,7,0,12,10,8,9,0,2,10,2,11,1,11,6,12,2,8,12,5,2,3,10,3,12,5,3,7,7,0,1,12,4,5,5,11,8,9,6,4,0,9,0,1,8,0,11,9,12,5] r21 (by decide)
theorem prev21 : z ^ (13^21) = cls r21 := by
  calc z ^ (13^21) = (z ^ (13^20))^13 := by rw [←pow_mul]; rfl
       _ = (cls r20)^13 := by rw [prev20]
       _ = (cls r20)^8 * (cls r20)^4 * cls r20 := by ring
       _ = cls r21 := by
         have a2 : (cls r20)^2=cls s21 := by simpa [pow_two] using ms21
         have a4 : (cls r20)^4=cls t21 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt21]
         have a8 : (cls r20)^8=cls v21 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv21]
         rw [a8,a4,mw21,mr21]
def b21 : V := [0,5,9,1,11,4,2,3,8,4,6,11,4,2,6,7,10,5,8,6,7,2,11,3,8,1,7,0,10,12,8,8,1,7,8,10,2,8,6,5,5,9,10,10,11,1,8,9,10,7,11,10,5,7,10]
def inv21 : V := [3,6,5,5,8,8,6,12,4,2,0,3,1,1,5,6,7,3,7,3,2,1,3,3,9,3,7,3,11,11,5,3,11,2,12,0,12,3,0,2,0,1,4,6,4,9,8,2,3,5,6,1,10,8,6,3]
theorem unit21 : IsUnit (z^(13^21)-z) := by
  rw [prev21,subX r21 b21 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv21)
  exact (mulCert b21 inv21 [10,9,5,8,8,12,6,5,1,9,10,7,10,7,2,10,12,4,1,4,12,9,1,3,0,1,9,12,9,2,0,12,12,3,8,4,3,4,3,7,3,8,2,9,12,12,0,7,2,10,6,3,8,4] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s22 : V := [4,12,8,9,9,10,6,4,8,10,4,4,3,12,3,12,10,0,10,11,0,6,8,4,5,6,5,6,0,0,6,9,9,6,9,11,2,6,9,10,10,12,6,8,0,12,0,11,3,2,6,4,12,12,5,9]
theorem ms22 : cls r21 * cls r21 = cls s22 :=
  mulCert r21 r21 [1,2,0,8,2,0,10,5,11,8,0,11,0,12,2,2,5,7,12,7,7,6,11,11,7,4,3,8,11,0,10,9,12,6,3,10,6,11,7,10,9,4,1,2,5,3,1,9,6,12,10,5,9] s22 (by decide)
def t22 : V := [7,6,3,3,12,10,6,10,4,5,3,5,12,10,7,6,4,10,4,2,4,2,1,2,7,8,11,2,2,5,10,1,5,7,4,3,7,0,11,0,0,7,5,6,11,3,9,2,1,9,4,0,9,4,10,12]
theorem mt22 : cls s22 * cls s22 = cls t22 :=
  mulCert s22 s22 [1,9,4,7,10,6,11,4,4,8,1,9,10,11,6,4,11,7,1,5,8,1,12,11,1,11,9,0,8,7,11,3,7,12,11,1,8,11,2,6,8,8,5,0,11,7,7,8,2,3,4,6,4,6,3] t22 (by decide)
def v22 : V := [3,9,9,1,8,11,5,4,9,7,11,10,10,3,12,12,1,3,6,1,12,2,1,4,3,5,9,5,11,6,12,8,11,10,8,10,5,12,9,9,10,2,7,12,4,10,2,3,12,12,0,11,5,10,2,2]
theorem mv22 : cls t22 * cls t22 = cls v22 :=
  mulCert t22 t22 [8,9,10,4,4,8,6,10,5,0,1,4,1,12,0,3,4,5,1,12,8,11,3,7,8,4,11,11,12,2,10,2,2,5,4,0,0,12,12,2,0,1,3,0,11,0,6,1,11,11,9,12,9,4,1] v22 (by decide)
def w22 : V := [12,1,10,3,11,12,8,6,6,11,5,4,5,2,0,11,6,4,2,3,0,5,8,9,5,11,7,11,12,6,7,6,11,6,6,8,11,1,8,2,0,6,4,1,3,4,7,5,9,8,9,5,5,0,11,2]
theorem mw22 : cls v22 * cls t22 = cls w22 :=
  mulCert v22 t22 [1,5,1,6,4,3,12,4,0,8,1,0,0,3,4,3,6,7,3,1,1,11,3,9,0,3,0,11,6,12,8,9,1,0,7,5,4,3,8,2,10,12,7,9,4,4,8,0,6,7,8,1,7,9,11] w22 (by decide)
def r22 : V := [2,2,11,6,10,9,5,6,6,1,6,10,4,3,2,10,4,8,11,10,0,8,2,5,12,11,5,10,0,2,9,6,7,12,4,0,3,8,12,0,0,10,9,2,1,11,0,12,12,2,6,11,2,5,10,10]
theorem mr22 : cls w22 * cls r21 = cls r22 :=
  mulCert w22 r21 [7,8,0,7,2,6,11,0,2,5,9,1,1,5,5,6,7,0,3,2,0,2,2,6,8,6,10,8,1,10,6,1,11,8,10,0,11,5,11,6,11,3,3,3,8,11,2,8,6,12,7,5,6,7] r22 (by decide)
theorem prev22 : z ^ (13^22) = cls r22 := by
  calc z ^ (13^22) = (z ^ (13^21))^13 := by rw [←pow_mul]; rfl
       _ = (cls r21)^13 := by rw [prev21]
       _ = (cls r21)^8 * (cls r21)^4 * cls r21 := by ring
       _ = cls r22 := by
         have a2 : (cls r21)^2=cls s22 := by simpa [pow_two] using ms22
         have a4 : (cls r21)^4=cls t22 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt22]
         have a8 : (cls r21)^8=cls v22 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv22]
         rw [a8,a4,mw22,mr22]
def b22 : V := [2,1,11,6,10,9,5,6,6,1,6,10,4,3,2,10,4,8,11,10,0,8,2,5,12,11,5,10,0,2,9,6,7,12,4,0,3,8,12,0,0,10,9,2,1,11,0,12,12,2,6,11,2,5,10,10]
def inv22 : V := [10,4,9,10,8,3,10,7,3,3,11,10,5,7,2,2,12,1,3,0,5,4,4,1,0,2,8,9,9,12,2,0,5,9,10,2,12,3,3,10,9,10,11,2,5,12,3,0,4,7,7,6,9,7,11,7]
theorem unit22 : IsUnit (z^(13^22)-z) := by
  rw [prev22,subX r22 b22 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv22)
  exact (mulCert b22 inv22 [5,10,2,5,5,6,9,11,5,6,8,7,2,8,7,4,8,3,10,2,11,10,3,5,10,2,6,10,4,5,11,1,11,1,11,2,4,5,3,3,8,2,1,0,2,11,0,10,0,5,0,11,7,1,5] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s23 : V := [6,0,8,8,8,7,0,11,5,11,12,9,1,0,11,2,12,2,11,4,2,8,9,7,6,8,9,7,0,6,5,9,3,12,0,0,0,5,9,12,9,7,12,2,4,1,1,9,6,3,9,1,12,2,8,9]
theorem ms23 : cls r22 * cls r22 = cls s23 :=
  mulCert r22 r22 [7,4,10,7,1,0,8,7,7,2,10,11,0,8,1,0,0,12,1,10,12,11,12,7,7,0,12,8,9,7,7,8,2,0,12,0,2,12,10,2,4,4,5,8,3,8,6,10,11,8,11,5,6,0,9] s23 (by decide)
def t23 : V := [8,12,6,6,9,1,6,4,9,0,11,0,12,8,11,11,0,1,8,5,11,7,10,0,8,2,7,6,8,0,9,8,7,3,4,9,7,11,9,4,10,5,5,6,8,6,4,4,8,2,10,12,2,11,0,2]
theorem mt23 : cls s23 * cls s23 = cls t23 :=
  mulCert s23 s23 [6,10,2,11,12,10,12,4,12,12,6,9,2,7,4,11,7,7,11,6,3,8,2,10,11,1,12,6,4,0,7,10,8,9,8,0,9,1,6,1,12,6,4,9,11,11,8,1,6,12,9,6,2,8,3] t23 (by decide)
def v23 : V := [4,3,5,7,10,8,2,5,1,0,4,8,12,12,3,5,2,8,2,5,7,6,0,2,6,1,0,5,10,5,6,0,1,0,11,1,12,9,3,11,9,4,0,6,10,1,3,7,2,6,12,6,11,8,8,12]
theorem mv23 : cls t23 * cls t23 = cls v23 :=
  mulCert t23 t23 [11,10,1,11,12,5,12,10,9,0,2,11,7,11,3,10,1,3,3,8,5,11,8,1,11,12,12,0,4,0,1,9,7,10,2,6,11,6,2,7,1,4,7,1,7,8,7,4,0,12,1,2,7,5,4] v23 (by decide)
def w23 : V := [0,12,2,4,6,11,5,9,11,7,2,4,8,0,2,11,12,1,0,10,12,7,12,3,1,4,10,3,9,12,3,5,4,10,0,10,1,6,12,9,10,4,4,11,6,10,3,0,3,7,11,2,7,0,7,9]
theorem mw23 : cls v23 * cls t23 = cls w23 :=
  mulCert v23 t23 [5,6,8,0,10,1,10,2,4,12,1,1,11,8,1,6,11,4,11,11,0,6,11,9,10,2,11,9,2,11,11,6,5,4,12,10,1,6,6,10,11,10,8,6,9,10,7,1,1,8,0,0,11,7,11] w23 (by decide)
def r23 : V := [1,6,12,6,0,3,9,2,1,3,12,5,8,11,0,4,7,9,5,2,4,9,10,10,8,12,9,11,9,12,0,3,5,5,0,9,12,0,6,4,9,8,0,7,3,2,1,8,9,1,2,10,8,0,8,7]
theorem mr23 : cls w23 * cls r22 = cls r23 :=
  mulCert w23 r22 [10,5,3,12,7,7,2,12,1,10,5,6,3,1,5,12,3,8,5,8,12,6,10,4,2,3,9,6,5,12,10,2,12,4,6,0,8,3,0,0,1,1,4,1,11,4,0,1,12,7,10,11,9,6,12] r23 (by decide)
theorem prev23 : z ^ (13^23) = cls r23 := by
  calc z ^ (13^23) = (z ^ (13^22))^13 := by rw [←pow_mul]; rfl
       _ = (cls r22)^13 := by rw [prev22]
       _ = (cls r22)^8 * (cls r22)^4 * cls r22 := by ring
       _ = cls r23 := by
         have a2 : (cls r22)^2=cls s23 := by simpa [pow_two] using ms23
         have a4 : (cls r22)^4=cls t23 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt23]
         have a8 : (cls r22)^8=cls v23 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv23]
         rw [a8,a4,mw23,mr23]
def b23 : V := [1,5,12,6,0,3,9,2,1,3,12,5,8,11,0,4,7,9,5,2,4,9,10,10,8,12,9,11,9,12,0,3,5,5,0,9,12,0,6,4,9,8,0,7,3,2,1,8,9,1,2,10,8,0,8,7]
def inv23 : V := [6,8,10,11,12,11,8,4,4,12,11,8,11,3,11,12,4,3,4,10,3,10,6,0,2,11,4,5,9,9,5,12,8,4,9,3,8,2,2,11,5,1,11,4,6,6,1,1,3,6,6,0,3,3,5,11]
theorem unit23 : IsUnit (z^(13^23)-z) := by
  rw [prev23,subX r23 b23 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv23)
  exact (mulCert b23 inv23 [2,8,12,12,12,12,1,2,6,9,2,0,4,1,8,3,6,0,11,5,0,6,0,8,0,6,9,10,5,1,2,5,11,3,8,9,10,4,7,11,4,12,2,3,9,1,10,11,11,5,1,0,3,8,12] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s24 : V := [2,12,6,0,8,12,10,5,10,3,8,11,7,11,11,3,6,0,8,12,3,12,8,5,0,7,1,8,7,3,4,12,4,2,12,10,1,7,9,0,7,6,8,4,4,7,1,9,1,2,2,6,7,9,12,5]
theorem ms24 : cls r23 * cls r23 = cls s24 :=
  mulCert r23 r23 [10,3,2,10,12,3,3,6,10,10,2,4,4,9,11,9,11,7,9,0,7,10,12,0,3,9,12,5,10,2,10,8,11,10,2,8,5,9,9,7,8,8,5,6,1,9,8,3,8,8,0,11,1,1,10] s24 (by decide)
def t24 : V := [5,1,10,2,8,7,1,10,3,8,5,1,9,10,6,1,3,10,5,10,12,1,10,1,11,9,7,3,10,3,11,2,10,9,7,2,9,2,9,7,6,5,12,7,11,0,9,3,5,0,4,0,2,7,10,4]
theorem mt24 : cls s24 * cls s24 = cls t24 :=
  mulCert s24 s24 [10,1,4,0,2,7,5,10,3,10,1,0,10,4,4,3,8,3,9,6,3,10,2,3,0,9,8,12,7,0,2,7,2,9,9,4,12,8,6,3,12,7,4,8,8,11,12,7,1,7,11,7,0,5,12] t24 (by decide)
def v24 : V := [6,4,1,4,6,2,10,9,8,9,2,7,2,8,4,10,11,5,5,2,1,9,7,4,2,10,10,7,0,8,5,2,1,9,0,5,10,7,7,7,12,0,3,8,10,1,2,7,10,8,2,2,4,5,7,12]
theorem mv24 : cls t24 * cls t24 = cls v24 :=
  mulCert t24 t24 [5,0,7,9,4,8,9,0,8,3,6,3,1,6,11,8,7,6,9,12,10,6,6,5,10,10,2,1,7,4,7,6,6,7,9,5,11,5,4,2,3,7,9,7,8,8,8,11,10,4,6,4,4,9,3] v24 (by decide)
def w24 : V := [8,6,7,12,5,6,10,3,5,3,4,11,9,2,2,10,6,4,11,9,9,3,5,0,10,6,1,9,10,2,3,6,0,4,0,6,0,3,9,8,2,0,11,1,0,7,3,10,3,5,1,3,7,0,5,10]
theorem mw24 : cls v24 * cls t24 = cls w24 :=
  mulCert v24 t24 [1,7,6,11,7,11,1,6,6,2,1,1,8,12,10,11,10,0,8,4,1,5,7,8,4,12,3,1,7,6,2,2,5,3,5,5,4,0,0,3,5,7,10,5,5,6,5,5,2,1,7,4,6,0,9] w24 (by decide)
def r24 : V := [10,1,1,6,2,10,2,2,1,4,12,9,9,10,12,10,6,9,3,4,11,1,6,4,8,3,11,9,1,11,3,10,12,8,11,0,9,8,4,9,12,3,6,7,5,2,7,10,9,8,3,10,4,4,6,6]
theorem mr24 : cls w24 * cls r23 = cls r24 :=
  mulCert w24 r23 [7,9,0,9,1,9,4,11,4,12,0,3,5,9,3,4,10,5,12,0,6,8,12,8,7,5,6,2,6,11,10,5,2,4,9,10,8,3,2,2,9,11,7,2,5,5,10,11,7,1,0,1,1,1,5] r24 (by decide)
theorem prev24 : z ^ (13^24) = cls r24 := by
  calc z ^ (13^24) = (z ^ (13^23))^13 := by rw [←pow_mul]; rfl
       _ = (cls r23)^13 := by rw [prev23]
       _ = (cls r23)^8 * (cls r23)^4 * cls r23 := by ring
       _ = cls r24 := by
         have a2 : (cls r23)^2=cls s24 := by simpa [pow_two] using ms24
         have a4 : (cls r23)^4=cls t24 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt24]
         have a8 : (cls r23)^8=cls v24 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv24]
         rw [a8,a4,mw24,mr24]
def b24 : V := [10,0,1,6,2,10,2,2,1,4,12,9,9,10,12,10,6,9,3,4,11,1,6,4,8,3,11,9,1,11,3,10,12,8,11,0,9,8,4,9,12,3,6,7,5,2,7,10,9,8,3,10,4,4,6,6]
def inv24 : V := [9,7,11,3,12,1,8,9,2,0,0,3,10,7,6,5,11,12,9,12,8,5,2,11,5,4,10,8,5,2,1,6,1,1,6,8,6,7,0,1,4,11,0,11,5,3,3,5,10,5,10,4,0,0,5,2]
theorem unit24 : IsUnit (z^(13^24)-z) := by
  rw [prev24,subX r24 b24 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv24)
  exact (mulCert b24 inv24 [7,8,9,7,2,11,12,1,10,1,5,8,12,11,1,12,11,3,5,9,7,0,8,5,5,0,2,2,10,4,12,3,10,6,3,11,5,3,10,10,0,10,6,0,7,8,10,1,6,9,2,11,12,5,12] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s25 : V := [9,9,9,5,12,1,11,9,4,11,10,1,9,10,4,1,8,4,4,2,12,5,10,10,6,12,8,11,9,11,10,12,5,8,8,2,12,11,10,7,6,12,0,6,5,8,8,2,12,4,8,7,5,7,5,8]
theorem ms25 : cls r24 * cls r24 = cls s25 :=
  mulCert r24 r24 [0,7,3,8,8,0,7,9,0,7,8,2,9,7,12,11,4,7,10,12,9,6,4,9,4,4,7,4,1,7,7,10,5,10,12,4,11,5,5,1,3,7,4,3,1,6,3,5,8,4,9,0,10,0,10] s25 (by decide)
def t25 : V := [12,2,0,5,11,5,12,7,3,4,4,0,10,4,2,9,10,12,4,6,4,4,5,5,0,0,3,5,11,7,7,0,6,11,8,2,12,10,2,0,8,11,0,4,12,6,8,5,12,9,9,11,10,5,7,4]
theorem mt25 : cls s25 * cls s25 = cls t25 :=
  mulCert s25 s25 [12,0,5,3,5,2,9,1,9,2,5,12,3,0,9,11,9,9,5,4,1,5,10,8,12,9,7,12,1,8,5,6,12,6,10,8,7,7,1,6,1,4,0,2,0,5,8,9,11,1,12,6,9,4,12] t25 (by decide)
def v25 : V := [2,0,1,5,1,9,3,6,6,10,2,3,12,6,1,5,11,3,8,5,7,7,8,8,1,10,8,7,10,9,12,9,8,0,9,4,4,5,6,0,11,11,6,9,0,12,10,12,11,11,10,0,0,8,4,7]
theorem mv25 : cls t25 * cls t25 = cls v25 :=
  mulCert t25 t25 [10,4,4,11,12,3,8,12,4,0,6,7,5,9,7,4,0,12,4,6,2,4,3,10,10,2,5,6,12,3,6,10,9,10,9,5,5,7,0,6,10,10,8,3,2,11,1,3,9,6,1,3,11,11,3] v25 (by decide)
def w25 : V := [3,11,6,8,8,4,1,10,2,0,10,2,2,7,9,1,4,6,5,1,7,12,12,1,3,7,9,2,10,7,2,11,1,2,4,3,3,8,0,5,7,12,0,8,9,7,9,9,7,11,7,11,7,11,12,11]
theorem mw25 : cls v25 * cls t25 = cls w25 :=
  mulCert v25 t25 [11,7,6,5,7,4,9,11,8,0,1,3,12,0,12,4,0,5,5,1,3,2,0,0,2,9,10,6,11,3,10,8,8,3,1,7,6,5,8,9,1,8,0,8,0,0,2,7,10,8,1,10,5,9,2] w25 (by decide)
def r25 : V := [4,10,2,4,12,9,9,0,9,10,5,7,4,2,8,10,0,12,5,10,9,2,12,12,8,7,5,2,11,4,0,11,10,10,6,10,12,2,4,2,6,9,8,1,5,11,8,2,12,4,12,5,1,1,5,11]
theorem mr25 : cls w25 * cls r24 = cls r25 :=
  mulCert w25 r24 [0,10,11,9,4,6,12,11,12,8,5,2,5,6,5,10,5,2,6,11,3,12,3,7,1,9,1,1,2,3,9,11,4,10,11,8,12,6,4,9,10,6,9,4,1,6,6,4,7,7,11,10,4,6,1] r25 (by decide)
theorem prev25 : z ^ (13^25) = cls r25 := by
  calc z ^ (13^25) = (z ^ (13^24))^13 := by rw [←pow_mul]; rfl
       _ = (cls r24)^13 := by rw [prev24]
       _ = (cls r24)^8 * (cls r24)^4 * cls r24 := by ring
       _ = cls r25 := by
         have a2 : (cls r24)^2=cls s25 := by simpa [pow_two] using ms25
         have a4 : (cls r24)^4=cls t25 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt25]
         have a8 : (cls r24)^8=cls v25 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv25]
         rw [a8,a4,mw25,mr25]
def b25 : V := [4,9,2,4,12,9,9,0,9,10,5,7,4,2,8,10,0,12,5,10,9,2,12,12,8,7,5,2,11,4,0,11,10,10,6,10,12,2,4,2,6,9,8,1,5,11,8,2,12,4,12,5,1,1,5,11]
def inv25 : V := [8,5,9,7,0,2,1,2,10,0,9,4,10,6,10,2,10,1,4,1,2,5,0,7,2,9,0,9,10,9,6,2,0,12,9,8,1,10,5,10,8,4,4,4,3,3,2,10,2,6,4,8,5,4,11,10]
theorem unit25 : IsUnit (z^(13^25)-z) := by
  rw [prev25,subX r25 b25 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv25)
  exact (mulCert b25 inv25 [2,1,9,8,9,12,7,11,10,2,2,6,12,1,10,9,3,5,7,6,10,5,7,9,3,12,9,8,5,10,2,10,6,9,7,9,9,4,6,10,10,10,10,4,9,6,8,12,0,10,9,2,4,3,6] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s26 : V := [1,1,1,4,4,12,3,4,12,3,8,10,3,9,4,7,6,9,3,9,6,7,4,6,11,9,3,1,9,10,11,11,1,10,8,7,8,11,4,5,9,3,9,9,12,3,10,5,10,5,1,3,0,5,12,3]
theorem ms26 : cls r25 * cls r25 = cls s26 :=
  mulCert r25 r25 [6,10,12,0,6,9,1,4,5,11,10,2,12,2,3,10,11,9,3,1,2,0,10,1,10,8,12,6,12,10,0,3,6,5,3,0,5,11,1,11,4,12,11,0,8,12,9,6,7,3,10,10,11,11,4] s26 (by decide)
def t26 : V := [10,6,1,2,9,8,10,9,0,5,0,4,6,1,9,10,10,0,4,6,7,11,12,3,5,3,6,5,10,4,5,4,3,2,4,8,9,11,8,3,0,10,12,12,1,0,6,1,4,0,0,6,0,9,0,11]
theorem mt26 : cls s26 * cls s26 = cls t26 :=
  mulCert s26 s26 [12,2,8,3,4,5,3,4,9,1,1,6,6,12,4,5,3,2,5,10,9,3,7,6,8,8,11,12,12,12,0,8,2,0,4,2,7,10,11,12,5,1,11,7,0,9,4,9,2,9,6,12,2,2,9] t26 (by decide)
def v26 : V := [12,2,7,8,3,1,1,7,11,10,6,0,9,9,5,0,1,5,5,1,5,0,9,0,12,5,11,5,5,9,4,8,10,6,5,7,0,3,3,0,6,6,12,10,4,4,6,1,6,6,10,12,11,5,0,11]
theorem mv26 : cls t26 * cls t26 = cls v26 :=
  mulCert t26 t26 [4,12,2,11,3,5,5,7,9,7,11,5,1,11,5,6,12,11,7,11,1,1,4,8,6,9,4,0,1,8,1,3,5,6,5,9,5,10,10,0,3,4,9,9,9,7,0,5,10,3,8,11,5,5,4] v26 (by decide)
def w26 : V := [10,4,11,8,5,0,9,9,12,8,8,4,6,9,0,11,3,6,3,11,5,1,6,7,0,3,3,4,5,3,4,5,11,4,3,3,10,11,5,5,5,2,4,5,8,12,0,4,12,10,9,9,12,8,10,5]
theorem mw26 : cls v26 * cls t26 = cls w26 :=
  mulCert v26 t26 [5,12,9,11,5,4,6,9,11,6,10,10,0,12,11,10,1,12,1,5,9,3,12,10,3,8,12,7,7,1,0,1,6,6,0,11,2,8,6,0,12,4,10,7,12,6,4,4,9,6,8,12,0,5,4] w26 (by decide)
def r26 : V := [6,9,9,8,11,12,5,4,5,4,3,9,11,1,11,10,1,7,12,2,4,3,6,3,1,8,0,4,6,3,1,9,2,11,2,12,0,5,8,8,6,3,12,8,7,12,0,6,0,9,7,5,8,0,6,1]
theorem mr26 : cls w26 * cls r25 = cls r26 :=
  mulCert w26 r25 [11,11,9,2,1,11,4,6,5,2,6,12,4,3,4,6,2,3,4,0,0,0,4,2,2,4,0,4,9,9,7,4,3,6,4,0,12,3,1,12,11,2,12,12,4,5,10,8,1,7,8,4,11,12,3] r26 (by decide)
theorem prev26 : z ^ (13^26) = cls r26 := by
  calc z ^ (13^26) = (z ^ (13^25))^13 := by rw [←pow_mul]; rfl
       _ = (cls r25)^13 := by rw [prev25]
       _ = (cls r25)^8 * (cls r25)^4 * cls r25 := by ring
       _ = cls r26 := by
         have a2 : (cls r25)^2=cls s26 := by simpa [pow_two] using ms26
         have a4 : (cls r25)^4=cls t26 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt26]
         have a8 : (cls r25)^8=cls v26 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv26]
         rw [a8,a4,mw26,mr26]
def b26 : V := [6,8,9,8,11,12,5,4,5,4,3,9,11,1,11,10,1,7,12,2,4,3,6,3,1,8,0,4,6,3,1,9,2,11,2,12,0,5,8,8,6,3,12,8,7,12,0,6,0,9,7,5,8,0,6,1]
def inv26 : V := [11,0,6,10,2,3,7,6,9,0,8,11,6,1,11,11,3,6,11,1,1,11,6,11,3,5,3,4,0,1,5,3,0,9,4,10,7,2,4,5,10,0,6,11,6,6,7,11,6,1,7,12,8,4,2,1]
theorem unit26 : IsUnit (z^(13^26)-z) := by
  rw [prev26,subX r26 b26 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv26)
  exact (mulCert b26 inv26 [0,4,11,2,8,8,7,8,8,7,5,3,7,0,4,0,9,9,0,2,1,10,0,0,8,12,5,9,0,2,1,10,4,9,8,5,8,5,9,12,10,10,12,12,10,11,0,7,8,1,6,0,7,6,1] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s27 : V := [9,0,5,11,1,10,0,9,6,12,10,0,8,10,1,10,2,0,5,3,6,3,4,6,3,9,4,8,0,4,5,7,11,7,4,11,12,12,3,8,11,6,7,10,2,3,11,8,9,7,5,10,1,4,3,11]
theorem ms27 : cls r26 * cls r26 = cls s27 :=
  mulCert r26 r26 [3,9,11,7,7,2,8,12,3,5,8,5,12,6,6,3,10,1,10,3,10,1,6,0,2,6,7,11,7,9,9,11,9,12,11,8,7,11,4,5,2,10,9,6,2,2,4,12,8,4,2,3,6,10,1] s27 (by decide)
def t27 : V := [1,8,9,1,1,3,7,11,9,5,1,6,10,5,1,2,7,2,0,6,5,2,4,8,4,3,4,5,0,9,11,5,8,12,4,9,12,11,3,4,9,8,6,4,2,0,3,2,6,1,10,12,5,0,11,7]
theorem mt27 : cls s27 * cls s27 = cls t27 :=
  mulCert s27 s27 [6,9,2,11,5,3,3,0,5,10,8,12,3,3,3,7,1,10,12,4,8,6,11,5,8,5,3,1,8,4,12,0,3,4,4,3,5,9,7,8,5,5,5,10,6,0,11,11,10,8,6,6,6,6,4] t27 (by decide)
def v27 : V := [3,11,11,8,4,5,0,10,10,4,12,11,10,3,11,2,12,0,9,11,6,6,12,9,5,10,7,6,1,9,9,7,9,0,0,7,10,5,10,5,12,10,2,1,4,5,11,11,3,4,6,4,12,6,4,8]
theorem mv27 : cls t27 * cls t27 = cls v27 :=
  mulCert t27 t27 [7,8,8,6,5,5,5,9,9,2,11,11,10,6,10,11,4,11,11,3,4,7,8,0,11,3,0,11,11,12,7,3,1,11,1,10,8,3,1,10,10,3,10,0,0,6,4,10,11,12,2,6,0,4,10] v27 (by decide)
def w27 : V := [1,6,1,0,7,0,4,7,4,1,5,9,3,11,2,1,8,10,1,10,0,12,12,2,1,6,7,8,7,4,7,3,5,8,8,6,8,8,10,1,2,4,7,7,0,7,0,12,8,2,7,6,3,6,10,10]
theorem mw27 : cls v27 * cls t27 = cls w27 :=
  mulCert v27 t27 [6,3,10,4,8,8,7,3,7,9,3,7,2,11,3,8,7,1,8,9,11,1,4,8,8,8,0,10,9,3,0,7,5,2,12,8,10,6,0,1,4,12,5,5,3,11,12,2,8,11,11,2,12,4,4] w27 (by decide)
def r27 : V := [12,0,1,5,4,3,11,8,2,4,5,12,12,5,4,5,7,6,6,11,2,0,4,9,4,2,12,2,11,5,3,3,1,6,7,1,2,7,2,3,10,6,3,12,6,11,8,3,11,5,12,6,4,10,9,4]
theorem mr27 : cls w27 * cls r26 = cls r27 :=
  mulCert w27 r26 [8,10,6,10,8,1,12,2,12,8,7,0,9,6,3,12,5,2,1,3,3,6,11,3,12,3,4,8,2,5,7,8,5,0,10,8,9,11,2,8,1,8,7,11,5,9,8,8,11,5,0,6,9,11,10] r27 (by decide)
theorem prev27 : z ^ (13^27) = cls r27 := by
  calc z ^ (13^27) = (z ^ (13^26))^13 := by rw [←pow_mul]; rfl
       _ = (cls r26)^13 := by rw [prev26]
       _ = (cls r26)^8 * (cls r26)^4 * cls r26 := by ring
       _ = cls r27 := by
         have a2 : (cls r26)^2=cls s27 := by simpa [pow_two] using ms27
         have a4 : (cls r26)^4=cls t27 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt27]
         have a8 : (cls r26)^8=cls v27 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv27]
         rw [a8,a4,mw27,mr27]
def b27 : V := [12,12,1,5,4,3,11,8,2,4,5,12,12,5,4,5,7,6,6,11,2,0,4,9,4,2,12,2,11,5,3,3,1,6,7,1,2,7,2,3,10,6,3,12,6,11,8,3,11,5,12,6,4,10,9,4]
def inv27 : V := [11,5,12,12,4,11,8,0,12,4,3,7,12,0,5,2,2,9,12,10,5,10,0,10,11,6,8,11,3,5,8,1,8,3,5,8,9,12,8,0,6,1,10,10,6,0,8,9,2,6,7,5,6,10,7,3]
theorem unit27 : IsUnit (z^(13^27)-z) := by
  rw [prev27,subX r27 b27 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv27)
  exact (mulCert b27 inv27 [3,1,8,7,3,12,4,7,6,1,7,4,12,10,0,4,3,12,5,9,10,2,9,5,11,7,8,4,3,3,9,12,12,11,0,7,2,6,8,6,10,8,7,5,2,2,8,7,0,0,6,2,3,5,12] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
namespace Steps
set_option maxHeartbeats 0
set_option maxRecDepth 7000
def s28 : V := [1,0,3,8,8,0,2,0,4,12,1,8,8,5,1,9,5,4,6,9,9,0,3,1,10,6,2,6,10,6,10,9,8,0,7,3,7,4,3,9,0,2,0,2,12,3,11,2,0,2,11,12,9,12,2,11]
theorem ms28 : cls r27 * cls r27 = cls s28 :=
  mulCert r27 r27 [0,0,11,0,2,0,3,4,10,2,12,0,10,5,4,0,7,2,4,12,3,3,1,0,0,0,1,5,6,7,9,2,11,0,5,8,7,3,3,9,4,3,1,11,5,12,9,1,1,9,0,7,12,1,3] s28 (by decide)
def t28 : V := [12,0,8,4,8,12,7,4,8,2,6,4,6,6,5,4,9,11,2,1,7,10,2,10,1,4,9,12,10,10,2,9,0,7,2,3,6,9,2,9,6,8,5,9,5,6,2,8,11,8,4,12,10,8,6,1]
theorem mt28 : cls s28 * cls s28 = cls t28 :=
  mulCert s28 s28 [6,7,2,10,12,11,6,12,5,0,0,10,12,12,8,9,5,3,3,10,11,0,6,12,3,2,4,6,10,7,2,3,5,10,9,10,1,9,0,10,7,5,1,1,8,11,12,5,4,3,8,9,0,10,4] t28 (by decide)
def v28 : V := [12,5,6,6,3,6,8,0,2,1,8,2,6,0,9,6,4,12,8,7,7,0,4,8,7,5,12,12,12,10,5,2,6,1,8,9,4,12,3,0,6,6,1,11,8,8,8,7,3,12,5,6,2,5,10,6]
theorem mv28 : cls t28 * cls t28 = cls v28 :=
  mulCert t28 t28 [6,5,9,11,5,1,12,7,7,12,4,7,4,8,3,3,4,10,4,10,8,11,7,0,9,8,6,8,4,11,5,5,6,0,10,3,0,5,6,4,10,5,3,9,1,9,1,2,9,0,3,6,9,10,1] v28 (by decide)
def w28 : V := [11,10,0,2,4,7,12,2,8,3,6,0,4,3,11,0,8,3,3,6,6,4,5,9,12,10,12,11,11,11,1,4,11,3,0,0,8,2,4,4,8,12,6,0,11,11,2,0,9,12,7,9,1,5,7,1]
theorem mw28 : cls v28 * cls t28 = cls w28 :=
  mulCert v28 t28 [9,11,2,5,0,10,11,2,2,4,10,4,3,7,11,5,5,6,11,10,6,1,9,6,0,1,0,4,9,10,0,1,10,12,3,12,2,2,12,4,9,8,3,4,4,6,0,8,0,6,7,1,11,8,6] w28 (by decide)
def r28 : V := [8,1,3,3,12,11,6,7,5,5,0,5,7,1,11,11,2,10,4,0,8,3,7,3,11,9,5,7,7,12,0,12,8,5,7,5,9,12,7,1,5,6,12,9,9,11,5,9,11,6,1,4,1,8,7,4]
theorem mr28 : cls w28 * cls r27 = cls r28 :=
  mulCert w28 r27 [8,11,7,0,0,3,2,9,1,3,1,1,6,5,1,8,1,7,8,10,5,9,6,10,6,1,6,7,3,3,6,10,12,0,2,7,9,12,6,2,6,11,12,5,5,11,1,10,5,11,7,5,8,3,4] r28 (by decide)
theorem prev28 : z ^ (13^28) = cls r28 := by
  calc z ^ (13^28) = (z ^ (13^27))^13 := by rw [←pow_mul]; rfl
       _ = (cls r27)^13 := by rw [prev27]
       _ = (cls r27)^8 * (cls r27)^4 * cls r27 := by ring
       _ = cls r28 := by
         have a2 : (cls r27)^2=cls s28 := by simpa [pow_two] using ms28
         have a4 : (cls r27)^4=cls t28 := by rw [show (4:ℕ)=2+2 by decide,pow_add,a2,mt28]
         have a8 : (cls r27)^8=cls v28 := by rw [show (8:ℕ)=4+4 by decide,pow_add,a4,mv28]
         rw [a8,a4,mw28,mr28]
def b28 : V := [8,0,3,3,12,11,6,7,5,5,0,5,7,1,11,11,2,10,4,0,8,3,7,3,11,9,5,7,7,12,0,12,8,5,7,5,9,12,7,1,5,6,12,9,9,11,5,9,11,6,1,4,1,8,7,4]
def inv28 : V := [2,5,1,2,4,5,8,2,2,2,10,0,10,5,3,9,0,1,0,12,6,10,6,10,3,9,9,11,8,9,0,7,10,7,6,0,12,1,5,12,11,10,7,4,6,5,2,12,11,7,11,12,8,0,1,6]
theorem unit28 : IsUnit (z^(13^28)-z) := by
  rw [prev28,subX r28 b28 (by decide)]
  apply IsUnit.of_mul_eq_one (cls inv28)
  exact (mulCert b28 inv28 [6,10,8,2,0,4,7,1,10,3,3,6,4,6,6,4,10,8,5,11,3,10,12,8,10,2,12,0,12,9,9,9,5,7,3,0,5,11,6,3,12,2,7,10,1,12,9,0,0,5,9,9,1,11,11] [1] (by decide)).trans oneCls
end Steps
end Klein49.F13
end

section
namespace Klein49.F13
open Steps
theorem norm_irreducible : Irreducible f13 := by
  apply irred_of_units; intro j h1 h2
  interval_cases j
  · exact unit1
  · exact unit2
  · exact unit3
  · exact unit4
  · exact unit5
  · exact unit6
  · exact unit7
  · exact unit8
  · exact unit9
  · exact unit10
  · exact unit11
  · exact unit12
  · exact unit13
  · exact unit14
  · exact unit15
  · exact unit16
  · exact unit17
  · exact unit18
  · exact unit19
  · exact unit20
  · exact unit21
  · exact unit22
  · exact unit23
  · exact unit24
  · exact unit25
  · exact unit26
  · exact unit27
  · exact unit28
#print axioms norm_irreducible
theorem klein_line_irreducible : Irreducible (lineHom (Klein49.Fiber13.planeForm Klein49.Field169.u Klein49.Fiber13.terms)) := literal_quad_line_irreducible norm_irreducible
#print axioms klein_line_irreducible
end Klein49.F13
end

section
namespace Klein49.F13
open scoped Polynomial
open Polynomial
open Klein49.Fiber13 (Pa Term terms ev planeForm termMv exOf)
open Klein49.Field169 (K u)
noncomputable section
abbrev Plane := MvPolynomial (Fin 3) K
abbrev S := K[X][X]
abbrev T := S[X]
def scS : K →+* S := (Polynomial.C : K[X] →+* S).comp Polynomial.C
def scaleX : T := C (C (X : K[X]))
def vv : T := C (X : S)
def deform : Plane →ₐ[K] T :=
  MvPolynomial.aeval (![scaleX,X,vv+2*X+4*scaleX] : Fin 3 → T)
def undo1 : K[X] →+* Plane :=
  eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
def undo2 : S →+* Plane :=
  eval₂RingHom undo1 (MvPolynomial.X 2 - 2*MvPolynomial.X 1 - 4*MvPolynomial.X 0)
def undo : T →+* Plane := eval₂RingHom undo2 (MvPolynomial.X 1)
theorem undo_comp : undo.comp deform.toRingHom = RingHom.id Plane := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [deform,undo,undo2,undo1,Polynomial.algebraMap_eq]
  · intro i; fin_cases i <;>
      simp [deform,undo,undo2,undo1,scaleX,vv,Polynomial.algebraMap_eq] <;> ring
def specialize : S →+* K := (evalRingHom 1).comp (evalRingHom (0 : K[X]))
theorem line_comp :
    (Polynomial.mapRingHom specialize).comp deform.toRingHom = lineHom.toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [deform,lineHom,specialize,Polynomial.algebraMap_eq]
  · intro i; fin_cases i <;> simp [deform,lineHom,specialize,scaleX,vv,Polynomial.algebraMap_eq]
structure Good (d : ℕ) (f : T) (g : K[X]) : Prop where
  df : f.natDegree ≤ d
  dg : g.natDegree ≤ d
  top : f.coeff d = scS (g.coeff d)
theorem Good.add {d : ℕ} {a b : T} {c e : K[X]} (x : Good d a c) (y : Good d b e) :
    Good d (a+b) (c+e) :=
  ⟨le_trans (natDegree_add_le _ _) (max_le x.df y.df),
   le_trans (natDegree_add_le _ _) (max_le x.dg y.dg), by simp [MvPolynomial.coeff_add,x.top,y.top]⟩
theorem Good.mul {d n : ℕ} {a b : T} {c e : K[X]} (x : Good d a c) (y : Good n b e) :
    Good (d+n) (a*b) (c*e) :=
  ⟨natDegree_mul_le.trans (add_le_add x.df y.df),
   natDegree_mul_le.trans (add_le_add x.dg y.dg), by
    rw [coeff_mul_add_eq_of_natDegree_le x.df y.df,coeff_mul_add_eq_of_natDegree_le x.dg y.dg,
        x.top,y.top,map_mul]⟩
theorem Good.pow {d : ℕ} {a : T} {b : K[X]} (x : Good d a b) (n : ℕ) :
    Good (n*d) (a^n) (b^n) := by
  refine ⟨natDegree_pow_le.trans (Nat.mul_le_mul_left n x.df),
          natDegree_pow_le.trans (Nat.mul_le_mul_left n x.dg),?_⟩
  rw [coeff_pow_of_natDegree_le x.df,coeff_pow_of_natDegree_le x.dg,x.top,map_pow]
theorem scalarGood (c : K) : Good 0 (C (scS c)) (C c) := by
  constructor <;> simp
theorem xGood : Good 1 scaleX (1:K[X]) := by
  constructor <;> simp [scaleX,Polynomial.coeff_one]
theorem yGood : Good 1 (X:T) (X:K[X]) := by
  constructor <;> simp
theorem zGood : Good 1 (vv+2*X+4*scaleX) (2*X+4:K[X]) := by
  constructor
  · unfold vv scaleX; compute_degree!
  · compute_degree!
  · simp [vv,scaleX,MvPolynomial.coeff_add,Polynomial.coeff_C_mul,map_ofNat]
theorem termGood (t : Term) :
    Good (t.i+t.j+t.k) (deform (termMv u t)) (lineHom (termMv u t)) := by
  have hh:=(((scalarGood (ev u t.c)).mul (xGood.pow t.i)).mul (yGood.pow t.j)).mul (zGood.pow t.k)
  rw [line_term,termMv,Klein49.Nef.JetTransfer.factorMono]
  simpa [deform,exOf,Klein49.Consequences.exps,scS,Polynomial.algebraMap_eq] using hh
theorem planeGood (ts : List Term) (h : ∀ t∈ts,t.i+t.j+t.k=28) :
    Good 28 (deform (planeForm u ts)) (lineHom (planeForm u ts)) := by
  induction ts with
  | nil => constructor <;> simp [planeForm]
  | cons t ts ih =>
    change Good 28 (deform (termMv u t + planeForm u ts)) (lineHom (termMv u t + planeForm u ts))
    rw [map_add,map_add]
    apply Good.add
    · simpa only [h t (by simp)] using termGood t
    · exact ih (fun q hq => h q (by simp [hq]))
theorem irreducible_of_unitLC_map {A B : Type*} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] (m : A →+* B) (p : A[X])
    (hl : IsUnit p.leadingCoeff) (hr : Irreducible (p.map m)) : Irreducible p := by
  refine ⟨fun h=>hr.not_isUnit (h.map (mapRingHom m)),?_⟩
  intro a b hab
  rw [hab,leadingCoeff_mul] at hl
  have hh := hr.isUnit_or_isUnit ((congrArg (Polynomial.map m) hab).trans (Polynomial.map_mul ..))
  rcases hh with h|h
  · exact Or.inl (isUnit_of_isUnit_leadingCoeff_of_isUnit_map m (isUnit_of_mul_isUnit_left hl) h)
  · exact Or.inr (isUnit_of_isUnit_leadingCoeff_of_isUnit_map m (isUnit_of_mul_isUnit_right hl) h)
theorem plane_irreducible_of_line (hl : Irreducible (lineHom (planeForm u terms))) :
    Irreducible (planeForm u terms) := by
  let f := planeForm u terms
  have hg := planeGood terms (by decide)
  have he : (deform f).map specialize=lineHom f := DFunLike.congr_fun line_comp f
  have cn : (lineHom f).coeff 28≠0 := by
    rw [←r_degree]; exact leadingCoeff_ne_zero.mpr hl.ne_zero
  have cn' : (deform f).coeff 28≠0 := by
    rw [hg.top]; exact (map_ne_zero scS).mpr cn
  have hdf := natDegree_eq_of_le_of_coeff_ne_zero hg.df cn'
  have hu : IsUnit (deform f).leadingCoeff := by
    rw [Polynomial.leadingCoeff,hdf,hg.top]
    exact (isUnit_iff_ne_zero.mpr cn).map scS
  have irr : Irreducible (deform f) := irreducible_of_unitLC_map specialize _ hu (he ▸ hl)
  refine ⟨fun h=>irr.not_isUnit (h.map deform),?_⟩
  intro a b hab
  obtain ha|hb := irr.isUnit_or_isUnit ((congrArg deform hab).trans (map_mul ..))
  · left; have h : undo (deform a) = a := DFunLike.congr_fun undo_comp a
    exact h ▸ ha.map undo
  · right; have h : undo (deform b) = b := DFunLike.congr_fun undo_comp b
    exact h ▸ hb.map undo
#print axioms plane_irreducible_of_line
end
end Klein49.F13
end

section
namespace Klein49.F13
/-- The actual literal Klein 28-ic in the actual 169-element field is irreducible
as a three-variable homogeneous polynomial. This is not a finite test bound
in characteristic zero; this is a theorem about the explicit special fiber. -/
theorem section_irreducible :
    Irreducible (Klein49.Fiber13.planeForm Klein49.Field169.u Klein49.Fiber13.terms) :=
  plane_irreducible_of_line klein_line_irreducible
#print axioms section_irreducible
end Klein49.F13
end

section
noncomputable section
namespace Klein49.Consequences
open MvPolynomial
open Klein49.Incidence
attribute [local instance] MvPolynomial.gradedAlgebra

def restrictLine (p : V) : R →ₐ[ℂ] Polynomial ℂ :=
  aeval (fun i => Polynomial.C (p i)*Polynomial.X)

theorem restrict_monomial (p : V) (e : E) (c : ℂ) :
    restrictLine p (monomial e c) =
    Polynomial.C (eval p (monomial e c)) * Polynomial.X^e.degree := by
  rw [mono_factor, edegree]
  simp only [restrictLine,map_mul,map_pow,aeval_C,aeval_X,eval_C,eval_X,
    Polynomial.algebraMap_eq,mul_pow,pow_add]
  ring

theorem restrict_coeff (p : V) (f : R) (n : ℕ) :
    (restrictLine p f).coeff n = eval p (homogeneousComponent n f) := by
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, Polynomial.finsetSum_coeff, restrict_monomial,Polynomial.coeff_C_mul_X_pow,
    homogeneousComponent_apply,Finset.sum_filter,eq_comm]
  apply Finset.sum_congr rfl; intro e _; split_ifs <;> simp

theorem component_zero_at_point (p : V) {f : R} (h : f ∈ pointIdeal p) (n : ℕ) :
    eval p (homogeneousComponent n f) = 0 := by
  rw [←restrict_coeff]; change restrictLine p f=0 at h; simp [h]

theorem component_vanishes_on_K {f : R} (h : f ∈ fat K 1) (n : ℕ) (b : BlockLabel) :
    eval (Klein49.Incidence.coords (pointRep kleinRoot b)) (homogeneousComponent n f) = 0 := by
  apply component_zero_at_point
  have hp : P b ∈ K := by
    by_cases hn : b.val < 28
    · exact Or.inr ⟨b,hn,rfl⟩
    · exact Or.inl ⟨b,by omega,rfl⟩
  simpa [pow_one] using! (mem_fat.mp h) _ hp

theorem lower_degree_of_seven_injective
    (H : ∀ F : R, F.IsHomogeneous 7 →
      (∀ b : BlockLabel, eval (Klein49.Incidence.coords (pointRep kleinRoot b)) F=0) → F=0) :
    fat K 1 ≤ degreeAtLeast 8 := by
  intro f hf e he
  let d := e.degree
  let G := homogeneousComponent d f
  have hd : d≤7 := by change e.degree≤7; omega
  have hh : (X (R:=ℂ) (0:Fin 3)^(7-d)*G).IsHomogeneous 7 := by
    convert (isHomogeneous_X_pow (R:=ℂ) (0:Fin 3) (7-d)).mul
      (homogeneousComponent_isHomogeneous d f) using 1; omega
  have hzero := H _ hh (fun b => by
    rw [map_mul,component_vanishes_on_K hf d b,mul_zero])
  have hg : G=0 := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ (X_ne_zero _))
  have hz : AddMonoidAlgebra.coeff G e=0 := by rw [hg,MvPolynomial.coeff_zero];rfl
  simpa [G,d,coeff_homogeneousComponent] using hz

theorem point_graded (p : V) : (pointIdeal p).IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) := by
  intro n f hf
  change _ ∈ pointIdeal p
  have he : ((DirectSum.decompose (homogeneousSubmodule (Fin 3) ℂ) f n) : R) =
      homogeneousComponent n f := decomposition.decompose'_apply f n
  rw [he]; change restrictLine p (homogeneousComponent n f)=0
  ext j
  rw [restrict_coeff,homogeneousComponent_of_mem (homogeneousComponent_mem n f)]
  split_ifs with h
  · exact component_zero_at_point p hf n
  · simp

theorem pow_point_graded (p : V) (m : ℕ) :
    ((pointIdeal p)^m).IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) := by
  induction m with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact Ideal.IsHomogeneous.top _
  | succ m ih => rw [pow_succ]; exact ih.mul (point_graded p)

theorem every_fat_component (P : Set V) (m d : ℕ) {f : R} (h : f ∈ fat P m) :
    homogeneousComponent d f ∈ fat P m := by
  have hg : (fat P m).IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) :=
    Ideal.IsHomogeneous.iInf fun p => pow_point_graded p.val m
  have hh := hg d h
  change (DirectSum.decompose (homogeneousSubmodule (Fin 3) ℂ) f d : R) ∈ fat P m at hh
  rwa [show ((DirectSum.decompose (homogeneousSubmodule (Fin 3) ℂ) f d) : R) =
    homogeneousComponent d f from decomposition.decompose'_apply f d] at hh

theorem homogeneous_lower_to_order (P : Set V)
    (lower : ∀ m d, d ∈ degrees P m → 13*m ≤ 2*d) :
    ∀ m, fat P m ≤ degreeAtLeast ((13*m+1)/2) := by
  intro m f hf e he; by_contra hn
  let d := e.degree; let G := homogeneousComponent d f
  have hG : G≠0 := by
    intro h0; have hh : AddMonoidAlgebra.coeff G e=0 := by rw [h0,MvPolynomial.coeff_zero];rfl
    exact hn (by simpa [G,d,coeff_homogeneousComponent] using hh)
  have := lower m d ⟨G,hG,homogeneousComponent_isHomogeneous _ _,every_fat_component P _ _ hf⟩
  change e.degree < (13*m+1)/2 at he; dsimp [d] at this; omega

theorem original_ideals_of_inputs_simplified
    (lower : ∀ m d, d ∈ degrees K m → 13*m ≤ 2*d)
    (deg7 : ∀ F : R, F.IsHomogeneous 7 →
      (∀ b : BlockLabel, eval (Klein49.Incidence.coords (pointRep kleinRoot b)) F=0) → F=0)
    {c : ℕ} (sat : SaturationBound K c) :
    OriginalIdealAssertions :=
  original_ideals_of_lower_and_regularity (lower_degree_of_seven_injective deg7)
    (homogeneous_lower_to_order K lower) sat

end Klein49.Consequences
end
end

section
noncomputable section
namespace Klein49.Consequences
open Klein49.Incidence
open MvPolynomial
open scoped BigOperators

theorem mem_K_iff {p : V} : p ∈ K ↔ ∃ b : BlockLabel, p=P b := by
  constructor
  · rintro (⟨b,_,h⟩|⟨b,_,h⟩) <;> exact ⟨b,h⟩
  · rintro ⟨b,rfl⟩; by_cases h : b.val < 28
    · exact Or.inr ⟨b,h,rfl⟩
    · exact Or.inl ⟨b,by omega,rfl⟩

/-- Each coordinate function can be split into one homogeneous linear
form vanishing at p and one vanishing at q when p,q are distinct points. -/
theorem coordinate_in_pair (a b : BlockLabel) (hab : a≠b) (j : Fin 3) :
    X j ∈ pointIdeal (P a) ⊔ pointIdeal (P b) := by
  obtain ⟨i,hi,hi'⟩ := different_blocks a b hab
  let L := lineEquation (lineNormal kleinRoot i)
  have he (v : BlockLabel) :
      eval (P v) L = dot (lineNormal kleinRoot i) (pointRep kleinRoot v) := by
    simp [L,P,Klein49.Consequences.coords,lineEquation,dot]
  have hL : L ∈ pointIdeal (P a) :=
    lineEquation_pointIdeal ((incidence_iff kleinRoot kleinRoot_eq a i).mpr hi)
  have hpb : eval (P b) L ≠ 0 := by
    rw [he]; exact fun hz => hi' ((incidence_iff kleinRoot kleinRoot_eq b i).mp hz)
  let c := P b j / eval (P b) L
  let H : R := X j - C c*L
  have hh : H.IsHomogeneous 1 := (isHomogeneous_X ℂ _).sub ((lineEquation_homogeneous _).C_mul _)
  have hv : eval (P b) H=0 := by simp [H,c,div_mul_cancel₀ _ hpb]
  have hh' : H ∈ pointIdeal (P b) := by
    change restrictLine _ H = 0; ext k
    rw [restrict_coeff,homogeneousComponent_of_mem hh]
    split_ifs
    · exact hv
    · simp
  exact Submodule.mem_sup.mpr ⟨C c*L,(pointIdeal _).mul_mem_left _ hL,H,hh',by simp [H]⟩

/-- General finite-product saturation, with no numerical regularity assumption. -/
theorem separate_product {ι A : Type*} [DecidableEq ι] [CommRing A]
    (J : ι → Ideal A) (s : Finset ι) (x : A)
    (pair : ∀ a ∈ s, ∀ b ∈ s, a≠b → ∃ n : ℕ, x^n ∈ J a ⊔ J b)
    {f : A} (hf : ∀ b ∈ s, f ∈ J b) :
    ∃ n : ℕ, x^n * f ∈ ∏ b ∈ s, J b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs (b) (hb : b∈s) := hf b (Finset.mem_insert_of_mem hb)
    obtain ⟨N,hN⟩ := ih (fun i hi j hj hn => pair i (Finset.mem_insert_of_mem hi) j
      (Finset.mem_insert_of_mem hj) hn) hfs
    have aux (t : Finset ι) (ht : t ⊆ s) : ∃ n : ℕ, x^n ∈ J a ⊔ (∏ b ∈ t, J b) := by
      induction t using Finset.induction_on with
      | empty => exact ⟨0,by simp⟩
      | @insert b t hb iht =>
        obtain ⟨u,hu⟩ := iht ((Finset.subset_insert _ _).trans ht)
        have hbs := ht (Finset.mem_insert_self _ _)
        obtain ⟨v,hv⟩ := pair a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hbs)
          (fun e => ha (e ▸ hbs))
        obtain ⟨A1,hA1,A2,hA2,eA⟩ := Submodule.mem_sup.mp hu
        obtain ⟨B1,hB1,B2,hB2,eB⟩ := Submodule.mem_sup.mp hv
        refine ⟨u+v,?_⟩; rw [pow_add,←eA,←eB,Finset.prod_insert hb]
        apply Submodule.mem_sup.mpr
        exact ⟨A1*(B1+B2)+A2*B1, (J a).add_mem ((J a).mul_mem_right _ hA1)
          ((J a).mul_mem_left _ hB1),B2*A2,Ideal.mul_mem_mul hB2 hA2,by ring⟩
    obtain ⟨M,hM⟩ := aux s (by rfl)
    obtain ⟨a1,ha1,a2,ha2,h⟩ := Submodule.mem_sup.mp hM
    refine ⟨M+N,?_⟩
    rw [pow_add,←h,Finset.prod_insert ha]
    have p1 := Ideal.mul_mem_mul ha1 hN
    have p2 := Ideal.mul_mem_mul hfa ha2
    have p3 := (J a * ∏ b ∈ s, J b).mul_mem_left (x^N) p2
    convert (J a * ∏ b ∈ s, J b).add_mem p1 p3 using 1 <;> ring

/-- Every fat-power member is in the projective saturation of the
ordinary power: for each projective coordinate some power clears it. -/
theorem fat_is_locally_ordinary (r : ℕ) {f : R} (hf : f ∈ fat K r) (j : Fin 3) :
    ∃ n : ℕ, X j^n*f ∈ (fat K 1)^r := by
  let J := fun b : BlockLabel => (pointIdeal (P b))^r
  have pair (a b : BlockLabel) (hab : a≠b) : ∃ n : ℕ, (X (R:=ℂ) j)^n ∈ J a ⊔ J b :=
    ⟨r+r,Ideal.sup_pow_add_le_pow_sup_pow
      (Ideal.pow_mem_pow (coordinate_in_pair a b hab j) _)⟩
  have h (b : BlockLabel) : f ∈ J b := mem_fat.mp hf _ (mem_K_iff.mpr ⟨b,rfl⟩)
  obtain ⟨n,hn⟩ := separate_product J Finset.univ (X j) (fun a _ b _ => pair a b) (fun b _ => h b)
  refine ⟨n,?_⟩
  have prod_le : (∏ b : BlockLabel, pointIdeal (P b)) ≤ fat K 1 := by
    intro g hg; rw [mem_fat]
    intro p hp; obtain ⟨b,rfl⟩ := mem_K_iff.mp hp
    rw [pow_one]
    rw [←Finset.mul_prod_erase Finset.univ (fun b => pointIdeal (P b)) (Finset.mem_univ b)] at hg
    exact Ideal.mul_le_left hg
  have le : (∏ b : BlockLabel, pointIdeal (P b))^r ≤ (fat K 1)^r :=
    pow_le_pow_left' prod_le r
  apply le; simpa [J,Finset.prod_pow] using hn

/-- Vanishing of the graded coordinate-torsion part at high degree,
the exact consequence of reg(I_K^r)=8r+6 required from Prop 8.2.
Only r≥2 appears here; r=0,1 require no regularity theorem. -/
def HighDegreeTorsionVanishes : Prop :=
  ∀ r : ℕ, 2≤r → ∀ d : ℕ, 8*r+6≤d → ∀ F : R, F.IsHomogeneous d →
    (∀ j : Fin 3, ∃ n : ℕ, X j^n*F ∈ (fat K 1)^r) → F ∈ (fat K 1)^r

theorem saturation_suffices (h : HighDegreeTorsionVanishes) : SaturationBound K 6 := by
  intro r f hf
  by_cases hr : 2≤r
  · rw [← sum_homogeneousComponent f]
    apply Ideal.sum_mem; intro d _
    let F := homogeneousComponent d f
    have hF := every_fat_component K r d hf.1
    by_cases hdeg : 8*r+6 ≤ d
    · exact h r hr d hdeg F (homogeneousComponent_isHomogeneous _ _)
        (fat_is_locally_ordinary r hF)
    · have hzero : F=0 := by
        ext e
        by_cases he : e.degree=d
        · have hz := hf.2 e (by omega)
          simp [F,coeff_homogeneousComponent,he,hz]
        · simp [F,coeff_homogeneousComponent,he]
      change F ∈ (fat K 1)^r
      rw [hzero]; exact ((fat K 1)^r).zero_mem
  · interval_cases r <;> simp_all

end Klein49.Consequences
end
end

section
noncomputable section
namespace Klein49.Consequences
open Filter Set MvPolynomial
open Klein49.Incidence

theorem restrict_rescale (a : ℂ) (p : V) :
    restrictLine (a • p) = (Polynomial.aeval (Polynomial.C a*Polynomial.X)).comp (restrictLine p) := by
  apply MvPolynomial.algHom_ext; intro i; simp [restrictLine,Pi.smul_apply,smul_eq_mul,Polynomial.aeval_C,
    Polynomial.algebraMap_eq]; ring
theorem pointIdeal_rescale (p : V) (a : ℂ) (ha : a≠0) : pointIdeal (a • p)=pointIdeal p := by
  have oneWay (a : ℂ) (p : V) : pointIdeal p ≤ pointIdeal (a • p) := by
    intro f hf; change restrictLine _ f=0; change restrictLine _ f=0 at hf
    rw [restrict_rescale,AlgHom.comp_apply,hf,map_zero]
  apply le_antisymm _ (oneWay a p)
  simpa [smul_smul,ha] using oneWay a⁻¹ (a • p)

/-- The ideal attached to actual P²(ℂ) points, independent of coordinates. -/
def projectiveFat (r : ℕ) : Ideal R :=
  ⨅ p : {p : Plane // Singular kleinRoot p}, (pointIdeal p.val.rep)^r

theorem projectiveFat_eq (r : ℕ) : projectiveFat r=fat K r := by
  ext f
  simp only [projectiveFat,Submodule.mem_iInf,Subtype.forall,mem_fat]
  have equal (b : BlockLabel) :
      pointIdeal (arrangementPoint kleinRoot kleinRoot_eq b).rep = pointIdeal (P b) := by
    have hh := asPoint_triple_rep (arrangementPoint kleinRoot kleinRoot_eq b)
    obtain ⟨s,hs,eq⟩ := (asPoint_eq_iff _ _ _ _).mp hh
    have hh' := congrArg Klein49.Incidence.coords eq
    rw [coords_triple,coord_scale] at hh'
    rw [hh']; exact pointIdeal_rescale _ _ hs
  constructor
  · intro h p hp
    obtain ⟨b,rfl⟩ := mem_K_iff.mp hp
    have hb := (singularEquiv kleinRoot kleinRoot_eq b).property
    simpa [←equal b] using! h _ hb
  · intro h p hp
    obtain ⟨b,he,_⟩ := (projective_singular_exact _ kleinRoot_eq p).mp hp
    rw [he,equal]; exact h _ (mem_K_iff.mpr ⟨_,rfl⟩)

theorem subadditive_alpha : Subadditive (fun m => (alpha K m : ℝ)) := by
  intro m n
  obtain ⟨d,hd,_⟩ := all_orders_upper m
  obtain ⟨g,hg,_⟩ := all_orders_upper n
  obtain ⟨F,hF,hFd,hFm⟩ := Nat.sInf_mem (show (degrees K m).Nonempty from ⟨_,hd⟩)
  obtain ⟨G,hG,hGd,hGn⟩ := Nat.sInf_mem (show (degrees K n).Nonempty from ⟨_,hg⟩)
  have h : alpha K m + alpha K n ∈ degrees K (m+n) :=
    ⟨F*G,mul_ne_zero hF hG,hFd.mul hGd,fat_mul hFm hGn⟩
  change (alpha K (m+n):ℝ) ≤ (alpha K m:ℝ)+(alpha K n:ℝ)
  exact_mod_cast (show alpha K (m+n) ≤ alpha K m + alpha K n from Nat.sInf_le h)

def kleinWaldschmidt : ℝ := subadditive_alpha.lim
theorem waldschmidt_converges : WaldschmidtIs K kleinWaldschmidt :=
  subadditive_alpha.tendsto_lim ⟨0, by rintro x ⟨n,rfl⟩; positivity⟩

/-- Unconditional upper half of the stated numerical equality, not just
a subsequence or finite experiment. -/
theorem waldschmidt_upper : kleinWaldschmidt ≤ 13/2 := by
  by_contra! h
  have hpos : 0 < 2*kleinWaldschmidt-13 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((186:ℝ)/(2*kleinWaldschmidt-13))
  let m := n+1
  have hm : 0 < m := Nat.zero_lt_succ _
  have hn' : 186 < (m:ℝ)*(2*kleinWaldschmidt-13) := by
    apply (div_lt_iff₀ hpos).mp
    exact hn.trans_le (by exact_mod_cast (show n ≤ m by omega))
  obtain ⟨d,hd,le⟩ := all_orders_upper m
  have hα : alpha K m ≤ d := Nat.sInf_le hd
  have low := subadditive_alpha.lim_le_div
    (show BddBelow (range fun n => (alpha K n:ℝ)/n) from ⟨0,by rintro x ⟨s,rfl⟩; positivity⟩) hm.ne'
  change kleinWaldschmidt ≤ (alpha K m : ℝ)/m at low
  have ll := (le_div_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mp low
  have uu : 2*(d:ℝ) ≤ 13*(m:ℝ)+186 := by exact_mod_cast le
  have u' : (alpha K m:ℝ) ≤ d := by exact_mod_cast hα
  nlinarith only [hn',ll,uu,u']

theorem original_waldschmidt_of_geometric
    (lower : ∀ m d, d ∈ degrees K m → 13*m ≤ 2*d) : kleinWaldschmidt=13/2 :=
  tendsto_nhds_unique waldschmidt_converges (limit_of_bounds _ lower actualUpper)

end Klein49.Consequences
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Klein49.Consequences.Octics
open Klein49.Incidence
structure Term where
  x : ℕ
  y : ℕ
  z : ℕ
  c : Q2
  deriving DecidableEq
def terms (i : Fin 3) : List Term := match i.val with
  | 0 => [⟨0,1,7,⟨-2,3⟩⟩,⟨0,3,5,⟨-7,0⟩⟩,⟨0,5,3,⟨7,0⟩⟩,⟨0,7,1,⟨2,-3⟩⟩,⟨2,1,5,⟨-7,-7⟩⟩,⟨2,5,1,⟨7,7⟩⟩,⟨4,1,3,⟨-35,0⟩⟩,⟨4,3,1,⟨35,0⟩⟩]
  | 1 => [⟨1,0,7,⟨-4,0⟩⟩,⟨1,2,5,⟨1,-5⟩⟩,⟨1,4,3,⟨-25,-15⟩⟩,⟨3,0,5,⟨-5,-3⟩⟩,⟨3,4,1,⟨25,15⟩⟩,⟨5,0,3,⟨5,3⟩⟩,⟨5,2,1,⟨-1,5⟩⟩,⟨7,0,1,⟨4,0⟩⟩]
  | _ => [⟨1,3,4,⟨-25,-15⟩⟩,⟨1,5,2,⟨1,-5⟩⟩,⟨1,7,0,⟨-4,0⟩⟩,⟨3,1,4,⟨25,15⟩⟩,⟨3,5,0,⟨-5,-3⟩⟩,⟨5,1,2,⟨-1,5⟩⟩,⟨5,3,0,⟨5,3⟩⟩,⟨7,1,0,⟨4,0⟩⟩]
def coverList (b : BlockLabel) : List LineLabel := match b.val with
  | 0 => [16,17,18,2,3,12,19,1,8,6,10]
  | 1 => [13,17,18,2,10,4,20,1,3,19,8]
  | 2 => [13,16,18,1,9,6,15,2,3,8,10]
  | 3 => [13,16,17,1,11,6,14,9,3,4,19]
  | 4 => [10,17,19,2,3,16,18,15,8,4,12]
  | 5 => [9,17,19,2,3,4,20,0,18,5,16]
  | 6 => [0,9,12,19,11,13,8,2,3,6,5]
  | 7 => [0,9,12,17,10,7,8,2,11,5,16]
  | 8 => [1,11,13,16,3,17,6,0,4,7,8]
  | 9 => [1,9,13,16,4,18,6,0,3,15,8]
  | 10 => [0,9,12,16,3,17,8,1,6,18,19]
  | 11 => [0,9,12,13,11,19,8,1,3,4,10]
  | 12 => [8,9,10,4,18,13,19,16,11,0,1]
  | 13 => [5,9,10,4,19,14,16,0,1,11,17]
  | 14 => [0,1,2,5,6,14,17,16,15,10,8]
  | 15 => [0,1,9,2,5,8,6,4,7,11,16]
  | 16 => [3,6,16,12,17,11,14,0,1,10,19]
  | 17 => [3,8,16,12,10,17,15,0,1,14,18]
  | 18 => [0,1,2,8,7,12,18,9,10,3,17]
  | 19 => [0,1,2,8,7,11,19,9,10,16,5]
  | 20 => [0,1,2,3,4,18,13,10,19,20,11]
  | 21 => [0,1,2,3,4,17,8,20,19,9,12]
  | 22 => [0,1,9,8,3,4,12,2,11,7,16]
  | 23 => [0,1,2,8,7,4,10,9,11,16,5]
  | 24 => [0,1,2,3,4,5,19,20,18,11,8]
  | 25 => [0,1,16,3,4,12,17,9,13,18,20]
  | 26 => [0,1,2,3,4,6,16,5,7,17,11]
  | 27 => [0,1,2,3,4,5,20,19,17,9,12]
  | 28 => [13,16,17,18,9,10,19,7,8,15,2]
  | 29 => [13,16,17,18,10,12,3,8,4,1,19]
  | 30 => [13,16,17,18,1,9,12,3,6,19,8]
  | 31 => [13,16,17,18,1,10,2,3,4,19,20]
  | 32 => [9,10,17,19,11,14,16,5,3,4,0]
  | 33 => [0,9,12,17,19,2,3,4,18,20,16]
  | 34 => [0,9,12,17,19,14,2,8,4,20,5]
  | 35 => [0,1,9,11,13,16,7,8,10,12,17]
  | 36 => [0,1,9,11,13,16,8,7,12,10,3]
  | 37 => [0,1,2,5,6,13,14,16,4,19,8]
  | 38 => [0,1,2,5,6,13,14,11,15,8,9]
  | 39 => [0,1,2,3,8,6,16,12,17,7,18]
  | 40 => [0,1,9,2,3,8,6,16,12,11,7]
  | 41 => [0,1,9,2,3,8,4,18,6,7,12]
  | 42 => [0,1,2,3,4,17,18,10,19,8,16]
  | 43 => [0,1,2,8,3,4,5,20,19,17,12]
  | 44 => [0,1,2,8,3,4,5,20,19,7,9]
  | 45 => [0,1,2,3,4,17,6,19,8,18,5]
  | 46 => [0,1,2,3,4,5,6,17,19,8,16]
  | 47 => [0,1,9,16,3,4,20,13,19,11,18]
  | _ => [0,1,2,3,4,18,6,17,7,20,16]
end Klein49.Consequences.Octics
end

section
noncomputable section
namespace Klein49.Consequences.Octics
open Klein49.Incidence MvPolynomial
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def cover (b : BlockLabel) := (coverList b).toFinset
theorem cover_card : ∀ b, (cover b).card=11 := by decide
theorem covers_others : ∀ b c : BlockLabel, c≠b → ∃ j∈cover b, j∈block c := by decide
theorem avoids_own : ∀ b : BlockLabel, ∀ j ∈ cover b, j ∉ block b := by decide

def separator (b : BlockLabel) : R := ∏ j∈cover b, lineEquation (lineNormal kleinRoot j)
theorem separator_homogeneous (b : BlockLabel) : (separator b).IsHomogeneous 11 := by
  simpa [separator,cover_card] using IsHomogeneous.prod (cover b)
    (fun j => lineEquation (lineNormal kleinRoot j)) (fun _ => 1) (fun _ _ => lineEquation_homogeneous _)
theorem eval_line (b : BlockLabel) (j : LineLabel) :
    eval (P b) (lineEquation (lineNormal kleinRoot j)) =
      dot (lineNormal kleinRoot j) (pointRep kleinRoot b) := by
  simp [P,Klein49.Consequences.coords,lineEquation,dot]
theorem separator_ne (b : BlockLabel) : eval (P b) (separator b) ≠ 0 := by
  rw [separator,map_prod]; apply Finset.prod_ne_zero_iff.mpr
  intro j hj; rw [eval_line]; exact (incidence_iff _ kleinRoot_eq _ j).not.mpr (avoids_own b j hj)
theorem separator_zero {b c : BlockLabel} (h : c≠b) : eval (P c) (separator b)=0 := by
  obtain ⟨j,hj,hjc⟩:=covers_others b c h
  rw [separator,map_prod]; apply Finset.prod_eq_zero hj
  rw [eval_line]; exact (incidence_iff _ kleinRoot_eq _ j).mpr hjc

def padded (b : BlockLabel) (n : ℕ) : R := separator b * X (chart (P b) (Pnz b) 2)^n
theorem padded_homogeneous (b : BlockLabel) (n : ℕ) : (padded b n).IsHomogeneous (11+n) :=
  (separator_homogeneous b).mul (isHomogeneous_X_pow _ _)
theorem padded_ne (b : BlockLabel) (n : ℕ) : eval (P b) (padded b n) ≠ 0 := by
  simp only [padded,map_mul,map_pow,eval_X]
  exact mul_ne_zero (separator_ne _) (pow_ne_zero _ (chart_nonzero _ _))
theorem padded_zero {b c : BlockLabel} (h : c≠b) (n : ℕ) : eval (P c) (padded b n)=0 := by
  simp [padded,separator_zero h]

/-- Every assignment of 49 fiber values is interpolated in *every* degree ≥ 11. -/
theorem evaluation_surjective (n : ℕ) (v : BlockLabel → ℂ) :
    ∃ F : R, F.IsHomogeneous (11+n) ∧ ∀ b, eval (P b) F=v b := by
  let G (b : BlockLabel) := C (v b / eval (P b) (padded b n)) * padded b n
  refine ⟨∑ b, G b, ?_, ?_⟩
  · change (∑ b, G b) ∈ homogeneousSubmodule (Fin 3) ℂ (11+n)
    apply Submodule.sum_mem; intro b _
    simpa [G] using (isHomogeneous_C (Fin 3) _).mul (padded_homogeneous b n)
  · intro j; rw [map_sum,Finset.sum_eq_single j]
    · simp [G,padded_ne]
    · intro b _ h; simp [G,padded_zero (Ne.symm h)]
    · simp
end Klein49.Consequences.Octics
end
end

section
noncomputable section
namespace Klein49.Consequences.Octics
open Klein49.Incidence MvPolynomial
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def qpow (q : Q2) : ℕ → Q2
| 0 => ⟨1,0⟩
| n+1 => mulQ (qpow q n) q
theorem ev_qpow (q : Q2) (n : ℕ) : ev kleinRoot (qpow q n)=(ev kleinRoot q)^n := by
  induction n with
  | zero => simp [qpow,ev]
  | succ n ih => simp [qpow,ev_mul _ kleinRoot_eq,ih,pow_succ]
def termEval (p : V3 Q2) (t : Term) : Q2 :=
  mulQ (mulQ (mulQ t.c (qpow p.x t.x)) (qpow p.y t.y)) (qpow p.z t.z)
def qeval (p : V3 Q2) : List Term → Q2
| [] => zeroQ
| t::l => addQ (termEval p t) (qeval p l)

def polyTerm (t : Term) : R :=
  C (ev kleinRoot t.c)*X 0^t.x*X 1^t.y*X 2^t.z
def poly (l : List Term) : R := (l.map polyTerm).sum
def gen (i : Fin 3) : R := poly (terms i)
theorem eval_poly (p : V3 Q2) (l : List Term) :
    eval (Klein49.Consequences.coords (evV kleinRoot p)) (poly l)=ev kleinRoot (qeval p l) := by
  induction l with
  | nil => simp [poly,qeval,ev,zeroQ]
  | cons t l ih =>
    simp only [poly, List.map_cons,List.sum_cons,map_add] at ih ⊢
    rw [ih]
    simp [qeval,termEval,polyTerm,ev_mul kleinRoot kleinRoot_eq,ev_add,ev_qpow,
      Klein49.Consequences.coords,evV]
theorem generator_cert : ∀ i : Fin 3, ∀ b : BlockLabel, qeval (rep b) (terms i)=zeroQ := by decide
theorem eval_gen_zero (i : Fin 3) (b : BlockLabel) : eval (P b) (gen i)=0 := by
  change eval (Klein49.Consequences.coords (evV kleinRoot (rep b))) (poly (terms i))=0
  rw [eval_poly,generator_cert]; simp [ev,zeroQ]

theorem term_homogeneous (t : Term) : (polyTerm t).IsHomogeneous (t.x+t.y+t.z) := by
  simpa [polyTerm] using (((isHomogeneous_C (Fin 3) (ev kleinRoot t.c)).mul
    (isHomogeneous_X_pow (0:Fin 3) t.x)).mul
    (isHomogeneous_X_pow (1:Fin 3) t.y)).mul (isHomogeneous_X_pow (2:Fin 3) t.z)
theorem term_degrees : ∀ i : Fin 3, (terms i).all (fun t => t.x+t.y+t.z==8)=true := by decide
theorem gen_homogeneous (i : Fin 3) : (gen i).IsHomogeneous 8 := by
  have H (l : List Term) (h : ∀ t∈l,t.x+t.y+t.z=8) : (poly l).IsHomogeneous 8 := by
    induction l with
    | nil => simp [poly,isHomogeneous_zero]
    | cons t l ih =>
      simpa [poly] using (h t (by simp) ▸ term_homogeneous t).add (ih (fun u hu => h u (by simp [hu])))
  exact H _ (fun t ht => beq_iff_eq.mp (List.all_eq_true.mp (term_degrees i) t ht))
theorem homogeneous_pointIdeal {f : R} {n : ℕ} (h : f.IsHomogeneous n) {p : V}
    (hv : eval p f=0) : f ∈ pointIdeal p := by
  change restrictLine p f=0; ext j
  rw [restrict_coeff,homogeneousComponent_of_mem (show f∈homogeneousSubmodule (Fin 3) ℂ n from h)]
  split_ifs <;> simp_all
theorem gen_mem (i : Fin 3) : gen i ∈ fat K 1 := by
  apply mem_fat.mpr; intro p hp
  obtain ⟨b,rfl⟩:=mem_K_iff.mp hp
  simpa using homogeneous_pointIdeal (gen_homogeneous i) (eval_gen_zero i b)

def testPoint : V3 Q2 := ⟨⟨1,0⟩,⟨2,0⟩,⟨3,0⟩⟩
theorem gen_ne (i : Fin 3) : gen i≠0 := by
  intro h; have hz := congrArg (eval (Klein49.Consequences.coords (evV kleinRoot testPoint))) h
  change eval _ (poly (terms i))=eval _ 0 at hz
  rw [eval_poly,map_zero,ev_eq_zero_iff _ kleinRoot_eq] at hz
  exact (show ∀ j : Fin 3, qeval testPoint (terms j)≠zeroQ by decide) i hz
theorem eight_in_degrees : 8 ∈ degrees K 1 := ⟨gen 0,gen_ne 0,gen_homogeneous 0,gen_mem 0⟩
end Klein49.Consequences.Octics
end
end

section
set_option autoImplicit false
namespace Klein49.Consequences.Octics
open Klein49.Incidence
abbrev Rows := Fin 42
abbrev Multiple := Fin 45
abbrev Tri := ℕ × ℕ × ℕ
def pivot (i : Rows) : Tri := match i.val with
  | 0 => (0,1,11)
  | 1 => (0,2,10)
  | 2 => (0,3,9)
  | 3 => (0,4,8)
  | 4 => (0,5,7)
  | 5 => (1,0,11)
  | 6 => (1,1,10)
  | 7 => (1,2,9)
  | 8 => (1,3,8)
  | 9 => (1,4,7)
  | 10 => (1,5,6)
  | 11 => (1,6,5)
  | 12 => (1,7,4)
  | 13 => (1,8,3)
  | 14 => (1,9,2)
  | 15 => (1,10,1)
  | 16 => (1,11,0)
  | 17 => (2,0,10)
  | 18 => (2,1,9)
  | 19 => (2,2,8)
  | 20 => (2,3,7)
  | 21 => (2,4,6)
  | 22 => (2,5,5)
  | 23 => (2,6,4)
  | 24 => (2,7,3)
  | 25 => (2,8,2)
  | 26 => (2,9,1)
  | 27 => (3,0,9)
  | 28 => (3,1,8)
  | 29 => (3,2,7)
  | 30 => (3,3,6)
  | 31 => (3,4,5)
  | 32 => (3,5,4)
  | 33 => (3,6,3)
  | 34 => (3,7,2)
  | 35 => (4,0,8)
  | 36 => (4,1,7)
  | 37 => (4,3,5)
  | 38 => (4,4,4)
  | 39 => (4,5,3)
  | 40 => (5,0,7)
  | _ => (5,3,4)
def multiple (i : Multiple) : Fin 3 × Tri := match i.val with
  | 0 => (0,(0,0,4))
  | 1 => (0,(0,1,3))
  | 2 => (0,(0,2,2))
  | 3 => (0,(0,3,1))
  | 4 => (0,(0,4,0))
  | 5 => (0,(1,0,3))
  | 6 => (0,(1,1,2))
  | 7 => (0,(1,2,1))
  | 8 => (0,(1,3,0))
  | 9 => (0,(2,0,2))
  | 10 => (0,(2,1,1))
  | 11 => (0,(2,2,0))
  | 12 => (0,(3,0,1))
  | 13 => (0,(3,1,0))
  | 14 => (0,(4,0,0))
  | 15 => (1,(0,0,4))
  | 16 => (1,(0,1,3))
  | 17 => (1,(0,2,2))
  | 18 => (1,(0,3,1))
  | 19 => (1,(0,4,0))
  | 20 => (1,(1,0,3))
  | 21 => (1,(1,1,2))
  | 22 => (1,(1,2,1))
  | 23 => (1,(1,3,0))
  | 24 => (1,(2,0,2))
  | 25 => (1,(2,1,1))
  | 26 => (1,(2,2,0))
  | 27 => (1,(3,0,1))
  | 28 => (1,(3,1,0))
  | 29 => (1,(4,0,0))
  | 30 => (2,(0,0,4))
  | 31 => (2,(0,1,3))
  | 32 => (2,(0,2,2))
  | 33 => (2,(0,3,1))
  | 34 => (2,(0,4,0))
  | 35 => (2,(1,0,3))
  | 36 => (2,(1,1,2))
  | 37 => (2,(1,2,1))
  | 38 => (2,(1,3,0))
  | 39 => (2,(2,0,2))
  | 40 => (2,(2,1,1))
  | 41 => (2,(2,2,0))
  | 42 => (2,(3,0,1))
  | 43 => (2,(3,1,0))
  | _ => (2,(4,0,0))
def combination (i : Rows) : List (Multiple × Q2) := match i.val with
  | 0 => [(0,⟨-2560,-1536⟩),(2,⟨896,2688⟩),(4,⟨2016,-4704⟩),(9,⟨2514,6806⟩),(11,⟨-5406,-2874⟩),(14,⟨28719,23229⟩),(21,⟨-12362,-2142⟩),(23,⟨-756,-1596⟩),(28,⟨7623,11781⟩),(35,⟨140,-252⟩),(37,⟨12978,3990⟩)]
  | 1 => [(1,⟨-460,-276⟩),(3,⟨161,483⟩),(10,⟨-63,651⟩),(22,⟨-1106,-56⟩),(36,⟨42,-112⟩),(38,⟨1113,91⟩),(43,⟨-336,-392⟩)]
  | 2 => [(2,⟨-640,-384⟩),(4,⟨224,672⟩),(9,⟨-606,6⟩),(11,⟨1074,566⟩),(14,⟨-1785,581⟩),(21,⟨294,-462⟩),(23,⟨364,-28⟩),(28,⟨-1953,-819⟩),(35,⟨-84,196⟩),(37,⟨-574,294⟩)]
  | 3 => [(3,⟨-2760,-1656⟩),(10,⟨-2096,-636⟩),(22,⟨2002,-777⟩),(36,⟨462,217⟩),(38,⟨-2408,840⟩),(43,⟨1456,840⟩)]
  | 4 => [(4,⟨-480,-288⟩),(9,⟨-282,-186⟩),(11,⟨-1002,54⟩),(14,⟨409,-477⟩),(21,⟨420,21⟩),(23,⟨-14,273⟩),(28,⟨945,-189⟩),(35,⟨-154,-273⟩),(37,⟨-252,-21⟩)]
  | 5 => [(6,⟨7304,38940⟩),(8,⟨22872,34068⟩),(13,⟨59536,82336⟩),(15,⟨-14336,0⟩),(17,⟨-65646,-25277⟩),(19,⟨19726,-8099⟩),(24,⟨17920,10752⟩),(26,⟨-39312,-3024⟩),(29,⟨-24192,-29568⟩),(31,⟨-2730,9065⟩),(33,⟨62538,25431⟩)]
  | 6 => [(5,⟨-3663480,-1568340⟩),(7,⟨-588840,195300⟩),(12,⟨473760,5678960⟩),(16,⟨-761670,-787185⟩),(18,⟨177030,671825⟩),(25,⟨-3984960,1790880⟩),(30,⟨431550,-183995⟩),(32,⟨-1470,685755⟩),(41,⟨3736320,-2029440⟩),(44,⟨-436800,-1983072⟩)]
  | 7 => [(6,⟨-11544,-3012⟩),(8,⟨-2632,2100⟩),(13,⟨-9632,13328⟩),(17,⟨-4046,-4893⟩),(19,⟨2254,2205⟩),(26,⟨-4928,-2016⟩),(31,⟨-490,-791⟩),(33,⟨1834,4599⟩)]
  | 8 => [(5,⟨-883560,-1156860⟩),(7,⟨-668280,-900180⟩),(12,⟨-8255520,-2495920⟩),(16,⟨2177070,783405⟩),(18,⟨-638190,136115⟩),(25,⟨-4643520,-2583840⟩),(30,⟨-318150,863695⟩),(32,⟨-1684410,-624015⟩),(41,⟨5187840,3373440⟩),(44,⟨4538688,3512544⟩)]
  | 9 => [(6,⟨-5448,-4428⟩),(8,⟨-4824,-3684⟩),(13,⟨-25056,-15056⟩),(17,⟨9366,1449⟩),(19,⟨-1302,1687⟩),(26,⟨1344,-672⟩),(31,⟨-1470,1211⟩),(33,⟨-7938,-987⟩)]
  | 10 => [(5,⟨1182360,-100860⟩),(7,⟨-192120,-109140⟩),(12,⟨110560,-350640⟩),(16,⟨-439890,1012845⟩),(18,⟨-217070,-128205⟩),(25,⟨947520,641760⟩),(30,⟨453050,266895⟩),(32,⟨-259770,7665⟩),(41,⟨-1079040,301440⟩),(44,⟨-880320,-831264⟩)]
  | 11 => [(6,⟨3768,-588⟩),(8,⟨-216,-612⟩),(13,⟨2848,48⟩),(17,⟨-1002,3561⟩),(19,⟨-1046,-489⟩),(26,⟨576,3168⟩),(31,⟨1730,891⟩),(33,⟨-1026,-603⟩)]
  | 12 => [(5,⟨706200,167940⟩),(7,⟨921480,424620⟩),(12,⟨1636320,2450000⟩),(16,⟨-605010,319725⟩),(18,⟨-947310,908915⟩),(25,⟨-4643520,-2583840⟩),(30,⟨-9030,90895⟩),(32,⟨1097670,-160335⟩),(41,⟨5187840,3373440⟩),(44,⟨4538688,3512544⟩)]
  | 13 => [(6,⟨-840,-588⟩),(8,⟨-216,156⟩),(13,⟨3616,-720⟩),(17,⟨1302,105⟩),(19,⟨-2198,3927⟩),(26,⟨1344,-672⟩),(31,⟨-574,-1029⟩),(33,⟨126,357⟩)]
  | 14 => [(5,⟨74200,7140⟩),(7,⟨1099080,595020⟩),(12,⟨157920,-305200⟩),(16,⟨-47810,46725⟩),(18,⟨265090,-16485⟩),(25,⟨-1328320,596960⟩),(30,⟨-62230,179095⟩),(32,⟨-206570,-80535⟩),(41,⟨1245440,-676480⟩),(44,⟨-145600,-661024⟩)]
  | 15 => [(6,⟨-840,4788⟩),(8,⟨25896,20124⟩),(13,⟨-28896,-17360⟩),(17,⟨-6762,-6615⟩),(19,⟨12138,343⟩),(26,⟨-14784,-6048⟩),(31,⟨-6846,3899⟩),(33,⟨126,5733⟩)]
  | 16 => [(5,⟨-83400,-219660⟩),(7,⟨683880,-459780⟩),(12,⟨423520,-706800⟩),(16,⟨371190,212025⟩),(18,⟨559690,-109785⟩),(25,⟨636480,2398560⟩),(30,⟨277970,157395⟩),(32,⟨-524370,-204435⟩),(34,⟨-706560,0⟩),(41,⟨-1186560,-2532480⟩),(44,⟨-1076160,-1677984⟩)]
  | 17 => [(10,⟨-104,156⟩),(20,⟨-224,0⟩),(22,⟨-238,7⟩),(27,⟨280,168⟩),(36,⟨238,-7⟩),(38,⟨224,0⟩),(43,⟨-280,-168⟩)]
  | 18 => [(9,⟨-11544,-3012⟩),(11,⟨-2632,2100⟩),(14,⟨-9632,13328⟩),(21,⟨-4046,-4893⟩),(23,⟨2254,2205⟩),(28,⟨-4928,-2016⟩),(35,⟨-490,-791⟩),(37,⟨1834,4599⟩)]
  | 19 => [(10,⟨-2096,-636⟩),(22,⟨-1862,-777⟩),(36,⟨462,217⟩),(38,⟨1456,840⟩),(43,⟨1456,840⟩)]
  | 20 => [(9,⟨-5448,-4428⟩),(11,⟨-4824,-3684⟩),(14,⟨-25056,-15056⟩),(21,⟨9366,1449⟩),(23,⟨-1302,1687⟩),(28,⟨1344,-672⟩),(35,⟨-1470,1211⟩),(37,⟨-7938,-987⟩)]
  | 21 => [(10,⟨-776,-476⟩),(22,⟨1102,13⟩),(36,⟨-878,1107⟩),(38,⟨-704,160⟩),(43,⟨-704,160⟩)]
  | 22 => [(9,⟨3768,-588⟩),(11,⟨-216,-612⟩),(14,⟨2848,48⟩),(21,⟨-1002,3561⟩),(23,⟨-1046,-489⟩),(28,⟨576,3168⟩),(35,⟨1730,891⟩),(37,⟨-1026,-603⟩)]
  | 23 => [(10,⟨440,-100⟩),(22,⟨-70,455⟩),(36,⟨182,105⟩),(38,⟨-352,80⟩),(43,⟨-352,80⟩)]
  | 24 => [(9,⟨-840,-588⟩),(11,⟨-216,156⟩),(14,⟨3616,-720⟩),(21,⟨1302,105⟩),(23,⟨-2198,3927⟩),(28,⟨1344,-672⟩),(35,⟨-574,-1029⟩),(37,⟨126,357⟩)]
  | 25 => [(10,⟨1000,2700⟩),(22,⟨-4550,-2625⟩),(36,⟨-1050,385⟩),(38,⟨5824,3360⟩),(43,⟨5824,3360⟩)]
  | 26 => [(9,⟨-840,4788⟩),(11,⟨25896,20124⟩),(14,⟨-28896,-17360⟩),(21,⟨-6762,-6615⟩),(23,⟨12138,343⟩),(28,⟨-14784,-6048⟩),(35,⟨-6846,3899⟩),(37,⟨126,5733⟩)]
  | 27 => [(6,⟨-618,-270⟩),(8,⟨-618,-270⟩),(13,⟨-507,127⟩),(17,⟨714,-126⟩),(19,⟨84,280⟩),(24,⟨-672,0⟩),(26,⟨525,-105⟩),(29,⟨840,504⟩),(31,⟨-84,-280⟩),(33,⟨-714,126⟩)]
  | 28 => [(5,⟨-432,-780⟩),(7,⟨-432,-780⟩),(12,⟨-5768,-1792⟩),(16,⟨1386,651⟩),(18,⟨-434,245⟩),(25,⟨-4200,-1680⟩),(30,⟨434,-245⟩),(32,⟨-1386,-651⟩),(41,⟨4368,2520⟩),(44,⟨4368,2520⟩)]
  | 29 => [(6,⟨-72,-60⟩),(8,⟨-72,-60⟩),(13,⟨-368,-232⟩),(17,⟨126,21⟩),(19,⟨-14,35⟩),(31,⟨14,-35⟩),(33,⟨-126,-21⟩)]
  | 30 => [(5,⟨4728,180⟩),(7,⟨4728,180⟩),(12,⟨-2448,88⟩),(16,⟨-2634,3321⟩),(18,⟨-2214,-1985⟩),(25,⟨672,3360⟩),(30,⟨2214,1985⟩),(32,⟨2634,-3321⟩),(41,⟨-2112,480⟩),(44,⟨-2112,480⟩)]
  | 31 => [(6,⟨12,0⟩),(8,⟨12,0⟩),(13,⟨-2,2⟩),(17,⟨-6,9⟩),(19,⟨-6,-5⟩),(26,⟨-2,10⟩),(31,⟨6,5⟩),(33,⟨6,-9⟩)]
  | 32 => [(5,⟨-120,-324⟩),(7,⟨-120,-324⟩),(12,⟨1536,-232⟩),(16,⟨546,315⟩),(18,⟨-210,77⟩),(25,⟨336,1680⟩),(30,⟨210,-77⟩),(32,⟨-546,-315⟩),(41,⟨-1056,240⟩),(44,⟨-1056,240⟩)]
  | 33 => [(6,⟨0,-12⟩),(8,⟨0,-12⟩),(13,⟨68,4⟩),(17,⟨18,15⟩),(19,⟨-10,1⟩),(26,⟨-12,60⟩),(31,⟨10,-1⟩),(33,⟨-18,-15⟩)]
  | 34 => [(5,⟨3240,1020⟩),(7,⟨3240,1020⟩),(12,⟨2320,8840⟩),(16,⟨-3150,1155⟩),(18,⟨-770,-1435⟩),(25,⟨-16800,-6720⟩),(30,⟨770,1435⟩),(32,⟨3150,-1155⟩),(41,⟨17472,10080⟩),(44,⟨17472,10080⟩)]
  | 35 => [(27,⟨-1,0⟩),(43,⟨1,0⟩)]
  | 36 => [(9,⟨-72,-60⟩),(11,⟨-72,-60⟩),(14,⟨-368,-232⟩),(21,⟨126,21⟩),(23,⟨-14,35⟩),(35,⟨14,-35⟩),(37,⟨-126,-21⟩)]
  | 37 => [(9,⟨12,0⟩),(11,⟨12,0⟩),(14,⟨-2,2⟩),(21,⟨-6,9⟩),(23,⟨-6,-5⟩),(28,⟨-2,10⟩),(35,⟨6,5⟩),(37,⟨6,-9⟩)]
  | 38 => [(43,⟨-2,3⟩)]
  | 39 => [(9,⟨0,-12⟩),(11,⟨0,-12⟩),(14,⟨68,4⟩),(21,⟨18,15⟩),(23,⟨-10,1⟩),(28,⟨-12,60⟩),(35,⟨10,-1⟩),(37,⟨-18,-15⟩)]
  | 40 => [(29,⟨-1,0⟩)]
  | _ => [(44,⟨-2,3⟩)]
def denom (i : Rows) : ℤ := match i.val with
  | 0 => 14336
  | 1 => 2576
  | 2 => 3584
  | 3 => 15456
  | 4 => 2688
  | 5 => 57344
  | 6 => 19783680
  | 7 => 57344
  | 8 => 59351040
  | 9 => 172032
  | 10 => 59351040
  | 11 => 172032
  | 12 => 59351040
  | 13 => 172032
  | 14 => 6594560
  | 15 => 172032
  | 16 => 2826240
  | 17 => 896
  | 18 => 57344
  | 19 => 15456
  | 20 => 172032
  | 21 => 61824
  | 22 => 172032
  | 23 => 30912
  | 24 => 172032
  | 25 => 61824
  | 26 => 172032
  | 27 => 2688
  | 28 => 46368
  | 29 => 2688
  | 30 => 185472
  | 31 => 448
  | 32 => 92736
  | 33 => 2688
  | 34 => 185472
  | 35 => 4
  | 36 => 2688
  | 37 => 448
  | 38 => 140
  | 39 => 2688
  | 40 => 4
  | _ => 140
end Klein49.Consequences.Octics
end

section
noncomputable section
namespace Klein49.Consequences.Octics
open Klein49.Incidence MvPolynomial
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def idx (v : Tri) : E := exps v.1 v.2.1 v.2.2
def xyz (t : Term) : Tri := (t.x,t.y,t.z)
def shift (v : Tri) (t : Term) : Term := ⟨v.1+t.x,v.2.1+t.y,v.2.2+t.z,t.c⟩
def mono (v : Tri) : R := X 0^v.1*X 1^v.2.1*X 2^v.2.2
def singleMult (j : Multiple) : R := mono (multiple j).2 * gen (multiple j).1
def shiftedTerms (j : Multiple) : List Term := (terms (multiple j).1).map (shift (multiple j).2)
@[simp] theorem exps_two_octic (a b c : ℕ) : exps a b c 2=c := by simp [exps,Finsupp.single_apply]
theorem idx_injective : Function.Injective idx := by
  rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
  have hh (i : Fin 3) := congrArg (fun (t : E) => t i) h
  have h0 := hh 0; have h1 := hh 1; have h2 := hh 2; simp [idx] at h0 h1 h2; simp [*]
theorem shift_poly (v : Tri) (l : List Term) : poly (l.map (shift v)) = mono v * poly l := by
  induction l with
  | nil => simp [poly]
  | cons h t ih =>
    simp only [List.map_cons,poly,List.sum_cons,List.map_map,mul_add] at ih ⊢
    rw [ih]; simp only [polyTerm,shift,mono,pow_add]; ring
theorem polyTerm_eq (t : Term) : polyTerm t = monomial (idx (xyz t)) (ev kleinRoot t.c) := by
  rw [mono_factor]; simp [polyTerm,idx,xyz]
def qcoeff (v : Tri) : List Term → Q2
| [] => zeroQ
| t::l => addQ (if xyz t=v then t.c else zeroQ) (qcoeff v l)
theorem pointCoeff (v : Tri) (l : List Term) :
    AddMonoidAlgebra.coeff (poly l) (idx v)=ev kleinRoot (qcoeff v l) := by
  induction l with
  | nil => simp [qcoeff,poly,ev,zeroQ]
  | cons h t ih =>
    simp only [poly,List.map_cons,List.sum_cons,MvPolynomial.coeff_add,qcoeff,ev_add] at ih ⊢
    rw [ih,polyTerm_eq,coeff_monomial]
    by_cases hz : xyz h=v
    · simp [hz]
    · have hne := idx_injective.ne hz
      simp [hz,hne,Ne.symm hne,ev,zeroQ]
def ambient (s : List (Multiple × Q2)) : R := (s.map (fun x => C (ev kleinRoot x.2)*singleMult x.1)).sum
def checker (v : Tri) : List (Multiple × Q2) → Q2
| [] => zeroQ
| (j,w)::l => addQ (mulQ w (qcoeff v (shiftedTerms j))) (checker v l)
theorem coeff_ambient (v : Tri) (s : List (Multiple × Q2)) :
  AddMonoidAlgebra.coeff (ambient s) (idx v)=ev kleinRoot (checker v s) := by
  induction s with
  | nil => simp [ambient,checker,ev,zeroQ]
  | cons x t ih =>
    obtain ⟨j,w⟩:=x
    simp only [ambient,List.map_cons,List.sum_cons,checker,MvPolynomial.coeff_add,coeff_C_mul,ev_add,ev_mul _ kleinRoot_eq] at ih ⊢
    rw [ih]; congr 2
    simpa [shiftedTerms,shift_poly,singleMult,gen] using pointCoeff v (shiftedTerms j)
def oracleValue (i j : Rows) : Q2 := if i=j then ⟨denom i,0⟩ else zeroQ
theorem denom_ne : ∀ i : Rows, denom i≠0 := by decide
end Klein49.Consequences.Octics
end
end

section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace Klein49.Consequences.Octics
theorem row_0 : ∀ j : Rows, checker (pivot j) (combination 0)=oracleValue 0 j := by decide
theorem row_1 : ∀ j : Rows, checker (pivot j) (combination 1)=oracleValue 1 j := by decide
theorem row_2 : ∀ j : Rows, checker (pivot j) (combination 2)=oracleValue 2 j := by decide
theorem row_3 : ∀ j : Rows, checker (pivot j) (combination 3)=oracleValue 3 j := by decide
theorem row_4 : ∀ j : Rows, checker (pivot j) (combination 4)=oracleValue 4 j := by decide
theorem row_5 : ∀ j : Rows, checker (pivot j) (combination 5)=oracleValue 5 j := by decide
theorem row_6 : ∀ j : Rows, checker (pivot j) (combination 6)=oracleValue 6 j := by decide
theorem row_7 : ∀ j : Rows, checker (pivot j) (combination 7)=oracleValue 7 j := by decide
theorem row_8 : ∀ j : Rows, checker (pivot j) (combination 8)=oracleValue 8 j := by decide
theorem row_9 : ∀ j : Rows, checker (pivot j) (combination 9)=oracleValue 9 j := by decide
theorem row_10 : ∀ j : Rows, checker (pivot j) (combination 10)=oracleValue 10 j := by decide
theorem row_11 : ∀ j : Rows, checker (pivot j) (combination 11)=oracleValue 11 j := by decide
theorem row_12 : ∀ j : Rows, checker (pivot j) (combination 12)=oracleValue 12 j := by decide
theorem row_13 : ∀ j : Rows, checker (pivot j) (combination 13)=oracleValue 13 j := by decide
theorem row_14 : ∀ j : Rows, checker (pivot j) (combination 14)=oracleValue 14 j := by decide
theorem row_15 : ∀ j : Rows, checker (pivot j) (combination 15)=oracleValue 15 j := by decide
theorem row_16 : ∀ j : Rows, checker (pivot j) (combination 16)=oracleValue 16 j := by decide
theorem row_17 : ∀ j : Rows, checker (pivot j) (combination 17)=oracleValue 17 j := by decide
theorem row_18 : ∀ j : Rows, checker (pivot j) (combination 18)=oracleValue 18 j := by decide
theorem row_19 : ∀ j : Rows, checker (pivot j) (combination 19)=oracleValue 19 j := by decide
theorem row_20 : ∀ j : Rows, checker (pivot j) (combination 20)=oracleValue 20 j := by decide
theorem row_21 : ∀ j : Rows, checker (pivot j) (combination 21)=oracleValue 21 j := by decide
theorem row_22 : ∀ j : Rows, checker (pivot j) (combination 22)=oracleValue 22 j := by decide
theorem row_23 : ∀ j : Rows, checker (pivot j) (combination 23)=oracleValue 23 j := by decide
theorem row_24 : ∀ j : Rows, checker (pivot j) (combination 24)=oracleValue 24 j := by decide
theorem row_25 : ∀ j : Rows, checker (pivot j) (combination 25)=oracleValue 25 j := by decide
theorem row_26 : ∀ j : Rows, checker (pivot j) (combination 26)=oracleValue 26 j := by decide
theorem row_27 : ∀ j : Rows, checker (pivot j) (combination 27)=oracleValue 27 j := by decide
theorem row_28 : ∀ j : Rows, checker (pivot j) (combination 28)=oracleValue 28 j := by decide
theorem row_29 : ∀ j : Rows, checker (pivot j) (combination 29)=oracleValue 29 j := by decide
theorem row_30 : ∀ j : Rows, checker (pivot j) (combination 30)=oracleValue 30 j := by decide
theorem row_31 : ∀ j : Rows, checker (pivot j) (combination 31)=oracleValue 31 j := by decide
theorem row_32 : ∀ j : Rows, checker (pivot j) (combination 32)=oracleValue 32 j := by decide
theorem row_33 : ∀ j : Rows, checker (pivot j) (combination 33)=oracleValue 33 j := by decide
theorem row_34 : ∀ j : Rows, checker (pivot j) (combination 34)=oracleValue 34 j := by decide
theorem row_35 : ∀ j : Rows, checker (pivot j) (combination 35)=oracleValue 35 j := by decide
theorem row_36 : ∀ j : Rows, checker (pivot j) (combination 36)=oracleValue 36 j := by decide
theorem row_37 : ∀ j : Rows, checker (pivot j) (combination 37)=oracleValue 37 j := by decide
theorem row_38 : ∀ j : Rows, checker (pivot j) (combination 38)=oracleValue 38 j := by decide
theorem row_39 : ∀ j : Rows, checker (pivot j) (combination 39)=oracleValue 39 j := by decide
theorem row_40 : ∀ j : Rows, checker (pivot j) (combination 40)=oracleValue 40 j := by decide
theorem row_41 : ∀ j : Rows, checker (pivot j) (combination 41)=oracleValue 41 j := by decide
theorem diagonals (i j : Rows) : checker (pivot j) (combination i)=oracleValue i j := by
  fin_cases i
  · exact row_0 j
  · exact row_1 j
  · exact row_2 j
  · exact row_3 j
  · exact row_4 j
  · exact row_5 j
  · exact row_6 j
  · exact row_7 j
  · exact row_8 j
  · exact row_9 j
  · exact row_10 j
  · exact row_11 j
  · exact row_12 j
  · exact row_13 j
  · exact row_14 j
  · exact row_15 j
  · exact row_16 j
  · exact row_17 j
  · exact row_18 j
  · exact row_19 j
  · exact row_20 j
  · exact row_21 j
  · exact row_22 j
  · exact row_23 j
  · exact row_24 j
  · exact row_25 j
  · exact row_26 j
  · exact row_27 j
  · exact row_28 j
  · exact row_29 j
  · exact row_30 j
  · exact row_31 j
  · exact row_32 j
  · exact row_33 j
  · exact row_34 j
  · exact row_35 j
  · exact row_36 j
  · exact row_37 j
  · exact row_38 j
  · exact row_39 j
  · exact row_40 j
  · exact row_41 j
end Klein49.Consequences.Octics
end

section
noncomputable section
namespace Klein49.Consequences.Octics
open Klein49.Incidence MvPolynomial
def hv : V3 Q2 := ⟨⟨1,0⟩,⟨2,0⟩,⟨4,0⟩⟩
def H : R := lineEquation (evV kleinRoot hv)
theorem H_hom : H.IsHomogeneous 1 := lineEquation_homogeneous _
theorem H_ne (b : BlockLabel) : eval (P b) H≠0 := by
  have hh : ∀ b : BlockLabel, dotQ hv (rep b)≠zeroQ := by decide
  have hd := (ev_eq_zero_iff _ kleinRoot_eq _).not.mpr (hh b)
  rw [dot_eval _ kleinRoot_eq] at hd
  simpa [dot,H,P,Klein49.Consequences.coords,lineEquation] using hd
def At (I : Ideal R) (n : ℕ) : Prop :=
  ∀ F : R, F.IsHomogeneous n → (∀ b, eval (P b) F=0) → F∈I
/-- Surjectivity of evaluation in d−2 implies the vanishing ideal in degree d
is generated from its d−1 part (Euler and interpolation). -/
theorem propagate (I : Ideal R) (n : ℕ) (prior : At I (12+n)) : At I (13+n) := by
  intro F hF zero
  have hi (i : Fin 3) := evaluation_surjective n (fun b => eval (P b) (pderiv i F)/(eval (P b) H))
  choose G hg eG using hi
  have ed (b : BlockLabel) (i : Fin 3) :
      eval (P b) (pderiv i F - H*G i)=0 := by
    simp [eG,H_ne,mul_div_cancel₀]
  have hD (i : Fin 3) : pderiv i F-H*G i ∈ I := by
    apply prior
    · apply IsHomogeneous.sub
      · convert (hF.pderiv (i:=i)) using 1 <;> omega
      · convert H_hom.mul (hg i) using 1 <;> omega
    · exact fun b => ed b i
  let Q : R := ∑ i : Fin 3, X i*G i
  have euler := hF.sum_X_mul_pderiv
  have zQ (b : BlockLabel) : eval (P b) Q=0 := by
    have eq1 : eval (P b) H * eval (P b) Q=eval (P b) (∑ i : Fin 3, X i*pderiv i F) := by
      simp only [Q,map_sum,map_mul,eval_X,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have h := ed b i
      simp only [map_sub,map_mul,sub_eq_zero] at h
      rw [h]; ring
    rw [euler,map_nsmul,zero,nsmul_zero,mul_eq_zero] at eq1
    exact eq1.resolve_left (H_ne b)
  have hQ : Q ∈ I := by
    apply prior _ _ zQ
    change (∑ i : Fin 3, X i*G i) ∈ homogeneousSubmodule (Fin 3) ℂ (12+n)
    apply Submodule.sum_mem; intro i _
    change (X i*G i).IsHomogeneous (12+n)
    convert (isHomogeneous_X (R:=ℂ) i).mul (hg i) using 1 <;> omega
  have finished : (13+n) • F ∈ I := by
    have hh : (∑ i : Fin 3, X i*(pderiv i F-H*G i)) + H*Q =
        ∑ i : Fin 3, X i*pderiv i F := by
      simp only [Q,Fin.sum_univ_three]; ring
    rw [←euler,←hh]
    exact I.add_mem (I.sum_mem fun i _ => I.mul_mem_left _ (hD i)) (I.mul_mem_left _ hQ)
  have hd : ((13+n:ℕ):ℂ)≠0 := by exact_mod_cast (show 13+n≠0 by omega)
  have hcast : C ((13+n:ℕ):ℂ) * F ∈ I := by simpa [nsmul_eq_mul] using! finished
  have hh := I.mul_mem_left (C ((13+n:ℕ):ℂ)⁻¹) hcast
  rwa [←mul_assoc,←map_mul,inv_mul_cancel₀ hd,map_one,one_mul] at hh
theorem all_larger (I : Ideal R) (base : At I 12) (n : ℕ) : At I (12+n) := by
  induction n with
  | zero => exact base
  | succ n ih => convert propagate I n ih using 1 <;> omega
end Klein49.Consequences.Octics
end
end

section
noncomputable section
namespace Klein49.Consequences.Octics
open Klein49.Incidence MvPolynomial
def B : Ideal R := Ideal.span (Set.range gen)
theorem B_le : B ≤ fat K 1 := Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact gen_mem i)
theorem mult_mem (j : Multiple) : singleMult j∈B :=
  B.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self _))
theorem ambient_mem (l : List (Multiple × Q2)) : ambient l∈B := by
  induction l with
  | nil => simp [ambient]
  | cons h t ih => simpa [ambient] using B.add_mem (B.mul_mem_left _ (mult_mem h.1)) ih
theorem multiple_degs : ∀ j : Multiple, (multiple j).2.1+(multiple j).2.2.1+(multiple j).2.2.2=4 := by decide
theorem mult_hom (j : Multiple) : (singleMult j).IsHomogeneous 12 := by
  have hh (t : Tri) : (mono t).IsHomogeneous (t.1+t.2.1+t.2.2) :=
    ((isHomogeneous_X_pow (0:Fin 3) t.1).mul (isHomogeneous_X_pow (1:Fin 3) t.2.1)).mul
      (isHomogeneous_X_pow (2:Fin 3) t.2.2)
  simpa [singleMult,multiple_degs j] using (hh (multiple j).2).mul (gen_homogeneous (multiple j).1)
theorem ambient_hom (l : List (Multiple × Q2)) : (ambient l).IsHomogeneous 12 := by
  induction l with
  | nil => simp [ambient,isHomogeneous_zero]
  | cons h t ih =>
    have hh := (isHomogeneous_C (Fin 3) (ev kleinRoot h.2)).mul (mult_hom h.1)
    simpa [ambient] using (show (C (ev kleinRoot h.2)*singleMult h.1).IsHomogeneous 12 by simpa using hh).add ih

def ev12 : Forms 12 →ₗ[ℂ] (BlockLabel → ℂ) where
  toFun F b := eval (P b) F.val
  map_add' _ _ := by ext; simp
  map_smul' c f := by ext; simp [MvPolynomial.smul_eval]
theorem ev12_surj : Function.Surjective ev12 := by
  intro v
  obtain ⟨f,h,e⟩ := evaluation_surjective 1 v
  exact ⟨⟨f,h⟩,funext e⟩
theorem ker_rank : Module.finrank ℂ (LinearMap.ker ev12)=42 := by
  have h:=LinearMap.finrank_range_add_finrank_ker ev12
  rw [LinearMap.range_eq_top.mpr ev12_surj,finrank_top,dimForms] at h
  norm_num [Module.finrank_pi,Nat.choose] at h; omega

def rowForm (i : Rows) : Forms 12 := ⟨ambient (combination i),ambient_hom _⟩
theorem row_mem (i : Rows) : rowForm i ∈ LinearMap.ker ev12 := by
  apply LinearMap.mem_ker.mpr
  ext b; change eval (P b) (ambient (combination i)) = 0
  have h := B_le (ambient_mem (combination i))
  have eq := component_vanishes_on_K h 12 b
  rw [homogeneousComponent_of_mem (show ambient _∈Forms 12 from ambient_hom (combination i)),if_pos rfl] at eq
  exact eq
def diagonalContract : Prop := ∀ i j : Rows, checker (pivot j) (combination i)=oracleValue i j
theorem independent (checked : diagonalContract) : LinearIndependent ℂ rowForm := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw j
  have h0 := congrArg (fun (F : Forms 12) => AddMonoidAlgebra.coeff F.val (idx (pivot j))) hw
  change AddMonoidAlgebra.coeff ((∑ i, w i • rowForm i : Forms 12).val) _ = AddMonoidAlgebra.coeff (0:R) _ at h0
  simp only [AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,MvPolynomial.coeff_zero,
    smul_eq_mul] at h0
  have eq (i : Rows) : AddMonoidAlgebra.coeff ((rowForm i).val) (idx (pivot j))=
      if i=j then (denom i:ℂ) else 0 := by
    rw [rowForm,coeff_ambient,checked]; by_cases h : i=j <;> simp [oracleValue,h,ev,zeroQ]
  simp_rw [eq,mul_ite,mul_zero] at h0
  simp at h0
  exact h0.resolve_right (denom_ne j)
theorem degree12_generated (checked : diagonalContract) : At B 12 := by
  let U := Submodule.span ℂ (Set.range rowForm)
  have incl : U ≤ LinearMap.ker ev12 := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact row_mem i)
  have ranks := linearIndependent_iff_card_eq_finrank_span.mp (independent checked)
  change Fintype.card Rows = Module.finrank ℂ (Submodule.span ℂ (Set.range rowForm)) at ranks
  have same : U=LinearMap.ker ev12 := Submodule.eq_of_le_of_finrank_le incl (by
    change Module.finrank ℂ (LinearMap.ker ev12) ≤ Module.finrank ℂ (Submodule.span _ _)
    rw [ker_rank,←ranks]; decide)
  intro f h z
  have hi : (⟨f,h⟩:Forms 12)∈U := same ▸ (LinearMap.mem_ker.mpr (funext z))
  change (⟨f,h⟩:Forms 12).val ∈ B
  apply Submodule.span_induction (x:= (⟨f,h⟩:Forms 12)) (p:=fun x _ => x.val∈B) _ _ _ _ hi
  · rintro _ ⟨i,rfl⟩; exact ambient_mem _
  · exact B.zero_mem
  · intro x y _ _ hx hy; exact B.add_mem hx hy
  · intro c x _ hx; simpa [MvPolynomial.smul_eq_C_mul] using B.mul_mem_left (C c) hx
end Klein49.Consequences.Octics
end
end

section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Klein49.Incidence
/-- Actual number of distinct arrangement line labels through P, not an input type label. -/
noncomputable def multiplicity (a : ℂ) (P : Plane) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : LineLabel => OnLine a i P)).card

theorem multiplicity_at_label (a : ℂ) (ha : a^2+a+2=0) (b : BlockLabel) :
    multiplicity a (arrangementPoint a ha b) = if b.val<28 then 3 else 4 := by
  classical
  unfold multiplicity
  have he : (Finset.univ.filter fun i : LineLabel => OnLine a i (arrangementPoint a ha b)) = (block b).toFinset := by
    ext i
    simp [points_on_line_exact a ha]
  rw [he,List.toFinset_card_of_nodup (block_size b).1,(block_size b).2]

theorem count_by_labels (a : ℂ) (ha : a^2+a+2=0) (pred : Plane → Prop) (s : Finset BlockLabel)
    (hs : ∀ b : BlockLabel, b∈s ↔ pred (arrangementPoint a ha b)) :
    Nat.card {P : Plane // Singular a P ∧ pred P} = s.card := by
  classical
  let f (b : s) : {P : Plane // Singular a P ∧ pred P} :=
    ⟨arrangementPoint a ha b.1, (projective_singular_exact a ha _).mpr
        ⟨b.1, rfl, fun c hc => arrangementPoint_injective a ha hc.symm⟩,
      (hs b.1).mp b.2⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro b c h
      exact Subtype.ext (arrangementPoint_injective a ha (congrArg Subtype.val h))
    · intro P; obtain ⟨b,hb,_⟩ := (projective_singular_exact a ha P.1).mp P.2.1
      refine ⟨⟨b,(hs b).mpr (hb ▸ P.2.2)⟩,Subtype.ext hb.symm⟩
  rw [←Nat.card_congr (Equiv.ofBijective f hbij),Nat.card_eq_fintype_card,Fintype.card_coe]

def triples : Finset BlockLabel := Finset.univ.filter (fun b : BlockLabel => b.val<28)
def quads : Finset BlockLabel := Finset.univ.filter (fun b : BlockLabel => 28≤b.val)
theorem triple_count : triples.card = 28 := by decide
theorem quad_count : quads.card = 21 := by decide

theorem exactly_twenty_eight_triples (a : ℂ) (ha : a^2+a+2=0) :
    Nat.card {P : Plane // Singular a P ∧ multiplicity a P=3} = 28 := by
  rw [←triple_count]; apply count_by_labels a ha
  intro b; simp [triples,multiplicity_at_label a ha]

theorem exactly_twenty_one_quads (a : ℂ) (ha : a^2+a+2=0) :
    Nat.card {P : Plane // Singular a P ∧ multiplicity a P=4} = 21 := by
  rw [←quad_count]; apply count_by_labels a ha
  intro b; simp [quads,multiplicity_at_label a ha]

def triplesOn (i : LineLabel) := triples.filter (fun b => i∈block b)
def quadsOn (i : LineLabel) := quads.filter (fun b => i∈block b)
theorem counts_per_given_line : ∀ i : LineLabel, (triplesOn i).card=4 ∧ (quadsOn i).card=4 := by decide

/-- On each line there are four actual triple and four actual quadruple points in P²(C). -/
theorem four_of_each_on_every_line (a : ℂ) (ha : a^2+a+2=0) (i : LineLabel) :
    Nat.card {P : Plane // Singular a P ∧ (multiplicity a P=3 ∧ OnLine a i P)}=4 ∧
    Nat.card {P : Plane // Singular a P ∧ (multiplicity a P=4 ∧ OnLine a i P)}=4 := by
  constructor
  · rw [←(counts_per_given_line i).1]; apply count_by_labels a ha
    intro b; simp [triplesOn,triples,points_on_line_exact a ha,multiplicity_at_label a ha]
  · refine Eq.trans ?_ (counts_per_given_line i).2
    apply count_by_labels a ha
    intro b; simp [quadsOn,quads,points_on_line_exact a ha,multiplicity_at_label a ha]
end Klein49.Incidence
end

section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Klein49.Incidence
/-- The actual linear form defining each projective line, in complex homogeneous coordinates. -/
noncomputable def linearForm (a : ℂ) (i : LineLabel) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ where
  toFun p := dot (lineNormal a i) (triple p)
  map_add' v w := by simp [dot,triple]; ring
  map_smul' c v := by simp [dot,triple]; ring

theorem onLine_is_linear_kernel (a : ℂ) (i : LineLabel) (P : Plane) :
    OnLine a i P ↔ P.rep ∈ LinearMap.ker (linearForm a i) := Iff.rfl

theorem off_each_line : ∀ i : LineLabel, ∃ b : BlockLabel, i∉block b := by decide
theorem lines_separated : ∀ i j : LineLabel, i≠j → ∃ b : BlockLabel, i∈block b ∧ j∉block b := by decide

theorem linearForm_nonzero (a : ℂ) (ha : a^2+a+2=0) (i : LineLabel) :
    linearForm a i ≠ 0 := by
  obtain ⟨b,hb⟩ := off_each_line i
  intro h; apply hb
  apply (points_on_line_exact a ha i b).mp
  change linearForm a i (arrangementPoint a ha b).rep = 0
  simp [h]

theorem lineSet_injective (a : ℂ) (ha : a^2+a+2=0) :
    Function.Injective (fun i : LineLabel => {P : Plane | OnLine a i P}) := by
  intro i j h
  by_contra hne
  obtain ⟨b,hi,hj⟩ := lines_separated i j hne
  have hh : arrangementPoint a ha b ∈ {P : Plane | OnLine a i P} :=
    (points_on_line_exact a ha i b).mpr hi
  change {P : Plane | OnLine a i P} = {P : Plane | OnLine a j P} at h
  rw [h] at hh
  exact hj ((points_on_line_exact a ha j b).mp hh)

theorem number_of_distinct_lines (a : ℂ) (ha : a^2+a+2=0) :
    Nat.card (Set.range (fun i : LineLabel => {P : Plane | OnLine a i P}))=21 := by
  rw [←Nat.card_congr (Equiv.ofInjective _ (lineSet_injective a ha)),Nat.card_eq_fintype_card]
  rfl
end Klein49.Incidence
end

section
set_option autoImplicit false
namespace Klein49.Incidence
/-- Independently specify the three families of §2 (the order here is immaterial).
    Integer pair (r,s) denotes r+s*u for u²+u+2=0. -/
def manuscriptNormals : List (V3 Q2) :=
  let z := zeroQ
  let o : Q2 := ⟨1,0⟩
  let u : Q2 := ⟨0,1⟩
  let sign : List Q2 := [⟨-1,0⟩,o]
  [⟨o,z,z⟩,⟨z,o,z⟩,⟨z,z,o⟩] ++
    sign.flatMap (fun s => [⟨o,s,z⟩,⟨o,z,s⟩,⟨z,o,s⟩]) ++
    sign.flatMap (fun s => sign.flatMap (fun t => [⟨u,s,t⟩,⟨s,u,t⟩,⟨s,t,u⟩]))

theorem manuscript_family_matches :
    ((List.finRange 21).map normal).toFinset = manuscriptNormals.toFinset := by decide

theorem manuscript_family_unique : manuscriptNormals.Nodup ∧ manuscriptNormals.length=21 := by decide
end Klein49.Incidence
end

section
set_option autoImplicit false
namespace Klein49.Incidence
abbrev Col := Fin 36
def exps (i : Col) : ℕ × ℕ × ℕ := match i.val with
  | 0 => (0,0,7)
  | 1 => (0,1,6)
  | 2 => (0,2,5)
  | 3 => (0,3,4)
  | 4 => (0,4,3)
  | 5 => (0,5,2)
  | 6 => (0,6,1)
  | 7 => (0,7,0)
  | 8 => (1,0,6)
  | 9 => (1,1,5)
  | 10 => (1,2,4)
  | 11 => (1,3,3)
  | 12 => (1,4,2)
  | 13 => (1,5,1)
  | 14 => (1,6,0)
  | 15 => (2,0,5)
  | 16 => (2,1,4)
  | 17 => (2,2,3)
  | 18 => (2,3,2)
  | 19 => (2,4,1)
  | 20 => (2,5,0)
  | 21 => (3,0,4)
  | 22 => (3,1,3)
  | 23 => (3,2,2)
  | 24 => (3,3,1)
  | 25 => (3,4,0)
  | 26 => (4,0,3)
  | 27 => (4,1,2)
  | 28 => (4,2,1)
  | 29 => (4,3,0)
  | 30 => (5,0,2)
  | 31 => (5,1,1)
  | 32 => (5,2,0)
  | 33 => (6,0,1)
  | 34 => (6,1,0)
  | _ => (7,0,0)
def entriesRow0 (j : Col) : Q2 := match j.val with
  | 0 => ⟨10,7⟩
  | 1 => ⟨2,-5⟩
  | 2 => ⟨-6,-1⟩
  | 3 => ⟨2,3⟩
  | 4 => ⟨2,-1⟩
  | 5 => ⟨-2,-1⟩
  | 6 => ⟨0,1⟩
  | 7 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow1 (j : Col) : Q2 := match j.val with
  | 0 => ⟨10,7⟩
  | 1 => ⟨-2,5⟩
  | 2 => ⟨-6,-1⟩
  | 3 => ⟨-2,-3⟩
  | 4 => ⟨2,-1⟩
  | 5 => ⟨2,1⟩
  | 6 => ⟨0,1⟩
  | 7 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow2 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨0,-1⟩
  | 2 => ⟨2,1⟩
  | 3 => ⟨-2,1⟩
  | 4 => ⟨-2,-3⟩
  | 5 => ⟨6,1⟩
  | 6 => ⟨-2,5⟩
  | 7 => ⟨-10,-7⟩
  | _ => zeroQ

def entriesRow3 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨0,-1⟩
  | 2 => ⟨-2,-1⟩
  | 3 => ⟨-2,1⟩
  | 4 => ⟨2,3⟩
  | 5 => ⟨6,1⟩
  | 6 => ⟨2,-5⟩
  | 7 => ⟨-10,-7⟩
  | _ => zeroQ

def entriesRow4 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-10,-7⟩
  | 8 => ⟨-2,5⟩
  | 15 => ⟨6,1⟩
  | 21 => ⟨-2,-3⟩
  | 26 => ⟨-2,1⟩
  | 30 => ⟨2,1⟩
  | 33 => ⟨0,-1⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow5 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-10,-7⟩
  | 8 => ⟨2,-5⟩
  | 15 => ⟨6,1⟩
  | 21 => ⟨2,3⟩
  | 26 => ⟨-2,1⟩
  | 30 => ⟨-2,-1⟩
  | 33 => ⟨0,-1⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow6 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 8 => ⟨0,1⟩
  | 15 => ⟨-2,-1⟩
  | 21 => ⟨2,-1⟩
  | 26 => ⟨2,3⟩
  | 30 => ⟨-6,-1⟩
  | 33 => ⟨2,-5⟩
  | 35 => ⟨10,7⟩
  | _ => zeroQ

def entriesRow7 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 8 => ⟨0,1⟩
  | 15 => ⟨2,1⟩
  | 21 => ⟨2,-1⟩
  | 26 => ⟨-2,-3⟩
  | 30 => ⟨-6,-1⟩
  | 33 => ⟨-2,5⟩
  | 35 => ⟨10,7⟩
  | _ => zeroQ

def entriesRow8 (j : Col) : Q2 := match j.val with
  | 7 => ⟨10,7⟩
  | 14 => ⟨2,-5⟩
  | 20 => ⟨-6,-1⟩
  | 25 => ⟨2,3⟩
  | 29 => ⟨2,-1⟩
  | 32 => ⟨-2,-1⟩
  | 34 => ⟨0,1⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow9 (j : Col) : Q2 := match j.val with
  | 7 => ⟨10,7⟩
  | 14 => ⟨-2,5⟩
  | 20 => ⟨-6,-1⟩
  | 25 => ⟨-2,-3⟩
  | 29 => ⟨2,-1⟩
  | 32 => ⟨2,1⟩
  | 34 => ⟨0,1⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow10 (j : Col) : Q2 := match j.val with
  | 7 => ⟨-1,0⟩
  | 14 => ⟨0,-1⟩
  | 20 => ⟨2,1⟩
  | 25 => ⟨-2,1⟩
  | 29 => ⟨-2,-3⟩
  | 32 => ⟨6,1⟩
  | 34 => ⟨-2,5⟩
  | 35 => ⟨-10,-7⟩
  | _ => zeroQ

def entriesRow11 (j : Col) : Q2 := match j.val with
  | 7 => ⟨1,0⟩
  | 14 => ⟨0,-1⟩
  | 20 => ⟨-2,-1⟩
  | 25 => ⟨-2,1⟩
  | 29 => ⟨2,3⟩
  | 32 => ⟨6,1⟩
  | 34 => ⟨2,-5⟩
  | 35 => ⟨-10,-7⟩
  | _ => zeroQ

def entriesRow12 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨1,0⟩
  | 2 => ⟨1,0⟩
  | 3 => ⟨1,0⟩
  | 4 => ⟨1,0⟩
  | 5 => ⟨1,0⟩
  | 6 => ⟨1,0⟩
  | 7 => ⟨1,0⟩
  | 8 => ⟨1,0⟩
  | 9 => ⟨1,0⟩
  | 10 => ⟨1,0⟩
  | 11 => ⟨1,0⟩
  | 12 => ⟨1,0⟩
  | 13 => ⟨1,0⟩
  | 14 => ⟨1,0⟩
  | 15 => ⟨1,0⟩
  | 16 => ⟨1,0⟩
  | 17 => ⟨1,0⟩
  | 18 => ⟨1,0⟩
  | 19 => ⟨1,0⟩
  | 20 => ⟨1,0⟩
  | 21 => ⟨1,0⟩
  | 22 => ⟨1,0⟩
  | 23 => ⟨1,0⟩
  | 24 => ⟨1,0⟩
  | 25 => ⟨1,0⟩
  | 26 => ⟨1,0⟩
  | 27 => ⟨1,0⟩
  | 28 => ⟨1,0⟩
  | 29 => ⟨1,0⟩
  | 30 => ⟨1,0⟩
  | 31 => ⟨1,0⟩
  | 32 => ⟨1,0⟩
  | 33 => ⟨1,0⟩
  | 34 => ⟨1,0⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow13 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨-1,0⟩
  | 2 => ⟨1,0⟩
  | 3 => ⟨-1,0⟩
  | 4 => ⟨1,0⟩
  | 5 => ⟨-1,0⟩
  | 6 => ⟨1,0⟩
  | 7 => ⟨-1,0⟩
  | 8 => ⟨-1,0⟩
  | 9 => ⟨1,0⟩
  | 10 => ⟨-1,0⟩
  | 11 => ⟨1,0⟩
  | 12 => ⟨-1,0⟩
  | 13 => ⟨1,0⟩
  | 14 => ⟨-1,0⟩
  | 15 => ⟨1,0⟩
  | 16 => ⟨-1,0⟩
  | 17 => ⟨1,0⟩
  | 18 => ⟨-1,0⟩
  | 19 => ⟨1,0⟩
  | 20 => ⟨-1,0⟩
  | 21 => ⟨-1,0⟩
  | 22 => ⟨1,0⟩
  | 23 => ⟨-1,0⟩
  | 24 => ⟨1,0⟩
  | 25 => ⟨-1,0⟩
  | 26 => ⟨1,0⟩
  | 27 => ⟨-1,0⟩
  | 28 => ⟨1,0⟩
  | 29 => ⟨-1,0⟩
  | 30 => ⟨-1,0⟩
  | 31 => ⟨1,0⟩
  | 32 => ⟨-1,0⟩
  | 33 => ⟨1,0⟩
  | 34 => ⟨-1,0⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow14 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-89,-91⟩
  | 1 => ⟨-1,45⟩
  | 2 => ⟨23,-11⟩
  | 3 => ⟨-17,-3⟩
  | 4 => ⟨7,5⟩
  | 5 => ⟨-1,-3⟩
  | 6 => ⟨-1,1⟩
  | 7 => ⟨1,0⟩
  | 8 => ⟨-1,45⟩
  | 9 => ⟨23,-11⟩
  | 10 => ⟨-17,-3⟩
  | 11 => ⟨7,5⟩
  | 12 => ⟨-1,-3⟩
  | 13 => ⟨-1,1⟩
  | 14 => ⟨1,0⟩
  | 15 => ⟨23,-11⟩
  | 16 => ⟨-17,-3⟩
  | 17 => ⟨7,5⟩
  | 18 => ⟨-1,-3⟩
  | 19 => ⟨-1,1⟩
  | 20 => ⟨1,0⟩
  | 21 => ⟨-17,-3⟩
  | 22 => ⟨7,5⟩
  | 23 => ⟨-1,-3⟩
  | 24 => ⟨-1,1⟩
  | 25 => ⟨1,0⟩
  | 26 => ⟨7,5⟩
  | 27 => ⟨-1,-3⟩
  | 28 => ⟨-1,1⟩
  | 29 => ⟨1,0⟩
  | 30 => ⟨-1,-3⟩
  | 31 => ⟨-1,1⟩
  | 32 => ⟨1,0⟩
  | 33 => ⟨-1,1⟩
  | 34 => ⟨1,0⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow15 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-89,-91⟩
  | 1 => ⟨1,-45⟩
  | 2 => ⟨23,-11⟩
  | 3 => ⟨17,3⟩
  | 4 => ⟨7,5⟩
  | 5 => ⟨1,3⟩
  | 6 => ⟨-1,1⟩
  | 7 => ⟨-1,0⟩
  | 8 => ⟨1,-45⟩
  | 9 => ⟨23,-11⟩
  | 10 => ⟨17,3⟩
  | 11 => ⟨7,5⟩
  | 12 => ⟨1,3⟩
  | 13 => ⟨-1,1⟩
  | 14 => ⟨-1,0⟩
  | 15 => ⟨23,-11⟩
  | 16 => ⟨17,3⟩
  | 17 => ⟨7,5⟩
  | 18 => ⟨1,3⟩
  | 19 => ⟨-1,1⟩
  | 20 => ⟨-1,0⟩
  | 21 => ⟨17,3⟩
  | 22 => ⟨7,5⟩
  | 23 => ⟨1,3⟩
  | 24 => ⟨-1,1⟩
  | 25 => ⟨-1,0⟩
  | 26 => ⟨7,5⟩
  | 27 => ⟨1,3⟩
  | 28 => ⟨-1,1⟩
  | 29 => ⟨-1,0⟩
  | 30 => ⟨1,3⟩
  | 31 => ⟨-1,1⟩
  | 32 => ⟨-1,0⟩
  | 33 => ⟨-1,1⟩
  | 34 => ⟨-1,0⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow16 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨1,0⟩
  | 2 => ⟨-1,0⟩
  | 3 => ⟨1,0⟩
  | 4 => ⟨-1,0⟩
  | 5 => ⟨1,0⟩
  | 6 => ⟨-1,0⟩
  | 7 => ⟨1,0⟩
  | 8 => ⟨-1,0⟩
  | 9 => ⟨1,0⟩
  | 10 => ⟨-1,0⟩
  | 11 => ⟨1,0⟩
  | 12 => ⟨-1,0⟩
  | 13 => ⟨1,0⟩
  | 14 => ⟨-1,0⟩
  | 15 => ⟨-1,0⟩
  | 16 => ⟨1,0⟩
  | 17 => ⟨-1,0⟩
  | 18 => ⟨1,0⟩
  | 19 => ⟨-1,0⟩
  | 20 => ⟨1,0⟩
  | 21 => ⟨-1,0⟩
  | 22 => ⟨1,0⟩
  | 23 => ⟨-1,0⟩
  | 24 => ⟨1,0⟩
  | 25 => ⟨-1,0⟩
  | 26 => ⟨-1,0⟩
  | 27 => ⟨1,0⟩
  | 28 => ⟨-1,0⟩
  | 29 => ⟨1,0⟩
  | 30 => ⟨-1,0⟩
  | 31 => ⟨1,0⟩
  | 32 => ⟨-1,0⟩
  | 33 => ⟨-1,0⟩
  | 34 => ⟨1,0⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow17 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨-1,0⟩
  | 2 => ⟨-1,0⟩
  | 3 => ⟨-1,0⟩
  | 4 => ⟨-1,0⟩
  | 5 => ⟨-1,0⟩
  | 6 => ⟨-1,0⟩
  | 7 => ⟨-1,0⟩
  | 8 => ⟨1,0⟩
  | 9 => ⟨1,0⟩
  | 10 => ⟨1,0⟩
  | 11 => ⟨1,0⟩
  | 12 => ⟨1,0⟩
  | 13 => ⟨1,0⟩
  | 14 => ⟨1,0⟩
  | 15 => ⟨-1,0⟩
  | 16 => ⟨-1,0⟩
  | 17 => ⟨-1,0⟩
  | 18 => ⟨-1,0⟩
  | 19 => ⟨-1,0⟩
  | 20 => ⟨-1,0⟩
  | 21 => ⟨1,0⟩
  | 22 => ⟨1,0⟩
  | 23 => ⟨1,0⟩
  | 24 => ⟨1,0⟩
  | 25 => ⟨1,0⟩
  | 26 => ⟨-1,0⟩
  | 27 => ⟨-1,0⟩
  | 28 => ⟨-1,0⟩
  | 29 => ⟨-1,0⟩
  | 30 => ⟨1,0⟩
  | 31 => ⟨1,0⟩
  | 32 => ⟨1,0⟩
  | 33 => ⟨-1,0⟩
  | 34 => ⟨-1,0⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow18 (j : Col) : Q2 := match j.val with
  | 0 => ⟨89,91⟩
  | 1 => ⟨-1,45⟩
  | 2 => ⟨-23,11⟩
  | 3 => ⟨-17,-3⟩
  | 4 => ⟨-7,-5⟩
  | 5 => ⟨-1,-3⟩
  | 6 => ⟨1,-1⟩
  | 7 => ⟨1,0⟩
  | 8 => ⟨1,-45⟩
  | 9 => ⟨23,-11⟩
  | 10 => ⟨17,3⟩
  | 11 => ⟨7,5⟩
  | 12 => ⟨1,3⟩
  | 13 => ⟨-1,1⟩
  | 14 => ⟨-1,0⟩
  | 15 => ⟨-23,11⟩
  | 16 => ⟨-17,-3⟩
  | 17 => ⟨-7,-5⟩
  | 18 => ⟨-1,-3⟩
  | 19 => ⟨1,-1⟩
  | 20 => ⟨1,0⟩
  | 21 => ⟨17,3⟩
  | 22 => ⟨7,5⟩
  | 23 => ⟨1,3⟩
  | 24 => ⟨-1,1⟩
  | 25 => ⟨-1,0⟩
  | 26 => ⟨-7,-5⟩
  | 27 => ⟨-1,-3⟩
  | 28 => ⟨1,-1⟩
  | 29 => ⟨1,0⟩
  | 30 => ⟨1,3⟩
  | 31 => ⟨-1,1⟩
  | 32 => ⟨-1,0⟩
  | 33 => ⟨1,-1⟩
  | 34 => ⟨1,0⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow19 (j : Col) : Q2 := match j.val with
  | 0 => ⟨89,91⟩
  | 1 => ⟨1,-45⟩
  | 2 => ⟨-23,11⟩
  | 3 => ⟨17,3⟩
  | 4 => ⟨-7,-5⟩
  | 5 => ⟨1,3⟩
  | 6 => ⟨1,-1⟩
  | 7 => ⟨-1,0⟩
  | 8 => ⟨-1,45⟩
  | 9 => ⟨23,-11⟩
  | 10 => ⟨-17,-3⟩
  | 11 => ⟨7,5⟩
  | 12 => ⟨-1,-3⟩
  | 13 => ⟨-1,1⟩
  | 14 => ⟨1,0⟩
  | 15 => ⟨-23,11⟩
  | 16 => ⟨17,3⟩
  | 17 => ⟨-7,-5⟩
  | 18 => ⟨1,3⟩
  | 19 => ⟨1,-1⟩
  | 20 => ⟨-1,0⟩
  | 21 => ⟨-17,-3⟩
  | 22 => ⟨7,5⟩
  | 23 => ⟨-1,-3⟩
  | 24 => ⟨-1,1⟩
  | 25 => ⟨1,0⟩
  | 26 => ⟨-7,-5⟩
  | 27 => ⟨1,3⟩
  | 28 => ⟨1,-1⟩
  | 29 => ⟨-1,0⟩
  | 30 => ⟨-1,-3⟩
  | 31 => ⟨-1,1⟩
  | 32 => ⟨1,0⟩
  | 33 => ⟨1,-1⟩
  | 34 => ⟨-1,0⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow20 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨1,-1⟩
  | 2 => ⟨1,3⟩
  | 3 => ⟨-7,-5⟩
  | 4 => ⟨17,3⟩
  | 5 => ⟨-23,11⟩
  | 6 => ⟨1,-45⟩
  | 7 => ⟨89,91⟩
  | 8 => ⟨-1,0⟩
  | 9 => ⟨1,-1⟩
  | 10 => ⟨1,3⟩
  | 11 => ⟨-7,-5⟩
  | 12 => ⟨17,3⟩
  | 13 => ⟨-23,11⟩
  | 14 => ⟨1,-45⟩
  | 15 => ⟨-1,0⟩
  | 16 => ⟨1,-1⟩
  | 17 => ⟨1,3⟩
  | 18 => ⟨-7,-5⟩
  | 19 => ⟨17,3⟩
  | 20 => ⟨-23,11⟩
  | 21 => ⟨-1,0⟩
  | 22 => ⟨1,-1⟩
  | 23 => ⟨1,3⟩
  | 24 => ⟨-7,-5⟩
  | 25 => ⟨17,3⟩
  | 26 => ⟨-1,0⟩
  | 27 => ⟨1,-1⟩
  | 28 => ⟨1,3⟩
  | 29 => ⟨-7,-5⟩
  | 30 => ⟨-1,0⟩
  | 31 => ⟨1,-1⟩
  | 32 => ⟨1,3⟩
  | 33 => ⟨-1,0⟩
  | 34 => ⟨1,-1⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow21 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨1,-1⟩
  | 2 => ⟨-1,-3⟩
  | 3 => ⟨-7,-5⟩
  | 4 => ⟨-17,-3⟩
  | 5 => ⟨-23,11⟩
  | 6 => ⟨-1,45⟩
  | 7 => ⟨89,91⟩
  | 8 => ⟨1,0⟩
  | 9 => ⟨1,-1⟩
  | 10 => ⟨-1,-3⟩
  | 11 => ⟨-7,-5⟩
  | 12 => ⟨-17,-3⟩
  | 13 => ⟨-23,11⟩
  | 14 => ⟨-1,45⟩
  | 15 => ⟨1,0⟩
  | 16 => ⟨1,-1⟩
  | 17 => ⟨-1,-3⟩
  | 18 => ⟨-7,-5⟩
  | 19 => ⟨-17,-3⟩
  | 20 => ⟨-23,11⟩
  | 21 => ⟨1,0⟩
  | 22 => ⟨1,-1⟩
  | 23 => ⟨-1,-3⟩
  | 24 => ⟨-7,-5⟩
  | 25 => ⟨-17,-3⟩
  | 26 => ⟨1,0⟩
  | 27 => ⟨1,-1⟩
  | 28 => ⟨-1,-3⟩
  | 29 => ⟨-7,-5⟩
  | 30 => ⟨1,0⟩
  | 31 => ⟨1,-1⟩
  | 32 => ⟨-1,-3⟩
  | 33 => ⟨1,0⟩
  | 34 => ⟨1,-1⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow22 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨-1,1⟩
  | 2 => ⟨1,3⟩
  | 3 => ⟨7,5⟩
  | 4 => ⟨17,3⟩
  | 5 => ⟨23,-11⟩
  | 6 => ⟨1,-45⟩
  | 7 => ⟨-89,-91⟩
  | 8 => ⟨1,0⟩
  | 9 => ⟨1,-1⟩
  | 10 => ⟨-1,-3⟩
  | 11 => ⟨-7,-5⟩
  | 12 => ⟨-17,-3⟩
  | 13 => ⟨-23,11⟩
  | 14 => ⟨-1,45⟩
  | 15 => ⟨-1,0⟩
  | 16 => ⟨-1,1⟩
  | 17 => ⟨1,3⟩
  | 18 => ⟨7,5⟩
  | 19 => ⟨17,3⟩
  | 20 => ⟨23,-11⟩
  | 21 => ⟨1,0⟩
  | 22 => ⟨1,-1⟩
  | 23 => ⟨-1,-3⟩
  | 24 => ⟨-7,-5⟩
  | 25 => ⟨-17,-3⟩
  | 26 => ⟨-1,0⟩
  | 27 => ⟨-1,1⟩
  | 28 => ⟨1,3⟩
  | 29 => ⟨7,5⟩
  | 30 => ⟨1,0⟩
  | 31 => ⟨1,-1⟩
  | 32 => ⟨-1,-3⟩
  | 33 => ⟨-1,0⟩
  | 34 => ⟨-1,1⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow23 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨-1,1⟩
  | 2 => ⟨-1,-3⟩
  | 3 => ⟨7,5⟩
  | 4 => ⟨-17,-3⟩
  | 5 => ⟨23,-11⟩
  | 6 => ⟨-1,45⟩
  | 7 => ⟨-89,-91⟩
  | 8 => ⟨-1,0⟩
  | 9 => ⟨1,-1⟩
  | 10 => ⟨1,3⟩
  | 11 => ⟨-7,-5⟩
  | 12 => ⟨17,3⟩
  | 13 => ⟨-23,11⟩
  | 14 => ⟨1,-45⟩
  | 15 => ⟨1,0⟩
  | 16 => ⟨-1,1⟩
  | 17 => ⟨-1,-3⟩
  | 18 => ⟨7,5⟩
  | 19 => ⟨-17,-3⟩
  | 20 => ⟨23,-11⟩
  | 21 => ⟨-1,0⟩
  | 22 => ⟨1,-1⟩
  | 23 => ⟨1,3⟩
  | 24 => ⟨-7,-5⟩
  | 25 => ⟨17,3⟩
  | 26 => ⟨1,0⟩
  | 27 => ⟨-1,1⟩
  | 28 => ⟨-1,-3⟩
  | 29 => ⟨7,5⟩
  | 30 => ⟨-1,0⟩
  | 31 => ⟨1,-1⟩
  | 32 => ⟨1,3⟩
  | 33 => ⟨1,0⟩
  | 34 => ⟨-1,1⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow24 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨1,0⟩
  | 2 => ⟨1,0⟩
  | 3 => ⟨1,0⟩
  | 4 => ⟨1,0⟩
  | 5 => ⟨1,0⟩
  | 6 => ⟨1,0⟩
  | 7 => ⟨1,0⟩
  | 8 => ⟨-1,1⟩
  | 9 => ⟨-1,1⟩
  | 10 => ⟨-1,1⟩
  | 11 => ⟨-1,1⟩
  | 12 => ⟨-1,1⟩
  | 13 => ⟨-1,1⟩
  | 14 => ⟨-1,1⟩
  | 15 => ⟨-1,-3⟩
  | 16 => ⟨-1,-3⟩
  | 17 => ⟨-1,-3⟩
  | 18 => ⟨-1,-3⟩
  | 19 => ⟨-1,-3⟩
  | 20 => ⟨-1,-3⟩
  | 21 => ⟨7,5⟩
  | 22 => ⟨7,5⟩
  | 23 => ⟨7,5⟩
  | 24 => ⟨7,5⟩
  | 25 => ⟨7,5⟩
  | 26 => ⟨-17,-3⟩
  | 27 => ⟨-17,-3⟩
  | 28 => ⟨-17,-3⟩
  | 29 => ⟨-17,-3⟩
  | 30 => ⟨23,-11⟩
  | 31 => ⟨23,-11⟩
  | 32 => ⟨23,-11⟩
  | 33 => ⟨-1,45⟩
  | 34 => ⟨-1,45⟩
  | 35 => ⟨-89,-91⟩
  | _ => zeroQ

def entriesRow25 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨-1,0⟩
  | 2 => ⟨-1,0⟩
  | 3 => ⟨-1,0⟩
  | 4 => ⟨-1,0⟩
  | 5 => ⟨-1,0⟩
  | 6 => ⟨-1,0⟩
  | 7 => ⟨-1,0⟩
  | 8 => ⟨-1,1⟩
  | 9 => ⟨-1,1⟩
  | 10 => ⟨-1,1⟩
  | 11 => ⟨-1,1⟩
  | 12 => ⟨-1,1⟩
  | 13 => ⟨-1,1⟩
  | 14 => ⟨-1,1⟩
  | 15 => ⟨1,3⟩
  | 16 => ⟨1,3⟩
  | 17 => ⟨1,3⟩
  | 18 => ⟨1,3⟩
  | 19 => ⟨1,3⟩
  | 20 => ⟨1,3⟩
  | 21 => ⟨7,5⟩
  | 22 => ⟨7,5⟩
  | 23 => ⟨7,5⟩
  | 24 => ⟨7,5⟩
  | 25 => ⟨7,5⟩
  | 26 => ⟨17,3⟩
  | 27 => ⟨17,3⟩
  | 28 => ⟨17,3⟩
  | 29 => ⟨17,3⟩
  | 30 => ⟨23,-11⟩
  | 31 => ⟨23,-11⟩
  | 32 => ⟨23,-11⟩
  | 33 => ⟨1,-45⟩
  | 34 => ⟨1,-45⟩
  | 35 => ⟨-89,-91⟩
  | _ => zeroQ

def entriesRow26 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨-1,0⟩
  | 2 => ⟨1,0⟩
  | 3 => ⟨-1,0⟩
  | 4 => ⟨1,0⟩
  | 5 => ⟨-1,0⟩
  | 6 => ⟨1,0⟩
  | 7 => ⟨-1,0⟩
  | 8 => ⟨1,-1⟩
  | 9 => ⟨-1,1⟩
  | 10 => ⟨1,-1⟩
  | 11 => ⟨-1,1⟩
  | 12 => ⟨1,-1⟩
  | 13 => ⟨-1,1⟩
  | 14 => ⟨1,-1⟩
  | 15 => ⟨-1,-3⟩
  | 16 => ⟨1,3⟩
  | 17 => ⟨-1,-3⟩
  | 18 => ⟨1,3⟩
  | 19 => ⟨-1,-3⟩
  | 20 => ⟨1,3⟩
  | 21 => ⟨-7,-5⟩
  | 22 => ⟨7,5⟩
  | 23 => ⟨-7,-5⟩
  | 24 => ⟨7,5⟩
  | 25 => ⟨-7,-5⟩
  | 26 => ⟨-17,-3⟩
  | 27 => ⟨17,3⟩
  | 28 => ⟨-17,-3⟩
  | 29 => ⟨17,3⟩
  | 30 => ⟨-23,11⟩
  | 31 => ⟨23,-11⟩
  | 32 => ⟨-23,11⟩
  | 33 => ⟨-1,45⟩
  | 34 => ⟨1,-45⟩
  | 35 => ⟨89,91⟩
  | _ => zeroQ

def entriesRow27 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨1,0⟩
  | 2 => ⟨-1,0⟩
  | 3 => ⟨1,0⟩
  | 4 => ⟨-1,0⟩
  | 5 => ⟨1,0⟩
  | 6 => ⟨-1,0⟩
  | 7 => ⟨1,0⟩
  | 8 => ⟨1,-1⟩
  | 9 => ⟨-1,1⟩
  | 10 => ⟨1,-1⟩
  | 11 => ⟨-1,1⟩
  | 12 => ⟨1,-1⟩
  | 13 => ⟨-1,1⟩
  | 14 => ⟨1,-1⟩
  | 15 => ⟨1,3⟩
  | 16 => ⟨-1,-3⟩
  | 17 => ⟨1,3⟩
  | 18 => ⟨-1,-3⟩
  | 19 => ⟨1,3⟩
  | 20 => ⟨-1,-3⟩
  | 21 => ⟨-7,-5⟩
  | 22 => ⟨7,5⟩
  | 23 => ⟨-7,-5⟩
  | 24 => ⟨7,5⟩
  | 25 => ⟨-7,-5⟩
  | 26 => ⟨17,3⟩
  | 27 => ⟨-17,-3⟩
  | 28 => ⟨17,3⟩
  | 29 => ⟨-17,-3⟩
  | 30 => ⟨-23,11⟩
  | 31 => ⟨23,-11⟩
  | 32 => ⟨-23,11⟩
  | 33 => ⟨1,-45⟩
  | 34 => ⟨-1,45⟩
  | 35 => ⟨89,91⟩
  | _ => zeroQ

def entriesRow28 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow29 (j : Col) : Q2 := match j.val with
  | 7 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow30 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨1,0⟩
  | 2 => ⟨1,0⟩
  | 3 => ⟨1,0⟩
  | 4 => ⟨1,0⟩
  | 5 => ⟨1,0⟩
  | 6 => ⟨1,0⟩
  | 7 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow31 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨-1,0⟩
  | 2 => ⟨1,0⟩
  | 3 => ⟨-1,0⟩
  | 4 => ⟨1,0⟩
  | 5 => ⟨-1,0⟩
  | 6 => ⟨1,0⟩
  | 7 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow32 (j : Col) : Q2 := match j.val with
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow33 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 8 => ⟨-1,0⟩
  | 15 => ⟨-1,0⟩
  | 21 => ⟨-1,0⟩
  | 26 => ⟨-1,0⟩
  | 30 => ⟨-1,0⟩
  | 33 => ⟨-1,0⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow34 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 8 => ⟨1,0⟩
  | 15 => ⟨-1,0⟩
  | 21 => ⟨1,0⟩
  | 26 => ⟨-1,0⟩
  | 30 => ⟨1,0⟩
  | 33 => ⟨-1,0⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow35 (j : Col) : Q2 := match j.val with
  | 7 => ⟨1,0⟩
  | 14 => ⟨1,0⟩
  | 20 => ⟨1,0⟩
  | 25 => ⟨1,0⟩
  | 29 => ⟨1,0⟩
  | 32 => ⟨1,0⟩
  | 34 => ⟨1,0⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow36 (j : Col) : Q2 := match j.val with
  | 7 => ⟨1,0⟩
  | 14 => ⟨-1,0⟩
  | 20 => ⟨1,0⟩
  | 25 => ⟨-1,0⟩
  | 29 => ⟨1,0⟩
  | 32 => ⟨-1,0⟩
  | 34 => ⟨1,0⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow37 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-3,7⟩
  | 1 => ⟨7,5⟩
  | 2 => ⟨5,-1⟩
  | 3 => ⟨-1,-3⟩
  | 4 => ⟨-3,-1⟩
  | 5 => ⟨-1,1⟩
  | 6 => ⟨1,1⟩
  | 7 => ⟨1,0⟩
  | 8 => ⟨7,5⟩
  | 9 => ⟨5,-1⟩
  | 10 => ⟨-1,-3⟩
  | 11 => ⟨-3,-1⟩
  | 12 => ⟨-1,1⟩
  | 13 => ⟨1,1⟩
  | 14 => ⟨1,0⟩
  | 15 => ⟨5,-1⟩
  | 16 => ⟨-1,-3⟩
  | 17 => ⟨-3,-1⟩
  | 18 => ⟨-1,1⟩
  | 19 => ⟨1,1⟩
  | 20 => ⟨1,0⟩
  | 21 => ⟨-1,-3⟩
  | 22 => ⟨-3,-1⟩
  | 23 => ⟨-1,1⟩
  | 24 => ⟨1,1⟩
  | 25 => ⟨1,0⟩
  | 26 => ⟨-3,-1⟩
  | 27 => ⟨-1,1⟩
  | 28 => ⟨1,1⟩
  | 29 => ⟨1,0⟩
  | 30 => ⟨-1,1⟩
  | 31 => ⟨1,1⟩
  | 32 => ⟨1,0⟩
  | 33 => ⟨1,1⟩
  | 34 => ⟨1,0⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow38 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-3,7⟩
  | 1 => ⟨-7,-5⟩
  | 2 => ⟨5,-1⟩
  | 3 => ⟨1,3⟩
  | 4 => ⟨-3,-1⟩
  | 5 => ⟨1,-1⟩
  | 6 => ⟨1,1⟩
  | 7 => ⟨-1,0⟩
  | 8 => ⟨-7,-5⟩
  | 9 => ⟨5,-1⟩
  | 10 => ⟨1,3⟩
  | 11 => ⟨-3,-1⟩
  | 12 => ⟨1,-1⟩
  | 13 => ⟨1,1⟩
  | 14 => ⟨-1,0⟩
  | 15 => ⟨5,-1⟩
  | 16 => ⟨1,3⟩
  | 17 => ⟨-3,-1⟩
  | 18 => ⟨1,-1⟩
  | 19 => ⟨1,1⟩
  | 20 => ⟨-1,0⟩
  | 21 => ⟨1,3⟩
  | 22 => ⟨-3,-1⟩
  | 23 => ⟨1,-1⟩
  | 24 => ⟨1,1⟩
  | 25 => ⟨-1,0⟩
  | 26 => ⟨-3,-1⟩
  | 27 => ⟨1,-1⟩
  | 28 => ⟨1,1⟩
  | 29 => ⟨-1,0⟩
  | 30 => ⟨1,-1⟩
  | 31 => ⟨1,1⟩
  | 32 => ⟨-1,0⟩
  | 33 => ⟨1,1⟩
  | 34 => ⟨-1,0⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow39 (j : Col) : Q2 := match j.val with
  | 0 => ⟨3,-7⟩
  | 1 => ⟨7,5⟩
  | 2 => ⟨-5,1⟩
  | 3 => ⟨-1,-3⟩
  | 4 => ⟨3,1⟩
  | 5 => ⟨-1,1⟩
  | 6 => ⟨-1,-1⟩
  | 7 => ⟨1,0⟩
  | 8 => ⟨-7,-5⟩
  | 9 => ⟨5,-1⟩
  | 10 => ⟨1,3⟩
  | 11 => ⟨-3,-1⟩
  | 12 => ⟨1,-1⟩
  | 13 => ⟨1,1⟩
  | 14 => ⟨-1,0⟩
  | 15 => ⟨-5,1⟩
  | 16 => ⟨-1,-3⟩
  | 17 => ⟨3,1⟩
  | 18 => ⟨-1,1⟩
  | 19 => ⟨-1,-1⟩
  | 20 => ⟨1,0⟩
  | 21 => ⟨1,3⟩
  | 22 => ⟨-3,-1⟩
  | 23 => ⟨1,-1⟩
  | 24 => ⟨1,1⟩
  | 25 => ⟨-1,0⟩
  | 26 => ⟨3,1⟩
  | 27 => ⟨-1,1⟩
  | 28 => ⟨-1,-1⟩
  | 29 => ⟨1,0⟩
  | 30 => ⟨1,-1⟩
  | 31 => ⟨1,1⟩
  | 32 => ⟨-1,0⟩
  | 33 => ⟨-1,-1⟩
  | 34 => ⟨1,0⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow40 (j : Col) : Q2 := match j.val with
  | 0 => ⟨3,-7⟩
  | 1 => ⟨-7,-5⟩
  | 2 => ⟨-5,1⟩
  | 3 => ⟨1,3⟩
  | 4 => ⟨3,1⟩
  | 5 => ⟨1,-1⟩
  | 6 => ⟨-1,-1⟩
  | 7 => ⟨-1,0⟩
  | 8 => ⟨7,5⟩
  | 9 => ⟨5,-1⟩
  | 10 => ⟨-1,-3⟩
  | 11 => ⟨-3,-1⟩
  | 12 => ⟨-1,1⟩
  | 13 => ⟨1,1⟩
  | 14 => ⟨1,0⟩
  | 15 => ⟨-5,1⟩
  | 16 => ⟨1,3⟩
  | 17 => ⟨3,1⟩
  | 18 => ⟨1,-1⟩
  | 19 => ⟨-1,-1⟩
  | 20 => ⟨-1,0⟩
  | 21 => ⟨-1,-3⟩
  | 22 => ⟨-3,-1⟩
  | 23 => ⟨-1,1⟩
  | 24 => ⟨1,1⟩
  | 25 => ⟨1,0⟩
  | 26 => ⟨3,1⟩
  | 27 => ⟨1,-1⟩
  | 28 => ⟨-1,-1⟩
  | 29 => ⟨-1,0⟩
  | 30 => ⟨-1,1⟩
  | 31 => ⟨1,1⟩
  | 32 => ⟨1,0⟩
  | 33 => ⟨-1,-1⟩
  | 34 => ⟨-1,0⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow41 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨-1,-1⟩
  | 2 => ⟨1,-1⟩
  | 3 => ⟨3,1⟩
  | 4 => ⟨1,3⟩
  | 5 => ⟨-5,1⟩
  | 6 => ⟨-7,-5⟩
  | 7 => ⟨3,-7⟩
  | 8 => ⟨-1,0⟩
  | 9 => ⟨-1,-1⟩
  | 10 => ⟨1,-1⟩
  | 11 => ⟨3,1⟩
  | 12 => ⟨1,3⟩
  | 13 => ⟨-5,1⟩
  | 14 => ⟨-7,-5⟩
  | 15 => ⟨-1,0⟩
  | 16 => ⟨-1,-1⟩
  | 17 => ⟨1,-1⟩
  | 18 => ⟨3,1⟩
  | 19 => ⟨1,3⟩
  | 20 => ⟨-5,1⟩
  | 21 => ⟨-1,0⟩
  | 22 => ⟨-1,-1⟩
  | 23 => ⟨1,-1⟩
  | 24 => ⟨3,1⟩
  | 25 => ⟨1,3⟩
  | 26 => ⟨-1,0⟩
  | 27 => ⟨-1,-1⟩
  | 28 => ⟨1,-1⟩
  | 29 => ⟨3,1⟩
  | 30 => ⟨-1,0⟩
  | 31 => ⟨-1,-1⟩
  | 32 => ⟨1,-1⟩
  | 33 => ⟨-1,0⟩
  | 34 => ⟨-1,-1⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow42 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨-1,-1⟩
  | 2 => ⟨-1,1⟩
  | 3 => ⟨3,1⟩
  | 4 => ⟨-1,-3⟩
  | 5 => ⟨-5,1⟩
  | 6 => ⟨7,5⟩
  | 7 => ⟨3,-7⟩
  | 8 => ⟨1,0⟩
  | 9 => ⟨-1,-1⟩
  | 10 => ⟨-1,1⟩
  | 11 => ⟨3,1⟩
  | 12 => ⟨-1,-3⟩
  | 13 => ⟨-5,1⟩
  | 14 => ⟨7,5⟩
  | 15 => ⟨1,0⟩
  | 16 => ⟨-1,-1⟩
  | 17 => ⟨-1,1⟩
  | 18 => ⟨3,1⟩
  | 19 => ⟨-1,-3⟩
  | 20 => ⟨-5,1⟩
  | 21 => ⟨1,0⟩
  | 22 => ⟨-1,-1⟩
  | 23 => ⟨-1,1⟩
  | 24 => ⟨3,1⟩
  | 25 => ⟨-1,-3⟩
  | 26 => ⟨1,0⟩
  | 27 => ⟨-1,-1⟩
  | 28 => ⟨-1,1⟩
  | 29 => ⟨3,1⟩
  | 30 => ⟨1,0⟩
  | 31 => ⟨-1,-1⟩
  | 32 => ⟨-1,1⟩
  | 33 => ⟨1,0⟩
  | 34 => ⟨-1,-1⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow43 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-1,0⟩
  | 1 => ⟨1,1⟩
  | 2 => ⟨1,-1⟩
  | 3 => ⟨-3,-1⟩
  | 4 => ⟨1,3⟩
  | 5 => ⟨5,-1⟩
  | 6 => ⟨-7,-5⟩
  | 7 => ⟨-3,7⟩
  | 8 => ⟨1,0⟩
  | 9 => ⟨-1,-1⟩
  | 10 => ⟨-1,1⟩
  | 11 => ⟨3,1⟩
  | 12 => ⟨-1,-3⟩
  | 13 => ⟨-5,1⟩
  | 14 => ⟨7,5⟩
  | 15 => ⟨-1,0⟩
  | 16 => ⟨1,1⟩
  | 17 => ⟨1,-1⟩
  | 18 => ⟨-3,-1⟩
  | 19 => ⟨1,3⟩
  | 20 => ⟨5,-1⟩
  | 21 => ⟨1,0⟩
  | 22 => ⟨-1,-1⟩
  | 23 => ⟨-1,1⟩
  | 24 => ⟨3,1⟩
  | 25 => ⟨-1,-3⟩
  | 26 => ⟨-1,0⟩
  | 27 => ⟨1,1⟩
  | 28 => ⟨1,-1⟩
  | 29 => ⟨-3,-1⟩
  | 30 => ⟨1,0⟩
  | 31 => ⟨-1,-1⟩
  | 32 => ⟨-1,1⟩
  | 33 => ⟨-1,0⟩
  | 34 => ⟨1,1⟩
  | 35 => ⟨1,0⟩
  | _ => zeroQ

def entriesRow44 (j : Col) : Q2 := match j.val with
  | 0 => ⟨1,0⟩
  | 1 => ⟨1,1⟩
  | 2 => ⟨-1,1⟩
  | 3 => ⟨-3,-1⟩
  | 4 => ⟨-1,-3⟩
  | 5 => ⟨5,-1⟩
  | 6 => ⟨7,5⟩
  | 7 => ⟨-3,7⟩
  | 8 => ⟨-1,0⟩
  | 9 => ⟨-1,-1⟩
  | 10 => ⟨1,-1⟩
  | 11 => ⟨3,1⟩
  | 12 => ⟨1,3⟩
  | 13 => ⟨-5,1⟩
  | 14 => ⟨-7,-5⟩
  | 15 => ⟨1,0⟩
  | 16 => ⟨1,1⟩
  | 17 => ⟨-1,1⟩
  | 18 => ⟨-3,-1⟩
  | 19 => ⟨-1,-3⟩
  | 20 => ⟨5,-1⟩
  | 21 => ⟨-1,0⟩
  | 22 => ⟨-1,-1⟩
  | 23 => ⟨1,-1⟩
  | 24 => ⟨3,1⟩
  | 25 => ⟨1,3⟩
  | 26 => ⟨1,0⟩
  | 27 => ⟨1,1⟩
  | 28 => ⟨-1,1⟩
  | 29 => ⟨-3,-1⟩
  | 30 => ⟨-1,0⟩
  | 31 => ⟨-1,-1⟩
  | 32 => ⟨1,-1⟩
  | 33 => ⟨1,0⟩
  | 34 => ⟨1,1⟩
  | 35 => ⟨-1,0⟩
  | _ => zeroQ

def entriesRow45 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-10,-7⟩
  | 1 => ⟨-10,-7⟩
  | 2 => ⟨-10,-7⟩
  | 3 => ⟨-10,-7⟩
  | 4 => ⟨-10,-7⟩
  | 5 => ⟨-10,-7⟩
  | 6 => ⟨-10,-7⟩
  | 7 => ⟨-10,-7⟩
  | 8 => ⟨-4,10⟩
  | 9 => ⟨-4,10⟩
  | 10 => ⟨-4,10⟩
  | 11 => ⟨-4,10⟩
  | 12 => ⟨-4,10⟩
  | 13 => ⟨-4,10⟩
  | 14 => ⟨-4,10⟩
  | 15 => ⟨24,4⟩
  | 16 => ⟨24,4⟩
  | 17 => ⟨24,4⟩
  | 18 => ⟨24,4⟩
  | 19 => ⟨24,4⟩
  | 20 => ⟨24,4⟩
  | 21 => ⟨-16,-24⟩
  | 22 => ⟨-16,-24⟩
  | 23 => ⟨-16,-24⟩
  | 24 => ⟨-16,-24⟩
  | 25 => ⟨-16,-24⟩
  | 26 => ⟨-32,16⟩
  | 27 => ⟨-32,16⟩
  | 28 => ⟨-32,16⟩
  | 29 => ⟨-32,16⟩
  | 30 => ⟨64,32⟩
  | 31 => ⟨64,32⟩
  | 32 => ⟨64,32⟩
  | 33 => ⟨0,-64⟩
  | 34 => ⟨0,-64⟩
  | 35 => ⟨-128,0⟩
  | _ => zeroQ

def entriesRow46 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-10,-7⟩
  | 1 => ⟨-10,-7⟩
  | 2 => ⟨-10,-7⟩
  | 3 => ⟨-10,-7⟩
  | 4 => ⟨-10,-7⟩
  | 5 => ⟨-10,-7⟩
  | 6 => ⟨-10,-7⟩
  | 7 => ⟨-10,-7⟩
  | 8 => ⟨4,-10⟩
  | 9 => ⟨4,-10⟩
  | 10 => ⟨4,-10⟩
  | 11 => ⟨4,-10⟩
  | 12 => ⟨4,-10⟩
  | 13 => ⟨4,-10⟩
  | 14 => ⟨4,-10⟩
  | 15 => ⟨24,4⟩
  | 16 => ⟨24,4⟩
  | 17 => ⟨24,4⟩
  | 18 => ⟨24,4⟩
  | 19 => ⟨24,4⟩
  | 20 => ⟨24,4⟩
  | 21 => ⟨16,24⟩
  | 22 => ⟨16,24⟩
  | 23 => ⟨16,24⟩
  | 24 => ⟨16,24⟩
  | 25 => ⟨16,24⟩
  | 26 => ⟨-32,16⟩
  | 27 => ⟨-32,16⟩
  | 28 => ⟨-32,16⟩
  | 29 => ⟨-32,16⟩
  | 30 => ⟨-64,-32⟩
  | 31 => ⟨-64,-32⟩
  | 32 => ⟨-64,-32⟩
  | 33 => ⟨0,-64⟩
  | 34 => ⟨0,-64⟩
  | 35 => ⟨128,0⟩
  | _ => zeroQ

def entriesRow47 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-10,-7⟩
  | 1 => ⟨10,7⟩
  | 2 => ⟨-10,-7⟩
  | 3 => ⟨10,7⟩
  | 4 => ⟨-10,-7⟩
  | 5 => ⟨10,7⟩
  | 6 => ⟨-10,-7⟩
  | 7 => ⟨10,7⟩
  | 8 => ⟨4,-10⟩
  | 9 => ⟨-4,10⟩
  | 10 => ⟨4,-10⟩
  | 11 => ⟨-4,10⟩
  | 12 => ⟨4,-10⟩
  | 13 => ⟨-4,10⟩
  | 14 => ⟨4,-10⟩
  | 15 => ⟨24,4⟩
  | 16 => ⟨-24,-4⟩
  | 17 => ⟨24,4⟩
  | 18 => ⟨-24,-4⟩
  | 19 => ⟨24,4⟩
  | 20 => ⟨-24,-4⟩
  | 21 => ⟨16,24⟩
  | 22 => ⟨-16,-24⟩
  | 23 => ⟨16,24⟩
  | 24 => ⟨-16,-24⟩
  | 25 => ⟨16,24⟩
  | 26 => ⟨-32,16⟩
  | 27 => ⟨32,-16⟩
  | 28 => ⟨-32,16⟩
  | 29 => ⟨32,-16⟩
  | 30 => ⟨-64,-32⟩
  | 31 => ⟨64,32⟩
  | 32 => ⟨-64,-32⟩
  | 33 => ⟨0,-64⟩
  | 34 => ⟨0,64⟩
  | 35 => ⟨128,0⟩
  | _ => zeroQ

def entriesRow48 (j : Col) : Q2 := match j.val with
  | 0 => ⟨-10,-7⟩
  | 1 => ⟨10,7⟩
  | 2 => ⟨-10,-7⟩
  | 3 => ⟨10,7⟩
  | 4 => ⟨-10,-7⟩
  | 5 => ⟨10,7⟩
  | 6 => ⟨-10,-7⟩
  | 7 => ⟨10,7⟩
  | 8 => ⟨-4,10⟩
  | 9 => ⟨4,-10⟩
  | 10 => ⟨-4,10⟩
  | 11 => ⟨4,-10⟩
  | 12 => ⟨-4,10⟩
  | 13 => ⟨4,-10⟩
  | 14 => ⟨-4,10⟩
  | 15 => ⟨24,4⟩
  | 16 => ⟨-24,-4⟩
  | 17 => ⟨24,4⟩
  | 18 => ⟨-24,-4⟩
  | 19 => ⟨24,4⟩
  | 20 => ⟨-24,-4⟩
  | 21 => ⟨-16,-24⟩
  | 22 => ⟨16,24⟩
  | 23 => ⟨-16,-24⟩
  | 24 => ⟨16,24⟩
  | 25 => ⟨-16,-24⟩
  | 26 => ⟨-32,16⟩
  | 27 => ⟨32,-16⟩
  | 28 => ⟨-32,16⟩
  | 29 => ⟨32,-16⟩
  | 30 => ⟨64,32⟩
  | 31 => ⟨-64,-32⟩
  | 32 => ⟨64,32⟩
  | 33 => ⟨0,-64⟩
  | 34 => ⟨0,64⟩
  | 35 => ⟨-128,0⟩
  | _ => zeroQ
def entries (i : BlockLabel) : Col → Q2 := match i.val with
  | 0 => entriesRow0
  | 1 => entriesRow1
  | 2 => entriesRow2
  | 3 => entriesRow3
  | 4 => entriesRow4
  | 5 => entriesRow5
  | 6 => entriesRow6
  | 7 => entriesRow7
  | 8 => entriesRow8
  | 9 => entriesRow9
  | 10 => entriesRow10
  | 11 => entriesRow11
  | 12 => entriesRow12
  | 13 => entriesRow13
  | 14 => entriesRow14
  | 15 => entriesRow15
  | 16 => entriesRow16
  | 17 => entriesRow17
  | 18 => entriesRow18
  | 19 => entriesRow19
  | 20 => entriesRow20
  | 21 => entriesRow21
  | 22 => entriesRow22
  | 23 => entriesRow23
  | 24 => entriesRow24
  | 25 => entriesRow25
  | 26 => entriesRow26
  | 27 => entriesRow27
  | 28 => entriesRow28
  | 29 => entriesRow29
  | 30 => entriesRow30
  | 31 => entriesRow31
  | 32 => entriesRow32
  | 33 => entriesRow33
  | 34 => entriesRow34
  | 35 => entriesRow35
  | 36 => entriesRow36
  | 37 => entriesRow37
  | 38 => entriesRow38
  | 39 => entriesRow39
  | 40 => entriesRow40
  | 41 => entriesRow41
  | 42 => entriesRow42
  | 43 => entriesRow43
  | 44 => entriesRow44
  | 45 => entriesRow45
  | 46 => entriesRow46
  | 47 => entriesRow47
  | _ => entriesRow48
def weightsRow0 (j : BlockLabel) : Q2 := match j.val with
  | 28 => ⟨1,0⟩
  | _ => zeroQ

def weightsRow1 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨16,24⟩
  | 1 => ⟨-44,-18⟩
  | 2 => ⟨-16,8⟩
  | 3 => ⟨4,22⟩
  | 4 => ⟨14,-3⟩
  | 5 => ⟨14,-3⟩
  | 6 => ⟨10,7⟩
  | 7 => ⟨-10,-7⟩
  | 12 => ⟨1,19⟩
  | 13 => ⟨1,19⟩
  | 14 => ⟨-3,-1⟩
  | 15 => ⟨-3,-1⟩
  | 16 => ⟨-1,-19⟩
  | 17 => ⟨-1,-19⟩
  | 18 => ⟨3,1⟩
  | 19 => ⟨3,1⟩
  | 20 => ⟨-1,-1⟩
  | 21 => ⟨1,1⟩
  | 22 => ⟨-1,-1⟩
  | 23 => ⟨1,1⟩
  | 24 => ⟨1,1⟩
  | 25 => ⟨-1,-1⟩
  | 26 => ⟨1,1⟩
  | 27 => ⟨-1,-1⟩
  | 28 => ⟨0,-768⟩
  | 29 => ⟨768,0⟩
  | 30 => ⟨168,-36⟩
  | 33 => ⟨-84,18⟩
  | 34 => ⟨-84,18⟩
  | _ => zeroQ

def weightsRow2 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-28,6⟩
  | 1 => ⟨-28,6⟩
  | 2 => ⟨28,10⟩
  | 3 => ⟨-28,-10⟩
  | 4 => ⟨-14,3⟩
  | 5 => ⟨-14,3⟩
  | 6 => ⟨-10,-7⟩
  | 7 => ⟨10,7⟩
  | 12 => ⟨-1,-19⟩
  | 13 => ⟨-1,-19⟩
  | 14 => ⟨3,1⟩
  | 15 => ⟨3,1⟩
  | 16 => ⟨1,19⟩
  | 17 => ⟨1,19⟩
  | 18 => ⟨-3,-1⟩
  | 19 => ⟨-3,-1⟩
  | 20 => ⟨1,1⟩
  | 21 => ⟨-1,-1⟩
  | 22 => ⟨1,1⟩
  | 23 => ⟨-1,-1⟩
  | 24 => ⟨-1,-1⟩
  | 25 => ⟨1,1⟩
  | 26 => ⟨-1,-1⟩
  | 27 => ⟨1,1⟩
  | 28 => ⟨960,1344⟩
  | 33 => ⟨84,-18⟩
  | 34 => ⟨84,-18⟩
  | _ => zeroQ

def weightsRow3 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-64,-32⟩
  | 1 => ⟨-32,16⟩
  | 2 => ⟨-64,-32⟩
  | 3 => ⟨-32,16⟩
  | 4 => ⟨48,8⟩
  | 5 => ⟨48,8⟩
  | 6 => ⟨16,24⟩
  | 7 => ⟨-16,-24⟩
  | 12 => ⟨-35,39⟩
  | 13 => ⟨-35,39⟩
  | 14 => ⟨-7,-5⟩
  | 15 => ⟨-7,-5⟩
  | 16 => ⟨35,-39⟩
  | 17 => ⟨35,-39⟩
  | 18 => ⟨7,5⟩
  | 19 => ⟨7,5⟩
  | 20 => ⟨-1,-3⟩
  | 21 => ⟨1,3⟩
  | 22 => ⟨-1,-3⟩
  | 23 => ⟨1,3⟩
  | 24 => ⟨1,3⟩
  | 25 => ⟨-1,-3⟩
  | 26 => ⟨1,3⟩
  | 27 => ⟨-1,-3⟩
  | 28 => ⟨1536,-1536⟩
  | 29 => ⟨1280,768⟩
  | 30 => ⟨576,96⟩
  | 33 => ⟨-288,-48⟩
  | 34 => ⟨-288,-48⟩
  | _ => zeroQ

def weightsRow4 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨96,16⟩
  | 1 => ⟨96,16⟩
  | 2 => ⟨32,48⟩
  | 3 => ⟨-32,-48⟩
  | 4 => ⟨-48,-8⟩
  | 5 => ⟨-48,-8⟩
  | 6 => ⟨-16,-24⟩
  | 7 => ⟨16,24⟩
  | 12 => ⟨35,-39⟩
  | 13 => ⟨35,-39⟩
  | 14 => ⟨7,5⟩
  | 15 => ⟨7,5⟩
  | 16 => ⟨-35,39⟩
  | 17 => ⟨-35,39⟩
  | 18 => ⟨-7,-5⟩
  | 19 => ⟨-7,-5⟩
  | 20 => ⟨1,3⟩
  | 21 => ⟨-1,-3⟩
  | 22 => ⟨1,3⟩
  | 23 => ⟨-1,-3⟩
  | 24 => ⟨-1,-3⟩
  | 25 => ⟨1,3⟩
  | 26 => ⟨-1,-3⟩
  | 27 => ⟨1,3⟩
  | 28 => ⟨-2816,768⟩
  | 33 => ⟨288,48⟩
  | 34 => ⟨288,48⟩
  | _ => zeroQ

def weightsRow5 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-32,0⟩
  | 1 => ⟨4,6⟩
  | 2 => ⟨32,-16⟩
  | 3 => ⟨52,-2⟩
  | 4 => ⟨14,-3⟩
  | 5 => ⟨14,-3⟩
  | 6 => ⟨10,7⟩
  | 7 => ⟨-10,-7⟩
  | 12 => ⟨1,19⟩
  | 13 => ⟨1,19⟩
  | 14 => ⟨-3,-1⟩
  | 15 => ⟨-3,-1⟩
  | 16 => ⟨-1,-19⟩
  | 17 => ⟨-1,-19⟩
  | 18 => ⟨3,1⟩
  | 19 => ⟨3,1⟩
  | 20 => ⟨-1,-1⟩
  | 21 => ⟨1,1⟩
  | 22 => ⟨-1,-1⟩
  | 23 => ⟨1,1⟩
  | 24 => ⟨1,1⟩
  | 25 => ⟨-1,-1⟩
  | 26 => ⟨1,1⟩
  | 27 => ⟨-1,-1⟩
  | 28 => ⟨0,-768⟩
  | 29 => ⟨-960,-576⟩
  | 30 => ⟨168,-36⟩
  | 33 => ⟨-84,18⟩
  | 34 => ⟨-84,18⟩
  | _ => zeroQ

def weightsRow6 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨20,-18⟩
  | 1 => ⟨20,-18⟩
  | 2 => ⟨-20,-14⟩
  | 3 => ⟨20,14⟩
  | 4 => ⟨-14,3⟩
  | 5 => ⟨-14,3⟩
  | 6 => ⟨-10,-7⟩
  | 7 => ⟨10,7⟩
  | 12 => ⟨-1,-19⟩
  | 13 => ⟨-1,-19⟩
  | 14 => ⟨3,1⟩
  | 15 => ⟨3,1⟩
  | 16 => ⟨1,19⟩
  | 17 => ⟨1,19⟩
  | 18 => ⟨-3,-1⟩
  | 19 => ⟨-3,-1⟩
  | 20 => ⟨1,1⟩
  | 21 => ⟨-1,-1⟩
  | 22 => ⟨1,1⟩
  | 23 => ⟨-1,-1⟩
  | 24 => ⟨-1,-1⟩
  | 25 => ⟨1,1⟩
  | 26 => ⟨-1,-1⟩
  | 27 => ⟨1,1⟩
  | 28 => ⟨-768,768⟩
  | 33 => ⟨84,-18⟩
  | 34 => ⟨84,-18⟩
  | _ => zeroQ

def weightsRow7 (j : BlockLabel) : Q2 := match j.val with
  | 29 => ⟨-1,0⟩
  | _ => zeroQ

def weightsRow8 (j : BlockLabel) : Q2 := match j.val with
  | 4 => ⟨-10,-7⟩
  | 5 => ⟨10,7⟩
  | 6 => ⟨2,-5⟩
  | 7 => ⟨2,-5⟩
  | 32 => ⟨-256,0⟩
  | 33 => ⟨-28,6⟩
  | 34 => ⟨28,-6⟩
  | _ => zeroQ

def weightsRow9 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨30,-11⟩
  | 1 => ⟨18,19⟩
  | 2 => ⟨2,3⟩
  | 3 => ⟨34,3⟩
  | 4 => ⟨-30,11⟩
  | 5 => ⟨-18,-19⟩
  | 6 => ⟨-2,-3⟩
  | 7 => ⟨-34,-3⟩
  | 12 => ⟨49,3⟩
  | 13 => ⟨-2,-6⟩
  | 14 => ⟨5,1⟩
  | 15 => ⟨2,4⟩
  | 16 => ⟨-19,-9⟩
  | 17 => ⟨-19,-9⟩
  | 18 => ⟨1,-1⟩
  | 19 => ⟨1,-1⟩
  | 20 => ⟨-1,0⟩
  | 21 => ⟨1,0⟩
  | 22 => ⟨-1,0⟩
  | 23 => ⟨1,0⟩
  | 24 => ⟨1,0⟩
  | 25 => ⟨-1,0⟩
  | 26 => ⟨1,0⟩
  | 27 => ⟨-1,0⟩
  | 28 => ⟨-1344,-192⟩
  | 29 => ⟨-384,-384⟩
  | 30 => ⟨-120,-84⟩
  | 32 => ⟨384,384⟩
  | 33 => ⟨120,84⟩
  | 35 => ⟨-72,-12⟩
  | 37 => ⟨18,6⟩
  | _ => zeroQ

def weightsRow10 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-48,-8⟩
  | 1 => ⟨-32,-48⟩
  | 2 => ⟨48,8⟩
  | 3 => ⟨32,48⟩
  | 4 => ⟨472,-156⟩
  | 5 => ⟨-392,212⟩
  | 6 => ⟨200,268⟩
  | 7 => ⟨216,228⟩
  | 8 => ⟨-16,-24⟩
  | 9 => ⟨-64,-32⟩
  | 10 => ⟨16,-40⟩
  | 12 => ⟨-157,-103⟩
  | 13 => ⟨9,107⟩
  | 14 => ⟨-49,-3⟩
  | 15 => ⟨45,-9⟩
  | 16 => ⟨9,107⟩
  | 17 => ⟨139,-111⟩
  | 18 => ⟨45,7⟩
  | 19 => ⟨-41,5⟩
  | 20 => ⟨1,3⟩
  | 21 => ⟨3,9⟩
  | 22 => ⟨3,-7⟩
  | 23 => ⟨-7,-5⟩
  | 24 => ⟨-9,5⟩
  | 25 => ⟨-1,-3⟩
  | 26 => ⟨5,-1⟩
  | 27 => ⟨5,-1⟩
  | 28 => ⟨3072,0⟩
  | 29 => ⟨-3072,0⟩
  | 30 => ⟨480,336⟩
  | 32 => ⟨2304,-8448⟩
  | 33 => ⟨144,-1128⟩
  | 34 => ⟨-624,792⟩
  | 35 => ⟨480,336⟩
  | _ => zeroQ

def weightsRow11 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨472,484⟩
  | 1 => ⟨-304,-8⟩
  | 2 => ⟨-472,-484⟩
  | 3 => ⟨304,8⟩
  | 4 => ⟨-424,-476⟩
  | 5 => ⟨352,-240⟩
  | 6 => ⟨296,156⟩
  | 8 => ⟨424,476⟩
  | 9 => ⟨-352,240⟩
  | 10 => ⟨-296,-156⟩
  | 12 => ⟨997,1087⟩
  | 13 => ⟨-483,-409⟩
  | 14 => ⟨33,51⟩
  | 15 => ⟨-103,-5⟩
  | 16 => ⟨-483,-409⟩
  | 17 => ⟨-435,-521⟩
  | 18 => ⟨57,-13⟩
  | 19 => ⟨57,-29⟩
  | 20 => ⟨-33,-51⟩
  | 21 => ⟨103,5⟩
  | 22 => ⟨-57,13⟩
  | 23 => ⟨-57,29⟩
  | 24 => ⟨33,43⟩
  | 25 => ⟨-55,19⟩
  | 26 => ⟨25,-21⟩
  | 27 => ⟨25,-21⟩
  | 28 => ⟨-21504,-16896⟩
  | 29 => ⟨21504,16896⟩
  | 30 => ⟨1488,-2952⟩
  | 32 => ⟨-30720,-7680⟩
  | 33 => ⟨-336,3144⟩
  | 35 => ⟨336,-3144⟩
  | 37 => ⟨-96,96⟩
  | 41 => ⟨96,-96⟩
  | _ => zeroQ

def weightsRow12 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-136,-44⟩
  | 1 => ⟨-48,-136⟩
  | 2 => ⟨136,44⟩
  | 3 => ⟨48,136⟩
  | 4 => ⟨64,32⟩
  | 5 => ⟨120,148⟩
  | 6 => ⟨-160,16⟩
  | 7 => ⟨-72,-76⟩
  | 8 => ⟨-216,28⟩
  | 9 => ⟨32,-208⟩
  | 10 => ⟨88,-92⟩
  | 12 => ⟨-571,-33⟩
  | 13 => ⟨123,-31⟩
  | 14 => ⟨-7,-5⟩
  | 15 => ⟨7,-27⟩
  | 16 => ⟨123,-31⟩
  | 17 => ⟨325,95⟩
  | 18 => ⟨-9,13⟩
  | 19 => ⟨9,19⟩
  | 20 => ⟨23,5⟩
  | 21 => ⟨-23,27⟩
  | 22 => ⟨-7,-13⟩
  | 23 => ⟨7,-19⟩
  | 24 => ⟨-31,-5⟩
  | 25 => ⟨1,-21⟩
  | 26 => ⟨15,13⟩
  | 27 => ⟨15,13⟩
  | 28 => ⟨9216,1536⟩
  | 29 => ⟨-9216,-1536⟩
  | 30 => ⟨1104,1080⟩
  | 32 => ⟨5888,-5376⟩
  | 33 => ⟨-1312,-816⟩
  | 34 => ⟨208,-264⟩
  | 35 => ⟨1104,1080⟩
  | _ => zeroQ

def weightsRow13 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨8,-148⟩
  | 2 => ⟨-264,212⟩
  | 3 => ⟨-416,-176⟩
  | 4 => ⟨-24,124⟩
  | 5 => ⟨-272,-24⟩
  | 6 => ⟨24,-124⟩
  | 7 => ⟨272,24⟩
  | 8 => ⟨264,-212⟩
  | 9 => ⟨416,176⟩
  | 10 => ⟨-8,148⟩
  | 12 => ⟨245,-657⟩
  | 13 => ⟨-103,155⟩
  | 14 => ⟨17,-13⟩
  | 15 => ⟨53,31⟩
  | 16 => ⟨33,179⟩
  | 17 => ⟨-103,155⟩
  | 18 => ⟨-27,-9⟩
  | 19 => ⟨-43,-9⟩
  | 20 => ⟨-49,5⟩
  | 21 => ⟨-77,-63⟩
  | 22 => ⟨27,17⟩
  | 23 => ⟨27,17⟩
  | 24 => ⟨17,-13⟩
  | 25 => ⟨53,31⟩
  | 26 => ⟨-43,-9⟩
  | 27 => ⟨-27,-9⟩
  | 28 => ⟨4608,12288⟩
  | 29 => ⟨9216,-7680⟩
  | 30 => ⟨-2736,-72⟩
  | 32 => ⟨4608,12288⟩
  | 33 => ⟨2352,-504⟩
  | 35 => ⟨-2736,-72⟩
  | 41 => ⟨-144,-48⟩
  | _ => zeroQ

def weightsRow14 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨36,38⟩
  | 1 => ⟨-40,36⟩
  | 2 => ⟨-36,-38⟩
  | 3 => ⟨40,-36⟩
  | 4 => ⟨-16,-24⟩
  | 5 => ⟨20,-50⟩
  | 6 => ⟨64,32⟩
  | 7 => ⟨-12,30⟩
  | 8 => ⟨76,66⟩
  | 9 => ⟨-80,8⟩
  | 10 => ⟨-76,-2⟩
  | 12 => ⟨229,127⟩
  | 13 => ⟨-75,-17⟩
  | 14 => ⟨1,3⟩
  | 15 => ⟨-15,3⟩
  | 16 => ⟨-75,-17⟩
  | 17 => ⟨-79,-93⟩
  | 18 => ⟨9,-1⟩
  | 19 => ⟨5,-5⟩
  | 20 => ⟨-1,-3⟩
  | 21 => ⟨15,-3⟩
  | 22 => ⟨-9,1⟩
  | 23 => ⟨-5,5⟩
  | 24 => ⟨9,7⟩
  | 25 => ⟨-11,3⟩
  | 26 => ⟨1,-5⟩
  | 27 => ⟨1,-5⟩
  | 28 => ⟨-3072,-2304⟩
  | 29 => ⟨3072,2304⟩
  | 30 => ⟨24,-444⟩
  | 32 => ⟨-4608,-768⟩
  | 33 => ⟨144,408⟩
  | 34 => ⟨-168,36⟩
  | 35 => ⟨24,-444⟩
  | _ => zeroQ

def weightsRow15 (j : BlockLabel) : Q2 := match j.val with
  | 4 => ⟨14,-3⟩
  | 5 => ⟨14,-3⟩
  | 6 => ⟨-6,-1⟩
  | 7 => ⟨6,1⟩
  | 28 => ⟨320,192⟩
  | 33 => ⟨-28,6⟩
  | 34 => ⟨-28,6⟩
  | _ => zeroQ

def weightsRow16 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-168,4⟩
  | 1 => ⟨280,-156⟩
  | 2 => ⟨-24,-100⟩
  | 3 => ⟨-232,-156⟩
  | 4 => ⟨-44,78⟩
  | 5 => ⟨-68,74⟩
  | 6 => ⟨-100,-38⟩
  | 7 => ⟨108,18⟩
  | 8 => ⟨8,12⟩
  | 9 => ⟨32,16⟩
  | 10 => ⟨-8,20⟩
  | 12 => ⟨-145,-259⟩
  | 13 => ⟨-132,-76⟩
  | 14 => ⟨-1,-3⟩
  | 15 => ⟨48,0⟩
  | 16 => ⟨171,113⟩
  | 17 => ⟨106,222⟩
  | 18 => ⟨-45,1⟩
  | 19 => ⟨-2,2⟩
  | 20 => ⟨13,3⟩
  | 21 => ⟨-15,-9⟩
  | 22 => ⟨12,8⟩
  | 23 => ⟨-10,-2⟩
  | 24 => ⟨-9,-7⟩
  | 25 => ⟨14,6⟩
  | 26 => ⟨-16,-4⟩
  | 27 => ⟨11,5⟩
  | 28 => ⟨5376,6912⟩
  | 29 => ⟨-384,3456⟩
  | 30 => ⟨-672,912⟩
  | 32 => ⟨768,768⟩
  | 33 => ⟨360,-516⟩
  | 34 => ⟨312,-396⟩
  | 35 => ⟨-48,120⟩
  | _ => zeroQ

def weightsRow17 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-144,-152⟩
  | 1 => ⟨-144,-152⟩
  | 2 => ⟨-112,24⟩
  | 3 => ⟨112,-24⟩
  | 4 => ⟨144,152⟩
  | 5 => ⟨144,152⟩
  | 6 => ⟨112,-24⟩
  | 7 => ⟨-112,24⟩
  | 12 => ⟨101,63⟩
  | 13 => ⟨101,63⟩
  | 14 => ⟨1,-13⟩
  | 15 => ⟨1,-13⟩
  | 16 => ⟨-101,-63⟩
  | 17 => ⟨-101,-63⟩
  | 18 => ⟨-1,13⟩
  | 19 => ⟨-1,13⟩
  | 20 => ⟨-9,-3⟩
  | 21 => ⟨9,3⟩
  | 22 => ⟨-9,-3⟩
  | 23 => ⟨9,3⟩
  | 24 => ⟨9,3⟩
  | 25 => ⟨-9,-3⟩
  | 26 => ⟨9,3⟩
  | 27 => ⟨-9,-3⟩
  | 28 => ⟨6144,6144⟩
  | _ => zeroQ

def weightsRow18 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨88,-92⟩
  | 2 => ⟨168,220⟩
  | 3 => ⟨32,176⟩
  | 4 => ⟨24,68⟩
  | 5 => ⟨-112,24⟩
  | 6 => ⟨-24,-68⟩
  | 7 => ⟨112,-24⟩
  | 8 => ⟨-168,-220⟩
  | 9 => ⟨-32,-176⟩
  | 10 => ⟨-88,92⟩
  | 12 => ⟨-139,-273⟩
  | 13 => ⟨-21,49⟩
  | 14 => ⟨9,-5⟩
  | 15 => ⟨23,5⟩
  | 16 => ⟨181,175⟩
  | 17 => ⟨-21,49⟩
  | 18 => ⟨-7,3⟩
  | 19 => ⟨-25,-3⟩
  | 20 => ⟨-1,21⟩
  | 21 => ⟨-33,5⟩
  | 22 => ⟨17,-13⟩
  | 23 => ⟨17,-13⟩
  | 24 => ⟨9,-5⟩
  | 25 => ⟨23,5⟩
  | 26 => ⟨-25,-3⟩
  | 27 => ⟨-7,3⟩
  | 28 => ⟨3072,4608⟩
  | 29 => ⟨-9216,-10752⟩
  | 30 => ⟨-528,552⟩
  | 32 => ⟨3072,4608⟩
  | 33 => ⟨528,-552⟩
  | 35 => ⟨-528,552⟩
  | _ => zeroQ

def weightsRow19 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨48,136⟩
  | 1 => ⟨48,136⟩
  | 2 => ⟨80,-72⟩
  | 3 => ⟨-80,72⟩
  | 4 => ⟨24,-60⟩
  | 5 => ⟨24,-60⟩
  | 6 => ⟨72,12⟩
  | 7 => ⟨-72,-12⟩
  | 12 => ⟨101,63⟩
  | 13 => ⟨101,63⟩
  | 14 => ⟨-15,3⟩
  | 15 => ⟨-15,3⟩
  | 16 => ⟨-101,-63⟩
  | 17 => ⟨-101,-63⟩
  | 18 => ⟨15,-3⟩
  | 19 => ⟨15,-3⟩
  | 20 => ⟨7,-3⟩
  | 21 => ⟨-7,3⟩
  | 22 => ⟨7,-3⟩
  | 23 => ⟨-7,3⟩
  | 24 => ⟨9,3⟩
  | 25 => ⟨-9,-3⟩
  | 26 => ⟨9,3⟩
  | 27 => ⟨-9,-3⟩
  | 28 => ⟨-3328,-6912⟩
  | 33 => ⟨-208,264⟩
  | 34 => ⟨-208,264⟩
  | _ => zeroQ

def weightsRow20 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-24,-4⟩
  | 1 => ⟨-16,-24⟩
  | 2 => ⟨24,4⟩
  | 3 => ⟨16,24⟩
  | 4 => ⟨-16,-24⟩
  | 5 => ⟨56,52⟩
  | 6 => ⟨-80,8⟩
  | 7 => ⟨-72,-12⟩
  | 8 => ⟨-152,60⟩
  | 9 => ⟨-224,-16⟩
  | 10 => ⟨152,4⟩
  | 12 => ⟨-107,79⟩
  | 13 => ⟨33,-77⟩
  | 14 => ⟨1,3⟩
  | 15 => ⟨-3,-9⟩
  | 16 => ⟨33,-77⟩
  | 17 => ⟨41,75⟩
  | 18 => ⟨-3,-1⟩
  | 19 => ⟨5,7⟩
  | 20 => ⟨-1,-3⟩
  | 21 => ⟨3,9⟩
  | 22 => ⟨3,1⟩
  | 23 => ⟨-5,-7⟩
  | 24 => ⟨-15,-5⟩
  | 25 => ⟨-11,-9⟩
  | 26 => ⟨13,7⟩
  | 27 => ⟨13,7⟩
  | 28 => ⟨1536,0⟩
  | 29 => ⟨-5376,-2304⟩
  | 30 => ⟨240,168⟩
  | 32 => ⟨1536,-3072⟩
  | 33 => ⟨-576,-96⟩
  | 34 => ⟨336,-72⟩
  | 35 => ⟨912,24⟩
  | _ => zeroQ

def weightsRow21 (j : BlockLabel) : Q2 := match j.val with
  | 4 => ⟨2,3⟩
  | 5 => ⟨-2,-3⟩
  | 6 => ⟨6,1⟩
  | 7 => ⟨6,1⟩
  | 32 => ⟨-160,-96⟩
  | 33 => ⟨-36,-6⟩
  | 34 => ⟨36,6⟩
  | _ => zeroQ

def weightsRow22 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-296,-156⟩
  | 2 => ⟨424,476⟩
  | 3 => ⟨-352,240⟩
  | 4 => ⟨248,148⟩
  | 5 => ⟨-48,248⟩
  | 6 => ⟨-248,-148⟩
  | 7 => ⟨48,-248⟩
  | 8 => ⟨-424,-476⟩
  | 9 => ⟨352,-240⟩
  | 10 => ⟨296,156⟩
  | 12 => ⟨-1061,-767⟩
  | 13 => ⟨563,393⟩
  | 14 => ⟨-33,-35⟩
  | 15 => ⟨55,-27⟩
  | 16 => ⟨611,281⟩
  | 17 => ⟨563,393⟩
  | 18 => ⟨-25,13⟩
  | 19 => ⟨-25,29⟩
  | 20 => ⟨33,43⟩
  | 21 => ⟨-103,3⟩
  | 22 => ⟨57,-21⟩
  | 23 => ⟨57,-21⟩
  | 24 => ⟨-33,-35⟩
  | 25 => ⟨55,-27⟩
  | 26 => ⟨-25,29⟩
  | 27 => ⟨-25,13⟩
  | 28 => ⟨24576,7680⟩
  | 29 => ⟨-15360,-16896⟩
  | 30 => ⟨-144,2664⟩
  | 32 => ⟨24576,7680⟩
  | 33 => ⟨-1008,-2856⟩
  | 35 => ⟨-144,2664⟩
  | 41 => ⟨-96,96⟩
  | _ => zeroQ

def weightsRow23 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨152,4⟩
  | 1 => ⟨144,152⟩
  | 2 => ⟨-152,-4⟩
  | 3 => ⟨-144,-152⟩
  | 4 => ⟨-264,20⟩
  | 5 => ⟨-32,-176⟩
  | 6 => ⟨8,-148⟩
  | 8 => ⟨264,-20⟩
  | 9 => ⟨32,176⟩
  | 10 => ⟨-8,148⟩
  | 12 => ⟨761,-69⟩
  | 13 => ⟨-321,-19⟩
  | 14 => ⟨29,7⟩
  | 15 => ⟨-5,33⟩
  | 16 => ⟨-321,-19⟩
  | 17 => ⟨-119,107⟩
  | 18 => ⟨-21,-23⟩
  | 19 => ⟨-3,-17⟩
  | 20 => ⟨-29,-7⟩
  | 21 => ⟨5,-33⟩
  | 22 => ⟨21,23⟩
  | 23 => ⟨3,17⟩
  | 24 => ⟨21,-9⟩
  | 25 => ⟨5,23⟩
  | 26 => ⟨-13,-7⟩
  | 27 => ⟨-13,-7⟩
  | 28 => ⟨-9216,1536⟩
  | 29 => ⟨9216,-1536⟩
  | 30 => ⟨-1776,-936⟩
  | 32 => ⟨-3072,7680⟩
  | 33 => ⟨1776,936⟩
  | 35 => ⟨-1776,-936⟩
  | _ => zeroQ

def weightsRow24 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-176,-328⟩
  | 1 => ⟨304,8⟩
  | 2 => ⟨48,8⟩
  | 3 => ⟨48,-248⟩
  | 4 => ⟨176,328⟩
  | 5 => ⟨-304,-8⟩
  | 6 => ⟨-48,-8⟩
  | 7 => ⟨-48,248⟩
  | 12 => ⟨301,-233⟩
  | 13 => ⟨157,103⟩
  | 14 => ⟨-7,-21⟩
  | 15 => ⟨41,27⟩
  | 16 => ⟨109,215⟩
  | 17 => ⟨109,215⟩
  | 18 => ⟨-39,-5⟩
  | 19 => ⟨-39,-5⟩
  | 20 => ⟨7,13⟩
  | 21 => ⟨7,-3⟩
  | 22 => ⟨7,13⟩
  | 23 => ⟨7,-3⟩
  | 24 => ⟨-7,-13⟩
  | 25 => ⟨-7,3⟩
  | 26 => ⟨-7,-13⟩
  | 27 => ⟨-7,3⟩
  | 28 => ⟨-3072,9216⟩
  | 29 => ⟨-6144,0⟩
  | 30 => ⟨-1344,288⟩
  | 32 => ⟨6144,0⟩
  | 33 => ⟨1344,-288⟩
  | 35 => ⟨-192,480⟩
  | 37 => ⟨96,-96⟩
  | _ => zeroQ

def weightsRow25 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-16,40⟩
  | 1 => ⟨-96,-16⟩
  | 2 => ⟨16,-40⟩
  | 3 => ⟨96,16⟩
  | 4 => ⟨32,-16⟩
  | 5 => ⟨80,-8⟩
  | 6 => ⟨32,48⟩
  | 7 => ⟨-48,-8⟩
  | 8 => ⟨-48,-8⟩
  | 9 => ⟨-64,32⟩
  | 10 => ⟨-80,-56⟩
  | 12 => ⟨47,189⟩
  | 13 => ⟨-39,-37⟩
  | 14 => ⟨-5,1⟩
  | 15 => ⟨-19,-9⟩
  | 16 => ⟨-39,-37⟩
  | 17 => ⟨31,-115⟩
  | 18 => ⟨13,7⟩
  | 19 => ⟨11,1⟩
  | 20 => ⟨5,-1⟩
  | 21 => ⟨19,9⟩
  | 22 => ⟨-13,-7⟩
  | 23 => ⟨-11,-1⟩
  | 24 => ⟨3,9⟩
  | 25 => ⟨-13,-7⟩
  | 26 => ⟨5,-1⟩
  | 27 => ⟨5,-1⟩
  | 28 => ⟨0,-3072⟩
  | 29 => ⟨0,3072⟩
  | 30 => ⟨672,-144⟩
  | 32 => ⟨-2816,-2304⟩
  | 33 => ⟨-384,192⟩
  | 34 => ⟨-288,-48⟩
  | 35 => ⟨672,-144⟩
  | _ => zeroQ

def weightsRow26 (j : BlockLabel) : Q2 := match j.val with
  | 4 => ⟨-6,-1⟩
  | 5 => ⟨-6,-1⟩
  | 6 => ⟨-2,-3⟩
  | 7 => ⟨2,3⟩
  | 28 => ⟨-160,-96⟩
  | 33 => ⟨-36,-6⟩
  | 34 => ⟨-36,-6⟩
  | _ => zeroQ

def weightsRow27 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨328,396⟩
  | 1 => ⟨-560,312⟩
  | 2 => ⟨-328,-460⟩
  | 3 => ⟨496,-344⟩
  | 4 => ⟨-112,-360⟩
  | 5 => ⟨344,-348⟩
  | 6 => ⟨400,280⟩
  | 7 => ⟨-424,164⟩
  | 8 => ⟨360,636⟩
  | 9 => ⟨-96,624⟩
  | 10 => ⟨24,-444⟩
  | 12 => ⟨1927,1477⟩
  | 13 => ⟨-527,-221⟩
  | 14 => ⟨3,41⟩
  | 15 => ⟨-171,-1⟩
  | 16 => ⟨-397,-439⟩
  | 17 => ⟨-1003,-817⟩
  | 18 => ⟨111,-11⟩
  | 19 => ⟨57,-29⟩
  | 20 => ⟨5,-49⟩
  | 21 => ⟨169,-5⟩
  | 22 => ⟨-109,17⟩
  | 23 => ⟨-65,37⟩
  | 24 => ⟨19,49⟩
  | 25 => ⟨-103,-13⟩
  | 26 => ⟨85,-17⟩
  | 27 => ⟨-1,-19⟩
  | 28 => ⟨-27648,-26112⟩
  | 29 => ⟨28416,34560⟩
  | 30 => ⟨1392,-4248⟩
  | 32 => ⟨-18432,-13824⟩
  | 33 => ⟨-768,3456⟩
  | 34 => ⟨-624,792⟩
  | 35 => ⟨144,-2664⟩
  | _ => zeroQ

def weightsRow28 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨32,48⟩
  | 1 => ⟨32,48⟩
  | 2 => ⟨-32,16⟩
  | 3 => ⟨32,-16⟩
  | 4 => ⟨-248,-276⟩
  | 5 => ⟨-248,-276⟩
  | 6 => ⟨-424,164⟩
  | 7 => ⟨424,-164⟩
  | 12 => ⟨65,-109⟩
  | 13 => ⟨65,-109⟩
  | 14 => ⟨-3,7⟩
  | 15 => ⟨-3,7⟩
  | 16 => ⟨-65,109⟩
  | 17 => ⟨-65,109⟩
  | 18 => ⟨3,-7⟩
  | 19 => ⟨3,-7⟩
  | 20 => ⟨-5,1⟩
  | 21 => ⟨5,-1⟩
  | 22 => ⟨-5,1⟩
  | 23 => ⟨5,-1⟩
  | 24 => ⟨-43,-1⟩
  | 25 => ⟨43,1⟩
  | 26 => ⟨-43,-1⟩
  | 27 => ⟨43,1⟩
  | 28 => ⟨-768,-8448⟩
  | 33 => ⟨624,-792⟩
  | 34 => ⟨624,-792⟩
  | _ => zeroQ

def weightsRow29 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-8,-12⟩
  | 1 => ⟨16,-8⟩
  | 2 => ⟨8,12⟩
  | 3 => ⟨-16,8⟩
  | 5 => ⟨-8,20⟩
  | 6 => ⟨-32,-16⟩
  | 7 => ⟨-8,-12⟩
  | 8 => ⟨24,4⟩
  | 9 => ⟨32,-16⟩
  | 10 => ⟨40,28⟩
  | 12 => ⟨-76,-36⟩
  | 13 => ⟨37,-1⟩
  | 15 => ⟨5,-1⟩
  | 16 => ⟨37,-1⟩
  | 17 => ⟨2,38⟩
  | 18 => ⟨-3,-1⟩
  | 19 => ⟨-2,2⟩
  | 21 => ⟨-5,1⟩
  | 22 => ⟨3,1⟩
  | 23 => ⟨2,-2⟩
  | 24 => ⟨-4,-4⟩
  | 25 => ⟨2,-2⟩
  | 26 => ⟨1,3⟩
  | 27 => ⟨1,3⟩
  | 28 => ⟨768,768⟩
  | 29 => ⟨-128,-384⟩
  | 30 => ⟨-48,120⟩
  | 32 => ⟨1536,0⟩
  | 33 => ⟨-96,-144⟩
  | 34 => ⟨144,24⟩
  | 35 => ⟨240,168⟩
  | _ => zeroQ

def weightsRow30 (j : BlockLabel) : Q2 := match j.val with
  | 4 => ⟨6,1⟩
  | 5 => ⟨-6,-1⟩
  | 6 => ⟨-14,3⟩
  | 7 => ⟨-14,3⟩
  | 32 => ⟨320,192⟩
  | 33 => ⟨-28,6⟩
  | 34 => ⟨28,-6⟩
  | _ => zeroQ

def weightsRow31 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-62,59⟩
  | 1 => ⟨-36,-38⟩
  | 2 => ⟨62,-59⟩
  | 3 => ⟨36,38⟩
  | 4 => ⟨66,-53⟩
  | 5 => ⟨104,44⟩
  | 6 => ⟨-2,37⟩
  | 8 => ⟨-66,53⟩
  | 9 => ⟨-104,-44⟩
  | 10 => ⟨2,-37⟩
  | 12 => ⟨-145,93⟩
  | 13 => ⟨44,-92⟩
  | 14 => ⟨-9,5⟩
  | 15 => ⟨-12,-12⟩
  | 16 => ⟨44,-92⟩
  | 17 => ⟨78,-86⟩
  | 18 => ⟨10,8⟩
  | 19 => ⟨14,8⟩
  | 20 => ⟨9,-5⟩
  | 21 => ⟨12,12⟩
  | 22 => ⟨-10,-8⟩
  | 23 => ⟨-14,-8⟩
  | 24 => ⟨-1,7⟩
  | 25 => ⟨-6,-4⟩
  | 26 => ⟨14,6⟩
  | 27 => ⟨14,6⟩
  | 28 => ⟨1536,-2688⟩
  | 29 => ⟨-1536,2688⟩
  | 30 => ⟨924,186⟩
  | 32 => ⟨-1920,-3840⟩
  | 33 => ⟨-828,-42⟩
  | 35 => ⟨828,42⟩
  | 37 => ⟨-36,-12⟩
  | 41 => ⟨36,12⟩
  | _ => zeroQ

def weightsRow32 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨-6,-17⟩
  | 1 => ⟨28,-6⟩
  | 2 => ⟨6,17⟩
  | 3 => ⟨-28,6⟩
  | 4 => ⟨16,24⟩
  | 5 => ⟨-38,-1⟩
  | 6 => ⟨8,-20⟩
  | 7 => ⟨42,-9⟩
  | 8 => ⟨-34,-27⟩
  | 9 => ⟨56,4⟩
  | 10 => ⟨34,11⟩
  | 12 => ⟨-61,-103⟩
  | 13 => ⟨21,47⟩
  | 14 => ⟨-1,-3⟩
  | 15 => ⟨9,3⟩
  | 16 => ⟨21,47⟩
  | 17 => ⟨19,9⟩
  | 18 => ⟨-3,1⟩
  | 19 => ⟨-5,-1⟩
  | 20 => ⟨1,3⟩
  | 21 => ⟨-9,-3⟩
  | 22 => ⟨3,-1⟩
  | 23 => ⟨5,1⟩
  | 24 => ⟨3,-1⟩
  | 25 => ⟨11,3⟩
  | 26 => ⟨-7,-1⟩
  | 27 => ⟨-7,-1⟩
  | 28 => ⟨768,1152⟩
  | 29 => ⟨-768,-1152⟩
  | 30 => ⟨-132,138⟩
  | 32 => ⟨1728,2496⟩
  | 33 => ⟨216,-156⟩
  | 34 => ⟨-84,18⟩
  | 35 => ⟨-132,138⟩
  | _ => zeroQ

def weightsRow33 (j : BlockLabel) : Q2 := match j.val with
  | 4 => ⟨-2,5⟩
  | 5 => ⟨-2,5⟩
  | 6 => ⟨10,7⟩
  | 7 => ⟨-10,-7⟩
  | 28 => ⟨-256,0⟩
  | 33 => ⟨-28,6⟩
  | 34 => ⟨-28,6⟩
  | _ => zeroQ

def weightsRow34 (j : BlockLabel) : Q2 := match j.val with
  | 0 => ⟨18,-13⟩
  | 1 => ⟨44,18⟩
  | 2 => ⟨-18,13⟩
  | 3 => ⟨-44,-18⟩
  | 4 => ⟨-28,6⟩
  | 5 => ⟨-34,-11⟩
  | 6 => ⟨4,-10⟩
  | 7 => ⟨30,21⟩
  | 8 => ⟨34,-21⟩
  | 9 => ⟨40,-4⟩
  | 10 => ⟨-34,-11⟩
  | 12 => ⟨52,-68⟩
  | 13 => ⟨-18,10⟩
  | 14 => ⟨4,0⟩
  | 15 => ⟨6,6⟩
  | 16 => ⟨-18,10⟩
  | 17 => ⟨-16,48⟩
  | 18 => ⟨-6,-4⟩
  | 19 => ⟨-4,-2⟩
  | 20 => ⟨-4,0⟩
  | 21 => ⟨-6,-6⟩
  | 22 => ⟨6,4⟩
  | 23 => ⟨4,2⟩
  | 24 => ⟨0,-2⟩
  | 25 => ⟨4,6⟩
  | 26 => ⟨-2,-2⟩
  | 27 => ⟨-2,-2⟩
  | 28 => ⟨-768,1152⟩
  | 29 => ⟨1536,-1152⟩
  | 30 => ⟨-372,-30⟩
  | 32 => ⟨-768,384⟩
  | 33 => ⟨288,48⟩
  | 34 => ⟨84,-18⟩
  | 35 => ⟨-204,-66⟩
  | _ => zeroQ

def weightsRow35 (j : BlockLabel) : Q2 := match j.val with
  | 32 => ⟨1,0⟩
  | _ => zeroQ
def weights (i : Col) : BlockLabel → Q2 := match i.val with
  | 0 => weightsRow0
  | 1 => weightsRow1
  | 2 => weightsRow2
  | 3 => weightsRow3
  | 4 => weightsRow4
  | 5 => weightsRow5
  | 6 => weightsRow6
  | 7 => weightsRow7
  | 8 => weightsRow8
  | 9 => weightsRow9
  | 10 => weightsRow10
  | 11 => weightsRow11
  | 12 => weightsRow12
  | 13 => weightsRow13
  | 14 => weightsRow14
  | 15 => weightsRow15
  | 16 => weightsRow16
  | 17 => weightsRow17
  | 18 => weightsRow18
  | 19 => weightsRow19
  | 20 => weightsRow20
  | 21 => weightsRow21
  | 22 => weightsRow22
  | 23 => weightsRow23
  | 24 => weightsRow24
  | 25 => weightsRow25
  | 26 => weightsRow26
  | 27 => weightsRow27
  | 28 => weightsRow28
  | 29 => weightsRow29
  | 30 => weightsRow30
  | 31 => weightsRow31
  | 32 => weightsRow32
  | 33 => weightsRow33
  | 34 => weightsRow34
  | _ => weightsRow35
def denominator (i : Col) : ℤ := match i.val with
  | 0 => 1
  | 1 => 768
  | 2 => 768
  | 3 => 1024
  | 4 => 1024
  | 5 => 768
  | 6 => 768
  | 7 => 1
  | 8 => 256
  | 9 => 384
  | 10 => 3072
  | 11 => 1024
  | 12 => 1024
  | 13 => 3072
  | 14 => 1536
  | 15 => 256
  | 16 => 1536
  | 17 => 1024
  | 18 => 1024
  | 19 => 1024
  | 20 => 3072
  | 21 => 128
  | 22 => 1024
  | 23 => 1024
  | 24 => 1024
  | 25 => 1024
  | 26 => 128
  | 27 => 3072
  | 28 => 3072
  | 29 => 512
  | 30 => 256
  | 31 => 768
  | 32 => 768
  | 33 => 256
  | 34 => 768
  | _ => 1
end Klein49.Incidence
end

section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Klein49.Incidence
abbrev Poly3 := MvPolynomial (Fin 3) ℂ
noncomputable def expIndex (j : Col) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![(exps j).1,(exps j).2.1,(exps j).2.2]
theorem exps_unique : ∀ i j : Col, exps i=exps j → i=j := by decide
theorem exps_spanning : ∀ x y : Fin 8, x.val+y.val≤7 →
    ∃ j : Col, exps j=(x.val,y.val,7-x.val-y.val) := by decide
theorem expIndex_injective : Function.Injective expIndex := by
  intro i j h
  have hx := congrArg (fun (v : Fin 3 →₀ ℕ) => v 0) h
  have hy := congrArg (fun (v : Fin 3 →₀ ℕ) => v 1) h
  have hz := congrArg (fun (v : Fin 3 →₀ ℕ) => v 2) h
  apply exps_unique i j
  exact Prod.ext hx (Prod.ext hy hz)

theorem exhaust_degree_seven (d : Fin 3 →₀ ℕ) (hd : d.degree=7) :
    ∃ j : Col, expIndex j=d := by
  have hs : d 0+d 1+d 2=7 := by
    calc
      _ = ∑ k : Fin 3, d k := (Fin.sum_univ_three _).symm
      _ = d.degree := (Finset.sum_subset (Finset.subset_univ d.support)
        (fun k _ hk => by simpa only [Finsupp.mem_support_iff,not_not] using hk)).symm
      _ = 7 := hd
  obtain ⟨j,hj⟩ := exps_spanning ⟨d 0,by omega⟩ ⟨d 1,by omega⟩ (by simp; omega)
  refine ⟨j, ?_⟩
  ext k
  fin_cases k <;> simp [expIndex,hj] <;> omega

theorem homogeneous_as_36_monomials (f : Poly3) (hf : f.IsHomogeneous 7) :
    f=∑ j : Col, MvPolynomial.monomial (expIndex j) (AddMonoidAlgebra.coeff f (expIndex j)) := by
  classical
  have sub : f.support ⊆ Finset.univ.image expIndex := by
    intro d hd
    have hn : AddMonoidAlgebra.coeff f d≠0 := MvPolynomial.mem_support_iff.mp hd
    have hg : d.degree=7 := by by_contra ht; exact hn (hf.coeff_eq_zero ht)
    obtain ⟨j,hj⟩ := exhaust_degree_seven d hg
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
  calc
    _ = _ := f.as_sum
    _ = ∑ d ∈ Finset.univ.image expIndex, MvPolynomial.monomial d (AddMonoidAlgebra.coeff f d) := by
      apply Finset.sum_subset sub
      intro d _ hd
      have hz : AddMonoidAlgebra.coeff f d=0 := by simpa only [MvPolynomial.mem_support_iff,not_not] using hd
      simp [hz]
    _ = _ := Finset.sum_image (fun _ _ _ _ h => expIndex_injective h)

theorem eval_basis (a : ℂ) (b : BlockLabel) (j : Col) (c : ℂ) :
    MvPolynomial.eval (coords (pointRep a b)) (MvPolynomial.monomial (expIndex j) c) =
      c*((pointRep a b).x^(exps j).1*(pointRep a b).y^(exps j).2.1*(pointRep a b).z^(exps j).2.2) := by
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three]
  rfl
end Klein49.Incidence
end

section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace Klein49.Incidence

def powQ (q : Q2) : ℕ → Q2
| 0 => ⟨1,0⟩
| n+1 => mulQ (powQ q n) q

def exactEntry (b : BlockLabel) (j : Col) : Q2 :=
  mulQ (mulQ (powQ (rep b).x (exps j).1) (powQ (rep b).y (exps j).2.1))
    (powQ (rep b).z (exps j).2.2)

theorem entries_exact : ∀ b : BlockLabel, ∀ j : Col, entries b j=exactEntry b j := by decide
theorem denom_positive : ∀ i : Col, 0<denominator i := by decide

def contracted (i j : Col) : Q2 :=
  ⟨∑ b : BlockLabel, (mulQ (weights i b) (entries b j)).r,
   ∑ b : BlockLabel, (mulQ (weights i b) (entries b j)).s⟩

def diagonal (i j : Col) : Q2 := if i=j then ⟨denominator i,0⟩ else zeroQ
theorem check_row_0 : ∀ j : Col, contracted 0 j = diagonal 0 j := by decide
theorem check_row_1 : ∀ j : Col, contracted 1 j = diagonal 1 j := by decide
theorem check_row_2 : ∀ j : Col, contracted 2 j = diagonal 2 j := by decide
theorem check_row_3 : ∀ j : Col, contracted 3 j = diagonal 3 j := by decide
theorem check_row_4 : ∀ j : Col, contracted 4 j = diagonal 4 j := by decide
theorem check_row_5 : ∀ j : Col, contracted 5 j = diagonal 5 j := by decide
theorem check_row_6 : ∀ j : Col, contracted 6 j = diagonal 6 j := by decide
theorem check_row_7 : ∀ j : Col, contracted 7 j = diagonal 7 j := by decide
theorem check_row_8 : ∀ j : Col, contracted 8 j = diagonal 8 j := by decide
theorem check_row_9 : ∀ j : Col, contracted 9 j = diagonal 9 j := by decide
theorem check_row_10 : ∀ j : Col, contracted 10 j = diagonal 10 j := by decide
theorem check_row_11 : ∀ j : Col, contracted 11 j = diagonal 11 j := by decide
theorem check_row_12 : ∀ j : Col, contracted 12 j = diagonal 12 j := by decide
theorem check_row_13 : ∀ j : Col, contracted 13 j = diagonal 13 j := by decide
theorem check_row_14 : ∀ j : Col, contracted 14 j = diagonal 14 j := by decide
theorem check_row_15 : ∀ j : Col, contracted 15 j = diagonal 15 j := by decide
theorem check_row_16 : ∀ j : Col, contracted 16 j = diagonal 16 j := by decide
theorem check_row_17 : ∀ j : Col, contracted 17 j = diagonal 17 j := by decide
theorem check_row_18 : ∀ j : Col, contracted 18 j = diagonal 18 j := by decide
theorem check_row_19 : ∀ j : Col, contracted 19 j = diagonal 19 j := by decide
theorem check_row_20 : ∀ j : Col, contracted 20 j = diagonal 20 j := by decide
theorem check_row_21 : ∀ j : Col, contracted 21 j = diagonal 21 j := by decide
theorem check_row_22 : ∀ j : Col, contracted 22 j = diagonal 22 j := by decide
theorem check_row_23 : ∀ j : Col, contracted 23 j = diagonal 23 j := by decide
theorem check_row_24 : ∀ j : Col, contracted 24 j = diagonal 24 j := by decide
theorem check_row_25 : ∀ j : Col, contracted 25 j = diagonal 25 j := by decide
theorem check_row_26 : ∀ j : Col, contracted 26 j = diagonal 26 j := by decide
theorem check_row_27 : ∀ j : Col, contracted 27 j = diagonal 27 j := by decide
theorem check_row_28 : ∀ j : Col, contracted 28 j = diagonal 28 j := by decide
theorem check_row_29 : ∀ j : Col, contracted 29 j = diagonal 29 j := by decide
theorem check_row_30 : ∀ j : Col, contracted 30 j = diagonal 30 j := by decide
theorem check_row_31 : ∀ j : Col, contracted 31 j = diagonal 31 j := by decide
theorem check_row_32 : ∀ j : Col, contracted 32 j = diagonal 32 j := by decide
theorem check_row_33 : ∀ j : Col, contracted 33 j = diagonal 33 j := by decide
theorem check_row_34 : ∀ j : Col, contracted 34 j = diagonal 34 j := by decide
theorem check_row_35 : ∀ j : Col, contracted 35 j = diagonal 35 j := by decide
theorem left_certificate (i j : Col) : contracted i j = diagonal i j := by
  fin_cases i
  · exact check_row_0 j
  · exact check_row_1 j
  · exact check_row_2 j
  · exact check_row_3 j
  · exact check_row_4 j
  · exact check_row_5 j
  · exact check_row_6 j
  · exact check_row_7 j
  · exact check_row_8 j
  · exact check_row_9 j
  · exact check_row_10 j
  · exact check_row_11 j
  · exact check_row_12 j
  · exact check_row_13 j
  · exact check_row_14 j
  · exact check_row_15 j
  · exact check_row_16 j
  · exact check_row_17 j
  · exact check_row_18 j
  · exact check_row_19 j
  · exact check_row_20 j
  · exact check_row_21 j
  · exact check_row_22 j
  · exact check_row_23 j
  · exact check_row_24 j
  · exact check_row_25 j
  · exact check_row_26 j
  · exact check_row_27 j
  · exact check_row_28 j
  · exact check_row_29 j
  · exact check_row_30 j
  · exact check_row_31 j
  · exact check_row_32 j
  · exact check_row_33 j
  · exact check_row_34 j
  · exact check_row_35 j
end Klein49.Incidence
end

section
set_option autoImplicit false
namespace Klein49.Incidence

theorem ev_pow (a : ℂ) (ha : a^2+a+2=0) (q : Q2) (n : ℕ) :
    ev a (powQ q n)=(ev a q)^n := by
  induction n with
  | zero => simp [powQ,ev]
  | succ n ih => simp [powQ,ev_mul a ha,ih,pow_succ]

def evalColumn (a : ℂ) (b : BlockLabel) (j : Col) : ℂ :=
  (pointRep a b).x^(exps j).1 * (pointRep a b).y^(exps j).2.1 * (pointRep a b).z^(exps j).2.2

theorem ev_entries (a : ℂ) (ha : a^2+a+2=0) (b : BlockLabel) (j : Col) :
    ev a (entries b j) = evalColumn a b j := by
  rw [entries_exact]; simp [exactEntry,evalColumn,evV,ev_mul a ha,ev_pow a ha]

theorem weighted_sum (a : ℂ) (ha : a^2+a+2=0) (i j : Col) :
    (∑ b : BlockLabel, ev a (weights i b) * evalColumn a b j) =
      if i=j then (denominator i:ℂ) else 0 := by
  have hh := congrArg (ev a) (left_certificate i j)
  have he : ev a (contracted i j) = (∑ b : BlockLabel, ev a (weights i b) * evalColumn a b j) := by
    calc
      _ = ∑ b : BlockLabel, ev a (mulQ (weights i b) (entries b j)) := by
        simp [contracted,ev,Int.cast_sum,Finset.sum_add_distrib,Finset.sum_mul]
      _ = _ := by simp_rw [ev_mul a ha,ev_entries a ha]
  rw [←he,hh]; by_cases h : i=j <;> simp [diagonal,h,ev,zeroQ]

theorem coefficient_injective (a : ℂ) (ha : a^2+a+2=0) (c : Col → ℂ)
    (h : ∀ b : BlockLabel, (∑ j : Col, c j*evalColumn a b j)=0) (i : Col) : c i=0 := by
  have hz : (∑ b : BlockLabel, ev a (weights i b)*(∑ j : Col,c j*evalColumn a b j))=0 := by simp [h]
  have he : (∑ b : BlockLabel, ev a (weights i b)*(∑ j : Col,c j*evalColumn a b j)) =
      ∑ j : Col, c j*(∑ b : BlockLabel, ev a (weights i b)*evalColumn a b j) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [he] at hz
  simp_rw [weighted_sum a ha, mul_ite, mul_zero] at hz
  simp at hz
  exact hz.resolve_right (ne_of_gt (denom_positive i))
end Klein49.Incidence
end

section
set_option autoImplicit false
namespace Klein49.Incidence
/-- No nonzero homogeneous septimic can vanish at all 49 actual Klein points. -/
theorem degreeSeven_injective (f : MvPolynomial (Fin 3) ℂ) (hf : f.IsHomogeneous 7)
    (h : ∀ b : BlockLabel, MvPolynomial.eval (coords (pointRep kleinRoot b)) f=0) :
    f=0 := by
  have he := homogeneous_as_36_monomials f hf
  let c (j : Col) := AddMonoidAlgebra.coeff f (expIndex j)
  have hz (b : BlockLabel) : (∑ j : Col, c j*evalColumn kleinRoot b j)=0 := by
    have hh := congrArg (MvPolynomial.eval (coords (pointRep kleinRoot b))) he
    rw [h b,map_sum] at hh
    simpa only [eval_basis,evalColumn,c] using hh.symm
  have hc : ∀ j : Col, c j=0 := coefficient_injective kleinRoot kleinRoot_eq c hz
  change f=∑ j : Col, MvPolynomial.monomial (expIndex j) (c j) at he
  simpa [hc] using he
end Klein49.Incidence
end

section
noncomputable section
namespace Klein49.Consequences
open Klein49.Incidence MvPolynomial Filter
theorem ordEight : fat K 1 ≤ degreeAtLeast 8 :=
  lower_degree_of_seven_injective degreeSeven_injective
theorem alpha_one_eq_eight : alpha K 1=8 := by
  refine le_antisymm (Nat.sInf_le Octics.eight_in_degrees) ?_
  have hh0 : alpha K 1∈degrees K 1 := Nat.sInf_mem ⟨_,Octics.eight_in_degrees⟩
  obtain ⟨f,hn,hh,hmem⟩ := hh0
  exact order_le_degree hn hh (ordEight hmem)
theorem all_subcritical_fail {m r : ℕ} (h : 13*m<16*r) :
    ∀ᶠ t : ℕ in atTop, ¬ projectiveFat (m*t) ≤ (projectiveFat 1)^(r*t) := by
  simpa only [projectiveFat_eq] using eventual_failure K ordEight actualUpper h
theorem assertions_of_geom_and_regular
    (lower : ∀ m d, d∈degrees K m → 13*m≤2*d)
    {c : ℕ} (h : SaturationBound K c) : OriginalIdealAssertions :=
  original_ideals_of_inputs_simplified lower degreeSeven_injective h
namespace Octics
theorem generated_above_eleven (n : ℕ) : At B (12+n) :=
  all_larger B (degree12_generated diagonals) n
/-- Uniform local equality of the explicit three octics and the actual
point ideal; no generator assertion at degrees 8 through 11 is needed. -/
theorem coordinate_promote (j : Fin 3) {f : R} (h : f∈fat K 1) :
    X j^12*f ∈ B := by
  have hh (n : ℕ) : X j^12*homogeneousComponent n f∈B := by
    apply generated_above_eleven n
    · exact (isHomogeneous_X_pow _ _).mul (homogeneousComponent_isHomogeneous _ _)
    · intro b
      rw [map_mul,show eval (P b) (homogeneousComponent n f)=0 from component_vanishes_on_K h n b,mul_zero]
  have sumh := B.sum_mem (t:=Finset.range (f.totalDegree+1))
    (fun n _ => hh n)
  rw [←Finset.mul_sum,sum_homogeneousComponent] at sumh
  exact sumh

theorem coordinate_promote_pow (j : Fin 3) (r : ℕ) {f : R} (hf : f∈(fat K 1)^r) :
    X j^(12*r)*f∈B^r := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ] at hf ⊢
    induction hf using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [Nat.mul_succ,pow_add]
      convert Ideal.mul_mem_mul (ih ha) (coordinate_promote j hb) using 1 <;> ring
    | add a b _ _ ha hb => simpa [mul_add] using (B^r*B).add_mem ha hb

theorem localized_octic_powers (r : ℕ) {f : R} (hf : f∈projectiveFat r) (j : Fin 3) :
    ∃ n : ℕ, X j^n*f∈B^r := by
  obtain ⟨n,hn⟩:=fat_is_locally_ordinary r (projectiveFat_eq r ▸ hf) j
  refine ⟨12*r+n,?_⟩; rw [pow_add,mul_assoc]
  exact coordinate_promote_pow j r hn
end Octics
end Klein49.Consequences
end
end

section
/-! A finite homogeneous presentation, using weights in ℤ so the Rees variable may have
negative weight on the target. For a finite-variable polynomial ring the construction
uses its Hilbert basis theorem instance, not a finitely-generated-kernel postulate. -/
noncomputable section
namespace Klein49.Consequences.Rees
open MvPolynomial
abbrev A (σ : Type*) := MvPolynomial σ ℂ
variable {σ : Type*} {ι : Type*}
def homogeneous (w : σ→ℤ) (s : ι→ℤ) (d : ℤ) (v : ι→A σ) : Prop :=
  ∀ i, (v i).IsWeightedHomogeneous w (d-s i)
def part (w : σ→ℤ) (s : ι→ℤ) (d : ℤ) (v : ι→A σ) : ι→A σ :=
  fun i => weightedHomogeneousComponent w (d-s i) (v i)
theorem part_hom (w : σ→ℤ) (s : ι→ℤ) (d : ℤ) (v : ι→A σ) : homogeneous w s d (part w s d v) :=
  fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _
theorem part_of_hom {w : σ→ℤ} {s : ι→ℤ} {n : ℤ} {v : ι→A σ}
    (h : homogeneous w s n v) (d : ℤ) : part w s d v = if n=d then v else 0 := by
  ext i e
  by_cases hn : n=d
  · subst d; simp [part,(h i).weightedHomogeneousComponent_same]
  · have hh : d-s i≠n-s i := by omega
    simp [part,hn,(h i).weightedHomogeneousComponent_ne _ hh]
def spectrum [Fintype ι] (w : σ→ℤ) (s : ι→ℤ) (v : ι→A σ) : Finset ℤ :=
  Finset.univ.biUnion fun i => (v i).support.image (fun e => Finsupp.weight w e + s i)
theorem sum_parts [Fintype ι] (w : σ→ℤ) (s : ι→ℤ) (v : ι→A σ) :
    ∑ d∈spectrum w s v, part w s d v = v := by
  ext i e
  simp only [Finset.sum_apply,part,coeff_sum,coeff_weightedHomogeneousComponent]
  by_cases hv : AddMonoidAlgebra.coeff (v i) e=0
  · simp [hv]
  · have hi : Finsupp.weight w e+s i ∈ spectrum w s v :=
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨e,mem_support_iff.mpr hv,rfl⟩⟩
    rw [Finset.sum_eq_single (Finsupp.weight w e+s i)]
    · simp
    · intro k _ hne; have hn : Finsupp.weight w e≠k-s i := by omega
      simp [hn]
    · simp [hi]
theorem zero_off [Fintype ι] (w : σ→ℤ) (s : ι→ℤ) (v : ι→A σ) (d : ℤ)
    (hd : d ∉ spectrum w s v) : part w s d v=0 := by
  ext i e; simp only [part,coeff_weightedHomogeneousComponent,Pi.zero_apply,MvPolynomial.coeff_zero]
  split_ifs with h
  · by_contra hn
    exact hd (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨e,mem_support_iff.mpr hn,by omega⟩⟩)
  · rfl
theorem part_sum {σ ι τ : Type*} (w : σ→ℤ) (s : ι→ℤ) (d : ℤ) (t : Finset τ) (f : τ→ι→A σ) :
  part w s d (∑ i∈t, f i)=∑ i∈t,part w s d (f i) := by
  ext i e; simp [part,map_sum]

theorem respects_part {σ' ι' : Type*} [Fintype ι] (w : σ→ℤ) (s : ι→ℤ)
    (w' : σ'→ℤ) (s' : ι'→ℤ) (F : (ι→A σ) →+ (ι'→A σ'))
    (hf : ∀ n v, homogeneous w s n v → homogeneous w' s' n (F v))
    (d : ℤ) (v : ι→A σ) : F (part w s d v) = part w' s' d (F v) := by
  conv_rhs => rw [←sum_parts w s v, map_sum,part_sum]
  simp_rw [fun i => part_of_hom (hf i _ (part_hom w s i v)) d]
  by_cases hd : d∈spectrum w s v
  · simp [hd]
  · simp [hd,zero_off w s v d hd]

structure Generators (σ ι : Type*) (w : σ→ℤ) (s : ι→ℤ) (M : Submodule (A σ) (ι→A σ)) where
  n : ℕ
  degree : Fin n → ℤ
  elem : Fin n → ι → A σ
  hom : ∀ j, homogeneous w s (degree j) (elem j)
  span : Submodule.span (A σ) (Set.range elem)=M

theorem finite_generators [Fintype ι] [IsNoetherian (A σ) (ι→A σ)]
    (w : σ→ℤ) (s : ι→ℤ) (M : Submodule (A σ) (ι→A σ))
    (hm : ∀ v∈M, ∀ d, part w s d v∈M) : Nonempty (Generators σ ι w s M) := by
  classical
  obtain ⟨n,g,hg⟩:=Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian M)
  let T := (Finset.univ : Finset (Fin n)).sigma fun i => spectrum w s (g i)
  let e := Fintype.equivFin (↑T : Type _)
  let key (i : Fin (Fintype.card (↑T : Type _))) := ((e.symm i).val : (i : Fin n) × ℤ)
  let G (i : Fin (Fintype.card (↑T : Type _))) := part w s (key i).2 (g (key i).1)
  refine ⟨⟨_,(fun i => (key i).2),G,(fun i => part_hom _ _ _ _),?_⟩⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
    apply hm; rw [←hg]; apply Submodule.subset_span; exact Set.mem_range_self _
  · rw [←hg]; apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
    rw [←sum_parts w s (g i)]
    apply Submodule.sum_mem; intro d hd
    apply Submodule.subset_span
    let x : ↑T := ⟨⟨i,d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hd⟩⟩
    exact ⟨e x,by simp [G,key,x]⟩
end Klein49.Consequences.Rees
end
end

section
noncomputable section
namespace Klein49.Consequences.Rees
open MvPolynomial
abbrev VX := Fin 3 ⊕ Fin 3
abbrev VT := Fin 3 ⊕ Unit
abbrev S := A VX
abbrev T := A VT
def xw : VX→ℤ := Sum.elim (fun _ => 1) (fun _ => 0)
def tw : VT→ℤ := Sum.elim (fun _ => 1) (fun _ => -8)
def inj : R →ₐ[ℂ] T := rename Sum.inl
def z : T := X (.inr ())
def ψ : S →ₐ[ℂ] T := aeval (Sum.elim (fun i => X (.inl i)) (fun j => inj (Octics.gen j)*z))
theorem aeval_hom {σ τ : Type*} [Fintype σ] (w : σ→ℤ) (u : τ→ℤ) (v : σ→A τ)
    (hv : ∀ i, (v i).IsWeightedHomogeneous u (w i)) {p : A σ} {d : ℤ}
    (hp : p.IsWeightedHomogeneous w d) : (aeval v p).IsWeightedHomogeneous u d := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  change _ ∈ weightedHomogeneousSubmodule ℂ u d
  apply Submodule.sum_mem; intro a ha
  have he := hp (mem_support_iff.mp ha)
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp)]
  have hh := IsWeightedHomogeneous.prod Finset.univ (fun i => v i ^ a i)
    (fun i => a i • w i) (fun i _ => (hv i).pow _)
  have eq : ∑ i, a i • w i=d := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype a (fun i (c:ℕ) => c • w i) (fun i => zero_nsmul _)] at he
    exact he
  rw [eq] at hh
  simpa using (isWeightedHomogeneous_C u (AddMonoidAlgebra.coeff p a)).mul hh

theorem inj_hom {f : R} {n : ℕ} (h : f.IsHomogeneous n) :
    (inj f).IsWeightedHomogeneous tw n := by
  rw [inj, rename_eq_aeval]
  apply aeval_hom (fun _ => (1:ℤ)) tw (fun i => (X (.inl i) : T)) (fun i => isWeightedHomogeneous_X _ _ _)
  intro e he
  have h0 := h he
  have h1 : Finsupp.weight (fun _ : Fin 3 => (1:ℤ)) e=(e.degree : ℤ) := by
    simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_three,edegree]
  have h2 : e.degree=n := by by_contra ht; exact he (h.coeff_eq_zero ht)
  rw [h1,h2]
theorem psi_hom {p : S} {d : ℤ} (h : p.IsWeightedHomogeneous xw d) :
    (ψ p).IsWeightedHomogeneous tw d := by
  apply aeval_hom xw tw _ _ h
  rintro (i|j)
  · exact isWeightedHomogeneous_X _ _ _
  · exact (inj_hom (Octics.gen_homogeneous j)).mul (isWeightedHomogeneous_X ℂ tw (.inr ()))

def lc {ι κ : Type*} [Fintype ι] (g : ι→κ→S) : (ι→S) →ₗ[S] (κ→S) where
  toFun a := ∑ i, a i • g i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum,smul_smul]

theorem lc_range {ι κ : Type*} [Fintype ι] (g : ι→κ→S) :
    LinearMap.range (lc g)=Submodule.span S (Set.range g) := by
  classical
  apply le_antisymm
  · rintro _ ⟨a,rfl⟩
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  · apply Submodule.span_le.mpr; rintro _ ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_⟩; simp [lc,Pi.single_apply,ite_smul,Finset.sum_ite_eq']
theorem lc_hom {ι κ : Type*} [Fintype ι] (s : κ→ℤ) (t : ι→ℤ) (g : ι→κ→S)
    (hg : ∀ i, homogeneous xw s (t i) (g i)) {a : ι→S} {d : ℤ} (ha : homogeneous xw t d a) :
    homogeneous xw s d (lc g a) := by
  intro j; change (∑ i, a i • g i) j∈weightedHomogeneousSubmodule ℂ xw _
  rw [Finset.sum_apply]; apply Submodule.sum_mem; intro i _
  change (a i*g i j).IsWeightedHomogeneous xw (d-s j)
  convert (ha i).mul (hg i j) using 1 <;> omega
def P0 : (Unit→S) →+ (Unit→T) where
  toFun a i := ψ (a i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def ker₀ : Submodule S (Unit→S) where
  carrier := {a | P0 a=0}
  zero_mem' := map_zero _
  add_mem' {a b} h k := by change P0 (a+b)=0; rw [map_add,show P0 a=0 from h,show P0 b=0 from k,add_zero]
  smul_mem' c a h := by
    change P0 (c • a)=0
    funext i; change ψ (c*a i)=0; rw [map_mul,show ψ (a i)=0 from congrFun h i,mul_zero]

theorem P0_hom (d : ℤ) (v : Unit→S) (hv : homogeneous xw (fun _ => 0) d v) :
    homogeneous tw (fun _ => 0) d (P0 v) := fun i => psi_hom (hv i)
def stage₁ : Generators VX Unit xw (fun _ => 0) ker₀ := Classical.choice
  (finite_generators xw (fun _ => 0) ker₀ (by
    intro v hv d; change P0 (part _ _ _ _)=0; change P0 v=0 at hv
    rw [respects_part _ _ _ _ P0 P0_hom,hv]; ext i m; simp [part]))
def stage₂ : Generators VX (Fin stage₁.n) xw stage₁.degree (LinearMap.ker (lc stage₁.elem)) :=
  Classical.choice (finite_generators xw _ _ (by
    intro v hv d
    change lc stage₁.elem (part _ _ _ _)=0; change lc stage₁.elem v=0 at hv
    have hh := respects_part xw stage₁.degree xw (fun _ => 0) (lc stage₁.elem).toAddMonoidHom
      (fun _ _ h => lc_hom _ _ _ stage₁.hom h) d v
    rw [show (lc stage₁.elem).toAddMonoidHom v = 0 from hv] at hh
    exact hh.trans (by ext i e; simp [part])))

theorem exact_first : LinearMap.range (lc stage₁.elem) = ker₀ := (lc_range _).trans stage₁.span
theorem exact_second : LinearMap.range (lc stage₂.elem) = LinearMap.ker (lc stage₁.elem) :=
  (lc_range _).trans stage₂.span
def C : ℕ := ((Finset.univ : Finset (Fin stage₂.n)).sup fun i => (stage₂.degree i).toNat)+2
theorem shifts_le (i : Fin stage₂.n) : stage₂.degree i ≤ C := by
  have hh := Finset.le_sup (f:=fun i => (stage₂.degree i).toNat) (Finset.mem_univ i)
  unfold C
  omega
end Klein49.Consequences.Rees
end
end

section
set_option autoImplicit false
noncomputable section
namespace Klein49.Consequences.Rees
open MvPolynomial
/-- Regard the image as a polynomial in the distinguished Rees variable. -/
def asPoly : T →ₐ[ℂ] Polynomial R :=
  aeval (Sum.elim (fun i => Polynomial.C (X i)) (fun _ => Polynomial.X))
theorem asPoly_inj (f : R) : asPoly (inj f) = Polynomial.C f := by
   induction f using MvPolynomial.induction_on with
   | C x => simp [inj,asPoly,Polynomial.algebraMap_eq]
   | add f g hf hg => simp only [map_add,hf,hg]
   | mul_X f i hf => simp [inj,asPoly,hf] at *
theorem asPoly_z : asPoly z=Polynomial.X := by simp [asPoly,z]
def liftBase : R →ₐ[ℂ] S := rename Sum.inl
theorem psi_liftBase (f:R) : ψ (liftBase f) = inj f := by
   suffices h : ψ.comp liftBase=inj from congrArg (· f) h
   apply algHom_ext; intro i; simp [ψ,liftBase,inj]
theorem generator_mem_B (j:Fin 3) : Octics.gen j ∈ Octics.B :=
  Ideal.subset_span ⟨j,rfl⟩
theorem coeff_mem_power (p:S) (r:ℕ) : (asPoly (ψ p)).coeff r ∈ Octics.B^r := by
   induction p using MvPolynomial.induction_on generalizing r with
   | C x =>
     cases r with
     | zero => simp
     | succ n => simp [ψ,asPoly,Polynomial.algebraMap_eq]
   | add f g hf hg => rw [map_add,map_add,Polynomial.coeff_add]; exact Ideal.add_mem _ (hf r) (hg r)
   | mul_X f i hf =>
     cases i with
     | inl i =>
       simp only [map_mul]
       have hx : asPoly (ψ (X (Sum.inl i))) = Polynomial.C (X i) := by simp [ψ,asPoly]
       rw [hx,Polynomial.coeff_mul_C]
       exact (Octics.B^r).mul_mem_right _ (hf r)
     | inr j =>
       simp only [map_mul]
       have hx : asPoly (ψ (X (Sum.inr j))) = Polynomial.C (Octics.gen j)*Polynomial.X := by
         simp [ψ,asPoly_inj,asPoly_z]
       rw [hx,←mul_assoc]
       cases r with
       | zero => simp
       | succ m =>
         rw [Polynomial.coeff_mul_X,Polynomial.coeff_mul_C,pow_succ]
         exact Ideal.mul_mem_mul (hf m) (generator_mem_B j)
def imageAt (r:ℕ) : Ideal R where
  carrier := {f | ∃ p:S,ψ p=inj f*z^r}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,by rw [map_add,map_add,hp,hq,add_mul]⟩
  smul_mem' := by
    rintro a b ⟨p,hp⟩
    refine ⟨liftBase a*p,?_⟩
    change ψ (liftBase a*p)=inj (a*b)*z^_
    rw [map_mul,map_mul,psi_liftBase,hp,mul_assoc]
theorem powers_in_image (r:ℕ) : Octics.B^r ≤ imageAt r := by
  induction r with
  | zero => intro f _; exact ⟨liftBase f,by simp [psi_liftBase]⟩
  | succ n ih =>
    rw [pow_succ]; apply Ideal.mul_le.mpr
    intro f hf g hg
    have hg' : Octics.B ≤ imageAt 1 := Ideal.span_le.mpr (by
       rintro _ ⟨j,rfl⟩; exact ⟨X (Sum.inr j),by simp [ψ]⟩)
    obtain ⟨p,hp⟩ := ih hf
    obtain ⟨q,hq⟩ := hg' hg
    exact ⟨p*q,by rw [map_mul,hp,hq,map_mul,pow_one,pow_succ]; ring⟩
theorem range_iff_ordinary (f : R) (r : ℕ) :
    (∃ p:S, ψ p=inj f*z^r) ↔ f ∈ Octics.B^r := by
   constructor
   · rintro ⟨p,hp⟩
     have hh:=coeff_mem_power p r
     rw [hp,map_mul,map_pow,asPoly_inj,asPoly_z,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,
        if_pos rfl,mul_one] at hh
     exact hh
   · intro hf; exact powers_in_image r hf
#print axioms range_iff_ordinary
end Klein49.Consequences.Rees
end
end

section
noncomputable section
namespace Klein49.Consequences.Rees
open MvPolynomial
abbrev E6 := VX→₀ℕ
def high {ι : Type*} (N : ℕ) (j : Fin 3) (v : ι→S) : Prop :=
  ∀ i e, e (Sum.inl j)<N → AddMonoidAlgebra.coeff (v i) e=0
def filt {ι : Type*} (p : E6→Prop) [DecidablePred p] (v : ι→S) : ι→S :=
  fun i => ⟨(v i).coeff.filter p⟩
@[simp] theorem coeff_filt {ι : Type*} (p : E6→Prop) [DecidablePred p] (v : ι→S) (i e) :
  AddMonoidAlgebra.coeff ((filt p v) i) e = if p e then AddMonoidAlgebra.coeff (v i) e else 0 := Finsupp.filter_apply ..
theorem weight_xw (e : E6) : Finsupp.weight xw e =
    (e (.inl 0):ℤ)+e (.inl 1)+e (.inl 2) := by
  simp [Finsupp.weight_apply,Finsupp.sum_fintype,Fintype.sum_sum_type,Fin.sum_univ_three,xw]

theorem sub_high {ι : Type*} {N j} {a b : ι→S} (ha : high N j a) (hb : high N j b) :
    high N j (a-b) := by intro i e he; simp [ha i e he,hb i e he]
theorem add_high {ι : Type*} {N j} {a b : ι→S} (ha : high N j a) (hb : high N j b) :
    high N j (a+b) := by intro i e he; simp [ha i e he,hb i e he]
theorem mask_hom {ι : Type*} {s : ι→ℤ} {d} {v : ι→S}
    (hv : homogeneous xw s d v) (p : E6→Prop) [DecidablePred p] :
    homogeneous xw s d (filt p v) := by
  intro i e hn; apply hv i; contrapose! hn; simp [hn]
theorem hom_add {ι : Type*} {s : ι→ℤ} {d} {a b : ι→S} (ha : homogeneous xw s d a)
    (hb : homogeneous xw s d b) : homogeneous xw s d (a+b) := fun i => (ha i).add (hb i)
theorem hom_sub {ι : Type*} {s : ι→ℤ} {d} {a b : ι→S} (ha : homogeneous xw s d a)
    (hb : homogeneous xw s d b) : homogeneous xw s d (a-b) := by
  intro i e hn; by_cases hz : AddMonoidAlgebra.coeff (a i) e=0
  · apply hb i; contrapose! hn; simp [hn,hz]
  · exact ha i hz

theorem poly_split_top {ι : Type*} (N : ℕ) {s : ι→ℤ} {d} {v : ι→S}
    (h : homogeneous xw s d v) (bound : ∀ i, s i + 3*(N:ℤ)-2 ≤ d) :
    ∃ a b c, high N 2 a ∧ high N 0 b ∧ high N 1 c ∧ v=a+b+c := by
  classical
  let a := filt (fun e => N≤e (.inl 2)) v
  let b := filt (fun e => e (.inl 2)<N ∧ N≤e (.inl 0)) v
  let c := filt (fun e => e (.inl 2)<N ∧ e (.inl 0)<N) v
  refine ⟨a,b,c,?_,?_,?_,?_⟩
  · intro i e he; simp [a,not_le.mpr he]
  · intro i e he; simp [b,not_le.mpr he]
  · intro i e he; by_cases hh : e (.inl 2)<N ∧ e (.inl 0)<N
    · have hzero : AddMonoidAlgebra.coeff (v i) e=0 := by
        by_contra hn; have heq := h i hn; rw [weight_xw] at heq; have := bound i; omega
      simp [c,hzero]
    · simp [c,hh]
  · ext i e; simp only [a,b,c,Pi.add_apply,MvPolynomial.coeff_add,coeff_filt]; split_ifs <;> simp_all <;> omega

theorem poly_split_cycle {ι : Type*} (N : ℕ) (a b c : ι→S)
    (ha : high N 2 a) (hb : high N 0 b) (hc : high N 1 c) (h : a+b+c=0) :
    ∃ l0 l1 l2 : ι→S, (high N 1 l0 ∧ high N 2 l0) ∧ (high N 0 l1 ∧ high N 2 l1) ∧
      (high N 0 l2 ∧ high N 1 l2) ∧ a=l1-l0 ∧ b=l2-l1 ∧ c=l0-l2 := by
  classical
  let u := -(filt (fun e => e (.inl 0)<N) a)
  have he (i e) := congrArg (fun q : S => AddMonoidAlgebra.coeff q e) (congrFun h i)
  simp only [Pi.add_apply,MvPolynomial.coeff_add,Pi.zero_apply,MvPolynomial.coeff_zero,Finsupp.zero_apply] at he
  have n1 : high N 1 u := by
    intro i e h1; by_cases h0 : e (.inl 0)<N
    · have hh:=he i e; rw [hb i e h0,hc i e h1] at hh
      simp [u,h0,show AddMonoidAlgebra.coeff (a i) e=0 by simpa using hh]
    · simp [u,h0]
  have n2 : high N 2 u := by intro i e ht; simp [u,ha i e ht]
  refine ⟨u,u+a,u-c,⟨n1,n2⟩,⟨?_,add_high n2 ha⟩,⟨?_,sub_high n1 hc⟩,?_,?_,?_⟩
  · intro i e h0; simp [u,h0]
  · intro i e h0; have hh:=he i e; rw [hb i e h0] at hh
    simp [u,h0]; linear_combination -hh
  · abel
  · ext i e; have hh:=he i e
    simp only [Pi.sub_apply,Pi.add_apply,MvPolynomial.coeff_sub,MvPolynomial.coeff_add]; linear_combination hh
  · abel
end Klein49.Consequences.Rees
end
end

section
noncomputable section
namespace Klein49.Consequences.Rees
open MvPolynomial
def U (j : Fin 3) : S := X (.inl j)
def W (j : Fin 3) : T := X (.inl j)
@[simp] theorem psi_U (j : Fin 3) : ψ (U j) = W j := by simp [ψ,U,W,Sum.elim]
theorem U_ne (j : Fin 3) : U j≠0 := X_ne_zero _
theorem W_ne (j : Fin 3) : W j≠0 := X_ne_zero _
def mon (e : E6) : S := monomial e 1
theorem mon_single (j : Fin 3) (N : ℕ) : mon (Finsupp.single (.inl j) N)=U j^N := by
  simp [mon,U,X_pow_eq_monomial]
theorem mon_add (a b : E6) : mon (a+b)=mon a*mon b := by simp [mon,monomial_mul]
theorem divide_monomial (m : E6) (p : S) (h : ∀ e∈p.support,m≤e) : mon m∣p := by
  conv_rhs => rw [p.as_sum]
  apply Finset.dvd_sum
  intro e he; exact monomial_dvd_monomial.mpr ⟨Or.inr (h e he),one_dvd _⟩
theorem high_iff {ι : Type*} (N : ℕ) (j : Fin 3) (v : ι→S) :
    high N j v ↔ ∃ u : ι→S, v=U j^N • u := by
  constructor
  · intro h
    have d (i : ι) : U j^N ∣ v i := by
      rw [←mon_single]; apply divide_monomial; intro e he
      rw [Finsupp.single_le_iff]
      by_contra! hh; exact (mem_support_iff.mp he) (h i e hh)
    choose u hu using d
    exact ⟨u,funext hu⟩
  · rintro ⟨u,rfl⟩ i e he
    change AddMonoidAlgebra.coeff (U j^N*u i) e=0
    rw [←mon_single,mon,coeff_monomial_mul',if_neg]
    simpa [Finsupp.single_le_iff] using not_le.mpr he

def allN (N : ℕ) : E6 := Finsupp.single (.inl 0) N+Finsupp.single (.inl 1) N+Finsupp.single (.inl 2) N
def D (N : ℕ) := mon (allN N)
theorem D_eq (N : ℕ) : D N=U 0^N*U 1^N*U 2^N := by simp [D,allN,mon_add,mon_single]
theorem D_ne (N : ℕ) : D N≠0 := by
  rw [D_eq]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (U_ne _)) (pow_ne_zero _ (U_ne _))) (pow_ne_zero _ (U_ne _))
theorem psi_D_ne (N : ℕ) : ψ (D N)≠0 := by
  rw [D_eq]; simp only [map_mul,map_pow,psi_U]; exact mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ (W_ne _)) (pow_ne_zero _ (W_ne _))) (pow_ne_zero _ (W_ne _))

theorem global_div {ι : Type*} (N : ℕ) (v : ι→S) (h : ∀ j,high N j v) :
    ∃ u : ι→S, v=D N • u := by
  have dv (i : ι) : D N ∣ v i := by
    apply divide_monomial; intro e he j
    rcases j with j|j
    · have hge : N≤e (.inl j) := by by_contra! hh; exact (mem_support_iff.mp he) (h j i e hh)
      fin_cases j <;> simpa [allN,Finsupp.single_apply] using hge
    · simp [allN,Finsupp.single_apply]
  choose u hu using dv; exact ⟨u,funext hu⟩

theorem lc_high {ι κ : Type*} [Fintype ι] (g : ι→κ→S) {N j} {v : ι→S}
    (hv : high N j v) : high N j (lc g v) := by
  rcases (high_iff ..).mp hv with ⟨u,rfl⟩
  exact (high_iff ..).mpr ⟨_,(lc g).map_smul _ _⟩
theorem lc_zero_first (v : Fin stage₁.n→S) : P0 (lc stage₁.elem v)=0 :=
  exact_first.le (LinearMap.mem_range_self _ _)
theorem lc_zero_second (v : Fin stage₂.n→S) : lc stage₁.elem (lc stage₂.elem v)=0 :=
  exact_second.le (LinearMap.mem_range_self _ _)
theorem exact_local (j : Fin 3) (N : ℕ) {v : Unit→S} (h : high N j v) (hv : P0 v=0) :
    ∃ g, high N j g ∧ lc stage₁.elem g=v := by
  obtain ⟨u,rfl⟩ := (high_iff ..).mp h
  have hu : u∈ker₀ := by
    change P0 u=0; funext i; change ψ (u i)=0
    have hh := congrFun hv i
    change ψ (U j^N*u i)=0 at hh
    rw [map_mul,map_pow,psi_U] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (W_ne _))
  obtain ⟨g,hg⟩ := (show u∈LinearMap.range (lc stage₁.elem) from exact_first.symm ▸ hu)
  exact ⟨U j^N • g,(high_iff ..).mpr ⟨_,rfl⟩,by simp [hg]⟩

theorem part_high {ι : Type*} {N j} {v : ι→S} (s : ι→ℤ) (d : ℤ)
    (hv : high N j v) : high N j (part xw s d v) := by
  intro i e he; simp [part,coeff_weightedHomogeneousComponent,hv i e he]
end Klein49.Consequences.Rees
end
end

section
noncomputable section
namespace Klein49.Consequences.Rees
open MvPolynomial
abbrev Z0 := Unit→S
abbrev Z1 := Fin stage₁.n→S
abbrev Z2 := Fin stage₂.n→S
def lift₁ (N : ℕ) (j : Fin 3) (d : ℤ) (v : Z0) (h : high N j v)
    (hv : P0 v=0) (hd : homogeneous xw (fun _ => 0) d v) :
    ∃ g : Z1, high N j g ∧ homogeneous xw stage₁.degree d g ∧ lc stage₁.elem g=v := by
  obtain ⟨g,hg,e⟩:=exact_local j N h hv
  refine ⟨part xw stage₁.degree d g,part_high _ _ hg,part_hom _ _ _ _,?_⟩
  have hh:=respects_part xw stage₁.degree xw (fun _ => 0) (lc stage₁.elem).toAddMonoidHom
    (fun _ _ h0 => lc_hom _ _ _ stage₁.hom h0) d g
  simpa [e,part_of_hom hd] using hh

theorem lift₂ (d : ℤ) (v : Z1) (hv : lc stage₁.elem v=0) (hd : homogeneous xw stage₁.degree d v) :
    ∃ g : Z2, homogeneous xw stage₂.degree d g ∧ lc stage₂.elem g=v := by
  have hl : v∈LinearMap.range (lc stage₂.elem) := by rw [exact_second]; exact hv
  obtain ⟨g,e⟩:=hl
  refine ⟨part xw stage₂.degree d g,part_hom _ _ _ _,?_⟩
  have hh:=respects_part xw stage₂.degree xw stage₁.degree (lc stage₂.elem).toAddMonoidHom
    (fun _ _ h0 => lc_hom _ _ _ stage₂.hom h0) d g
  simpa [e,part_of_hom hd] using hh

def chartHigh {ι : Type*} (N : ℕ) (i : Fin 3) (g : ι→S) := ∀ j, j≠i → high N j g
theorem patch_three (N : ℕ) (d : ℤ) (hd : (C:ℤ)≤d)
    (g : Fin 3 → Z0) (f : Unit→T)
    (eg : ∀ i, P0 (g i)=f) (hg : ∀ i,chartHigh N i (g i))
    (deg : ∀ i, homogeneous xw (fun _ => 0) (d+3*N) (g i)) :
    ∃ G : Z0, (∀ j,high N j G) ∧ P0 G=f := by
  obtain ⟨a,ha,da,ea⟩:=lift₁ N 2 _ (g 1-g 0) (sub_high (hg 1 2 (by decide)) (hg 0 2 (by decide)))
    (by simp [eg]) (hom_sub (deg 1) (deg 0))
  obtain ⟨b,hb,db,eb⟩:=lift₁ N 0 _ (g 2-g 1) (sub_high (hg 2 0 (by decide)) (hg 1 0 (by decide)))
    (by simp [eg]) (hom_sub (deg 2) (deg 1))
  obtain ⟨c,hc,dc,ec⟩:=lift₁ N 1 _ (g 0-g 2) (sub_high (hg 0 1 (by decide)) (hg 2 1 (by decide)))
    (by simp [eg]) (hom_sub (deg 0) (deg 2))
  obtain ⟨k,dk,ek⟩:=lift₂ _ (a+b+c) (by simp [ea,eb,ec]) (hom_add (hom_add da db) dc)
  obtain ⟨u,v,w,nu,nv,nw,ku⟩:=poly_split_top N dk (fun i => by have := shifts_le i; omega)
  let A:=a-lc stage₂.elem u; let B:=b-lc stage₂.elem v; let B' := c-lc stage₂.elem w
  have hcoc : A+B+B'=0 := by
    rw [ku,map_add,map_add] at ek
    dsimp [A,B,B']; calc
      _ = (a+b+c)-(lc stage₂.elem u+lc stage₂.elem v+lc stage₂.elem w) := by abel
      _ = 0 := by rw [ek,sub_self]
  obtain ⟨l0,l1,l2,h0,h1,h2,e01,_,e20⟩:=poly_split_cycle N A B B'
    (sub_high ha (lc_high _ nu)) (sub_high hb (lc_high _ nv)) (sub_high hc (lc_high _ nw)) hcoc
  have k01 : g 1-lc stage₁.elem l1=g 0-lc stage₁.elem l0 := by
    have h:=congrArg (lc stage₁.elem) e01
    simp only [A,map_sub,lc_zero_second,sub_zero,ea] at h
    funext j; have hj:=congrFun h j; simp only [Pi.sub_apply] at hj ⊢; linear_combination hj
  have k20 : g 0-lc stage₁.elem l0=g 2-lc stage₁.elem l2 := by
    have h:=congrArg (lc stage₁.elem) e20
    simp only [B',map_sub,lc_zero_second,sub_zero,ec] at h
    funext j; have hj:=congrFun h j; simp only [Pi.sub_apply] at hj ⊢; linear_combination hj
  refine ⟨g 0-lc stage₁.elem l0,?_,by simp [lc_zero_first,eg]⟩
  intro j; fin_cases j
  · rw [←k01]; exact sub_high (hg 1 0 (by decide)) (lc_high _ h1.1)
  · exact sub_high (hg 0 1 (by decide)) (lc_high _ h0.1)
  · exact sub_high (hg 0 2 (by decide)) (lc_high _ h0.2)
end Klein49.Consequences.Rees
end
end

section
noncomputable section
namespace Klein49.Consequences.Rees
open MvPolynomial
def others (N : ℕ) (i : Fin 3) : S := ∏ k∈Finset.univ.erase i, U k^N
theorem others_mul (N : ℕ) (i : Fin 3) : others N i*U i^N=D N := by
  rw [others,Finset.prod_erase_mul _ _ (Finset.mem_univ _),Fin.prod_univ_three,D_eq]
theorem off_dvd (N : ℕ) {i j : Fin 3} (h : j≠i) : U j^N∣others N i :=
  Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
theorem uniform_hom (r d : ℕ) {f:R} (hf : f.IsHomogeneous d)
    (hfat : f∈projectiveFat r) (hd : 8*r+C≤d) : f ∈ Octics.B^r := by
  let tgt := inj f*z^r
  have htgt : tgt.IsWeightedHomogeneous tw ((d:ℤ)-8*r) := by
    have hh := (inj_hom hf).mul ((isWeightedHomogeneous_X ℂ tw (.inr ())).pow r)
    convert! hh using 1 <;> simp [tw,z] <;> ring
  have localReady (j : Fin 3) : ∃ n : ℕ, ∃ p:S, ψ p=W j^n*tgt := by
    obtain ⟨n,h⟩:=Octics.localized_octic_powers r hfat j
    obtain ⟨p,hp⟩:= (range_iff_ordinary _ _).mpr h
    exact ⟨n,p,by simpa [tgt,inj,W,map_mul,map_pow,mul_assoc] using hp⟩
  choose n p e using localReady
  let N := ∑ i,n i
  have leN (i : Fin 3) : n i≤N := Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let a (i : Fin 3) := others N i*U i^(N-n i)*p i
  have ae (i : Fin 3) : ψ (a i)=ψ (D N)*tgt := by
    dsimp only [a]; rw [map_mul,map_mul,e,←others_mul N i,map_mul,map_pow,psi_U,map_pow,psi_U]
    calc
      _ = ψ (others N i)*(W i^(N-n i)*W i^(n i))*tgt := by ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel (leN i)]
  have ta (i : Fin 3) : chartHigh N i (fun _ : Unit => a i) := by
    intro j hj; obtain ⟨l,hl⟩:=off_dvd N hj
    exact (high_iff ..).mpr ⟨fun _ => l*U i^(N-n i)*p i, by funext b; simp [a,hl]; ring⟩
  let dd : ℤ := (d:ℤ)-8*r+3*N
  let g (i : Fin 3) := part xw (fun _ : Unit => 0) dd (fun _ => a i)
  have he2 : (ψ (D N)).IsWeightedHomogeneous tw (3*(N:ℤ)) := by
    rw [D_eq]; simp only [map_mul,map_pow,psi_U]
    have hW (j : Fin 3) : (W j^N).IsWeightedHomogeneous tw (N:ℤ) := by
      simpa [W,tw] using (isWeightedHomogeneous_X ℂ tw (.inl j)).pow N
    convert ((hW 0).mul (hW 1)).mul (hW 2) using 1 <;> ring
  have targetHom : homogeneous tw (fun _ : Unit => 0) dd (fun _ => ψ (D N)*tgt) := by
    intro i; convert he2.mul htgt using 1 <;> simp [dd] <;> ring
  have go (i : Fin 3) : P0 (g i)=(fun _ => ψ (D N)*tgt) := by
    rw [show P0 (g i)=part tw (fun _ => 0) dd (P0 (fun _ => a i)) from respects_part _ _ _ _ P0 P0_hom _ _]
    rw [show P0 (fun _ => a i)=(fun _ => ψ (D N)*tgt) from funext (fun _ => ae i)]
    simp [part_of_hom targetHom]
  obtain ⟨G,hG,eG⟩:=patch_three N ((d:ℤ)-8*r) (by omega) g _ go
    (fun i j h => part_high _ _ (ta i j h)) (fun _ => part_hom _ _ _ _)
  obtain ⟨u,rfl⟩:=global_div N G hG
  apply (range_iff_ordinary ..).mp
  refine ⟨u (),?_⟩
  have eq := congrFun eG ()
  change ψ (D N * u ())=ψ (D N)*tgt at eq
  rw [map_mul] at eq
  exact mul_left_cancel₀ (psi_D_ne N) eq
end Klein49.Consequences.Rees
end
end

section
noncomputable section
namespace Klein49.Consequences.Rees
open MvPolynomial
/-- Uniform containment on homogeneous pieces implies actual ideal containment
for every polynomial in the indicated degree truncation, for every r including 0. -/
theorem saturation_of_uniform_hom (h : ∀ (r d : ℕ) {f:R}, f.IsHomogeneous d →
    f∈projectiveFat r → 8*r+Rees.C≤d → f∈Octics.B^r) :
    SaturationBound K Rees.C := by
  intro r f hf
  rw [←sum_homogeneousComponent f]
  apply Ideal.sum_mem
  intro d _
  let F:=homogeneousComponent d f
  have hF := every_fat_component K r d hf.1
  by_cases hd : 8*r+Rees.C ≤ d
  · have hb := h r d (homogeneousComponent_isHomogeneous _ _) ((projectiveFat_eq r).symm ▸ hF) hd
    exact Ideal.pow_right_mono Octics.B_le r hb
  · have hzero : F=0 := by
      ext e
      by_cases he : e.degree=d
      · have hz := hf.2 e (by omega)
        simp [F,coeff_homogeneousComponent,he,hz]
      · simp [F,coeff_homogeneousComponent,he]
    change F∈(fat K 1)^r
    rw [hzero]; exact Ideal.zero_mem _
theorem assertions_of_lower_and_uniform_hom
    (lower : ∀ m d, d∈degrees K m → 13*m≤2*d)
    (h : ∀ (r d : ℕ) {f:R}, f.IsHomogeneous d →
    f∈projectiveFat r → 8*r+Rees.C≤d → f∈Octics.B^r) :
    OriginalIdealAssertions := assertions_of_geom_and_regular lower (saturation_of_uniform_hom @h)
#print axioms saturation_of_uniform_hom
#print axioms assertions_of_lower_and_uniform_hom
/-- The uniform regularity bound for ordinary powers of the literal 49-point ideal. -/
theorem ordinary_saturation : SaturationBound K Rees.C :=
  saturation_of_uniform_hom (fun r d {_} hf hfat hd => uniform_hom r d hf hfat hd)

/-- The only input here is the geometric lower bound, discharged independently in NefFinal. -/
theorem original_assertions_of_geometric_lower (lower : ∀ m d, d ∈ degrees K m → 13*m ≤ 2*d) :
    OriginalIdealAssertions := assertions_of_geom_and_regular lower ordinary_saturation

#print axioms ordinary_saturation
#print axioms original_assertions_of_geometric_lower
end Klein49.Consequences.Rees
end
end

section
noncomputable section
namespace Klein49.Nef.JetTransfer
open MvPolynomial Klein49.Incidence
attribute [local instance] MvPolynomial.gradedAlgebra
/-- The projective-plane all-forms criterion, over ℂ, with completely
independent orders at all 49 actual Klein points. -/
theorem klein49_allForms_nef : AllFormsNef :=
  allForms_of_irreducible Klein49.F13.section_irreducible
/-- All exceptional curves and strict transforms of ALL irreducible plane curves. -/
theorem klein49_all_curves_numeric : ∀ C:CurveCode,0≤degreeOn C :=
  nef_on_every_code klein49_allForms_nef
theorem klein49_every_prime_curve : ∀ C:PrimeCurve,0≤pair Dclass (primeClass C) :=
  primeClass_nonneg klein49_allForms_nef
theorem klein49_height_one_primes :
    (∀ i,0 ≤ pair Dclass (Ecurve i)) ∧ ∀ I : Ideal (R ℂ), ∀ [hI:I.IsPrime],
     I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℂ) → I.height=1 →
     ∃ (d:ℕ) (q:R ℂ), Irreducible q ∧ q.IsHomogeneous d ∧ I=Ideal.span {q} ∧
       0 ≤ pair Dclass (strictClass d q) := D_all_exceptional_and_plane_primes klein49_allForms_nef
theorem klein49_waldschmidt_13_over_2 :
    Klein49.Consequences.WaldschmidtIs Klein49.Consequences.K (13/2) :=
  waldschmidt_of_irreducible Klein49.F13.section_irreducible
/-- Exact equivalence between the numerical nef criterion and all-form mixed
multiplicity inequalities; this is not a statement about one orbit of curves. -/
theorem klein49_nef_criterion_both_directions : AllFormsNef ↔ ∀ C:CurveCode,0≤degreeOn C :=
  allForms_iff_all_curves

/-- All three conclusions of the manuscript, using its point-ideal definitions
and the numerical curve presentation of the smooth blowup. -/
theorem klein49_manuscript_assertions :
    (∀ C:CurveCode,0≤degreeOn C) ∧ Klein49.Consequences.WaldschmidtIs Klein49.Consequences.K (13/2) ∧
    Klein49.Consequences.asymptoticResurgence Klein49.Consequences.K=16/13 :=
  ⟨klein49_all_curves_numeric,Klein49.Consequences.Rees.original_assertions_of_geometric_lower
    (lower_of_mixed klein49_allForms_nef)⟩
#print axioms klein49_nef_criterion_both_directions
#print axioms klein49_manuscript_assertions
#print axioms klein49_every_prime_curve
#print axioms klein49_allForms_nef
#print axioms klein49_all_curves_numeric
#print axioms klein49_height_one_primes
#print axioms klein49_waldschmidt_13_over_2
end Klein49.Nef.JetTransfer
end
end

#print axioms Klein49.Nef.JetTransfer.klein49_manuscript_assertions
