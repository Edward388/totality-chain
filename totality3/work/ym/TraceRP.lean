/-
  ym/TraceRP — T45C-g7b: reflection positivity of the Wilson crossing kernel for every gauge group G ⊂ U(N), on
  rational complex matrices: for c_k ≥ 0, every F and every finite list xs,
      Σ_{x,y ∈ xs} F(x) F(y) Σ_{k<M} c_k (Re tr(x y*))^k ≥ 0.
  Re tr(x y*) = Σ_{ij} (Re x_ij Re y_ij + Im x_ij Im y_ij) is a Gram kernel on the 2N² real coordinates, so
  WilsonGram.wilson_rp applies.
    posQ           the positivity predicate of the rationals (LibRat.ratPos)
    coordL, coordV the 2N² real coordinates of a matrix
    dot_rtr        Σ_a v_a(x) v_a(y) = Re tr(x y*)
    trace_rp       the positivity above
  Lean 4 core only, no axioms.
-/
import ym.WilsonGram
import ym.PlaqAlg
import lib.RatField
import stmt.clay.ExpCoef

namespace TraceRP

open LibRat Open.YangMills Open.YangMillsC PlaqAlg YMChain

/-- the positivity predicate of the rationals -/
def posQ : Positivity ratR where
  nn := NN
  nn_sq := ratPos.nn_sq
  nn_add := ratPos.nn_add
  nn_mul := ratPos.nn_mul
  nn_zero := ⟨0, rfl⟩

/-- the real coordinates (i, j, imaginary?) of an N × N complex matrix -/
def coordL (N : Nat) : List (Nat × Nat × Bool) :=
  (pairs N).flatMap (fun p => [(p.1, p.2, false), (p.1, p.2, true)])

def coordV (x : CQ) (a : Nat × Nat × Bool) : Q := cond a.2.2 (x a.1 a.2.1).2 (x a.1 a.2.1).1

theorem sumK_flatMap {A B : Type} (f : B → Q) (g : A → List B) :
    ∀ l : List A, sumK ratR f (l.flatMap g) = sumK ratR (fun a => sumK ratR f (g a)) l
  | [] => rfl
  | a :: l => by
    show sumK ratR f (g a ++ l.flatMap g) = ratR.add (sumK ratR f (g a)) (sumK ratR (fun a => sumK ratR f (g a)) l)
    rw [sumK_append, sumK_flatMap f g l]

theorem sumK_map {A B : Type} (f : B → Q) (g : A → B) :
    ∀ l : List A, sumK ratR f (l.map g) = sumK ratR (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by
    show ratR.add (f (g a)) (sumK ratR f (l.map g)) = ratR.add (f (g a)) (sumK ratR (fun a => f (g a)) l)
    rw [sumK_map f g l]

theorem sumK_sum (f : Nat → Q) : ∀ l : List Nat, sumK ratR f l = LibSum.sum SQ f l
  | [] => rfl
  | a :: l => by
    show ratR.add (f a) (sumK ratR f l) = ratR.add (f a) (LibSum.sum SQ f l)
    rw [sumK_sum f l]

theorem rngL_eq : ∀ n : Nat, ExpCoef.rngL n = LibSum.rng n
  | 0 => rfl
  | n + 1 => by
    show ExpCoef.rngL n ++ [n] = LibSum.rng n ++ [n]
    rw [rngL_eq n]

theorem sumK_range (n : Nat) (f : Nat → Q) : sumK ratR f (List.range n) = sQ n f := by
  rw [ExpCoef.range_eq, rngL_eq, sumK_sum]; rfl

/-- **the dot product of the real coordinates is Re tr(x y*)** -/
theorem dot_rtr (N : Nat) (x y : CQ) :
    sumK ratR (fun a => ratR.mul (coordV x a) (coordV y a)) (coordL N) = rtr N (qMul N x (qStar y)) := by
  rw [rtr_XYs]
  unfold coordL pairs
  rw [sumK_flatMap, sumK_flatMap, ← sumK_range]
  refine sumK_ext ratR _ _ (fun i => ?_) (List.range N)
  rw [sumK_map, ← sumK_range]
  refine sumK_ext ratR _ _ (fun j => ?_) (List.range N)
  show ratR.add (ratR.mul (x i j).1 (y i j).1) (ratR.add (ratR.mul (x i j).2 (y i j).2) ratR.zero) = pXY x y i j
  show _ = ratR.add (ratR.mul (x i j).1 (y i j).1) (ratR.mul (x i j).2 (y i j).2)
  generalize ratR.mul (x i j).1 (y i j).1 = u
  generalize ratR.mul (x i j).2 (y i j).2 = w
  lib_ring

/-- **reflection positivity of every truncation of the Wilson crossing kernel, every N** -/
theorem trace_rp (N : Nat) (c : Nat → Q) (hc : ∀ k, NN (c k)) (F : CQ → Q) (xs : List CQ) (M : Nat) :
    NN (sumK ratR (fun x => sumK ratR (fun y => ratR.mul (ratR.mul (F x) (F y))
      (WilsonGram.series ratR c (rtr N (qMul N x (qStar y))) M)) xs) xs) := by
  have h := WilsonGram.wilson_rp ratR posQ (coordL N) coordV c hc F xs M
  rw [sumK_ext ratR _ _ (fun x => sumK_ext ratR _ _ (fun y => by rw [dot_rtr]) xs)] at h
  exact h

end TraceRP

#print axioms TraceRP.posQ
#print axioms TraceRP.sumK_flatMap
#print axioms TraceRP.dot_rtr
#print axioms TraceRP.trace_rp
