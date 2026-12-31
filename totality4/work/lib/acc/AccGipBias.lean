/-
  lib/acc/AccGipBias.lean — T46 shared library, P vs NP cell 5' (round 1570, route F1 step 4). The exact bias of
  generalized inner product, over any commutative ring. sgn b is -1 for true and 1 for false; allV k lists all 2^k
  Boolean vectors of length k; allT k r lists all r-tuples of them; gipT t is the XOR over the rows of the AND of
  each row. Then
    sum over allV k of sgn (AND v) + 2 = 2^k                                  (and_bias)
    sum over allT k r of sgn (gipT t) = (sum over allV k of sgn (AND v))^r     (gip_bias)
  so the signed sum of GIP over all r-tuples of k-bit rows is (2^k - 2)^r, the quantity the BNS bound averages.
  Sums are sL (AccDiscStep).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDiscIter
namespace LibAccGipBias
set_option autoImplicit false
open DetChain LibRing LibAccDiscStep

variable {R : Type} (K : CRing R)

def sgn (b : Bool) : R := cond b (K.neg K.one) K.one

def andL : List Bool → Bool
  | [] => true
  | b :: l => b && andL l

/-- prefix every vector by b. -/
def pre (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | v :: l => (b :: v) :: pre b l

def allV : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => pre true (allV k) ++ pre false (allV k)

/-- 2^k as a ring element. -/
def tk : Nat → R
  | 0 => K.one
  | k + 1 => K.add (tk k) (tk k)

theorem sL_app {X : Type} (f : X → R) : ∀ a b : List X, sL K f (a ++ b) = K.add (sL K f a) (sL K f b)
  | [], b => by show sL K f b = K.add K.zero (sL K f b); lib_ring
  | x :: a, b => by
    show K.add (f x) (sL K f (a ++ b)) = K.add (K.add (f x) (sL K f a)) (sL K f b)
    rw [sL_app f a b]; lib_ring

theorem sL_pre (f : List Bool → R) (b : Bool) : ∀ l, sL K f (pre b l) = sL K (fun v => f (b :: v)) l
  | [] => rfl
  | v :: l => by
    show K.add (f (b :: v)) (sL K f (pre b l)) = K.add (f (b :: v)) (sL K (fun v => f (b :: v)) l)
    rw [sL_pre f b l]

theorem cnt_allV : ∀ k, sL K (fun _ => K.one) (allV k) = tk K k
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | k + 1 => by
    show sL K (fun _ => K.one) (pre true (allV k) ++ pre false (allV k)) = K.add (tk K k) (tk K k)
    rw [sL_app, sL_pre, sL_pre]
    show K.add (sL K (fun _ => K.one) (allV k)) (sL K (fun _ => K.one) (allV k)) = _
    rw [cnt_allV k]

/-- **and_bias**: sum of sgn (AND v) over all k-bit vectors, plus 2, is 2^k. -/
theorem and_bias : ∀ k, K.add (sL K (fun v => sgn K (andL v)) (allV k)) (K.add K.one K.one) = tk K k
  | 0 => by show K.add (K.add (K.neg K.one) K.zero) (K.add K.one K.one) = K.one; lib_ring
  | k + 1 => by
    have ih := and_bias k
    show K.add (sL K (fun v => sgn K (andL v)) (pre true (allV k) ++ pre false (allV k))) (K.add K.one K.one)
      = K.add (tk K k) (tk K k)
    rw [sL_app, sL_pre, sL_pre]
    have e1 : sL K (fun v => sgn K (andL (true :: v))) (allV k) = sL K (fun v => sgn K (andL v)) (allV k) :=
      LibAccDiscStep.sL_congr K _ _ (fun v => rfl) (allV k)
    have e2 : sL K (fun v => sgn K (andL (false :: v))) (allV k) = sL K (fun _ => K.one) (allV k) :=
      LibAccDiscStep.sL_congr K _ _ (fun v => rfl) (allV k)
    rw [e1, e2, cnt_allV, ← ih]
    lib_ring

/-- all pairs v :: t with v from vs and t from ts. -/
def cr (ts : List (List (List Bool))) : List (List Bool) → List (List (List Bool))
  | [] => []
  | v :: vs => (ts.map (fun t => v :: t)) ++ cr ts vs

def allT (k : Nat) : Nat → List (List (List Bool))
  | 0 => [[]]
  | r + 1 => cr (allT k r) (allV k)

def gipT : List (List Bool) → Bool
  | [] => false
  | v :: t => xor (andL v) (gipT t)

theorem sgn_xor (a b : Bool) : sgn K (xor a b) = K.mul (sgn K a) (sgn K b) := by
  cases a <;> cases b
  · show K.one = K.mul K.one K.one; lib_ring
  · show K.neg K.one = K.mul K.one (K.neg K.one); lib_ring
  · show K.neg K.one = K.mul (K.neg K.one) K.one; lib_ring
  · show K.one = K.mul (K.neg K.one) (K.neg K.one); lib_ring

theorem sL_mapc (f : List (List Bool) → R) (v : List Bool) : ∀ ts : List (List (List Bool)),
    sL K f (ts.map (fun t => v :: t)) = sL K (fun t => f (v :: t)) ts
  | [] => rfl
  | t :: ts => by
    show K.add (f (v :: t)) (sL K f (ts.map (fun t => v :: t))) = K.add (f (v :: t)) (sL K (fun t => f (v :: t)) ts)
    rw [sL_mapc f v ts]

theorem sL_cr (ts : List (List (List Bool))) : ∀ vs : List (List Bool),
    sL K (fun t => sgn K (gipT t)) (cr ts vs)
      = K.mul (sL K (fun v => sgn K (andL v)) vs) (sL K (fun t => sgn K (gipT t)) ts)
  | [] => by show K.zero = K.mul K.zero _; lib_ring
  | v :: vs => by
    show sL K (fun t => sgn K (gipT t)) ((ts.map (fun t => v :: t)) ++ cr ts vs)
      = K.mul (K.add (sgn K (andL v)) (sL K (fun v => sgn K (andL v)) vs)) (sL K (fun t => sgn K (gipT t)) ts)
    rw [sL_app, sL_mapc, sL_cr ts vs]
    have e : sL K (fun t => sgn K (gipT (v :: t))) ts = K.mul (sgn K (andL v)) (sL K (fun t => sgn K (gipT t)) ts) := by
      rw [LibAccDiscStep.mul_sL]
      exact LibAccDiscStep.sL_congr K _ _ (fun t => sgn_xor K (andL v) (gipT t)) ts
    rw [e]; lib_ring

def pw (x : R) : Nat → R
  | 0 => K.one
  | r + 1 => K.mul x (pw x r)

/-- **gip_bias**: the signed GIP sum over all r-tuples of k-bit rows is (signed AND sum)^r. -/
theorem gip_bias (k : Nat) : ∀ r, sL K (fun t => sgn K (gipT t)) (allT k r) = pw K (sL K (fun v => sgn K (andL v)) (allV k)) r
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | r + 1 => by
    show sL K (fun t => sgn K (gipT t)) (cr (allT k r) (allV k)) = K.mul _ (pw K _ r)
    rw [sL_cr, gip_bias k r]

end LibAccGipBias

#print axioms LibAccGipBias.sL_app
#print axioms LibAccGipBias.sL_pre
#print axioms LibAccGipBias.cnt_allV
#print axioms LibAccGipBias.and_bias
#print axioms LibAccGipBias.sgn_xor
#print axioms LibAccGipBias.sL_mapc
#print axioms LibAccGipBias.sL_cr
#print axioms LibAccGipBias.gip_bias
