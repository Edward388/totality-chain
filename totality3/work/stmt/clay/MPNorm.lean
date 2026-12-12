/-
  stmt/clay/MPNorm — T45C toolkit: a decision procedure for polynomial identity (PEq) of the polynomials of
  stmt/clay/GaugeGrp.  Normal form: sort the variables of each monomial, merge equal monomials, and check that
  every coefficient of nf(p - q) is zero; soundness: check p q = true → PEq p q.  Lean 4 core only, no axioms.
-/
import stmt.clay.GaugeGrpLem

namespace Open.YangMillsC.Norm

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem LibRing

/-- insert a variable into a sorted list -/
def ins (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: r => cond (Nat.ble v w) (v :: w :: r) (w :: ins v r)

def isort : List Nat → List Nat
  | [] => []
  | v :: r => ins v (isort r)

theorem ev_ins (ρ : Nat → Q) (v : Nat) : ∀ m, evMono ρ (ins v m) = mulQ (ρ v) (evMono ρ m)
  | [] => rfl
  | w :: r => by
    show evMono ρ (cond (Nat.ble v w) (v :: w :: r) (w :: ins v r)) = _
    cases Nat.ble v w with
    | true => rfl
    | false =>
      show ratR.mul (ρ w) (evMono ρ (ins v r)) = ratR.mul (ρ v) (ratR.mul (ρ w) (evMono ρ r))
      rw [ev_ins ρ v r]; show ratR.mul (ρ w) (ratR.mul (ρ v) (evMono ρ r)) = _; lib_ring

theorem ev_isort (ρ : Nat → Q) : ∀ m, evMono ρ (isort m) = evMono ρ m
  | [] => rfl
  | v :: r => by show evMono ρ (ins v (isort r)) = _; rw [ev_ins, ev_isort ρ r]; rfl

/-- equality test of variable lists -/
def lbeq : List Nat → List Nat → Bool
  | [], [] => true
  | v :: r, w :: s => Nat.beq v w && lbeq r s
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem lbeq_eq : ∀ m n, lbeq m n = true → m = n
  | [], [], _ => rfl
  | v :: r, w :: s, h => by
    have h' : (Nat.beq v w && lbeq r s) = true := h
    cases hv : Nat.beq v w with
    | false => rw [hv] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hv] at h'
      rw [Nat.eq_of_beq_eq_true hv, lbeq_eq r s h']
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

/-- add a term to a list of terms, merging with a term of the same monomial -/
def insT (c : Q) (m : List Nat) : MP → MP
  | [] => [(c, m)]
  | (d, n) :: r => cond (lbeq m n) ((addQ c d, n) :: r) ((d, n) :: insT c m r)

theorem ev_insT (ρ : Nat → Q) (c : Q) (m : List Nat) :
    ∀ L, evP ρ (insT c m L) = addQ (mulQ c (evMono ρ m)) (evP ρ L)
  | [] => rfl
  | (d, n) :: r => by
    show evP ρ (cond (lbeq m n) ((addQ c d, n) :: r) ((d, n) :: insT c m r)) = _
    cases h : lbeq m n with
    | true =>
      rw [lbeq_eq m n h]
      show ratR.add (ratR.mul (ratR.add c d) (evMono ρ n)) (evP ρ r) =
        ratR.add (ratR.mul c (evMono ρ n)) (ratR.add (ratR.mul d (evMono ρ n)) (evP ρ r))
      lib_ring
    | false =>
      show ratR.add (ratR.mul d (evMono ρ n)) (evP ρ (insT c m r)) =
        ratR.add (ratR.mul c (evMono ρ m)) (ratR.add (ratR.mul d (evMono ρ n)) (evP ρ r))
      rw [ev_insT ρ c m r]
      show ratR.add (ratR.mul d (evMono ρ n)) (ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r)) = _
      lib_ring

/-- the normal form -/
def nf : MP → MP
  | [] => []
  | (c, m) :: r => insT c (isort m) (nf r)

theorem ev_nf (ρ : Nat → Q) : ∀ p, evP ρ (nf p) = evP ρ p
  | [] => rfl
  | (c, m) :: r => by
    show evP ρ (insT c (isort m) (nf r)) = _
    rw [ev_insT, ev_isort, ev_nf ρ r]; rfl

/-- every coefficient has numerator 0 -/
def allZ : MP → Bool
  | [] => true
  | (c, _) :: r => decide (c.num = 0) && allZ r

theorem q_zero (x : Q) (h : x.num = 0) : x = zeroQ := LibRat.zero_eq x h

theorem ev_allZ (ρ : Nat → Q) : ∀ L, allZ L = true → evP ρ L = zeroQ
  | [], _ => rfl
  | (c, m) :: r, h => by
    have h' : (decide (c.num = 0) && allZ r) = true := h
    cases hc : decide (c.num = 0) with
    | false => rw [hc] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hc] at h'
      show ratR.add (ratR.mul c (evMono ρ m)) (evP ρ r) = ratR.zero
      rw [q_zero c (of_decide_eq_true hc), ev_allZ ρ r h']
      show ratR.add (ratR.mul ratR.zero (evMono ρ m)) ratR.zero = ratR.zero
      lib_ring

/-- the decision procedure -/
def check (p q : MP) : Bool := allZ (nf (mpSub p q))

/-- **soundness**: check p q = true gives the polynomial identity -/
theorem sound (p q : MP) (h : check p q = true) : PEq p q := by
  intro ρ
  have h0 := ev_allZ ρ _ h
  rw [ev_nf, evP_sub] at h0
  have e : evP ρ p = ratR.add (ratR.add (evP ρ p) (ratR.neg (evP ρ q))) (evP ρ q) := by
    generalize evP ρ p = a; generalize evP ρ q = b; lib_ring
  rw [e]
  have h1 : ratR.add (evP ρ p) (ratR.neg (evP ρ q)) = ratR.zero := h0
  rw [h1]
  generalize evP ρ q = b; show ratR.add ratR.zero b = b; lib_ring

end Open.YangMillsC.Norm

#print axioms Open.YangMillsC.Norm.ev_ins
#print axioms Open.YangMillsC.Norm.ev_isort
#print axioms Open.YangMillsC.Norm.lbeq_eq
#print axioms Open.YangMillsC.Norm.ev_insT
#print axioms Open.YangMillsC.Norm.ev_nf
#print axioms Open.YangMillsC.Norm.q_zero
#print axioms Open.YangMillsC.Norm.ev_allZ
#print axioms Open.YangMillsC.Norm.sound
