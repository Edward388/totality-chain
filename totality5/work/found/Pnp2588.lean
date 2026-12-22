/-
  T330 piece 2588. found/Pnp2588 -- W53 attack (f), step f3b: a MOD_6 bottom gate as a short F_3 character sum.
  Polynomials are lists of (coefficient, mask) and are evaluated by Pnp2587.evalL; concatenation adds, smul scales,
  mulP multiplies (masks xor, ev_mulP). An input bit is t + chi_{e_j} (bit_var), so the residue of a linear form
  L = sum_j a_j x_j is a list of 2n terms (ev_lin). A period-3 function of L is a quadratic in L (interp3), and the
  parity of L is chi_A with A = odd coefficients (chi_par). So a period-6 gate F(L) is a list of
  4(1 + 2n + 4n^2) terms (gate3_id, len_gateP).
    * Poly, zm, chi_zm, ev_app, smul, ev_smul, mulT, m4', ev_mulT, mulP, ev_mulP, len_app, len_smul, len_mulT,
      len_mulP, ofN, ofN_add, ofN3, ej, chi_ej, bit_var, linP, ofN_cond, rearr, ev_lin, len_lin, q1, q2, ip3,
      interp3, gPoly, ev_gPoly, len_gPoly, chi_par, bit_cond3, evP, odP, ev_evP, ev_odP, fF, gF, gateP, gate3_id,
      len_gateP.
  CIC dependence: none.
-/
import found.Pnp2587
import found.Pnp2583
namespace Found.Pnp2588
set_option autoImplicit false
open Found.Pnp2587 (F3 add mul bit sgn chi evalL chi_mul sgn_xor mul_assoc distL distR mul_one mul_zero add_zero)
open Found.Pnp2587.F3
open Found.Pnp2578 (lsum per3)
open Found.Pnp2579 (Gate gval)
open Found.Pnp2583 (par par_add par_cond per6_split g0_per g1_per)

abbrev Poly := List (F3 × (Nat -> Bool))

def zm : Nat -> Bool := fun _ => false

theorem chi_zm (y : Nat -> Bool) : forall n : Nat, chi zm y n = o
  | 0 => rfl
  | n + 1 => by show mul (chi zm y n) (sgn (false && y n)) = o; rw [chi_zm y n]; rfl

theorem ev_app (N : Nat) (y : Nat -> Bool) : forall p q : Poly, evalL N (p ++ q) y = add (evalL N p y) (evalL N q y)
  | [], q => rfl
  | r :: p, q => by
    show add _ (evalL N (p ++ q) y) = add (add _ (evalL N p y)) (evalL N q y)
    rw [ev_app N y p q, Found.Pnp2587.add_assoc]

def smul (c : F3) : Poly -> Poly
  | [] => []
  | r :: p => (mul c r.1, r.2) :: smul c p

theorem ev_smul (N : Nat) (y : Nat -> Bool) (c : F3) : forall p : Poly, evalL N (smul c p) y = mul c (evalL N p y)
  | [] => (mul_zero c).symm
  | r :: p => by
    show add (mul (mul c r.1) (chi r.2 y N)) (evalL N (smul c p) y) = mul c (add (mul r.1 (chi r.2 y N)) (evalL N p y))
    rw [ev_smul N y c p, distL, mul_assoc]

def mulT (q : F3 × (Nat -> Bool)) : Poly -> Poly
  | [] => []
  | r :: p => (mul q.1 r.1, fun i => xor (q.2 i) (r.2 i)) :: mulT q p

theorem m4' (A B C D : F3) : mul (mul A B) (mul C D) = mul (mul A C) (mul B D) := Found.Pnp2587.m4 A B C D

theorem ev_mulT (N : Nat) (y : Nat -> Bool) (q : F3 × (Nat -> Bool)) : forall p : Poly,
    evalL N (mulT q p) y = mul (mul q.1 (chi q.2 y N)) (evalL N p y)
  | [] => (mul_zero _).symm
  | r :: p => by
    show add (mul (mul q.1 r.1) (chi (fun i => xor (q.2 i) (r.2 i)) y N)) (evalL N (mulT q p) y) =
      mul (mul q.1 (chi q.2 y N)) (add (mul r.1 (chi r.2 y N)) (evalL N p y))
    rw [ev_mulT N y q p, distL, m4', chi_mul]

def mulP : Poly -> Poly -> Poly
  | [], _ => []
  | q :: p, r => mulT q r ++ mulP p r

theorem ev_mulP (N : Nat) (y : Nat -> Bool) : forall p r : Poly, evalL N (mulP p r) y = mul (evalL N p y) (evalL N r y)
  | [], _ => rfl
  | q :: p, r => by
    show evalL N (mulT q r ++ mulP p r) y = mul (add (mul q.1 (chi q.2 y N)) (evalL N p y)) (evalL N r y)
    rw [ev_app, ev_mulT, ev_mulP N y p r, distR]

theorem len_app {A : Type} : forall l1 l2 : List A, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = l1.length + 1 + l2.length
    rw [len_app l1 l2]; lib_nat

theorem len_smul (c : F3) : forall p : Poly, (smul c p).length = p.length
  | [] => rfl
  | _ :: p => by show (smul c p).length + 1 = p.length + 1; rw [len_smul c p]

theorem len_mulT (q : F3 × (Nat -> Bool)) : forall p : Poly, (mulT q p).length = p.length
  | [] => rfl
  | _ :: p => by show (mulT q p).length + 1 = p.length + 1; rw [len_mulT q p]

theorem len_mulP : forall p r : Poly, (mulP p r).length = p.length * r.length
  | [], _ => (Nat.zero_mul _).symm
  | q :: p, r => by
    show (mulT q r ++ mulP p r).length = (p.length + 1) * r.length
    rw [len_app, len_mulT, len_mulP p r]; lib_nat

def ofN : Nat -> F3
  | 0 => z
  | k + 1 => add (ofN k) o

theorem ofN_add (u : Nat) : forall v : Nat, ofN (u + v) = add (ofN u) (ofN v)
  | 0 => (add_zero _).symm
  | v + 1 => by
    show add (ofN (u + v)) o = add (ofN u) (add (ofN v) o)
    rw [ofN_add u v, Found.Pnp2587.add_assoc]

theorem ofN3 (v : Nat) : ofN (v + 3) = ofN v := by
  rw [ofN_add]; exact add_zero _

def ej (j : Nat) (i : Nat) : Bool := Nat.beq i j

theorem chi_ej (j : Nat) (y : Nat -> Bool) : forall N : Nat, chi (ej j) y N = cond (Nat.blt j N) (sgn (y j)) o
  | 0 => by show o = cond (Nat.blt j 0) _ o; rw [Found.Pnp2587.blt_f (Nat.zero_le j)]; rfl
  | N + 1 => by
    show mul (chi (ej j) y N) (sgn (Nat.beq N j && y N)) = cond (Nat.blt j (N + 1)) (sgn (y j)) o
    rw [chi_ej j y N]
    cases Nat.lt_or_ge j N with
    | inl l =>
      have hb : Nat.beq N j = false := Found.Pnp2587.beq_ne' (fun e => Nat.lt_irrefl N (by rw [e] at l ⊢; exact l))
      rw [Found.Pnp2587.blt_t l, Found.Pnp2587.blt_t (Nat.lt_succ_of_lt l), hb]; exact mul_one _
    | inr g =>
      cases Found.Pnp2566.le_cases N j g with
      | inl e =>
        rw [e, Found.Pnp2587.blt_f (Nat.le_refl j), Found.Pnp2565.beq_self, Found.Pnp2587.blt_t (Nat.lt_succ_self j)]
        exact Found.Pnp2587.one_mul _
      | inr l =>
        have hb : Nat.beq N j = false := Found.Pnp2587.beq_ne' (fun e => Nat.lt_irrefl j (by rw [e] at l; exact l))
        rw [Found.Pnp2587.blt_f g, hb, Found.Pnp2587.blt_f (Nat.succ_le_of_lt l)]; rfl

theorem bit_var (b : Bool) : bit b = add t (sgn b) := by cases b <;> rfl

def linP (a : Nat -> Nat) : Nat -> Poly
  | 0 => []
  | k + 1 => (mul (ofN (a k)) t, zm) :: (ofN (a k), ej k) :: linP a k

theorem ofN_cond (b : Bool) (A : Nat) : ofN (cond b A 0) = mul (ofN A) (bit b) := by
  cases b with
  | true => exact (mul_one _).symm
  | false => exact (mul_zero _).symm

theorem rearr (A X E : F3) : add E (mul A (add t X)) = add (mul (mul A t) o) (add (mul A X) E) := by
  cases A <;> cases X <;> cases E <;> rfl

theorem ev_lin (N : Nat) (a : Nat -> Nat) (y : Nat -> Bool) : forall k, k ≤ N -> evalL N (linP a k) y = ofN (lsum a y k)
  | 0, _ => rfl
  | k + 1, hk => by
    show add (mul (mul (ofN (a k)) t) (chi zm y N)) (add (mul (ofN (a k)) (chi (ej k) y N)) (evalL N (linP a k) y)) =
      ofN (lsum a y k + cond (y k) (a k) 0)
    rw [ev_lin N a y k (Nat.le_of_succ_le hk), chi_zm, chi_ej, Found.Pnp2587.blt_t hk, ofN_add, ofN_cond, bit_var, rearr]
    rfl

theorem len_lin (a : Nat -> Nat) : forall k, (linP a k).length = 2 * k
  | 0 => rfl
  | k + 1 => by
    show (linP a k).length + 1 + 1 = 2 * (k + 1)
    rw [len_lin a k]; lib_nat

/-- Interpolation coefficients over F_3. -/
def q1 (_f0 f1 f2 : Bool) : F3 := add (bit f2) (mul t (bit f1))
def q2 (f0 f1 f2 : Bool) : F3 := mul t (add (bit f0) (add (bit f1) (bit f2)))

def ip3 (f0 f1 f2 : Bool) (v : F3) : F3 := add (bit f0) (add (mul (q1 f0 f1 f2) v) (mul (q2 f0 f1 f2) (mul v v)))

theorem interp3 (G : Nat -> Bool) (hG : forall v, G (v + 3) = G v) : forall v, bit (G v) = ip3 (G 0) (G 1) (G 2) (ofN v) :=
  per3 _ (by unfold ip3 q1 q2; cases G 0 <;> cases G 1 <;> cases G 2 <;> rfl)
    (by unfold ip3 q1 q2; cases G 0 <;> cases G 1 <;> cases G 2 <;> rfl)
    (by unfold ip3 q1 q2; cases G 0 <;> cases G 1 <;> cases G 2 <;> rfl)
    (fun v h => by rw [hG v, ofN3]; exact h)

def gPoly (f0 f1 f2 : Bool) (lin : Poly) : Poly :=
  (bit f0, zm) :: (smul (q1 f0 f1 f2) lin ++ smul (q2 f0 f1 f2) (mulP lin lin))

theorem ev_gPoly (N : Nat) (y : Nat -> Bool) (f0 f1 f2 : Bool) (lin : Poly) :
    evalL N (gPoly f0 f1 f2 lin) y = ip3 f0 f1 f2 (evalL N lin y) := by
  show add (mul (bit f0) (chi zm y N)) (evalL N (smul _ lin ++ smul _ (mulP lin lin)) y) = _
  rw [chi_zm, mul_one, ev_app, ev_smul, ev_smul, ev_mulP]; rfl

theorem len_gPoly (f0 f1 f2 : Bool) (lin : Poly) : (gPoly f0 f1 f2 lin).length = 1 + (lin.length + lin.length * lin.length) := by
  show (smul _ lin ++ smul _ (mulP lin lin)).length + 1 = _
  rw [len_app, len_smul, len_smul, len_mulP, Nat.add_comm]

theorem chi_par (a : Nat -> Nat) (y : Nat -> Bool) : forall N, chi (fun j => par (a j)) y N = sgn (par (lsum a y N))
  | 0 => rfl
  | N + 1 => by
    show mul (chi (fun j => par (a j)) y N) (sgn (par (a N) && y N)) = sgn (par (lsum a y N + cond (y N) (a N) 0))
    rw [chi_par a y N, sgn_xor, par_add, par_cond, Bool.and_comm]

theorem bit_cond3 (p A B : Bool) :
    bit (cond p B A) = add (mul (bit A) (add t (mul t (sgn p)))) (mul (bit B) (add t (sgn p))) := by
  cases p <;> cases A <;> cases B <;> rfl

def evP (A : Nat -> Bool) : Poly := [(t, zm), (t, A)]
def odP (A : Nat -> Bool) : Poly := [(t, zm), (o, A)]

theorem ev_evP (N : Nat) (y A : Nat -> Bool) : evalL N (evP A) y = add t (mul t (chi A y N)) := by
  show add (mul t (chi zm y N)) (add (mul t (chi A y N)) z) = _
  rw [chi_zm, add_zero]; rfl

theorem ev_odP (N : Nat) (y A : Nat -> Bool) : evalL N (odP A) y = add t (chi A y N) := by
  show add (mul t (chi zm y N)) (add (mul o (chi A y N)) z) = _
  rw [chi_zm, add_zero]; rfl

def fF (F : Nat -> Bool) (i : Nat) : Bool := F (4 * i)
def gF (F : Nat -> Bool) (i : Nat) : Bool := F (4 * i + 3)

def gateP (N : Nat) (g : Gate) : Poly :=
  mulP (gPoly (fF g.2 0) (fF g.2 1) (fF g.2 2) (linP g.1 N)) (evP (fun j => par (g.1 j))) ++
  mulP (gPoly (gF g.2 0) (gF g.2 1) (gF g.2 2) (linP g.1 N)) (odP (fun j => par (g.1 j)))

/-- **A period-6 gate is a short F_3 character sum.** -/
theorem gate3_id (N : Nat) (g : Gate) (hp : forall v, g.2 (v + 6) = g.2 v) (y : Nat -> Bool) :
    bit (gval N g y) = evalL N (gateP N g) y := by
  show bit (g.2 (lsum g.1 y N)) = _
  unfold gateP
  rw [ev_app, ev_mulP, ev_mulP, ev_gPoly, ev_gPoly, ev_evP, ev_odP, ev_lin N g.1 y N (Nat.le_refl N), chi_par,
    per6_split g.2 hp, bit_cond3]
  rw [<- interp3 (fF g.2) (g0_per g.2 hp), <- interp3 (gF g.2) (g1_per g.2 hp)]
  rfl

theorem len_gateP (N : Nat) (g : Gate) : (gateP N g).length = 4 * (1 + (2 * N + 2 * N * (2 * N))) := by
  unfold gateP
  rw [len_app, len_mulP, len_mulP, len_gPoly, len_gPoly, len_lin]
  show (1 + (2 * N + 2 * N * (2 * N))) * 2 + (1 + (2 * N + 2 * N * (2 * N))) * 2 = _
  lib_nat

end Found.Pnp2588

#print axioms Found.Pnp2588.chi_zm
#print axioms Found.Pnp2588.ev_app
#print axioms Found.Pnp2588.ev_smul
#print axioms Found.Pnp2588.m4'
#print axioms Found.Pnp2588.ev_mulT
#print axioms Found.Pnp2588.ev_mulP
#print axioms Found.Pnp2588.len_app
#print axioms Found.Pnp2588.len_smul
#print axioms Found.Pnp2588.len_mulT
#print axioms Found.Pnp2588.len_mulP
#print axioms Found.Pnp2588.ofN_add
#print axioms Found.Pnp2588.ofN3
#print axioms Found.Pnp2588.chi_ej
#print axioms Found.Pnp2588.bit_var
#print axioms Found.Pnp2588.ofN_cond
#print axioms Found.Pnp2588.rearr
#print axioms Found.Pnp2588.ev_lin
#print axioms Found.Pnp2588.len_lin
#print axioms Found.Pnp2588.interp3
#print axioms Found.Pnp2588.ev_gPoly
#print axioms Found.Pnp2588.len_gPoly
#print axioms Found.Pnp2588.chi_par
#print axioms Found.Pnp2588.bit_cond3
#print axioms Found.Pnp2588.ev_evP
#print axioms Found.Pnp2588.ev_odP
#print axioms Found.Pnp2588.gate3_id
#print axioms Found.Pnp2588.len_gateP
