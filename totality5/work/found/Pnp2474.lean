/-
  T330 piece 2474. found/Pnp2474 -- W37 tool (k), step 2: a large OR as t squared random F_3 sums, with exact error count.
  Walls avoided: W43 (the OR gate of any fan-in becomes a product of t factors 1 - (sum_j rho_j b_j)^2, so its F_3
  character count grows like (S^2+1)^t, polynomially in the input count S, not exponentially in the fan-in), B6/W38, W8.
  For an input vector b and a tuple R of t vectors rho, apx R b = 1 - prod_r (1 - (rho . b)^2) in F_3. It equals the OR
  of b except when every rho . b = 0 (apx_ok); for b = 0 it is exact (apx_zero); for b /= 0 of length s+1 the bad tuples
  are exactly (3^s)^t of the (3^(s+1))^t (bad_count), i.e. error probability 3^(-t).
    * sq, fac_cases, fac, prodE, apx, orB, AllZ, dot_or, prodE_one, prodE_zero, orB_cases, allz, apx_ok, apx_zero, pre, allT, bz, cntA, ar_cond, cntA_map,
      cntA_app, cntA_pre, len_pre, len_allT, bz_allz, apx_good, bad_count.
  CIC dependence: none.
-/
import found.Pnp2473
import lib.Semi
namespace Found.Pnp2474
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2473

def sq (z : Z3) : Z3 := zmul z z

/-- One factor: 1 - (rho . b)^2, which is 1 iff rho . b = 0. -/
def fac (r : List Z3) (b : List Bool) : Z3 := zadd a1 (zmul a2 (sq (dot r b)))

def prodE (b : List Bool) : List (List Z3) -> Z3
  | [] => a1
  | r :: R => zmul (fac r b) (prodE b R)

/-- The approximation of OR. -/
def apx (R : List (List Z3)) (b : List Bool) : Z3 := zadd a1 (zmul a2 (prodE b R))

def orB : List Bool -> Bool
  | [] => false
  | x :: r => x || orB r

def embB : Bool -> Z3
  | false => a0
  | true => a1

/-- Every rho of R has rho . b = 0. -/
def AllZ (b : List Bool) : List (List Z3) -> Prop
  | [] => True
  | r :: R => dot r b = a0 /\ AllZ b R

theorem fac_cases : forall z : Z3, zadd a1 (zmul a2 (sq z)) = cond (zeq z a0) a1 a0 := by
  intro z; cases z <;> rfl

theorem dot_or : forall (r : List Z3) (b : List Bool), orB b = false -> dot r b = a0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | v :: r, bb :: bs, h => by
    cases bb with
    | true => exact Bool.noConfusion h
    | false =>
      show zadd a0 (dot r bs) = a0
      rw [dot_or r bs h]; rfl

theorem prodE_one (b : List Bool) : forall R : List (List Z3), AllZ b R -> prodE b R = a1
  | [], _ => rfl
  | r :: R, h => by
    show zmul (zadd a1 (zmul a2 (sq (dot r b)))) (prodE b R) = a1
    rw [h.1, prodE_one b R h.2]; rfl

theorem prodE_zero (b : List Bool) : forall R : List (List Z3), (AllZ b R -> False) -> prodE b R = a0
  | [], h => (h True.intro).elim
  | r :: R, h => by
    show zmul (zadd a1 (zmul a2 (sq (dot r b)))) (prodE b R) = a0
    rw [fac_cases]
    cases e : zeq (dot r b) a0 with
    | false => cases prodE b R <;> rfl
    | true =>
      have hz : dot r b = a0 := by
        revert e; cases dot r b <;> intro e
        · rfl
        · exact Bool.noConfusion e
        · exact Bool.noConfusion e
      rw [prodE_zero b R (fun h2 => h ⟨hz, h2⟩)]; rfl

theorem orB_cases : forall b : List Bool, orB b = false \/ orB b = true := by
  intro b; cases orB b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem allz (b : List Bool) (h0 : orB b = false) : forall R : List (List Z3), AllZ b R
  | [] => True.intro
  | r :: R => ⟨dot_or r b h0, allz b h0 R⟩

/-- **The approximation is exact unless every random sum vanishes.** -/
theorem apx_ok (R : List (List Z3)) (b : List Bool) (h : AllZ b R -> False) : apx R b = embB (orB b) := by
  cases orB_cases b with
  | inl h0 => exact (h (allz b h0 R)).elim
  | inr h1 =>
    show zadd a1 (zmul a2 (prodE b R)) = embB (orB b)
    rw [prodE_zero b R h, h1]; rfl

/-- **Exact on the zero vector.** -/
theorem apx_zero (R : List (List Z3)) (b : List Bool) (h0 : orB b = false) : apx R b = embB (orB b) := by
  show zadd a1 (zmul a2 (prodE b R)) = embB (orB b)
  rw [prodE_one b R (allz b h0 R), h0]; rfl

/-- All tuples: r :: M for r in L, M in Ms. -/
def pre : List (List Z3) -> List (List (List Z3)) -> List (List (List Z3))
  | [], _ => []
  | r :: L, Ms => Ms.map (List.cons r) ++ pre L Ms

def allT (s : Nat) : Nat -> List (List (List Z3))
  | 0 => [[]]
  | t + 1 => pre (allZ s) (allT s t)

/-- Is every sum zero (as a Boolean). -/
def bz (b : List Bool) : List (List Z3) -> Bool
  | [] => true
  | r :: R => zeq (dot r b) a0 && bz b R

def cntA (b : List Bool) : List (List (List Z3)) -> Nat
  | [] => 0
  | R :: Ms => cond (bz b R) 1 0 + cntA b Ms

theorem cntA_app (b : List Bool) : forall L M : List (List (List Z3)), cntA b (L ++ M) = cntA b L + cntA b M
  | [], M => (Nat.zero_add _).symm
  | R :: L, M => by
    show cond (bz b R) 1 0 + cntA b (L ++ M) = cond (bz b R) 1 0 + cntA b L + cntA b M
    rw [cntA_app b L M]; generalize cond (bz b R) 1 0 = a; generalize cntA b L = p; generalize cntA b M = q; lib_nat

theorem ar_cond : forall (u v : Bool) (q : Nat), cond (u && v) 1 0 + cond u 1 0 * q = cond u 1 0 * (cond v 1 0 + q)
  | false, _, q => by show 0 + 0 * q = 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
  | true, v, q => by show cond v 1 0 + 1 * q = 1 * (cond v 1 0 + q); rw [Nat.one_mul, Nat.one_mul]

theorem cntA_map (b : List Bool) (r : List Z3) : forall Ms : List (List (List Z3)),
    cntA b (Ms.map (List.cons r)) = cond (zeq (dot r b) a0) 1 0 * cntA b Ms
  | [] => (Nat.mul_zero _).symm
  | R :: Ms => by
    show cond (zeq (dot r b) a0 && bz b R) 1 0 + cntA b (Ms.map (List.cons r)) =
      cond (zeq (dot r b) a0) 1 0 * (cond (bz b R) 1 0 + cntA b Ms)
    rw [cntA_map b r Ms]
    exact ar_cond _ _ _

theorem cntA_pre (b : List Bool) (Ms : List (List (List Z3))) : forall L : List (List Z3),
    cntA b (pre L Ms) = cntC b a0 L * cntA b Ms
  | [] => (Nat.zero_mul _).symm
  | r :: L => by
    show cntA b (Ms.map (List.cons r) ++ pre L Ms) = (cond (zeq (dot r b) a0) 1 0 + cntC b a0 L) * cntA b Ms
    rw [cntA_app, cntA_map, cntA_pre b Ms L]
    generalize cond (zeq (dot r b) a0) 1 0 = a; generalize cntC b a0 L = p; generalize cntA b Ms = q; lib_nat

theorem len_pre (Ms : List (List (List Z3))) : forall L : List (List Z3), (pre L Ms).length = L.length * Ms.length
  | [] => (Nat.zero_mul _).symm
  | r :: L => by
    show (Ms.map (List.cons r) ++ pre L Ms).length = (L.length + 1) * Ms.length
    rw [len_app', len_map', len_pre Ms L]; generalize L.length = a; generalize Ms.length = q; lib_nat

theorem len_allT (s : Nat) : forall t : Nat, (allT s t).length = (3 ^ s) ^ t
  | 0 => rfl
  | t + 1 => by
    show (pre (allZ s) (allT s t)).length = (3 ^ s) ^ (t + 1)
    rw [len_pre, len_allZ, len_allT s t, Nat.pow_succ, Nat.mul_comm]

/-- A tuple outside the counted bad set gives the exact OR. -/
theorem bz_allz (b : List Bool) : forall R : List (List Z3), AllZ b R -> bz b R = true
  | [], _ => rfl
  | r :: R, h => by
    show (zeq (dot r b) a0 && bz b R) = true
    rw [h.1, bz_allz b R h.2]; rfl

theorem apx_good (R : List (List Z3)) (b : List Bool) (h : bz b R = false) : apx R b = embB (orB b) :=
  apx_ok R b (fun hz => Bool.noConfusion ((bz_allz b R hz).symm.trans h))

/-- **Error count**: for b /= 0 of length s+1, exactly (3^s)^t of the (3^(s+1))^t tuples make every sum vanish. -/
theorem bad_count (s : Nat) (b : List Bool) (hl : b.length = s + 1) (hb : HasT b) : forall t : Nat,
    cntA b (allT (s + 1) t) = (3 ^ s) ^ t
  | 0 => rfl
  | t + 1 => by
    show cntA b (pre (allZ (s + 1)) (allT (s + 1) t)) = (3 ^ s) ^ (t + 1)
    rw [cntA_pre, cnt_uni s b hl hb a0, bad_count s b hl hb t, Nat.pow_succ, Nat.mul_comm]

end Found.Pnp2474

#print axioms Found.Pnp2474.fac_cases
#print axioms Found.Pnp2474.dot_or
#print axioms Found.Pnp2474.prodE_one
#print axioms Found.Pnp2474.prodE_zero
#print axioms Found.Pnp2474.orB_cases
#print axioms Found.Pnp2474.allz
#print axioms Found.Pnp2474.apx_ok
#print axioms Found.Pnp2474.apx_zero
#print axioms Found.Pnp2474.cntA_app
#print axioms Found.Pnp2474.ar_cond
#print axioms Found.Pnp2474.cntA_map
#print axioms Found.Pnp2474.cntA_pre
#print axioms Found.Pnp2474.len_pre
#print axioms Found.Pnp2474.len_allT
#print axioms Found.Pnp2474.bz_allz
#print axioms Found.Pnp2474.apx_good
#print axioms Found.Pnp2474.bad_count
