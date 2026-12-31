/-
  lib/acc/AccGateAF.lean — T46 shared library, P vs NP cell 5' (round 1594, route F12 step 1): one weighted ACC gate
  of modulus 3 as AF formulas (window 5's model found/Pnp815) with MOD 3, OR, AND and negation.
  A value v t (a natural number) is carried by three formulas e1 t, e2 t, en t that are true exactly when v t is 1 mod 3,
  2 mod 3, and nonzero. For weights w and S = sum over t < R of w t * v t:
    sum_test   evA (sT e1 e2 w R r) = [S mod 3 = r]  for r < 3 (a negated MOD 3 gate over repeated inputs)
    zero_test  evA (zT en w R)      = [S = 0]        (a negated OR over the inputs with nonzero weight)
    gate_af    for a gate h with h s = g (s mod 3) [s = 0], three formulas carry the value h S in the same way.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPnpBridge
import lib.acc.AccDep2Sep

namespace LibAccGateAF
open Found.Pnp815 LibMod LibAccFermatInd LibAccPnpBridge
open LibAccDep2Sep (gsum)

/-- the constant formulas. -/
def ttF : AF := .andG .nil
def ffF : AF := .orG .nil
def cB (b : Bool) : AF := match b with | true => ttF | false => ffF

theorem ev_cB (x : Nat → Bool) (b : Bool) : evA x (cB b) = b := by cases b <;> rfl

/-- 1 for true, 0 for false. -/
def ind (b : Bool) : Nat := match b with | true => 1 | false => 0

/-- k copies of f in front of l. -/
def repc (f : AF) : Nat → AFL → AFL
  | 0, l => l
  | k + 1, l => .cons f (repc f k l)

theorem cnt_repc (x : Nat → Bool) (f : AF) : ∀ k l, cntT x (repc f k l) = k * ind (evA x f) + cntT x l
  | 0, l => by
    show cntT x l = 0 * ind (evA x f) + cntT x l
    rw [Nat.zero_mul, Nat.zero_add]
  | k + 1, l => by
    show ind (evA x f) + cntT x (repc f k l) = (k + 1) * ind (evA x f) + cntT x l
    rw [cnt_repc x f k l, Nat.succ_mul]
    generalize ind (evA x f) = a
    generalize cntT x l = c
    lib_nat

/-- the repeated inputs whose count is S mod 3. -/
def cntL (e1 e2 : Nat → AF) (w : Nat → Nat) : Nat → AFL
  | 0 => .nil
  | N + 1 => repc (e1 N) (md 3 (w N)) (repc (e2 N) (md 3 (2 * w N)) (cntL e1 e2 w N))

theorem term_md (a v : Nat) :
    md 3 (md 3 a * ind (Nat.beq (md 3 v) 1) + md 3 (2 * a) * ind (Nat.beq (md 3 v) 2)) = md 3 (a * v) := by
  rw [← md_mul_r (Nat.zero_lt_succ 2) a v, ← md_mul_l (Nat.zero_lt_succ 2) a (md 3 v), ← md_mul_r (Nat.zero_lt_succ 2) 2 a]
  have hv := md_lt (Nat.zero_lt_succ 2) v
  generalize md 3 v = r at hv ⊢
  generalize md 3 a = b
  match r, hv with
  | 0, _ =>
    show md 3 (b * 0 + md 3 (2 * b) * 0) = md 3 (b * 0)
    rw [Nat.mul_zero, Nat.mul_zero]
  | 1, _ =>
    show md 3 (b * 1 + md 3 (2 * b) * 0) = md 3 (b * 1)
    rw [Nat.mul_zero, Nat.add_zero]
  | 2, _ =>
    show md 3 (b * 0 + md 3 (2 * b) * 1) = md 3 (b * 2)
    rw [Nat.mul_zero, Nat.zero_add, Nat.mul_one, md_md (Nat.zero_lt_succ 2), Nat.mul_comm]
  | r + 3, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 r))

/-- **the count of cntL is S mod 3.** -/
theorem cnt_cntL (x : Nat → Bool) (e1 e2 : Nat → AF) (w v : Nat → Nat) : ∀ N,
    (∀ t, t < N → evA x (e1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (e2 t) = Nat.beq (md 3 (v t)) 2) →
    md 3 (cntT x (cntL e1 e2 w N)) = md 3 (gsum (fun t => w t * v t) N)
  | 0, _ => rfl
  | N + 1, hN => by
    show md 3 (cntT x (repc (e1 N) (md 3 (w N)) (repc (e2 N) (md 3 (2 * w N)) (cntL e1 e2 w N)))) =
      md 3 (gsum (fun t => w t * v t) N + w N * v N)
    rw [cnt_repc, cnt_repc]
    obtain ⟨h1, h2⟩ := hN N (Nat.lt_succ_self N)
    rw [h1, h2, ← Nat.add_assoc, md_add (Nat.zero_lt_succ 2), term_md, md_add (Nat.zero_lt_succ 2) (gsum _ N),
      cnt_cntL x e1 e2 w v N (fun t ht => hN t (Nat.lt_succ_of_lt ht)), Nat.add_comm (md 3 (w N * v N))]

/-- the test S mod 3 = r. -/
def sT (e1 e2 : Nat → AF) (w : Nat → Nat) (N r : Nat) : AF := .neg (.modG 3 (repc ttF (2 * r) (cntL e1 e2 w N)))

theorem bmod_case (r s : Nat) (hr : r < 3) (hs : s < 3) :
    (!(match md 3 (2 * r + s) with | 0 => false | _ + 1 => true)) = Nat.beq s r :=
  match r, hr, s, hs with
  | 0, _, 0, _ => rfl | 0, _, 1, _ => rfl | 0, _, 2, _ => rfl
  | 1, _, 0, _ => rfl | 1, _, 1, _ => rfl | 1, _, 2, _ => rfl
  | 2, _, 0, _ => rfl | 2, _, 1, _ => rfl | 2, _, 2, _ => rfl
  | r + 3, h, _, _ => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 r))
  | _, _, s + 3, h => absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 s))

/-- **the sum test.** -/
theorem sum_test (x : Nat → Bool) (e1 e2 : Nat → AF) (w v : Nat → Nat) (N r : Nat) (hr : r < 3)
    (hN : ∀ t, t < N → evA x (e1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (e2 t) = Nat.beq (md 3 (v t)) 2) :
    evA x (sT e1 e2 w N r) = Nat.beq (md 3 (gsum (fun t => w t * v t) N)) r := by
  show (!(evA x (.modG 3 (repc ttF (2 * r) (cntL e1 e2 w N))))) = _
  rw [ev_modG x 3 _ (Nat.le_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 1))), cnt_repc]
  show (!(match md 3 ((2 * r) * 1 + cntT x (cntL e1 e2 w N)) with | 0 => false | _ + 1 => true)) = _
  rw [Nat.mul_one, md_add (Nat.zero_lt_succ 2), cnt_cntL x e1 e2 w v N hN, ← md_add (Nat.zero_lt_succ 2), ← md_add_r (Nat.zero_lt_succ 2) (2 * r)]
  have hs := md_lt (Nat.zero_lt_succ 2) (gsum (fun t => w t * v t) N)
  generalize md 3 (gsum (fun t => w t * v t) N) = s at hs ⊢
  exact bmod_case r s hr hs

theorem beq_add0 (a : Nat) : ∀ b, Nat.beq (a + b) 0 = (Nat.beq a 0 && Nat.beq b 0)
  | 0 => by show Nat.beq a 0 = (Nat.beq a 0 && true); cases Nat.beq a 0 <;> rfl
  | b + 1 => by show false = (Nat.beq a 0 && false); cases Nat.beq a 0 <;> rfl

theorem beq_mul0 : ∀ a b : Nat, Nat.beq (a * b) 0 = (Nat.beq a 0 || Nat.beq b 0)
  | a, 0 => by show true = (Nat.beq a 0 || true); cases Nat.beq a 0 <;> rfl
  | 0, b + 1 => by rw [Nat.zero_mul]; rfl
  | a + 1, b + 1 => rfl

/-- the inputs with nonzero weight, each guarded by its weight test. -/
def nzL (en : Nat → AF) (w : Nat → Nat) : Nat → AFL
  | 0 => .nil
  | N + 1 => .cons (.andG (.cons (cB (!(Nat.beq (w N) 0))) (.cons (en N) .nil))) (nzL en w N)

/-- the test S = 0. -/
def zT (en : Nat → AF) (w : Nat → Nat) (N : Nat) : AF := .neg (.orG (nzL en w N))

theorem any_nzL (x : Nat → Bool) (en : Nat → AF) (w v : Nat → Nat) : ∀ N,
    (∀ t, t < N → evA x (en t) = !(Nat.beq (v t) 0)) →
    anyA x (nzL en w N) = !(Nat.beq (gsum (fun t => w t * v t) N) 0)
  | 0, _ => rfl
  | N + 1, hN => by
    show ((evA x (cB (!(Nat.beq (w N) 0))) && (evA x (en N) && true)) || anyA x (nzL en w N)) =
      !(Nat.beq (gsum (fun t => w t * v t) N + w N * v N) 0)
    rw [ev_cB, hN N (Nat.lt_succ_self N), any_nzL x en w v N (fun t ht => hN t (Nat.lt_succ_of_lt ht)),
      beq_add0, beq_mul0]
    cases Nat.beq (w N) 0 <;> cases Nat.beq (v N) 0 <;> cases Nat.beq (gsum (fun t => w t * v t) N) 0 <;> rfl

/-- **the zero test.** -/
theorem zero_test (x : Nat → Bool) (en : Nat → AF) (w v : Nat → Nat) (N : Nat)
    (hN : ∀ t, t < N → evA x (en t) = !(Nat.beq (v t) 0)) :
    evA x (zT en w N) = Nat.beq (gsum (fun t => w t * v t) N) 0 := by
  show (!(anyA x (nzL en w N))) = _
  rw [any_nzL x en w v N hN]
  cases Nat.beq (gsum (fun t => w t * v t) N) 0 <;> rfl

/-- one guarded case of the output table. -/
def cs (p : Bool) (s z : AF) : AF := .andG (.cons (cB p) (.cons s (.cons z .nil)))

/-- the output bit P (g r b) read off from the tests s0, s1, s2 (sum mod 3) and z (sum = 0). -/
def oF (P : Nat → Bool) (g : Nat → Bool → Nat) (s0 s1 s2 z : AF) : AF :=
  .orG (.cons (cs (P (g 0 true)) s0 z) (.cons (cs (P (g 0 false)) s0 (.neg z))
    (.cons (cs (P (g 1 true)) s1 z) (.cons (cs (P (g 1 false)) s1 (.neg z))
    (.cons (cs (P (g 2 true)) s2 z) (.cons (cs (P (g 2 false)) s2 (.neg z)) .nil))))))

theorem ev_cs (x : Nat → Bool) (p : Bool) (s z : AF) : evA x (cs p s z) = (p && (evA x s && evA x z)) := by
  show (evA x (cB p) && (evA x s && (evA x z && true))) = _
  rw [ev_cB]; cases evA x z <;> rfl

/-- **the output table.** -/
theorem ev_oF (x : Nat → Bool) (P : Nat → Bool) (g : Nat → Bool → Nat) (s0 s1 s2 z : AF) (m : Nat) (hm : m < 3)
    (h0 : evA x s0 = Nat.beq m 0) (h1 : evA x s1 = Nat.beq m 1) (h2 : evA x s2 = Nat.beq m 2) :
    evA x (oF P g s0 s1 s2 z) = P (g m (evA x z)) := by
  show (evA x (cs (P (g 0 true)) s0 z) || (evA x (cs (P (g 0 false)) s0 (.neg z)) ||
    (evA x (cs (P (g 1 true)) s1 z) || (evA x (cs (P (g 1 false)) s1 (.neg z)) ||
    (evA x (cs (P (g 2 true)) s2 z) || (evA x (cs (P (g 2 false)) s2 (.neg z)) || false)))))) = _
  rw [ev_cs, ev_cs, ev_cs, ev_cs, ev_cs, ev_cs, h0, h1, h2]
  show (P (g 0 true) && (Nat.beq m 0 && evA x z) || (P (g 0 false) && (Nat.beq m 0 && !(evA x z)) ||
    (P (g 1 true) && (Nat.beq m 1 && evA x z) || (P (g 1 false) && (Nat.beq m 1 && !(evA x z)) ||
    (P (g 2 true) && (Nat.beq m 2 && evA x z) || (P (g 2 false) && (Nat.beq m 2 && !(evA x z)) || false)))))) = _
  generalize evA x z = b
  match m, hm with
  | 0, _ =>
    cases b
    · show _ = P (g 0 false); cases P (g 0 false) <;> cases P (g 0 true) <;> cases P (g 1 true) <;>
        cases P (g 1 false) <;> cases P (g 2 true) <;> cases P (g 2 false) <;> rfl
    · show _ = P (g 0 true); cases P (g 0 false) <;> cases P (g 0 true) <;> cases P (g 1 true) <;>
        cases P (g 1 false) <;> cases P (g 2 true) <;> cases P (g 2 false) <;> rfl
  | 1, _ =>
    cases b
    · show _ = P (g 1 false); cases P (g 0 false) <;> cases P (g 0 true) <;> cases P (g 1 true) <;>
        cases P (g 1 false) <;> cases P (g 2 true) <;> cases P (g 2 false) <;> rfl
    · show _ = P (g 1 true); cases P (g 0 false) <;> cases P (g 0 true) <;> cases P (g 1 true) <;>
        cases P (g 1 false) <;> cases P (g 2 true) <;> cases P (g 2 false) <;> rfl
  | 2, _ =>
    cases b
    · show _ = P (g 2 false); cases P (g 0 false) <;> cases P (g 0 true) <;> cases P (g 1 true) <;>
        cases P (g 1 false) <;> cases P (g 2 true) <;> cases P (g 2 false) <;> rfl
    · show _ = P (g 2 true); cases P (g 0 false) <;> cases P (g 0 true) <;> cases P (g 1 true) <;>
        cases P (g 1 false) <;> cases P (g 2 true) <;> cases P (g 2 false) <;> rfl
  | m + 3, h => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 m))

/-- the three formulas carrying the gate value g (S mod 3) [S = 0]. -/
def gF (P : Nat → Bool) (g : Nat → Bool → Nat) (e1 e2 en : Nat → AF) (w : Nat → Nat) (N : Nat) : AF :=
  oF P g (sT e1 e2 w N 0) (sT e1 e2 w N 1) (sT e1 e2 w N 2) (zT en w N)

/-- **one ACC gate of modulus 3 as AF formulas.** If the inputs are carried by e1, e2, en, then for any bit P of the
  output value, gF P g … computes P (g (S mod 3) [S = 0]). -/
theorem gate_af (x : Nat → Bool) (P : Nat → Bool) (g : Nat → Bool → Nat) (e1 e2 en : Nat → AF) (w v : Nat → Nat)
    (N : Nat) (hN : ∀ t, t < N → evA x (e1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (e2 t) = Nat.beq (md 3 (v t)) 2 ∧
      evA x (en t) = !(Nat.beq (v t) 0)) :
    evA x (gF P g e1 e2 en w N) =
      P (g (md 3 (gsum (fun t => w t * v t) N)) (Nat.beq (gsum (fun t => w t * v t) N) 0)) := by
  have h12 : ∀ t, t < N → evA x (e1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (e2 t) = Nat.beq (md 3 (v t)) 2 :=
    fun t ht => ⟨(hN t ht).1, (hN t ht).2.1⟩
  have hz := zero_test x en w v N (fun t ht => (hN t ht).2.2)
  show evA x (oF P g (sT e1 e2 w N 0) (sT e1 e2 w N 1) (sT e1 e2 w N 2) (zT en w N)) = _
  rw [ev_oF x P g _ _ _ _ _ (md_lt (Nat.zero_lt_succ 2) _) (sum_test x e1 e2 w v N 0 (Nat.zero_lt_succ 2) h12)
    (sum_test x e1 e2 w v N 1 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) h12)
    (sum_test x e1 e2 w v N 2 (Nat.lt_succ_self 2) h12), hz]

/-- **the gate value carried by three formulas** (the shape that lets gates be stacked). -/
theorem gate_carry (x : Nat → Bool) (h : Nat → Nat) (g : Nat → Bool → Nat)
    (hg : ∀ s, h s = g (md 3 s) (Nat.beq s 0)) (e1 e2 en : Nat → AF) (w v : Nat → Nat) (N : Nat)
    (hN : ∀ t, t < N → evA x (e1 t) = Nat.beq (md 3 (v t)) 1 ∧ evA x (e2 t) = Nat.beq (md 3 (v t)) 2 ∧
      evA x (en t) = !(Nat.beq (v t) 0)) :
    evA x (gF (fun y => Nat.beq (md 3 y) 1) g e1 e2 en w N) = Nat.beq (md 3 (h (gsum (fun t => w t * v t) N))) 1 ∧
    evA x (gF (fun y => Nat.beq (md 3 y) 2) g e1 e2 en w N) = Nat.beq (md 3 (h (gsum (fun t => w t * v t) N))) 2 ∧
    evA x (gF (fun y => !(Nat.beq y 0)) g e1 e2 en w N) = !(Nat.beq (h (gsum (fun t => w t * v t) N)) 0) := by
  rw [hg]
  exact ⟨gate_af x _ g e1 e2 en w v N hN, gate_af x _ g e1 e2 en w v N hN, gate_af x _ g e1 e2 en w v N hN⟩

end LibAccGateAF

#print axioms LibAccGateAF.ev_cB
#print axioms LibAccGateAF.cnt_repc
#print axioms LibAccGateAF.term_md
#print axioms LibAccGateAF.cnt_cntL
#print axioms LibAccGateAF.bmod_case
#print axioms LibAccGateAF.sum_test
#print axioms LibAccGateAF.beq_add0
#print axioms LibAccGateAF.beq_mul0
#print axioms LibAccGateAF.any_nzL
#print axioms LibAccGateAF.zero_test
#print axioms LibAccGateAF.ev_cs
#print axioms LibAccGateAF.ev_oF
#print axioms LibAccGateAF.gate_af
#print axioms LibAccGateAF.gate_carry
