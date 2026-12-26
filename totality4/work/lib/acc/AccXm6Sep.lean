/-
  lib/acc/AccXm6Sep.lean — T46 shared library, P vs NP cell 5' (round 1181, upper bound matching AccXm6W).
  For every pair of inputs a standard MOD_6 gate with weights e_i + e_j and constant 4 computes NOT (x_i AND x_j)
  (g_head). The number of such gates on is C(n,2) - C(k,2) (cnt_P, k = |x|), and C(k,2) mod 2 is the second count
  bit (par_ch2). A standard MOD_6 top that reads every gate three times sees only the parity of the count
  (tri_3, par_3).
    pair_b2: 3 C(n,2) standard MOD_6 bottom gates and a standard MOD_6 top compute b2 on all inputs of length n;
    pair_size: the gate list has length 3 C(n,2) and every gate is on n inputs.
  With AccXm6W.xm6_w (a top depending only on the count mod 3 needs about 2^(n/2)/(12 n^2) gates) this separates
  MOD_3 and MOD_6 tops over MOD_6 bottom gates for b2.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccXm6W
namespace LibAccXm6Sep
open LibAccWalsh3 LibAccB2Walsh LibAccXm3Par LibAccXm6Top3 LibAccXm6W

/-- C(k, 2). -/
def ch2 : Nat → Nat
  | 0 => 0
  | k + 1 => ch2 k + k

theorem par_ch2 : ∀ k : Nat, bI (par (ch2 k)) = get4 base k
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | k + 4 => by
    show bI (par ((((ch2 k + k) + (k + 1)) + (k + 2)) + (k + 3))) = get4 base k
    rw [par_add, par_add, par_add, par_add, ← par_ch2 k]
    show bI (xor (xor (xor (xor (par (ch2 k)) (par k)) (!par k)) (!!par k)) (!!!par k)) = bI (par (ch2 k))
    cases par (ch2 k) <;> cases par k <;> rfl

def zN : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zN n

theorem cntW_zN : ∀ (n : Nat) (x : List Bool), cntW (zN n) x = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, false :: x => cntW_zN n x
  | n + 1, true :: x => by show 0 + cntW (zN n) x = 0; rw [cntW_zN n x]

theorem len_zN : ∀ n, (zN n).length = n
  | 0 => rfl
  | n + 1 => by show (zN n).length + 1 = n + 1; rw [len_zN n]

/-- Insert a zero weight at position 1. -/
def ins1 : List Nat × Nat → List Nat × Nat
  | ([], c) => ([], c)
  | (w :: ws, c) => (w :: 0 :: ws, c)

def lift0W : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | (ws, c) :: G => (0 :: ws, c) :: lift0W G

def mapIns : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | g :: G => ins1 g :: mapIns G

/-- Gates pairing the head input with each of the n tail inputs. -/
def H : Nat → List (List Nat × Nat)
  | 0 => []
  | n + 1 => (1 :: 1 :: zN n, 4) :: mapIns (H n)

/-- All pair gates. -/
def P : Nat → List (List Nat × Nat)
  | 0 => []
  | n + 1 => H n ++ lift0W (P n)

theorem cntGW_app (x : List Bool) : ∀ A B : List (List Nat × Nat), cntGW (A ++ B) x = cntGW A x + cntGW B x
  | [], B => (Nat.zero_add _).symm
  | (ws, c) :: A, B => by
    show cond (gW ws c x) (cntGW (A ++ B) x + 1) (cntGW (A ++ B) x) =
      cond (gW ws c x) (cntGW A x + 1) (cntGW A x) + cntGW B x
    rw [cntGW_app x A B]
    cases gW ws c x
    · rfl
    · show cntGW A x + cntGW B x + 1 = cntGW A x + 1 + cntGW B x; rw [Nat.add_right_comm]

theorem gW_lift (ws : List Nat) (c : Nat) (b : Bool) (x : List Bool) : gW (0 :: ws) c (b :: x) = gW ws c x := by
  unfold gW
  cases b
  · rfl
  · show (par (0 + cntW ws x + c) || triB false true true (0 + cntW ws x + c)) = _
    rw [Nat.zero_add]

theorem cnt_lift (b : Bool) (x : List Bool) : ∀ G, cntGW (lift0W G) (b :: x) = cntGW G x
  | [] => rfl
  | (ws, c) :: G => by
    show cond (gW (0 :: ws) c (b :: x)) (cntGW (lift0W G) (b :: x) + 1) (cntGW (lift0W G) (b :: x)) =
      cond (gW ws c x) (cntGW G x + 1) (cntGW G x)
    rw [gW_lift, cnt_lift b x G]

theorem gW_ins (w : Nat) (ws : List Nat) (c : Nat) (b d : Bool) (x : List Bool) :
    gW (w :: 0 :: ws) c (b :: d :: x) = gW (w :: ws) c (b :: x) := by
  have e : cntW (w :: 0 :: ws) (b :: d :: x) = cntW (w :: ws) (b :: x) := by
    show cond b (w + cntW (0 :: ws) (d :: x)) (cntW (0 :: ws) (d :: x)) = cond b (w + cntW ws x) (cntW ws x)
    have e2 : cntW (0 :: ws) (d :: x) = cntW ws x := by
      cases d
      · rfl
      · show 0 + cntW ws x = cntW ws x; rw [Nat.zero_add]
    rw [e2]
  unfold gW; rw [e]

/-- Gates in mapIns all have at least one weight. -/
def nonE : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => (∃ w ws', ws = w :: ws') ∧ nonE G

theorem cnt_ins (b d : Bool) (x : List Bool) : ∀ G, nonE G → cntGW (mapIns G) (b :: d :: x) = cntGW G (b :: x)
  | [], _ => rfl
  | (ws, c) :: G, ⟨⟨w, ws', e⟩, hG⟩ => by
    subst e
    show cond (gW (w :: 0 :: ws') c (b :: d :: x)) (cntGW (mapIns G) (b :: d :: x) + 1) (cntGW (mapIns G) (b :: d :: x)) =
      cond (gW (w :: ws') c (b :: x)) (cntGW G (b :: x) + 1) (cntGW G (b :: x))
    rw [gW_ins, cnt_ins b d x G hG]

theorem nonE_ins : ∀ G, nonE G → nonE (mapIns G)
  | [], _ => trivial
  | (ws, c) :: G, ⟨⟨w, ws', e⟩, hG⟩ => by
    subst e
    exact ⟨⟨w, 0 :: ws', rfl⟩, nonE_ins G hG⟩

theorem nonE_H : ∀ n, nonE (H n)
  | 0 => trivial
  | n + 1 => ⟨⟨1, 1 :: zN n, rfl⟩, nonE_ins _ (nonE_H n)⟩

theorem g_head (n : Nat) (b d : Bool) (x : List Bool) : gW (1 :: 1 :: zN n) 4 (b :: d :: x) = !(b && d) := by
  unfold gW
  cases b <;> cases d
  · show (par (cntW (zN n) x + 4) || triB false true true (cntW (zN n) x + 4)) = true
    rw [cntW_zN]; rfl
  · show (par (1 + cntW (zN n) x + 4) || triB false true true (1 + cntW (zN n) x + 4)) = true
    rw [cntW_zN]; rfl
  · show (par (1 + cntW (1 :: zN n) (false :: x) + 4) || triB false true true (1 + cntW (1 :: zN n) (false :: x) + 4)) = true
    show (par (1 + cntW (zN n) x + 4) || triB false true true (1 + cntW (zN n) x + 4)) = true
    rw [cntW_zN]; rfl
  · show (par (1 + (1 + cntW (zN n) x) + 4) || triB false true true (1 + (1 + cntW (zN n) x) + 4)) = false
    rw [cntW_zN]; rfl

theorem cnt_H : ∀ (n : Nat) (b : Bool) (x : List Bool), x.length = n →
    cntGW (H n) (b :: x) + cond b (cntB x) 0 = n
  | 0, b, [], _ => by cases b <;> rfl
  | 0, _, _ :: _, h => Nat.noConfusion h
  | _ + 1, _, [], h => Nat.noConfusion h
  | n + 1, b, d :: x, h => by
    have ih := cnt_H n b x (Nat.succ.inj h)
    show cond (gW (1 :: 1 :: zN n) 4 (b :: d :: x)) (cntGW (mapIns (H n)) (b :: d :: x) + 1)
        (cntGW (mapIns (H n)) (b :: d :: x)) + cond b (cond d (cntB x + 1) (cntB x)) 0 = n + 1
    rw [g_head, cnt_ins b d x (H n) (nonE_H n)]
    revert ih
    generalize cntGW (H n) (b :: x) = a
    generalize cntB x = k
    intro ih
    cases b <;> cases d
    · show a + 1 + 0 = n + 1; rw [← ih]; rfl
    · show a + 1 + 0 = n + 1; rw [← ih]; rfl
    · show a + 1 + k = n + 1; rw [← ih]; show a + 1 + k = a + k + 1; rw [Nat.add_right_comm]
    · show a + (k + 1) = n + 1; rw [← ih]; rfl

theorem ch2_add (k : Nat) (b : Bool) : ch2 (cond b (k + 1) k) = ch2 k + cond b k 0 := by
  cases b <;> rfl

theorem cnt_P : ∀ (n : Nat) (x : List Bool), x.length = n → cntGW (P n) x + ch2 (cntB x) = ch2 n
  | 0, [], _ => rfl
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | n + 1, b :: x, h => by
    have ih := cnt_P n x (Nat.succ.inj h)
    have hh := cnt_H n b x (Nat.succ.inj h)
    show cntGW (H n ++ lift0W (P n)) (b :: x) + ch2 (cond b (cntB x + 1) (cntB x)) = ch2 n + n
    rw [cntGW_app, cnt_lift, ch2_add]
    calc cntGW (H n) (b :: x) + cntGW (P n) x + (ch2 (cntB x) + cond b (cntB x) 0)
        = (cntGW (P n) x + ch2 (cntB x)) + (cntGW (H n) (b :: x) + cond b (cntB x) 0) := by
          generalize cntGW (H n) (b :: x) = a
          generalize cntGW (P n) x = p
          generalize ch2 (cntB x) = q
          generalize cond b (cntB x) 0 = r
          lib_nat
      _ = ch2 n + n := by rw [ih, hh]

def trip : List (List Nat × Nat) → List (List Nat × Nat)
  | [] => []
  | g :: G => g :: g :: g :: trip G

theorem cnt_cons (ws : List Nat) (c : Nat) (G : List (List Nat × Nat)) (x : List Bool) :
    cntGW ((ws, c) :: G) x = cntGW G x + cond (gW ws c x) 1 0 := by
  show cond (gW ws c x) (cntGW G x + 1) (cntGW G x) = _
  cases gW ws c x <;> rfl

theorem cnt_trip (x : List Bool) : ∀ G, cntGW (trip G) x = 3 * cntGW G x
  | [] => rfl
  | (ws, c) :: G => by
    show cntGW ((ws, c) :: (ws, c) :: (ws, c) :: trip G) x = 3 * cntGW ((ws, c) :: G) x
    rw [cnt_cons, cnt_cons, cnt_cons, cnt_trip x G, cnt_cons]
    generalize cntGW G x = a
    generalize cond (gW ws c x) 1 0 = e
    lib_nat

theorem len_trip : ∀ G, (trip G).length = 3 * G.length
  | [] => rfl
  | _ :: G => by show (trip G).length + 1 + 1 + 1 = 3 * (G.length + 1); rw [len_trip G]; rfl

theorem tri_3 : ∀ m : Nat, triB false true true (3 * m) = false
  | 0 => rfl
  | m + 1 => by show triB false true true (3 * m + 3) = false; exact tri_3 m

theorem par_3 : ∀ m : Nat, par (3 * m) = par m
  | 0 => rfl
  | m + 1 => by
    show (!!!par (3 * m)) = !par m
    rw [par_3 m]; cases par m <;> rfl

/-- The top: a standard MOD_6 gate with constant t reading the gate count. -/
def topV (t c : Nat) : Bool := par (c + t) || triB false true true (c + t)

/-- **Upper bound.** 3 C(n,2) standard MOD_6 pair gates (each reading two inputs once, constant 4) and a standard
    MOD_6 top with constant 3 C(n,2) compute the second count bit b2 on all inputs of length n. -/
theorem pair_b2 (n : Nat) (x : List Bool) (hx : x.length = n) :
    bI (topV (3 * ch2 n) (cntGW (trip (P n)) x)) = get4 base (cntB x) := by
  have hP := cnt_P n x hx
  unfold topV
  rw [cnt_trip, show 3 * cntGW (P n) x + 3 * ch2 n = 3 * (cntGW (P n) x + ch2 n) by
    generalize cntGW (P n) x = a; generalize ch2 n = b; lib_nat, tri_3, par_3, ← par_ch2, ← hP]
  rw [par_add, par_add]
  generalize par (cntGW (P n) x) = p
  generalize par (ch2 (cntB x)) = q
  cases p <;> cases q <;> rfl

theorem len_appW : ∀ A B : List (List Nat × Nat), (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add B.length).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [len_appW A B, Nat.add_right_comm]

theorem len_mapIns : ∀ G, (mapIns G).length = G.length
  | [] => rfl
  | _ :: G => by show (mapIns G).length + 1 = G.length + 1; rw [len_mapIns G]

theorem len_lift0W : ∀ G, (lift0W G).length = G.length
  | [] => rfl
  | (_, _) :: G => by show (lift0W G).length + 1 = G.length + 1; rw [len_lift0W G]

theorem len_H : ∀ n, (H n).length = n
  | 0 => rfl
  | n + 1 => by show (mapIns (H n)).length + 1 = n + 1; rw [len_mapIns, len_H n]

theorem len_P : ∀ n, (P n).length = ch2 n
  | 0 => rfl
  | n + 1 => by
    show (H n ++ lift0W (P n)).length = ch2 n + n
    rw [len_appW, len_lift0W, len_H, len_P n, Nat.add_comm]

theorem allW_app (n : Nat) : ∀ A B, allW n A → allW n B → allW n (A ++ B)
  | [], _, _, hB => hB
  | (_, _) :: A, B, hA, hB => ⟨hA.1, allW_app n A B hA.2 hB⟩

theorem allW_lift (n : Nat) : ∀ G, allW n G → allW (n + 1) (lift0W G)
  | [], _ => trivial
  | (_, _) :: G, h => ⟨congrArg (· + 1) h.1, allW_lift n G h.2⟩

theorem allW_ins (n : Nat) : ∀ G, nonE G → allW (n + 1) G → allW (n + 2) (mapIns G)
  | [], _, _ => trivial
  | (ws, c) :: G, ⟨⟨w, ws', e⟩, hN⟩, h => by
    subst e
    exact ⟨congrArg (· + 1) h.1, allW_ins n G hN h.2⟩

theorem allW_H : ∀ n, allW (n + 1) (H n)
  | 0 => trivial
  | n + 1 => ⟨by show (zN n).length + 1 + 1 = n + 1 + 1; rw [len_zN], allW_ins n _ (nonE_H n) (allW_H n)⟩

theorem allW_P : ∀ n, allW n (P n)
  | 0 => trivial
  | n + 1 => allW_app (n + 1) _ _ (allW_H n) (allW_lift n _ (allW_P n))

theorem allW_trip (n : Nat) : ∀ G, allW n G → allW n (trip G)
  | [], _ => trivial
  | (_, _) :: G, h => ⟨h.1, h.1, h.1, allW_trip n G h.2⟩

/-- **Size.** The circuit of pair_b2 has 3 C(n,2) bottom gates, all on n inputs. -/
theorem pair_size (n : Nat) : (trip (P n)).length = 3 * ch2 n ∧ allW n (trip (P n)) :=
  ⟨by rw [len_trip, len_P], allW_trip n _ (allW_P n)⟩

end LibAccXm6Sep

#print axioms LibAccXm6Sep.pair_b2
#print axioms LibAccXm6Sep.pair_size
#print axioms LibAccXm6Sep.cnt_P
#print axioms LibAccXm6Sep.cnt_H
#print axioms LibAccXm6Sep.par_ch2
#print axioms LibAccXm6Sep.cnt_trip
#print axioms LibAccXm6Sep.cnt_cons
#print axioms LibAccXm6Sep.len_trip
#print axioms LibAccXm6Sep.tri_3
#print axioms LibAccXm6Sep.par_3
#print axioms LibAccXm6Sep.g_head
#print axioms LibAccXm6Sep.cnt_ins
#print axioms LibAccXm6Sep.cnt_lift
#print axioms LibAccXm6Sep.cntGW_app
#print axioms LibAccXm6Sep.gW_lift
#print axioms LibAccXm6Sep.gW_ins
#print axioms LibAccXm6Sep.nonE_ins
#print axioms LibAccXm6Sep.nonE_H
#print axioms LibAccXm6Sep.ch2_add
#print axioms LibAccXm6Sep.cntW_zN
#print axioms LibAccXm6Sep.len_zN
#print axioms LibAccXm6Sep.len_appW
#print axioms LibAccXm6Sep.len_mapIns
#print axioms LibAccXm6Sep.len_lift0W
#print axioms LibAccXm6Sep.len_H
#print axioms LibAccXm6Sep.len_P
#print axioms LibAccXm6Sep.allW_app
#print axioms LibAccXm6Sep.allW_lift
#print axioms LibAccXm6Sep.allW_ins
#print axioms LibAccXm6Sep.allW_H
#print axioms LibAccXm6Sep.allW_P
#print axioms LibAccXm6Sep.allW_trip
