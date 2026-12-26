/-
  lib/acc/AccAnfMod3.lean — T46 shared library (round 1451): MOD_3 of monotone AND gates. Over F_3 the gate value
  [P(x) not 0 mod 3] equals P(x)^2 (Fermat), where P(x) = number of AND gates g <= x, mod 3. Expanding the square,
  it is the F_3 evaluation of the gate-pair coefficients (pairs g OR h). With AccAnf3.anf3_unique: if MOD_3 over the
  s AND gates G computes ev3 c, every monomial S with c S /= 0 is some g OR h, so pairwise distinct monomials
  with nonzero coefficient number at most s * s (monos3_le_sq).
    mul3, b3, nz3, sq_nz          F_3 products, [P /= 0] = P^2
    orV, le_or, ind3_one          one gate as an F_3 polynomial; [g <= x][h <= x] = [g OR h <= x]
    Pz, pairs, Pz_sq              P(x)^2 = sum over gate pairs
    cQ, ev3_cQ, monos3_le_sq      the bound
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnf3
import lib.acc.AccAnfOr

namespace LibAccAnfMod3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfCount LibAccAnfIvl

def mul3 : Z3 → Z3 → Z3
  | .z0, _ => .z0
  | .z1, b => b
  | .z2, b => neg3 b

def b3 : Bool → Z3
  | true => .z1
  | false => .z0

def nz3 : Z3 → Bool
  | .z0 => false
  | .z1 => true
  | .z2 => true

theorem sq_nz (p : Z3) : mul3 p p = b3 (nz3 p) := by cases p <;> rfl

theorem mul_b3 (a b : Bool) : mul3 (b3 a) (b3 b) = b3 (a && b) := by cases a <;> cases b <;> rfl

def orV : List Bool → List Bool → List Bool
  | [], [] => []
  | [], _ :: _ => []
  | _ :: _, [] => []
  | a :: g, b :: h => (a || b) :: orV g h

theorem le_or : ∀ (x g h : List Bool), g.length = x.length → h.length = x.length →
    (leL g x && leL h x) = leL (orV g h) x
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, hg, _ => Nat.noConfusion hg
  | [], [], _ :: _, _, hh => Nat.noConfusion hh
  | _ :: _, [], _, hg, _ => Nat.noConfusion hg
  | _ :: _, _ :: _, [], _, hh => Nat.noConfusion hh
  | b :: x, a :: g, c :: h, hg, hh => by
    have ih := le_or x g h (Nat.succ.inj hg) (Nat.succ.inj hh)
    cases a <;> cases b <;> cases c <;>
    (show (_ && leL g x && (_ && leL h x)) = (_ && leL (orV g h) x)
     rw [← ih]
     cases leL g x <;> cases leL h x <;> rfl)

theorem len_orV : ∀ (g h : List Bool), g.length = h.length → (orV g h).length = g.length
  | [], [], _ => rfl
  | [], _ :: _, e => Nat.noConfusion e
  | _ :: _, [], e => Nat.noConfusion e
  | _ :: g, _ :: h, e => congrArg Nat.succ (len_orV g h (Nat.succ.inj e))

theorem vals3_congr (c d : List Bool → Z3) (h : ∀ S, c S = d S) : ∀ A, vals3 c A = vals3 d A
  | [] => rfl
  | s :: A => by show c s :: vals3 c A = d s :: vals3 d A; rw [h s, vals3_congr c d h A]

theorem vals3_zero : ∀ A : List (List Bool), sum3 (vals3 (fun _ => .z0) A) = .z0
  | [] => rfl
  | _ :: A => by show add3 .z0 (sum3 (vals3 (fun _ => .z0) A)) = .z0; rw [vals3_zero A]; rfl

theorem add3_z0 (a : Z3) : add3 a .z0 = a := by cases a <;> rfl

def ind3 (g : List Bool) (S : List Bool) : Z3 := b3 (beqL S g)

/-- **one gate over F_3**: the evaluation of the indicator of g at x is [g <= x]. -/
theorem ind3_one : ∀ (x g : List Bool), g.length = x.length → ev3 (ind3 g) x = b3 (leL g x)
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: x, a :: g, h => by
    have hl : g.length = x.length := Nat.succ.inj h
    rw [ev3_false]
    cases a with
    | false => rw [show ev3 (fun S => ind3 (false :: g) (false :: S)) x = ev3 (ind3 g) x from
        congrArg sum3 (vals3_congr _ _ (fun S => rfl) _), ind3_one x g hl]; rfl
    | true => rw [show ev3 (fun S => ind3 (true :: g) (false :: S)) x = .z0 from
        (congrArg sum3 (vals3_congr _ (fun _ => .z0) (fun S => rfl) _)).trans (vals3_zero _)]; rfl
  | true :: x, a :: g, h => by
    have hl : g.length = x.length := Nat.succ.inj h
    rw [ev3_true]
    cases a with
    | false =>
      rw [show ev3 (fun S => ind3 (false :: g) (false :: S)) x = ev3 (ind3 g) x from
        congrArg sum3 (vals3_congr _ _ (fun S => rfl) _), ind3_one x g hl,
        show ev3 (fun S => ind3 (false :: g) (true :: S)) x = .z0 from
        (congrArg sum3 (vals3_congr _ (fun _ => .z0) (fun S => rfl) _)).trans (vals3_zero _), add3_z0]
      rfl
    | true =>
      rw [show ev3 (fun S => ind3 (true :: g) (false :: S)) x = .z0 from
        (congrArg sum3 (vals3_congr _ (fun _ => .z0) (fun S => rfl) _)).trans (vals3_zero _),
        show ev3 (fun S => ind3 (true :: g) (true :: S)) x = ev3 (ind3 g) x from
        congrArg sum3 (vals3_congr _ _ (fun S => rfl) _), ind3_one x g hl]
      rfl

/-- P(x) = number of gates g <= x, mod 3. -/
def Pz (x : List Bool) : List (List Bool) → Z3
  | [] => .z0
  | g :: G => add3 (b3 (leL g x)) (Pz x G)

def mapOr (a : List Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | b :: B => orV a b :: mapOr a B

def pairs (B : List (List Bool)) : List (List Bool) → List (List Bool)
  | [] => []
  | a :: A => mapOr a B ++ pairs B A

theorem Pz_app (x : List Bool) : ∀ A B, Pz x (A ++ B) = add3 (Pz x A) (Pz x B)
  | [], _ => rfl
  | a :: A, B => by
    show add3 (b3 (leL a x)) (Pz x (A ++ B)) = add3 (add3 (b3 (leL a x)) (Pz x A)) (Pz x B)
    rw [Pz_app x A B, add3_assoc]

theorem mul_add3 (c a b : Z3) : mul3 c (add3 a b) = add3 (mul3 c a) (mul3 c b) := by
  cases c <;> cases a <;> cases b <;> rfl

theorem Pz_mapOr (x a : List Bool) (ha : a.length = x.length) : ∀ B : List (List Bool), (∀ b, b ∈ B → b.length = x.length) →
    Pz x (mapOr a B) = mul3 (b3 (leL a x)) (Pz x B)
  | [], _ => by cases leL a x <;> rfl
  | b :: B, hB => by
    show add3 (b3 (leL (orV a b) x)) (Pz x (mapOr a B)) = mul3 (b3 (leL a x)) (add3 (b3 (leL b x)) (Pz x B))
    rw [Pz_mapOr x a ha B (fun b' h' => hB b' (List.Mem.tail b h')), mul_add3, mul_b3,
      le_or x a b ha (hB b (List.Mem.head B))]

theorem mul_add3r (a b c : Z3) : mul3 (add3 a b) c = add3 (mul3 a c) (mul3 b c) := by
  cases c <;> cases a <;> cases b <;> rfl

/-- **P(x) * P'(x) is the sum over gate pairs.** -/
theorem Pz_pairs (x : List Bool) (B : List (List Bool)) (hB : ∀ b, b ∈ B → b.length = x.length) :
    ∀ A : List (List Bool), (∀ a, a ∈ A → a.length = x.length) → Pz x (pairs B A) = mul3 (Pz x A) (Pz x B)
  | [], _ => rfl
  | a :: A, hA => by
    show Pz x (mapOr a B ++ pairs B A) = mul3 (add3 (b3 (leL a x)) (Pz x A)) (Pz x B)
    rw [Pz_app, Pz_mapOr x a (hA a (List.Mem.head A)) B hB, Pz_pairs x B hB A (fun a' h' => hA a' (List.Mem.tail a h')),
      mul_add3r]

/-- gate-list coefficient over F_3: number of copies of S in Q, mod 3. -/
def cQ (Q : List (List Bool)) (S : List Bool) : Z3 :=
  match Q with
  | [] => .z0
  | q :: Q' => add3 (ind3 q S) (cQ Q' S)

theorem vals3_add (c d : List Bool → Z3) : ∀ A : List (List Bool),
    sum3 (vals3 (fun S => add3 (c S) (d S)) A) = add3 (sum3 (vals3 c A)) (sum3 (vals3 d A))
  | [] => rfl
  | s :: A => by
    show add3 (add3 (c s) (d s)) (sum3 (vals3 (fun S => add3 (c S) (d S)) A)) =
      add3 (add3 (c s) (sum3 (vals3 c A))) (add3 (d s) (sum3 (vals3 d A)))
    rw [vals3_add c d A]
    cases c s <;> cases d s <;> cases sum3 (vals3 c A) <;> cases sum3 (vals3 d A) <;> rfl

theorem ev3_cQ (x : List Bool) : ∀ Q : List (List Bool), (∀ q, q ∈ Q → q.length = x.length) → ev3 (cQ Q) x = Pz x Q
  | [], _ => vals3_zero (subs x)
  | q :: Q, hQ => by
    show sum3 (vals3 (fun S => add3 (ind3 q S) (cQ Q S)) (subs x)) = add3 (b3 (leL q x)) (Pz x Q)
    rw [vals3_add]
    show add3 (ev3 (ind3 q) x) (ev3 (cQ Q) x) = _
    rw [ind3_one x q (hQ q (List.Mem.head Q)), ev3_cQ x Q (fun q' h' => hQ q' (List.Mem.tail q h'))]

theorem cQ_mem (S : List Bool) : ∀ Q : List (List Bool), cQ Q S ≠ .z0 → S ∈ Q
  | [], h => absurd rfl h
  | q :: Q, h => by
    cases e : beqL S q with
    | true => rw [beqL_eq S q e]; exact List.Mem.head Q
    | false =>
      have h' : cQ Q S ≠ .z0 := fun hz => h (by
        show add3 (b3 (beqL S q)) (cQ Q S) = .z0
        rw [e, hz]; rfl)
      exact List.Mem.tail q (cQ_mem S Q h')

theorem mem_mapOr_len (n : Nat) (a : List Bool) (ha : a.length = n) : ∀ B : List (List Bool),
    (∀ b, b ∈ B → b.length = n) → ∀ q, q ∈ mapOr a B → q.length = n
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: B, hB, q, h => by
    cases h with
    | head => rw [len_orV a b ((ha.trans (hB b (List.Mem.head B)).symm))]; exact ha
    | tail _ h' => exact mem_mapOr_len n a ha B (fun b' hb => hB b' (List.Mem.tail b hb)) q h'

theorem mem_pairs_len (n : Nat) (B : List (List Bool)) (hB : ∀ b, b ∈ B → b.length = n) : ∀ A : List (List Bool),
    (∀ a, a ∈ A → a.length = n) → ∀ q, q ∈ pairs B A → q.length = n
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: A, hA, q, h => by
    cases LibAccAnfOr.mem_app_inv q _ _ h with
    | inl h1 => exact mem_mapOr_len n a (hA a (List.Mem.head A)) B hB q h1
    | inr h1 => exact mem_pairs_len n B hB A (fun a' h' => hA a' (List.Mem.tail a h')) q h1

theorem len_mapOr (a : List Bool) : ∀ B : List (List Bool), (mapOr a B).length = B.length
  | [] => rfl
  | _ :: B => congrArg Nat.succ (len_mapOr a B)

theorem len_pairs (B : List (List Bool)) : ∀ A : List (List Bool), (pairs B A).length = A.length * B.length
  | [] => (Nat.zero_mul _).symm
  | a :: A => by
    show (mapOr a B ++ pairs B A).length = (A.length + 1) * B.length
    rw [len_app, len_mapOr, len_pairs B A, Nat.succ_mul, Nat.add_comm]

/-- **MOD_3 over s monotone AND gates: at most s * s monomials with nonzero F_3 coefficient.** -/
theorem monos3_le_sq (n : Nat) (G : List (List Bool)) (hG : ∀ g, g ∈ G → g.length = n) (c : List Bool → Z3)
    (hc : ∀ x : List Bool, x.length = n → b3 (nz3 (Pz x G)) = ev3 c x) (L : List (List Bool)) (hD : Dist L)
    (hL : ∀ S, S ∈ L → S.length = n ∧ c S ≠ .z0) : L.length ≤ G.length * G.length := by
  rw [← len_pairs G G]
  have hQ := mem_pairs_len n G hG G hG
  refine sub_len L (pairs G G) hD (fun S hS => ?_)
  have e := anf3_unique n (cQ (pairs G G)) c (fun x hx => by
    rw [ev3_cQ x (pairs G G) (fun q hq => (hQ q hq).trans hx.symm),
      Pz_pairs x G (fun b hb => (hG b hb).trans hx.symm) G (fun b hb => (hG b hb).trans hx.symm), sq_nz]
    exact hc x hx) S (hL S hS).1
  exact cQ_mem S (pairs G G) (fun hz => (hL S hS).2 (e.symm.trans hz))

end LibAccAnfMod3

#print axioms LibAccAnfMod3.sq_nz
#print axioms LibAccAnfMod3.mul_b3
#print axioms LibAccAnfMod3.le_or
#print axioms LibAccAnfMod3.len_orV
#print axioms LibAccAnfMod3.vals3_congr
#print axioms LibAccAnfMod3.vals3_zero
#print axioms LibAccAnfMod3.add3_z0
#print axioms LibAccAnfMod3.ind3_one
#print axioms LibAccAnfMod3.Pz_app
#print axioms LibAccAnfMod3.mul_add3
#print axioms LibAccAnfMod3.Pz_mapOr
#print axioms LibAccAnfMod3.mul_add3r
#print axioms LibAccAnfMod3.Pz_pairs
#print axioms LibAccAnfMod3.vals3_add
#print axioms LibAccAnfMod3.ev3_cQ
#print axioms LibAccAnfMod3.cQ_mem
#print axioms LibAccAnfMod3.mem_mapOr_len
#print axioms LibAccAnfMod3.mem_pairs_len
#print axioms LibAccAnfMod3.len_mapOr
#print axioms LibAccAnfMod3.len_pairs
#print axioms LibAccAnfMod3.monos3_le_sq
