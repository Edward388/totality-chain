/-
  T330 piece 2119. found/Pnp2119 -- choosing a branch by a unary number (route (a)-2, concrete checker H10
  step (v), part (E6) F4): the gadget USelAt q o k2 p t K T P has K states of 16 instructions. State i
  reads the bit of string k2 at the position in p: a 1 moves p on and goes to state i + 1, a 0 moves p
  on and goes to the branch T i, the end of the string goes to T i at once; state K goes to P. So from
  state i it reads a unary number n (decU, Pnp2118) and goes to T (i + n) when i + n < K, with p at the
  rest of the string, and to P otherwise (usel_run; ut names the target). It keeps t empty and every
  register other than p, within (|z| + 1) (12 B + 30) steps when |p| + |z| <= B.

  USelAt, ut, ut_lt, ut_ge, e_st, usel_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2118
import found.Pnp2116

namespace Found.Pnp2119

set_option autoImplicit false

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV strAt bitAt)
open Found.Pnp799 (IRuns iruns_seq bsel3 irun1_rdx)
open Found.Pnp801 (irun1_jmp)
open Found.Pnp779 (lead incL binV_inc Keep keep_trans)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp804 (lead_le len_incL)
open Found.Pnp2114 (Pos pos_tail le_mulC e_rec)
open Found.Pnp2118 (decU)

structure USelAt (q : List IIns) (o k2 p t K : Nat) (T : Nat -> Nat) (P : Nat) : Prop where
  st : forall i, i < K -> inthI q (o + 16 * i) = some (.rdx k2 p (o + 16 * i + 8) (o + 16 * i + 1) (o + 16 * i + 9))
  inc0 : forall i, i < K -> IIncAt q (o + 16 * i + 1) p t
  jT : forall i, i < K -> inthI q (o + 16 * i + 8) = some (.base (.jmp (T i)))
  inc1 : forall i, i < K -> IIncAt q (o + 16 * i + 9) p t
  jP : inthI q (o + 16 * K) = some (.base (.jmp P))

/-- The target for a unary value n. -/
def ut (K : Nat) (T : Nat -> Nat) (P n : Nat) : Nat :=
  match Found.Pnp2098.ltB n K with
  | true => T n
  | false => P

theorem ut_lt (K : Nat) (T : Nat -> Nat) (P n : Nat) (h : n < K) : ut K T P n = T n := by
  show (match Found.Pnp2098.ltB n K with | true => T n | false => P) = T n
  rw [Found.Pnp2098.ltB_of h]

theorem ut_ge (K : Nat) (T : Nat -> Nat) (P n : Nat) (h : K <= n) : ut K T P n = P := by
  show (match Found.Pnp2098.ltB n K with | true => T n | false => P) = P
  cases c : Found.Pnp2098.ltB n K with
  | false => rfl
  | true => exact absurd (Found.Pnp2098.ltB_t c) (Nat.not_lt_of_le h)

theorem e_st (o i : Nat) : o + 16 * i + 9 + 7 = o + 16 * (i + 1) := by lib_nat

theorem e_add (i n : Nat) : i + (n + 1) = i + 1 + n := by lib_nat

section
variable (xs : List (List Bool)) (q : List IIns) (o k2 p t K : Nat) (T : Nat -> Nat) (P : Nat)
  (he : USelAt q o k2 p t K T P) (hpt : Nat.beq p t = false)
include he hpt

theorem usel_run (B : Nat) : forall (z : List Bool) (i : Nat) (x : Nat -> List Bool) (l : List Bool),
    i <= K -> x p = l -> x t = [] -> Pos xs k2 (binV l) z -> l.length + z.length <= B ->
    Exists fun N => Exists fun y => Exists fun l' : List Bool => N <= (z.length + 1) * (12 * B + 30) /\
      IRuns xs q N (o + 16 * i) x (ut K T P (i + (decU z).1)) y /\ y p = l' /\
      (i + (decU z).1 < K -> Pos xs k2 (binV l') (decU z).2 /\ l'.length + (decU z).2.length <= B) /\
      y t = [] /\ Keep p t x y
  | z, i, x, l, hiK, hp, ht, hP, hB => by
    cases Found.Pnp2092.lt_or_ge' i K with
    | inr hge =>
      have e : i = K := Nat.le_antisymm hiK hge
      rw [e]
      have s := irun1_jmp xs q (o + 16 * K) P he.jP x
      refine ⟨1, x, l, Nat.le_trans (Nat.le_add_left 1 (12 * B + 29)) (le_mulC _ _), ?_, hp,
        fun h => absurd (Nat.lt_of_le_of_lt (Nat.le_add_right K _) h) (Nat.lt_irrefl K), ht, fun _ _ _ => rfl⟩
      rw [ut_ge K T P (K + (decU z).1) (Nat.le_add_right K _)]
      exact s
    | inl hlt =>
      have s := irun1_rdx xs q (o + 16 * i) k2 p (o + 16 * i + 8) (o + 16 * i + 1) (o + 16 * i + 9) (he.st i hlt) x
      have hl : lead l <= B := Nat.le_trans (lead_le l) (Nat.le_trans (Nat.le_add_right _ _) hB)
      have hC : 1 + 1 <= (z.length + 1) * (12 * B + 30) :=
        Nat.le_trans (Nat.le_add_left 2 (12 * B + 28)) (le_mulC _ _)
      match z, hP, hB with
      | [], hP, hB =>
        have h0 : strAt xs k2 (binV l) = none := hP 0
        rw [hp, h0] at s
        have s2 := irun1_jmp xs q (o + 16 * i + 8) (T i) (he.jT i hlt) x
        refine ⟨1 + 1, x, l, hC, ?_, hp, fun _ => ⟨hP, hB⟩, ht, fun _ _ _ => rfl⟩
        rw [show i + (decU []).1 = i from rfl, ut_lt K T P i hlt]
        exact iruns_seq xs q 1 1 _ _ _ _ _ _ s s2
      | false :: r, hP, hB =>
        have h0 : strAt xs k2 (binV l) = some false := hP 0
        rw [hp, h0] at s
        obtain ⟨N1, y1, h1, R1, p1, t1, k1⟩ := iinc_run xs q (o + 16 * i + 1) p t (he.inc0 i hlt) hpt l x hp ht
        have s2 := irun1_jmp xs q (o + 16 * i + 1 + 7) (T i) (he.jT i hlt) y1
        refine ⟨1 + (N1 + 1), y1, incL l, ?_, ?_, p1, fun _ => ⟨?_, ?_⟩, t1, k1⟩
        · have a : 1 + (N1 + 1) <= 12 * B + 30 := by
            have b := Found.Pnp2116.e_pass N1 0 B (Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl) 3)) (Nat.zero_le _)
            exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_left 1 1) N1) 1) b
          exact Nat.le_trans a (le_mulC _ _)
        · rw [show i + (decU (false :: r)).1 = i from rfl, ut_lt K T P i hlt]
          exact iruns_seq xs q 1 _ _ _ _ _ _ _ s (iruns_seq xs q N1 1 _ _ _ _ _ _ R1 s2)
        · rw [binV_inc]; exact pos_tail xs k2 (binV l) false r hP
        · exact Nat.le_trans (Nat.add_le_add_right (len_incL l) r.length)
            (Nat.le_trans (Nat.le_of_eq (Found.Pnp1289.e_len l.length r.length)) hB)
      | true :: r, hP, hB =>
        have h0 : strAt xs k2 (binV l) = some true := hP 0
        rw [hp, h0] at s
        obtain ⟨N1, y1, h1, R1, p1, t1, k1⟩ := iinc_run xs q (o + 16 * i + 9) p t (he.inc1 i hlt) hpt l x hp ht
        rw [e_st] at R1
        have hP' : Pos xs k2 (binV (incL l)) r := by rw [binV_inc]; exact pos_tail xs k2 (binV l) true r hP
        have hB' : (incL l).length + r.length <= B := Nat.le_trans (Nat.add_le_add_right (len_incL l) r.length)
          (Nat.le_trans (Nat.le_of_eq (Found.Pnp1289.e_len l.length r.length)) hB)
        obtain ⟨N2, y2, l2, h2, R2, p2, P2, t2, k2'⟩ := usel_run B r (i + 1) y1 (incL l) (Nat.succ_le_of_lt hlt) p1 t1 hP' hB'
        have ea : i + (decU (true :: r)).1 = i + 1 + (decU r).1 := e_add i (decU r).1
        refine ⟨1 + (N1 + N2), y2, l2, ?_, ?_, p2, fun h => ?_, t2, keep_trans p t _ _ _ k1 k2'⟩
        · have a : 1 + N1 <= 12 * B + 30 := by
            have b := Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 6 hl) 3)
            have c : 1 + (6 * B + 3) <= 12 * B + 30 := by
              have e : 12 * B + 30 = 1 + (6 * B + 3) + (6 * B + 26) := by lib_nat
              rw [e]; exact Nat.le_add_right _ _
            exact Nat.le_trans (Nat.add_le_add_left b 1) c
          have d := Nat.add_le_add a h2
          rw [<- Nat.add_assoc]
          refine Nat.le_trans d (Nat.le_of_eq ?_)
          show 12 * B + 30 + (r.length + 1) * (12 * B + 30) = (r.length + 1 + 1) * (12 * B + 30)
          lib_nat
        · rw [ea]
          exact iruns_seq xs q 1 _ _ _ _ _ _ _ s (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2)
        · rw [ea] at h
          exact P2 h

end

end Found.Pnp2119

#print axioms Found.Pnp2119.ut_lt
#print axioms Found.Pnp2119.ut_ge
#print axioms Found.Pnp2119.usel_run
#print axioms Found.Pnp2119.e_st
#print axioms Found.Pnp2119.e_add
