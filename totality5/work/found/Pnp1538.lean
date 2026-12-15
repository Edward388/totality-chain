/-
  T330 piece 1538. found/Pnp1538 -- counting the cells of a coded slot in binary (route (a)-2,
  PNP_MAP note 91 progress 171, step (c2-c)): the skeleton entry check needs the length of the decoded
  own slot, |decC l| (Pnp1338: two bits per cell, 00 empty, 10 and 11 a bit, 01 or a short end stops).
  CntCAt q o l p v t E pops two bits of l; on 00, 10, 11 it pushes one bit on v, adds v to p with the
  adder AddAtB of Pnp1302 (temporary t) and goes back; on 01 or an early end it leaves at E.
  cntc_run: from c in l, a binary a in p and v, t empty, the run ends at E with v, t empty and a binary
  number in p of value binV a + |decC c|; every register other than l, p, v, t is as at the start.

  CntCAt; one_step, cntc_run.
    * CntCAt; cntc_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1534
import found.Pnp1338

namespace Found.Pnp1538

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp801 (irun1_pop_nil irun1_pop_cons irun1_push)
open Found.Pnp1302 (addL AddAtB add_run)
open Found.Pnp1534 (inc_val bsel_same)
open Found.Pnp1338 (decC)

/-- The code counting gadget. -/
structure CntCAt (q : List IIns) (o l p v t E : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop l E (o + 1) (o + 2)))
  i1 : inthI q (o + 1) = some (.base (.pop l E (o + 3) E))
  i2 : inthI q (o + 2) = some (.base (.pop l E (o + 3) (o + 3)))
  i3 : inthI q (o + 3) = some (.base (.push v true))
  ad : AddAtB q (o + 4) p v t o

/-- The counting tail: one bit on v, added to p, back at o. -/
theorem one_step (xs : List (List Bool)) (q : List IIns) (o l p v t E : Nat) (he : CntCAt q o l p v t E)
    (hpv : Nat.beq p v = false) (hvp : Nat.beq v p = false) (hpt : Nat.beq p t = false) (htp : Nat.beq t p = false)
    (hvt : Nat.beq v t = false) (htv : Nat.beq t v = false)
    (a : List Bool) (x : Nat -> List Bool) (xp : x p = a) (xv : x v = []) (xt : x t = []) :
    Exists fun N => Exists fun y => IRuns xs q N (o + 3) x o y /\ y p = addL false a (true :: []) /\ y v = [] /\
      y t = [] /\ forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> y r = x r := by
  have R1 := irun1_push xs q (o + 3) v true he.i3 x
  have x1v : upd x v (true :: x v) v = true :: [] := by rw [upd_same, xv]
  have x1p : upd x v (true :: x v) p = a := by rw [upd_other x v p _ hpv, xp]
  have x1t : upd x v (true :: x v) t = [] := by rw [upd_other x v t _ htv, xt]
  obtain ⟨N2, y2, _, R2, p2, v2, t2, k2⟩ := add_run xs q (o + 4) p v t o he.ad hpv hvp hpt htp hvt htv a (true :: [])
    _ x1p x1v x1t
  exact ⟨_, y2, iruns_seq xs q 1 N2 _ _ _ _ _ _ R1 R2, p2, v2, t2, fun r rp rv rt =>
    (k2 r rp rv rt).trans (upd_other x v r _ rv)⟩

/-- The counting run. -/
theorem cntc_run (xs : List (List Bool)) (q : List IIns) (o l p v t E : Nat) (he : CntCAt q o l p v t E)
    (hpv : Nat.beq p v = false) (hvp : Nat.beq v p = false) (hpt : Nat.beq p t = false) (htp : Nat.beq t p = false)
    (hvt : Nat.beq v t = false) (htv : Nat.beq t v = false) (hlp : Nat.beq l p = false) (hpl : Nat.beq p l = false)
    (hlv : Nat.beq l v = false) (hvl : Nat.beq v l = false) (hlt : Nat.beq l t = false) (htl : Nat.beq t l = false) :
    forall (c a : List Bool) (x : Nat -> List Bool), x l = c -> x p = a -> x v = [] -> x t = [] ->
      Exists fun N => Exists fun y =>
        IRuns xs q N o x E y /\ binV (y p) = binV a + (decC c).length /\ y v = [] /\ y t = [] /\
        forall r, Nat.beq r l = false -> Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false ->
          y r = x r
  | [], a, x, xl, xp, xv, xt =>
    ⟨1, x, irun1_pop_nil xs q o l E (o + 1) (o + 2) he.i0 x xl, by rw [xp]; rfl, xv, xt, fun _ _ _ _ _ => rfl⟩
  | false :: [], a, x, xl, xp, xv, xt => by
    have R0 := irun1_pop_cons xs q o l E (o + 1) (o + 2) he.i0 x false [] xl
    have R1 := irun1_pop_nil xs q (o + 1) l E (o + 3) E he.i1 (upd x l []) (upd_same x l [])
    refine ⟨_, _, iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1, ?_, ?_, ?_, fun r rl _ _ _ => upd_other x l r _ rl⟩
    · rw [upd_other x l p _ hpl, xp]; rfl
    · rw [upd_other x l v _ hvl, xv]
    · rw [upd_other x l t _ htl, xt]
  | true :: [], a, x, xl, xp, xv, xt => by
    have R0 := irun1_pop_cons xs q o l E (o + 1) (o + 2) he.i0 x true [] xl
    have R1 := irun1_pop_nil xs q (o + 2) l E (o + 3) (o + 3) he.i2 (upd x l []) (upd_same x l [])
    refine ⟨_, _, iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1, ?_, ?_, ?_, fun r rl _ _ _ => upd_other x l r _ rl⟩
    · rw [upd_other x l p _ hpl, xp]; rfl
    · rw [upd_other x l v _ hvl, xv]
    · rw [upd_other x l t _ htl, xt]
  | false :: true :: c, a, x, xl, xp, xv, xt => by
    have R0 := irun1_pop_cons xs q o l E (o + 1) (o + 2) he.i0 x false (true :: c) xl
    have R1 := irun1_pop_cons xs q (o + 1) l E (o + 3) E he.i1 (upd x l (true :: c)) true c (upd_same x l _)
    refine ⟨_, _, iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1, ?_, ?_, ?_,
      fun r rl _ _ _ => (upd_other _ l r _ rl).trans (upd_other x l r _ rl)⟩
    · rw [upd_other _ l p _ hpl, upd_other x l p _ hpl, xp]; rfl
    · rw [upd_other _ l v _ hvl, upd_other x l v _ hvl, xv]
    · rw [upd_other _ l t _ htl, upd_other x l t _ htl, xt]
  | false :: false :: c, a, x, xl, xp, xv, xt => by
    have R0 := irun1_pop_cons xs q o l E (o + 1) (o + 2) he.i0 x false (false :: c) xl
    have R1 := irun1_pop_cons xs q (o + 1) l E (o + 3) E he.i1 (upd x l (false :: c)) false c (upd_same x l _)
    have x2l : upd (upd x l (false :: c)) l c l = c := upd_same _ l c
    have x2p : upd (upd x l (false :: c)) l c p = a := by rw [upd_other _ l p _ hpl, upd_other x l p _ hpl, xp]
    have x2v : upd (upd x l (false :: c)) l c v = [] := by rw [upd_other _ l v _ hvl, upd_other x l v _ hvl, xv]
    have x2t : upd (upd x l (false :: c)) l c t = [] := by rw [upd_other _ l t _ htl, upd_other x l t _ htl, xt]
    obtain ⟨N3, y3, R3, p3, v3, t3, k3⟩ := one_step xs q o l p v t E he hpv hvp hpt htp hvt htv a _ x2p x2v x2t
    obtain ⟨N4, y, R4, p4, v4, t4, k4⟩ := cntc_run xs q o l p v t E he hpv hvp hpt htp hvt htv hlp hpl hlv hvl hlt htl
      c (addL false a (true :: [])) y3 ((k3 l hlp hlv hlt).trans x2l) p3 v3 t3
    refine ⟨_, y, iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R3) R4,
      ?_, v4, t4, fun r rl rp rv rt => ?_⟩
    · rw [p4, inc_val, Nat.add_assoc, Nat.add_comm 1]; rfl
    · rw [k4 r rl rp rv rt, k3 r rp rv rt, upd_other _ l r _ rl, upd_other x l r _ rl]
  | true :: b :: c, a, x, xl, xp, xv, xt => by
    have R0 := irun1_pop_cons xs q o l E (o + 1) (o + 2) he.i0 x true (b :: c) xl
    have R1 := irun1_pop_cons xs q (o + 2) l E (o + 3) (o + 3) he.i2 (upd x l (b :: c)) b c (upd_same x l _)
    rw [bsel_same] at R1
    have x2l : upd (upd x l (b :: c)) l c l = c := upd_same _ l c
    have x2p : upd (upd x l (b :: c)) l c p = a := by rw [upd_other _ l p _ hpl, upd_other x l p _ hpl, xp]
    have x2v : upd (upd x l (b :: c)) l c v = [] := by rw [upd_other _ l v _ hvl, upd_other x l v _ hvl, xv]
    have x2t : upd (upd x l (b :: c)) l c t = [] := by rw [upd_other _ l t _ htl, upd_other x l t _ htl, xt]
    obtain ⟨N3, y3, R3, p3, v3, t3, k3⟩ := one_step xs q o l p v t E he hpv hvp hpt htp hvt htv a _ x2p x2v x2t
    obtain ⟨N4, y, R4, p4, v4, t4, k4⟩ := cntc_run xs q o l p v t E he hpv hvp hpt htp hvt htv hlp hpl hlv hvl hlt htl
      c (addL false a (true :: [])) y3 ((k3 l hlp hlv hlt).trans x2l) p3 v3 t3
    have dl : (decC (true :: b :: c)).length = (decC c).length + 1 := by
      cases b with
      | false => rfl
      | true => rfl
    refine ⟨_, y, iruns_seq xs q _ N4 _ _ _ _ _ _ (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q 1 1 _ _ _ _ _ _ R0 R1) R3) R4,
      ?_, v4, t4, fun r rl rp rv rt => ?_⟩
    · rw [p4, inc_val, dl, Nat.add_assoc, Nat.add_comm 1]
    · rw [k4 r rl rp rv rt, k3 r rp rv rt, upd_other _ l r _ rl, upd_other x l r _ rl]

end Found.Pnp1538

#print axioms Found.Pnp1538.one_step
#print axioms Found.Pnp1538.cntc_run
