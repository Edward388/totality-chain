/-
  T330 piece 946. found/Pnp946 -- checking the output pair of a record (route (a)-2, route R1: in
  the format test of Pnp943 the two bits after a pc field must be the code of an output, that is
  any pair but 0 then 1).

  OutChkAt: at o a read (0 goes to o + 1, 1 to o + 9, past the end to Bad); an INC block at o + 1
  and at o + 8 a read of the second bit (0 goes to o + 17, 1 and past the end to Bad); an INC block
  at o + 9 and at o + 16 a read of the second bit (any bit goes to o + 17, past the end to Bad); an
  INC block at o + 17 that ends at o + 24. From the position p, if the two bits a, b at p, p + 1
  are not 0 then 1, the run reaches o + 24 with the position at p + 2 and the other registers but
  t kept (outchk_ok); if they are 0 then 1 it reaches Bad (outchk_bad). The good pairs are exactly
  the codes of outputs (pair_code).
    * OutChkAt, okP; outchk_ok, outchk_bad, pair_code.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp945
import found.Pnp795

namespace Found.Pnp946

open Found.Pnp774 (IIns inthI binV strAt)
open Found.Pnp799 (IRuns iruns_seq irun1_rdx)
open Found.Pnp779 (binV_inc Keep)
open Found.Pnp802 (IIncAt iinc_run)
open Found.Pnp795 (encO2 decO2)

structure OutChkAt (q : List IIns) (o k i t Bad : Nat) : Prop where
  r0 : inthI q o = some (.rdx k i Bad (o + 1) (o + 9))
  incF : IIncAt q (o + 1) i t
  r8 : inthI q (o + 8) = some (.rdx k i Bad (o + 17) Bad)
  incT : IIncAt q (o + 9) i t
  r16 : inthI q (o + 16) = some (.rdx k i Bad (o + 17) (o + 17))
  inc2 : IIncAt q (o + 17) i t

/-- A good pair: anything but 0 then 1. -/
def okP : Bool -> Bool -> Bool
  | false, false => true
  | false, true => false
  | true, _ => true

theorem pair_code : forall a b : Bool, okP a b = true -> encO2 (decO2 a b) = [a, b]
  | false, false, _ => rfl
  | false, true, h => Bool.noConfusion h
  | true, false, _ => rfl
  | true, true, _ => rfl

theorem keep_tr (i t : Nat) (x y z : Nat -> List Bool) (h1 : Keep i t x y) (h2 : Keep i t y z) : Keep i t x z :=
  fun r ri rt => (h2 r ri rt).trans (h1 r ri rt)

theorem outchk_ok (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (hit : Nat.beq i t = false) (p : Nat) (a b : Bool) (hok : okP a b = true)
    (ha : strAt xs k p = some a) (hb : strAt xs k (p + 1) = some b) (x : Nat -> List Bool)
    (hx : binV (x i) = p) (ht : x t = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x (o + 24) y /\ binV (y i) = p + 2 /\ y t = [] /\
      Keep i t x y := by
  have r0 := irun1_rdx xs q o k i Bad (o + 1) (o + 9) h.r0 x
  rw [hx, ha] at r0
  cases a with
  | false =>
    cases b with
    | true => exact Bool.noConfusion hok
    | false =>
      obtain ⟨N1, y1, _, R1, a1, t1, k1⟩ := iinc_run xs q (o + 1) i t h.incF hit (x i) x rfl ht
      have r2 := irun1_rdx xs q (o + 8) k i Bad (o + 17) Bad h.r8 y1
      rw [a1, binV_inc, hx, hb] at r2
      obtain ⟨N3, y3, _, R3, a3, t3, k3⟩ := iinc_run xs q (o + 17) i t h.inc2 hit (y1 i) y1 rfl t1
      refine ⟨1 + N1 + 1 + N3, y3, ?_, by rw [a3, binV_inc, a1, binV_inc, hx], t3, keep_tr i t x y1 y3 k1 k3⟩
      exact iruns_seq xs q _ _ _ _ _ x y1 y3 (iruns_seq xs q _ 1 _ _ _ x y1 y1
        (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2) R3
  | true =>
    obtain ⟨N1, y1, _, R1, a1, t1, k1⟩ := iinc_run xs q (o + 9) i t h.incT hit (x i) x rfl ht
    have r2 := irun1_rdx xs q (o + 16) k i Bad (o + 17) (o + 17) h.r16 y1
    have r2' : IRuns xs q 1 (o + 16) y1 (o + 17) y1 := by
      rw [a1, binV_inc, hx, hb] at r2
      cases b <;> exact r2
    obtain ⟨N3, y3, _, R3, a3, t3, k3⟩ := iinc_run xs q (o + 17) i t h.inc2 hit (y1 i) y1 rfl t1
    refine ⟨1 + N1 + 1 + N3, y3, ?_, by rw [a3, binV_inc, a1, binV_inc, hx], t3, keep_tr i t x y1 y3 k1 k3⟩
    exact iruns_seq xs q _ _ _ _ _ x y1 y3 (iruns_seq xs q _ 1 _ _ _ x y1 y1
      (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2') R3

theorem outchk_bad (xs : List (List Bool)) (q : List IIns) (o k i t Bad : Nat) (h : OutChkAt q o k i t Bad)
    (hit : Nat.beq i t = false) (p : Nat) (ha : strAt xs k p = some false) (hb : strAt xs k (p + 1) = some true)
    (x : Nat -> List Bool) (hx : binV (x i) = p) (ht : x t = []) :
    Exists fun N => Exists fun y => IRuns xs q N o x Bad y := by
  have r0 := irun1_rdx xs q o k i Bad (o + 1) (o + 9) h.r0 x
  rw [hx, ha] at r0
  obtain ⟨N1, y1, _, R1, a1, _, _⟩ := iinc_run xs q (o + 1) i t h.incF hit (x i) x rfl ht
  have r2 := irun1_rdx xs q (o + 8) k i Bad (o + 17) Bad h.r8 y1
  rw [a1, binV_inc, hx, hb] at r2
  exact ⟨1 + N1 + 1, y1, iruns_seq xs q _ 1 _ _ _ x y1 y1 (iruns_seq xs q 1 _ _ _ _ x x y1 r0 R1) r2⟩

end Found.Pnp946

#print axioms Found.Pnp946.pair_code
#print axioms Found.Pnp946.keep_tr
#print axioms Found.Pnp946.outchk_ok
#print axioms Found.Pnp946.outchk_bad
