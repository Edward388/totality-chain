/-
  T330 piece 1626. found/Pnp1626 -- the end of check (C1) in the form of a first check (route (a)-2,
  PNP_MAP note 91 progress 267): a run in the shape of the conclusion of c1_runR (Pnp1622) -- a value
  pass to Ex with end state y1 (facts I, the readout state OSt at Qg, facts G with the ready state Rdy),
  then a cover pass to Ex2 whose end state y agrees with y1 off the cover area -- gives the first-check
  form of seq_chk (Pnp1624) with the state fact Rdy y /\ OSt y at Qg, when every register that Rdy and
  OSt read is off the cover area (c1_pre; rdy_keep, ost_keep of Pnp1623).

  c1_pre.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1623
import found.Pnp799

namespace Found.Pnp1626

open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1434 (OSt)
open Found.Pnp1620 (Rdy)

theorem c1_pre (xs : List (List Bool)) (q : List IIns) (o0 Ex Ex2 Nn Nn2 Rc R6 Cnt Qs : Nat)
    (R W s M m T S b t u vr K L0 B Qg : Nat) (x : Nat -> List Bool)
    (I X : Prop) (G : (Nat -> List Bool) -> Prop) (gR : forall y, G y -> Rdy R W s M m T S b t u vr K L0 B y)
    (pR : forall c, c < 92 -> (R + c < Rc /\ Nat.beq (R + c) Cnt = false /\ Nat.beq (R + c) Qs = false) \/ R6 + 92 <= R + c)
    (pM : (M < Rc /\ Nat.beq M Cnt = false /\ Nat.beq M Qs = false) \/ R6 + 92 <= M)
    (pE : forall i, i < T ->
      ((i < Rc /\ Nat.beq i Cnt = false /\ Nat.beq i Qs = false) \/ R6 + 92 <= i) /\
      ((Ab T i < Rc /\ Nat.beq (Ab T i) Cnt = false /\ Nat.beq (Ab T i) Qs = false) \/ R6 + 92 <= Ab T i) /\
      ((Be T i < Rc /\ Nat.beq (Be T i) Cnt = false /\ Nat.beq (Be T i) Qs = false) \/ R6 + 92 <= Be T i))
    (pT : (T < Rc /\ Nat.beq T Cnt = false /\ Nat.beq T Qs = false) \/ R6 + 92 <= T)
    (pS : (S < Rc /\ Nat.beq S Cnt = false /\ Nat.beq S Qs = false) \/ R6 + 92 <= S)
    (pt : (t < Rc /\ Nat.beq t Cnt = false /\ Nat.beq t Qs = false) \/ R6 + 92 <= t)
    (pu : (u < Rc /\ Nat.beq u Cnt = false /\ Nat.beq u Qs = false) \/ R6 + 92 <= u)
    (pv : (vr < Rc /\ Nat.beq vr Cnt = false /\ Nat.beq vr Qs = false) \/ R6 + 92 <= vr)
    (pK : forall c, 1 <= c -> c <= 11 ->
      (K + c < Rc /\ Nat.beq (K + c) Cnt = false /\ Nat.beq (K + c) Qs = false) \/ R6 + 92 <= K + c)
    (pL : forall c, 1 <= c -> c <= 10 ->
      (L0 + c < Rc /\ Nat.beq (L0 + c) Cnt = false /\ Nat.beq (L0 + c) Qs = false) \/ R6 + 92 <= L0 + c)
    (pB : forall i, B <= i -> i < B + 26 -> (i < Rc /\ Nat.beq i Cnt = false /\ Nat.beq i Qs = false) \/ R6 + 92 <= i)
    (h : Exists fun N => Exists fun y =>
      ((Exists fun N1 => Exists fun y1 => ((forall z, z < Rc -> Nat.beq z Cnt = false -> Nat.beq z Qs = false -> y z = y1 z) /\
        (forall z, R6 + 92 <= z -> y z = y1 z)) /\ IRuns xs q N1 o0 x Ex y1 /\ I /\ OSt R W y1 Qg /\ G y1) /\
        IRuns xs q N o0 x Ex2 y /\ X) \/
      IRuns xs q N o0 x Nn y \/ IRuns xs q N o0 x Nn2 y) :
    Exists fun N => Exists fun y =>
      (((Exists fun N1 => Exists fun y1 => IRuns xs q N1 o0 x Ex y1 /\ I /\ OSt R W y1 Qg /\ G y1) /\ X) /\
        IRuns xs q N o0 x Ex2 y /\ (Rdy R W s M m T S b t u vr K L0 B y /\ OSt R W y Qg)) \/
      IRuns xs q N o0 x Nn y \/ IRuns xs q N o0 x Nn2 y := by
  obtain ⟨N, y, r⟩ := h
  cases r with
  | inr F => exact ⟨N, y, Or.inr F⟩
  | inl P =>
    obtain ⟨⟨N1, y1, ⟨fl, fh⟩, R1, i1, o1, g1⟩, R2, xx⟩ := P
    have hk : forall z, ((z < Rc /\ Nat.beq z Cnt = false /\ Nat.beq z Qs = false) \/ R6 + 92 <= z) -> y z = y1 z :=
      fun z hz => by
        cases hz with
        | inl a => exact fl z a.1 a.2.1 a.2.2
        | inr a => exact fh z a
    exact ⟨N, y, Or.inl ⟨⟨⟨N1, y1, R1, i1, o1, g1⟩, xx⟩, R2,
      Found.Pnp1623.rdy_keep R W s M m T S b t u vr K L0 B _ y1 y hk pR pM pE pT pS pt pu pv pK pL pB (gR y1 g1),
      Found.Pnp1623.ost_keep R W Qg _ y1 y hk pR o1⟩⟩

end Found.Pnp1626

#print axioms Found.Pnp1626.c1_pre
